/* Integer proposals for the 17-trit renewal table.  No raw rows on disk.
 * Build with POWER_HEIGHT=9 or 10 for the short independent tests.
 * Stream order: credits 13 down to 0, columns 0 through 11 within a credit.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

#ifndef POWER_HEIGHT
#define POWER_HEIGHT 17
#endif
#if POWER_HEIGHT != 17 && POWER_HEIGHT != 10 && POWER_HEIGHT != 9
#error Only the public depth and the small regression depths are supported
#endif

typedef uint32_t Word;
typedef uint64_t Wide;
enum { CAP = 13, SWEEPS = 55, LIMIT = (1U << 27) - 1U };
/* Rounded down prices at exponent 9/10, denominator 2^28. */
static const Wide A = 77087841U, B = 207202511U, D = 386653558U;
static Word M, L, N, blocks, lanes;

static Word pow3(unsigned n) {
    Word v = 1;
    while (n--) v *= 3;
    return v;
}
static Word *allocate(Word n) {
    Word *p = (Word *)malloc(sizeof(Word) * (size_t)n);
    if (!p) {
        fputs("Not enough memory for the integer tables\n", stderr);
        exit(2);
    }
    return p;
}
static inline Word smaller(Word x, Word y) { return x < y ? x : y; }
static inline Word clip(Wide x) {
    x >>= 28;
    return x < LIMIT ? (Word)x : LIMIT;
}
static inline Word advance(Word x, Word step, Word modulus) {
    x += step;
    return x < modulus ? x : x - modulus;
}

/* The saturated row is its own upper successor.  Walk backwards along
 * x -> 4x+1 mod M, including the original 48 warmup positions.
 * M is odd, so its own residue modulo four is its inverse modulo four. */
static void top(Word *out, const Word *u, const Word *v) {
    Word x = 0, t = 0;
    for (Word i = 0; i < M + 48; ++i) {
        Wide z = A * t;
        if (x % 3 == 1) z += B * u[((4*x-1)/3) % L];
        if (x % 3 == 2) z += D * v[((2*x-1)/3) % L];
        t = clip(z);
        if (i >= 48) out[x] = t;
        Word y = x ? x-1 : M-1;
        Word m = ((4U - (y & 3U)) * (M & 3U)) & 3U;
        x = (y + m*M) >> 2;
    }
}

/* u and v are projections from the previous sweep.  up is a full row
 * from this sweep.  At zero credit both side contributions vanish. */
static void lower(Word *out, const Word *up, const Word *u, const Word *v) {
    Word i = 1, j = 1, k = 1;
    if (!v) {
        for (Word h = 0; h < M; ++h) {
            out[h] = clip(A * up[i]);
            i = advance(i, 4, M);
        }
        return;
    }
    for (Word h = 0; h < L; ++h) {
        out[3*h] = clip(A * up[i]);
        i = advance(i, 4, M);
        out[3*h+1] = clip(A * up[i] + B * u[j]);
        i = advance(i, 4, M);
        out[3*h+2] = clip(A * up[i] + D * v[k]);
        i = advance(i, 4, M);
        j = advance(j, 4, L);
        k = advance(k, 2, L);
    }
}

/* The first ceil(N/2) values occupy the low halves of the 64-bit lanes.
 * The rest occupy high halves.  The last high half is always zero. */
static void packet(Word col, const Word *src, Word *line) {
    Word stride = col < 9 ? 9 : 3;
    Word half = lanes * blocks * stride;
    for (Word i = 0; i < blocks; ++i) {
        Word at = col % stride + i * stride;
        for (Word j = 0; j + 1 < lanes; ++j) {
            line[2*j] = src[at];
            line[2*j+1] = src[at + half];
            at += blocks * stride;
        }
        line[2*lanes-2] = src[at];
        line[2*lanes-1] = 0;
        if (fwrite(line, sizeof(Word), 2*lanes, stdout) != 2*lanes) {
            fputs("Cannot write packet\n", stderr);
            exit(3);
        }
    }
}
int main(int argc, char **argv) {
    const Word one = 1;
    if (argc != 2 || strcmp(argv[1], "--stream") != 0) {
        fputs("usage: power --stream\n", stderr);
        return 1;
    }
    if (*(const unsigned char *)&one != 1 || sizeof(Word) != 4) {
        fputs("Little-endian 32-bit words required\n", stderr);
        return 1;
    }
#ifdef _WIN32
    if (_setmode(_fileno(stdout), _O_BINARY) == -1) return 1;
#endif
    M = pow3(POWER_HEIGHT);
    L = M/3;
    N = pow3(POWER_HEIGHT/2);
    blocks = M / (9*N);
    lanes = (N+1)/2;
    Word *low[CAP+1];
    for (int c = 0; c <= CAP; ++c) {
        low[c] = allocate(L);
        for (Word i = 0; i < L; ++i) low[c][i] = 1U << 20;
    }
    /* The last use of the full row at c is at credit c-2. */
    Word *ring[3] = {allocate(M), allocate(M), allocate(M)};
    Word *line = allocate(2*lanes);
    for (int sweep = 1; sweep <= SWEEPS; ++sweep) {
        Word root = 0;
        for (int c = CAP; c >= 0; --c) {
            Word *out = ring[c%3], *u = low[c];
            const Word *v = c ? low[c-1] : NULL;
            if (c == CAP) top(out, u, v);
            else lower(out, ring[smaller((Word)c+2, CAP)%3], u, v);
            if (c == 1) root = out[5];
            for (Word i = 0; i < L; ++i) {
                Word z = smaller(out[i], smaller(out[i+L], out[i+2*L]));
                if (POWER_HEIGHT == 17 && sweep == SWEEPS && (!z || z < u[i])) {
                    fprintf(stderr, "Projection failed at credit %d index %u\n", c, i);
                    return 4;
                }
                u[i] = z;
            }
            if (sweep == SWEEPS)
                for (Word col = 0; col < 12; ++col)
                    packet(col, col < 9 ? out : u, line);
        }
        if (sweep % 5 == 0) {
            fprintf(stderr, "sweep %d of %d, root %u\n", sweep, SWEEPS, root);
            fflush(stderr);
        }
    }
    free(line);
    for (int i = 0; i < 3; ++i) free(ring[i]);
    for (int c = 0; c <= CAP; ++c) free(low[c]);
    return fflush(stdout) ? 5 : 0;
}
