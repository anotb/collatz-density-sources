"""Prepare the 17-trit integer proposals offline before Lean elaboration.

The only persistent outputs are .lake/build/tables/pack/PlusD*.bin and
the completion stamp. Validate existing files before any regeneration.
"""
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory
import hashlib
import json
import os
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
CHUNK = 1 << 20


def names():
    return [f'PlusD{c:02d}{j:02d}.bin' for c in range(13, -1, -1) for j in range(12)]


def manifest(raw):
    spec = json.loads(raw)
    height = spec['depth']
    if type(height) is not int or height not in (10, 17):
        raise ValueError('unsupported trit depth')
    n = 3**(height // 2)
    length = 8 * ((n + 1) // 2) * (3**height // (9 * n))
    if type(spec['number_of_bytes']) is not int or spec['number_of_bytes'] != length:
        raise ValueError('unexpected packet length')
    sha = spec['sha256']
    if sorted(sha) != sorted(names()) or any(not re.fullmatch('[0-9a-f]{64}', v) for v in sha.values()):
        raise ValueError('invalid packet manifest')
    return height, length, sha


def match(path, size, digest):
    if path.is_symlink() or (path.exists() and not path.is_file()):
        raise ValueError('unexpected packet location ' + str(path))
    if not path.is_file():
        return False
    if path.stat().st_size != size:
        raise ValueError('wrong packet length ' + str(path))
    h = hashlib.sha256()
    with path.open('rb') as f:
        for data in iter(lambda: f.read(CHUNK), b''):
            h.update(data)
    if h.hexdigest() != digest:
        raise ValueError('existing packet disagrees with manifest ' + str(path))
    return True


def executable(stage, height):
    if height not in (9, 10, 17):
        raise ValueError('unsupported trit depth')
    src = HERE / 'power.c'
    if os.name == 'nt':
        exe = stage / 'make-tables.exe'
        cmd = ['cl', '/nologo', '/O2', '/D_CRT_SECURE_NO_WARNINGS', f'/DPOWER_HEIGHT={height}',
               '/Fe:' + str(exe), '/Fo:' + str(stage / 'power.obj'), str(src)]
    else:
        exe = stage / 'make-tables'
        cmd = ['cc', '-O3', '-std=c11', f'-DPOWER_HEIGHT={height}', str(src), '-o', str(exe)]
    env = dict(os.environ, TMP=str(stage), TEMP=str(stage), TMPDIR=str(stage))
    subprocess.run(cmd, cwd=stage, env=env, check=True)
    return exe


def receive(pipe, size, name, digest, dest=None):
    """Hash exactly one packet, with at most one chunk in flight."""
    h = hashlib.sha256()
    left = size
    while left:
        data = pipe.read(min(left, CHUNK))
        if not data:
            raise RuntimeError('incomplete computation for ' + name)
        h.update(data)
        if dest is not None:
            dest.write(data)
        left -= len(data)
    if h.hexdigest() != digest:
        raise RuntimeError('computation mismatch for ' + name)


def install(pipe, pack, name, size, digest):
    path = pack / name
    with NamedTemporaryFile(dir=pack, suffix='.bin', delete=False) as stream:
        temp = Path(stream.name)
        try:
            receive(pipe, size, name, digest, stream)
            stream.close()
            if not match(path, size, digest):
                temp.rename(path)
        finally:
            stream.close()
            temp.unlink(missing_ok=True)


def generate(exe, pack, pending, size, sha):
    flags = {'creationflags': subprocess.BELOW_NORMAL_PRIORITY_CLASS} if os.name == 'nt' else {}
    with subprocess.Popen([exe, '--stream'], cwd=exe.parent, stdout=subprocess.PIPE, **flags) as child:
        try:
            for name in names():
                if name in pending:
                    install(child.stdout, pack, name, size, sha[name])
                else:
                    receive(child.stdout, size, name, sha[name])
            if child.stdout.read(1) or child.wait() != 0:
                raise RuntimeError('inconsistent generator exit')
        except BaseException:
            if child.poll() is None:
                child.terminate()
            raise


def prepare():
    if HERE.name != 'witness':
        raise RuntimeError('use the package witness directory to prepare tables')
    raw = (HERE / 'packets.json').read_bytes()
    height, size, sha = manifest(raw)
    directory = HERE.parent / '.lake' / 'build' / 'tables'
    pack = directory / 'pack'
    pack.mkdir(parents=True, exist_ok=True)
    if pack.is_symlink() or directory.is_symlink():
        raise ValueError('unexpected table directory')
    stamp = directory / 'complete'
    stamp.unlink(missing_ok=True)
    pending = {k for k in names() if not match(pack / k, size, sha[k])}
    if pending:
        if shutil.disk_usage(directory).free < (len(pending) + 1) * size + (8 << 20):
            raise OSError('not enough free space for integer certificates')
        with TemporaryDirectory(dir=directory) as tmp:
            exe = executable(Path(tmp), height)
            generate(exe, pack, pending, size, sha)
    stamp.write_bytes((hashlib.sha256(raw).hexdigest() + '\n').encode())
    print('checked', len(sha), 'integer packets for depth', height)


if __name__ == '__main__':
    prepare()
