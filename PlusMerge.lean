module
public import PlusRead

/-! Merge the nine interleaved checks without expanding packet functions. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Pack

theorem merge9 {f : ℕ → Bool}
    (h0 : Cover (fun j => f (0+9*j)) 0 729)
    (h1 : Cover (fun j => f (1+9*j)) 0 729)
    (h2 : Cover (fun j => f (2+9*j)) 0 729)
    (h3 : Cover (fun j => f (3+9*j)) 0 729)
    (h4 : Cover (fun j => f (4+9*j)) 0 729)
    (h5 : Cover (fun j => f (5+9*j)) 0 729)
    (h6 : Cover (fun j => f (6+9*j)) 0 729)
    (h7 : Cover (fun j => f (7+9*j)) 0 729)
    (h8 : Cover (fun j => f (8+9*j)) 0 729) :
    ∀ h < 6561, f h = true := by
  intro h hh
  have hq : h/9 < 729 := by omega
  have a : h%9 = 0 ∨ h%9 = 1 ∨ h%9 = 2 ∨ h%9 = 3 ∨ h%9 = 4 ∨ h%9 = 5 ∨ h%9 = 6 ∨ h%9 = 7 ∨ h%9 = 8 := by omega
  rcases a with a | a | a | a | a | a | a | a | a
  · have := h0.span.all (h/9) hq
    simpa only [show 0+9*(h/9) = h by omega] using this
  · have := h1.span.all (h/9) hq
    simpa only [show 1+9*(h/9) = h by omega] using this
  · have := h2.span.all (h/9) hq
    simpa only [show 2+9*(h/9) = h by omega] using this
  · have := h3.span.all (h/9) hq
    simpa only [show 3+9*(h/9) = h by omega] using this
  · have := h4.span.all (h/9) hq
    simpa only [show 4+9*(h/9) = h by omega] using this
  · have := h5.span.all (h/9) hq
    simpa only [show 5+9*(h/9) = h by omega] using this
  · have := h6.span.all (h/9) hq
    simpa only [show 6+9*(h/9) = h by omega] using this
  · have := h7.span.all (h/9) hq
    simpa only [show 7+9*(h/9) = h by omega] using this
  · have := h8.span.all (h/9) hq
    simpa only [show 8+9*(h/9) = h by omega] using this

#print axioms merge9
end CollatzLocal.Narrow.RangePlus
end
