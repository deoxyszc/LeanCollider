/-!
# DEMO-C001: Collatz Conjecture (Format Example Only)

Classic open conjecture used solely as a formatting example for `CONJECTURES.md`.
Future AI-discovered conjectures start from `C-001`.
-/

namespace Conjecture

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

/-- Every positive integer eventually reaches `1` under iteration of the Collatz map. -/
theorem demo_collatz_conjecture (n : Nat) (hn : 0 < n) :
    ∃ k : Nat, collatzIter k n = 1 := by
  sorry

/-- Concrete witness 1 (0 sorry): `n = 3` reaches `1` in 7 steps. -/
example : collatzIter 7 3 = 1 := rfl

/-- Concrete witness 2 (0 sorry): `n = 6` reaches `1` in 8 steps. -/
example : collatzIter 8 6 = 1 := rfl

end Conjecture
