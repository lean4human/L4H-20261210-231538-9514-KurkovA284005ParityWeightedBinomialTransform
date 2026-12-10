import Mathlib

def wishpool_target_prop : Prop :=
  let a : ℕ → ℕ := fun r =>
    (Finset.range (r.log2 + 1)).prod (fun i => 1 + (Nat.digits 2 (r / 2 ^ i)).sum)
  let b : ℕ → ℕ := fun k =>
    let w := k.log2 + 1
    Nat.card { p : Equiv.Perm (Fin (w + 1)) //
      ∀ j : Fin (w + 1), j < p j ↔ j.val < w ∧ k.testBit (w - 1 - j.val) = true }
  ∀ n : ℕ,
    a n = (Finset.range (n + 1)).sum (fun k => (Nat.choose n k % 2) * b k)
