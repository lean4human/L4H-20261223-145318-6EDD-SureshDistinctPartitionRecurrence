import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

noncomputable def sureshTail (n r k p : ℕ) : ℕ :=
  ((Nat.Partition.distincts r).filter fun t =>
    (∀ x ∈ t.parts, x ≤ k) ∧ Nat.Prime (n + p * t.parts.prod)).card

noncomputable def sureshCount (n : ℕ) : ℕ :=
  ((Nat.Partition.distincts n).filter fun t => Nat.Prime (n + t.parts.prod)).card

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ k p : ℕ, 1 ≤ p → sureshTail n 0 k p = if Nat.Prime (n + p) then 1 else 0) ∧
    (∀ r k p : ℕ, 1 ≤ r → 1 ≤ p →
      sureshTail n r k p =
        ∑ j ∈ Finset.Icc 1 (min r k), sureshTail n (r - j) (j - 1) (p * j)) ∧
    sureshCount n = sureshTail n n n 1
