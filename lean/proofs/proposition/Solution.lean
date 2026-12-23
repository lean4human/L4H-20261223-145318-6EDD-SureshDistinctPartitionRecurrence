import Target
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

open scoped Classical

private theorem sureshProof.nonempty {r : ℕ} (hr : 1 ≤ r) (t : r.Partition) :
    t.parts.toFinset.Nonempty := by
  by_contra hn
  have hzero : t.parts.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hempty : t.parts = 0 := by simpa using hzero
  have ht := t.parts_sum
  rw [hempty, Multiset.sum_zero] at ht
  omega

private noncomputable def sureshProof.largest {r : ℕ} (hr : 1 ≤ r) (t : r.Partition) : ℕ :=
  t.parts.toFinset.max' (sureshProof.nonempty hr t)

private theorem sureshProof.largest_mem {r : ℕ} (hr : 1 ≤ r) (t : r.Partition) :
    sureshProof.largest hr t ∈ t.parts := by
  simpa [sureshProof.largest] using Finset.max'_mem _ (sureshProof.nonempty hr t)

private theorem sureshProof.le_largest {r : ℕ} (hr : 1 ≤ r) (t : r.Partition)
    {i : ℕ} (hi : i ∈ t.parts) : i ≤ sureshProof.largest hr t :=
  Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hi)

private noncomputable def sureshProof.tails (n r k p : ℕ) : Finset r.Partition :=
  (Nat.Partition.distincts r).filter fun t =>
    (∀ x ∈ t.parts, x ≤ k) ∧ Nat.Prime (n + p * t.parts.prod)

private theorem sureshProof.mem_tails {n r k p : ℕ} {t : r.Partition} :
    t ∈ sureshProof.tails n r k p ↔
      t.parts.Nodup ∧ (∀ x ∈ t.parts, x ≤ k) ∧ Nat.Prime (n + p * t.parts.prod) := by
  simp [sureshProof.tails, Nat.Partition.distincts]

private theorem sureshProof.fiber {n r k p j : ℕ} (hr : 1 ≤ r)
    (hj : j ∈ Finset.Icc 1 (min r k)) :
    ((sureshProof.tails n r k p).filter fun t => sureshProof.largest hr t = j).card =
      (sureshProof.tails n (r-j) (j-1) (p*j)).card := by
  have hj₁ := (Finset.mem_Icc.mp hj).1
  have hjr := le_trans (Finset.mem_Icc.mp hj).2 (min_le_left _ _)
  have hjk := le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _)
  let e := Nat.Partition.partitionWithPartEquiv hj₁ hjr
  symm
  apply Finset.card_bij
    (fun (u : (r-j).Partition) (_ : u ∈ sureshProof.tails n (r-j) (j-1) (p*j)) => (e.symm u).val)
  · intro u hu
    rcases sureshProof.mem_tails.mp hu with ⟨hund, hub, hup⟩
    have he : (e.symm u).val.parts = j ::ₘ u.parts :=
      Nat.Partition.partitionWithPartEquiv_symm_apply_parts hj₁ hjr u
    have hjmem : j ∈ (e.symm u).val.parts := (e.symm u).property
    have hn : j ∉ u.parts := fun h => by have := hub j h; omega
    have hb : ∀ x ∈ (e.symm u).val.parts, x ≤ j := by
      intro x hx
      rw [he, Multiset.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact le_trans (hub x hx) (Nat.sub_le _ _)
    apply Finset.mem_filter.mpr
    constructor
    · apply sureshProof.mem_tails.mpr
      refine ⟨?_, fun x hx => (hb x hx).trans hjk, ?_⟩
      · rw [he, Multiset.nodup_cons]
        exact ⟨hn, hund⟩
      · simpa [he, Multiset.prod_cons, Nat.mul_assoc] using hup
    · exact le_antisymm (hb _ (sureshProof.largest_mem hr _))
        (sureshProof.le_largest hr _ hjmem)
  · intro u _ v _ he
    apply e.symm.injective
    exact Subtype.ext he
  · intro t ht
    obtain ⟨ht, hlarge⟩ := Finset.mem_filter.mp ht
    obtain ⟨htnd, _, htp⟩ := sureshProof.mem_tails.mp ht
    have hjmem : j ∈ t.parts := hlarge ▸ sureshProof.largest_mem hr t
    let u := e ⟨t, hjmem⟩
    have he : u.parts = t.parts.erase j :=
      Nat.Partition.partitionWithPartEquiv_apply_parts hj₁ hjr ⟨t, hjmem⟩
    have hparts : j ::ₘ u.parts = t.parts := by rw [he, Multiset.cons_erase hjmem]
    refine ⟨u, sureshProof.mem_tails.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [he]
      exact htnd.erase j
    · intro x hx
      rw [he] at hx
      obtain ⟨hne, hxm⟩ := htnd.mem_erase_iff.mp hx
      have hle := sureshProof.le_largest hr t hxm
      omega
    · rw [← hparts, Multiset.prod_cons, ← Nat.mul_assoc] at htp
      exact htp
    · exact congrArg Subtype.val (e.symm_apply_apply ⟨t, hjmem⟩)

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  refine ⟨?_, ?_, ?_⟩
  · intro k p _
    have hzero :
        (sureshProof.tails n 0 k p) =
          if Nat.Prime (n+p) then {default} else ∅ := by
      ext t
      cases Subsingleton.elim t (default : Nat.Partition 0)
      by_cases h : Nat.Prime (n+p) <;> simp [sureshProof.mem_tails, h]
    change (sureshProof.tails n 0 k p).card = _
    rw [hzero]
    split_ifs <;> simp
  · intro r k p hr _
    change (sureshProof.tails n r k p).card =
      ∑ j ∈ Finset.Icc 1 (min r k), (sureshProof.tails n (r-j) (j-1) (p*j)).card
    have hmap : ∀ t ∈ sureshProof.tails n r k p,
        sureshProof.largest hr t ∈ Finset.Icc 1 (min r k) := by
      intro t ht
      have hm := sureshProof.largest_mem hr t
      exact Finset.mem_Icc.mpr ⟨t.parts_pos hm, le_min (t.le_of_mem_parts hm)
        ((sureshProof.mem_tails.mp ht).2.1 _ hm)⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := sureshProof.largest hr) hmap]
    exact Finset.sum_congr rfl fun _ hj => sureshProof.fiber hr hj
  · unfold sureshCount sureshTail
    congr 1
    ext t
    simp
    intro _ _ x hx
    exact t.le_of_mem_parts hx
