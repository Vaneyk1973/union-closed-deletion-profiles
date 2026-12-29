-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Realize
import Simultaneous
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Profiles
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem necessary {T : Finset α} {d : Finset α → α → ℤ}
    {F : Family (α ⊕ β)} (h : Matches T d F) : Parity T d := by
  intro S hs i hi j hj
  rw [← h S hs i hi,← h S hs j hj]
  unfold deficit
  omega

omit [DecidableEq α] in
theorem marked_mono {S T : Finset α} (β : Type) (h : S ⊆ T) :
    marked β S ⊆ marked β T := by
  rintro (i|b) hi
  · exact inl_mem_disjSum.mpr (h (inl_mem_disjSum.mp hi))
  · exact (notMem_empty b (inr_mem_disjSum.mp hi)).elim

theorem zero_proj (F : Family (α ⊕ β)) :
    proj F (marked β ∅) = F := by
  have e : marked β (∅ : Finset α) = ∅ := by ext j; cases j <;> simp [marked]
  simp [proj,e]

/-- Initial marked scarcity in an exact realization. -/
theorem initial {T : Finset α} {d : Finset α → α → ℤ} {W : Family (α ⊕ β)}
    (matchW : Matches T d W) (pos : ∀ j ∈ T, 0 < d ∅ j) :
    ∀ z ∈ marked β T, 2 * freq W z < W.card := by
  rintro (j|v) h
  · have hj : j ∈ T := inl_mem_disjSum.mp h
    have e := matchW ∅ (empty_subset _) j (by simpa)
    rw [zero_proj] at e
    unfold deficit at e
    have := pos j hj
    omega
  · exact (notMem_empty v (inr_mem_disjSum.mp h)).elim

/-- Conditional realization of every profile whose undeleted entries are positive. -/
theorem global_profile (fail : ¬ FranklGoal) (T : Finset α) (ht : T.Nonempty)
    (d : Finset α → α → ℤ) (par : Parity T d) (pos : ∀ j ∈ T, 0 < d ∅ j) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Family ((α ⊕ ℕ) ⊕ β)),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      marked β (marked ℕ T) ⊆ K.biUnion id ∧
      ∀ S ⊆ T,
        (∀ j ∈ T \ S, deficit (proj K (marked β (marked ℕ S))) (.inl (.inl j)) = d S j) ∧
        ∀ y, y ∉ marked β (marked ℕ T) →
          2 * freq (proj K (marked β (marked ℕ S))) y + k + 3 ≤ (proj K (marked β (marked ℕ S))).card := by
  obtain ⟨W,hw,hsupp,matchW⟩ := (realization T d).mp par
  obtain ⟨i,hi⟩ := ht
  have hn : (marked ℕ T).Nonempty := ⟨_,inl_mem_disjSum.mpr hi⟩
  obtain ⟨β,eq,K,hc,hne,hb,hs,_,hp⟩ :=
    transfer fail W _ hw hn hsupp (initial matchW pos) k
  refine ⟨β,eq,K,hc,hne,hb,hs,?_⟩
  intro S hS
  have ⟨hl,hr⟩ := hp (marked ℕ S) (marked_mono ℕ hS)
  constructor
  · intro j hj
    have hm : Sum.inl j ∈ marked ℕ T \ marked ℕ S :=
      mem_sdiff.mpr ⟨inl_mem_disjSum.mpr (mem_sdiff.mp hj).1,
        fun h => (mem_sdiff.mp hj).2 (inl_mem_disjSum.mp h)⟩
    exact (hl _ hm).trans (matchW S hS j hj)
  · intro y hy
    have := hr y hy
    omega

/-- The selected surviving points are exactly those with deficit -1. -/
noncomputable def signs (R : Finset α → α → Prop) (S : Finset α) (j : α) : ℤ := by
  classical
  exact if S.Nonempty ∧ R S j then -1 else 1

theorem signs_par (T : Finset α) (R : Finset α → α → Prop) : Parity T (signs R) := by
  intro S _ i _ j _
  unfold signs
  split <;> split <;> omega

omit [DecidableEq α] in
theorem signs_pos (T : Finset α) (R : Finset α → α → Prop) : ∀ j ∈ T, 0 < signs R ∅ j := by
  intro j _
  simp [signs]

omit [DecidableEq α] in
theorem signs_iff {R : Finset α → α → Prop} {S : Finset α} {j : α}
    {γ : Type} [DecidableEq γ] {F : Family γ} {x : γ}
    (h : deficit F x = signs R S j) :
    Abundant F x ↔ S.Nonempty ∧ R S j := by
  classical
  unfold deficit signs at h
  unfold Abundant
  by_cases e : S.Nonempty ∧ R S j
  · rw [ite_eq_left e] at h
    exact iff_of_true (by omega) e
  · rw [ite_eq_right e] at h
    exact iff_of_false (by omega) e

theorem prescription (T : Finset α) (R : Finset α → α → Prop) :
    ∃ W : Family (α ⊕ ℕ), UC W ∧ marked ℕ T ⊆ W.biUnion id ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S,
        (Abundant (proj W (marked ℕ S)) (.inl j) ↔ S.Nonempty ∧ R S j) := by
  obtain ⟨W,hc,hs,hm⟩ := (realization T _).mp (signs_par T R)
  exact ⟨W,hc,hs,fun S hS j hj => signs_iff (hm S hS j hj)⟩

theorem global_prescription (fail : ¬ FranklGoal) (T : Finset α) (ht : T.Nonempty)
    (R : Finset α → α → Prop) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Family ((α ⊕ ℕ) ⊕ β)),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      marked β (marked ℕ T) ⊆ K.biUnion id ∧
      ∀ S ⊆ T,
        (∀ j ∈ T \ S,
           Abundant (proj K (marked β (marked ℕ S))) (.inl (.inl j)) ↔ S.Nonempty ∧ R S j) ∧
        ∀ y, y ∉ marked β (marked ℕ T) →
          2 * freq (proj K (marked β (marked ℕ S))) y + k + 3 ≤ (proj K (marked β (marked ℕ S))).card := by
  obtain ⟨β,eq,K,hc,hn,hb,hs,h⟩ := global_profile fail T ht _ (signs_par T R) (signs_pos T R) k
  exact ⟨β,eq,K,hc,hn,hb,hs,fun S hS =>
    ⟨fun j hj => signs_iff ((h S hS).1 j hj),(h S hS).2⟩⟩

end Frankl.Profiles
#print axioms Frankl.Profiles.prescription
#print axioms Frankl.Profiles.global_prescription
