-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Consequences
open Finset Frankl
set_option autoImplicit false
namespace ProfileAudit

theorem realization {α : Type} [DecidableEq α] (T : Finset α) (d : Finset α → α → ℤ) :
    (∀ S ⊆ T, ∀ i ∈ T \ S, ∀ j ∈ T \ S, d S i % 2 = d S j % 2) ↔
    ∃ W : Finset (Finset (α ⊕ ℕ)),
      (∀ A ∈ W, ∀ B ∈ W, A ∪ B ∈ W) ∧
      T.disjSum (∅ : Finset ℕ) ⊆ W.biUnion id ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := W.image (fun A => A \ S.disjSum (∅ : Finset ℕ))
        (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl j ∈ A)).card : ℤ) = d S j := by
  exact Profiles.realization T d

theorem necessity {α β : Type} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (d : Finset α → α → ℤ) (W : Finset (Finset (α ⊕ β)))
    (h : ∀ S ⊆ T, ∀ j ∈ T \ S,
      let P := W.image (fun A => A \ S.disjSum (∅ : Finset β))
      (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl j ∈ A)).card : ℤ) = d S j) :
    ∀ S ⊆ T, ∀ i ∈ T \ S, ∀ j ∈ T \ S, d S i % 2 = d S j % 2 := by
  exact Profiles.necessary (F:=W) (T:=T) (d:=d) h

theorem simultaneous_transfer {α : Type} [DecidableEq α]
    (fail : ¬ FranklGoal) (W : Finset (Finset α)) (T : Finset α)
    (hw : ∀ A ∈ W, ∀ B ∈ W, A ∪ B ∈ W)
    (ht : T.Nonempty) (hs : T ⊆ W.biUnion id)
    (hrare : ∀ j ∈ T, 2 * (W.filter (fun A => j ∈ A)).card < W.card) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Finset (Finset (α ⊕ β))),
      (∀ A ∈ K, ∀ B ∈ K, A ∪ B ∈ K) ∧ (∃ A ∈ K, A.Nonempty) ∧
      (¬ ∃ z, K.card ≤ 2 * (K.filter (fun A => z ∈ A)).card) ∧
      T.disjSum (∅ : Finset β) ⊆ K.biUnion id ∧
      (∀ A ⊆ T, A.disjSum (∅ : Finset β) ∈ K ↔ A ∈ W) ∧
      ∀ S ⊆ T,
        let P := W.image (fun A => A \ S)
        let Q := K.image (fun A => A \ S.disjSum (∅ : Finset β))
        (∀ j ∈ T \ S,
          (Q.card : ℤ) - 2 * ((Q.filter (fun A => Sum.inl j ∈ A)).card : ℤ) =
          (P.card : ℤ) - 2 * ((P.filter (fun A => j ∈ A)).card : ℤ)) ∧
        ∀ y : α ⊕ β, y ∉ T.disjSum (∅ : Finset β) →
          2 * (Q.filter (fun A => y ∈ A)).card + (k+3) + P.card ≤ Q.card := by
  exact Profiles.transfer fail W T hw ht hs hrare k

theorem counterexample_profile {α : Type} [DecidableEq α] (fail : ¬ FranklGoal)
    (T : Finset α) (ht : T.Nonempty) (d : Finset α → α → ℤ)
    (p : ∀ S ⊆ T, ∀ i ∈ T \ S, ∀ j ∈ T \ S, d S i % 2 = d S j % 2)
    (h : ∀ j ∈ T, 0 < d ∅ j) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Finset (Finset ((α ⊕ ℕ) ⊕ β))),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) ⊆ K.biUnion id ∧
      ∀ S ⊆ T,
        let P := K.image (fun A => A \ (S.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β))
        (∀ j ∈ T \ S,
           (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl (Sum.inl j) ∈ A)).card : ℤ) = d S j) ∧
        ∀ y, y ∉ (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) →
          2 * (P.filter (fun A => y ∈ A)).card + k + 3 ≤ P.card := by
  exact Profiles.global_profile fail T ht d p h k

theorem patterns {α : Type} [DecidableEq α] (T : Finset α) (R : Finset α → α → Prop) :
    ∃ W : Finset (Finset (α ⊕ ℕ)), UC W ∧ T.disjSum (∅ : Finset ℕ) ⊆ W.biUnion id ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := W.image (fun A => A \ S.disjSum (∅ : Finset ℕ))
        P.card ≤ 2 * (P.filter (fun A => Sum.inl j ∈ A)).card ↔ S.Nonempty ∧ R S j := by
  exact Profiles.prescription T R

theorem counterexample_patterns {α : Type} [DecidableEq α] (fail : ¬ FranklGoal)
    (T : Finset α) (ht : T.Nonempty) (R : Finset α → α → Prop) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Finset (Finset ((α ⊕ ℕ) ⊕ β))),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) ⊆ K.biUnion id ∧
      ∀ S ⊆ T,
        let P := K.image (fun A => A \ (S.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β))
        (∀ j ∈ T \ S,
           P.card ≤ 2 * (P.filter (fun A => Sum.inl (Sum.inl j) ∈ A)).card ↔ S.Nonempty ∧ R S j) ∧
        ∀ y, y ∉ (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) →
          2 * (P.filter (fun A => y ∈ A)).card + k + 3 ≤ P.card := by
  exact Profiles.global_prescription fail T ht R k

theorem deletion_graph {α : Type} [DecidableEq α] (T : Finset α) (E : α → α → Prop) :
    ∃ W : Finset (Finset (α ⊕ ℕ)), UC W ∧ T.disjSum (∅ : Finset ℕ) ⊆ W.biUnion id ∧
      (∀ j ∈ T, 2 * freq W (.inl j) < W.card) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        (Abundant (W.image (fun A => A.erase (.inl i))) (.inl j) ↔ E i j) := by
  let R := fun S : Finset α => fun j => ∃ a ∈ S, E a j
  obtain ⟨W,hw,hs,h⟩ := Profiles.prescription T R
  refine ⟨W,hw,hs,?_,?_⟩
  · intro j hj
    have e := h ∅ (empty_subset _) j (by simpa)
    rw [Profiles.zero_proj] at e
    exact lt_of_not_ge (fun he => not_nonempty_empty (e.mp he).1)
  · intro i hi j hj ne
    have p := h {i} (singleton_subset_iff.mpr hi) j (by simp [hj,ne.symm])
    have e : Profiles.marked ℕ {i} = {Sum.inl i} := by ext a; cases a <;> simp [Profiles.marked]
    rw [e] at p
    simpa [Profiles.proj,sdiff_singleton_eq_erase,R] using p

theorem counterexample_graph {α : Type} [DecidableEq α] (fail : ¬ FranklGoal)
    (T : Finset α) (ht : T.Nonempty) (E : α → α → Prop) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Finset (Finset ((α ⊕ ℕ) ⊕ β))),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) ⊆ K.biUnion id ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        (Abundant (K.image (fun A => A.erase (.inl (.inl i)))) (.inl (.inl j)) ↔ E i j)) ∧
      ∀ S ⊆ T,
        let P := K.image (fun A => A \ (S.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β))
        ∀ y, y ∉ (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) →
          2 * freq P y + k + 3 ≤ P.card := by
  let R := fun S : Finset α => fun j => ∃ a ∈ S, E a j
  obtain ⟨β,eq,K,hc,hn,hb,hs,h⟩ := Profiles.global_prescription fail T ht R k
  refine ⟨β,eq,K,hc,hn,hb,hs,?_,fun S hS => (h S hS).2⟩
  intro i hi j hj ne
  have p := (h {i} (singleton_subset_iff.mpr hi)).1 j (by simp [hj,ne.symm])
  have e : Profiles.marked β (Profiles.marked ℕ {i}) = {Sum.inl (Sum.inl i)} := by
    ext a
    rcases a with (a|a)|a <;> simp [Profiles.marked]
  rw [e] at p
  simpa [Profiles.proj,sdiff_singleton_eq_erase,R] using p

end ProfileAudit
#print axioms ProfileAudit.realization
#print axioms ProfileAudit.necessity
#print axioms ProfileAudit.simultaneous_transfer
#print axioms ProfileAudit.counterexample_profile
#print axioms ProfileAudit.patterns
#print axioms ProfileAudit.counterexample_patterns
#print axioms ProfileAudit.deletion_graph
#print axioms ProfileAudit.counterexample_graph
