-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lower
import Synthesis

open Finset Frankl.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Cost
open Profiles
variable {α : Type} [DecidableEq α]

def tag (α : Type) (Z : Finset ℕ) := (∅ : Finset α).disjSum Z

private theorem outside {A T : Finset α} (Z : Finset ℕ) (h : A ⊆ T) :
    A.disjSum Z \ marked ℕ T = tag α Z := by
  rw [proj_row,sdiff_eq_empty_iff_subset.mpr h]; rfl

theorem packed (T : Finset α) (L : List (Family α)) (ok : Thin T L)
    (n : ℕ) (hn : L.length ≤ n) :
    Small (assemble T (range n) L) (marked ℕ T) ∧
    (assemble T (range n) L).card = 2 ^ T.card + mass L := by
  have full : ∀ U ⊆ marked ℕ T, U ∪ tag α (range n) ∈ assemble T (range n) L := by
    intro U hu
    unfold marked at hu
    rw [disjSum_empty] at hu
    obtain ⟨A,ha,rfl⟩ := Finset.subset_map_iff.mp hu
    have e : (A.map (Function.Embedding.inl : α ↪ α ⊕ ℕ)) ∪ tag α (range n) =
        A.disjSum (range n) := by
      rw [← disjSum_empty]
      ext z; cases z <;> simp [tag]
    rw [e]
    exact full_layer _ _ _ (to_box (mem_powerset.mpr ha))
  have hd : Disjoint (tag α (range n)) (marked ℕ T) := by
    apply disjoint_left.mpr
    rintro (a|i) h <;> simp [tag,marked] at *
  suffices (∀ D, D ≠ tag α (range n) →
      (bucket (assemble T (range n) L) (marked ℕ T) D).card ≤ 2) ∧
      (assemble T (range n) L).card = 2 ^ T.card + mass L from
    ⟨⟨_,hd,full,this.1⟩,this.2⟩
  clear full hd
  induction L with
  | nil =>
    rw [assemble]
    constructor
    · intro D ne
      unfold bucket
      rw [filter_false_of_mem]
      · simp
      · intro A h
        obtain ⟨U,hu,rfl⟩ := from_box h
        exact fun e => ne (e.symm.trans (outside _ (mem_powerset.mp hu)))
    · simp [box_card,mass]
  | cons C L ih =>
    have lt : L.length < n := by simp only [List.length_cons] at hn; omega
    have rest : Thin T L := ⟨fun D hd => ok.1 _ (List.mem_cons_of_mem _ hd),
      fun D hd => ok.2 _ (List.mem_cons_of_mem _ hd)⟩
    obtain ⟨thin,sz⟩ := ih rest lt.le
    rw [assemble]
    have hor : ∀ A ∈ box C {(range n).erase L.length},
        A \ marked ℕ T = tag α ((range n).erase L.length) := by
      intro A h
      obtain ⟨U,hu,rfl⟩ := from_box h
      exact outside _ ((ok.1 C (by simp)).2 U hu)
    have htail : ∀ A ∈ assemble T (range n) L,
        A \ marked ℕ T ≠ tag α ((range n).erase L.length) := by
      intro A h
      obtain ⟨U,hu,D,_,rfl,hD⟩ := structure_row rest.1 h
      rw [outside _ hu]
      intro e
      have hh := (disjSum_inj.mp e).2
      have mem := hD L.length (mem_range.mpr lt) le_rfl
      rw [hh] at mem
      exact notMem_erase _ _ mem
    constructor
    · intro D hD
      by_cases he : D = tag α ((range n).erase L.length)
      · have sub : bucket (box C {(range n).erase L.length} ∪ assemble T (range n) L)
            (marked ℕ T) D ⊆ box C {(range n).erase L.length} := by
          intro A ha
          obtain ⟨h,h'⟩ := mem_filter.mp ha
          exact (mem_union.mp h).resolve_right (fun k => htail A k (h'.trans he))
        apply (card_le_card sub).trans
        rw [box_card,card_singleton,mul_one]
        exact ok.2 C (by simp)
      · apply le_trans _ (thin D hD)
        apply card_le_card
        intro A ha
        obtain ⟨h,h'⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨(mem_union.mp h).resolve_left
          (fun k => he (h'.symm.trans (hor _ k))),h'⟩
    · have hdis : Disjoint (box C {(range n).erase L.length}) (assemble T (range n) L) :=
        disjoint_left.mpr fun A h h' => htail _ h' (hor A h)
      have e : mass (C :: L) = C.card + mass L := rfl
      rw [card_union_of_disjoint hdis,box_card,card_singleton,mul_one,sz,e]
      omega

theorem upper (T : Finset α) (d : Data α) (par : Parity T d) :
    ∃ F : Family (α ⊕ ℕ), UC F ∧ marked ℕ T ⊆ F.biUnion id ∧
      Small F (marked ℕ T) ∧ Matches T d F ∧ F.card = price T d := by
  obtain ⟨L,ok,n,val⟩ := synthesize T d par
  have ⟨sm,size⟩ := packed T L ok (L.length+1) (by omega)
  refine ⟨_,assemble_uc ok.1 _,assemble_support _ _ _,sm,?_,size.trans ?_⟩
  · intro S hs j hj
    rw [assemble_total ok.1 _ (by omega) S j hj,val S hs j hj]
  · rw [n]; rfl

theorem formula (T : Finset α) (d : Data α) :
    price T d =
      2 ^ T.card + T.sup (fun j => (2 * d (T.erase j) j - d ∅ j).natAbs)
      + 2 * ∑ R ∈ T.powerset.erase ∅, (T \ R).sup (fun j => (mob d R j).natAbs) := by
  unfold price charge
  rw [← sum_erase_add _ _ (mem_powerset.mpr (empty_subset T)),Finset.mul_sum]
  have e : ∑ R ∈ T.powerset.erase ∅, weight R * norm T (coeff T d) R =
      ∑ R ∈ T.powerset.erase ∅, 2 * (T \ R).sup (fun j => (mob d R j).natAbs) := by
    apply sum_congr rfl
    intro R hr
    simp [weight,norm,coeff,(mem_erase.mp hr).1]
  rw [e]
  simp only [weight,norm,coeff,sdiff_empty,ite_true,one_mul]
  omega

end Frankl.Cost
#print axioms Frankl.Cost.upper
#print axioms Frankl.Cost.formula
