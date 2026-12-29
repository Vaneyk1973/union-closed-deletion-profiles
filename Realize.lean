-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Interpolation
open Finset Frankl.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Profiles
variable {α : Type} [DecidableEq α]

/-- A list can repeat a layer. Index each occurrence separately by a missing
    exterior point, keeping the full exterior label for a balanced cube. -/
def assemble (T : Finset α) (Z : Finset ℕ) : List (Family α) → Family (α ⊕ ℕ)
  | [] => box T.powerset {Z}
  | C :: L => box C {Z.erase L.length} ∪ assemble T Z L

variable {T : Finset α} {Z : Finset ℕ} {L : List (Family α)} {C : Family α}

theorem from_box {A : Finset (α ⊕ ℕ)} (h : A ∈ box C {Z}) :
    ∃ U ∈ C, U.disjSum Z = A := by
  obtain ⟨⟨U,V⟩,hp,rfl⟩ := mem_image.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  have he : V = Z := mem_singleton.mp hv
  subst V
  exact ⟨U,hu,rfl⟩

theorem to_box {U : Finset α} (hu : U ∈ C) :
    U.disjSum Z ∈ box C {Z} :=
  mem_image.mpr ⟨(U,Z),mem_product.mpr ⟨hu,mem_singleton_self _⟩,rfl⟩

theorem full_layer (T : Finset α) (Z : Finset ℕ) (L : List (Family α)) :
    box T.powerset {Z} ⊆ assemble T Z L := by
  induction L with
  | nil => exact Subset.rfl
  | cons C L ih => exact fun _ h => mem_union_right _ (ih h)

theorem structure_row (ok : Valid T L) {A : Finset (α ⊕ ℕ)} (h : A ∈ assemble T Z L) :
    ∃ U ⊆ T, ∃ V ⊆ Z, U.disjSum V = A ∧ ∀ i ∈ Z, L.length ≤ i → i ∈ V := by
  induction L with
  | nil =>
    obtain ⟨U,hu,rfl⟩ := from_box h
    exact ⟨U,mem_powerset.mp hu,Z,Subset.rfl,rfl,fun _ hz _ => hz⟩
  | cons C L ih =>
    rw [assemble] at h
    rcases mem_union.mp h with hh | ht
    · obtain ⟨U,hu,rfl⟩ := from_box hh
      refine ⟨U,(ok C (by simp)).2 U hu,Z.erase L.length,erase_subset _ _,rfl,?_⟩
      intro i hi hlen
      exact mem_erase.mpr ⟨by simp only [List.length_cons] at hlen; omega,hi⟩
    · obtain ⟨U,hu,V,hv,e,above⟩ := ih (fun D hd => ok D (List.mem_cons_of_mem _ hd)) ht
      refine ⟨U,hu,V,hv,e,?_⟩
      intro i hi hlen
      exact above i hi (by simp only [List.length_cons] at hlen; omega)

private theorem cross_join (hc : Safe T C) (ok : Valid T L)
    {A B : Finset (α ⊕ ℕ)} (ha : A ∈ box C {Z.erase L.length}) (hb : B ∈ assemble T Z L) :
    A ∪ B ∈ assemble T Z L := by
  obtain ⟨U,hu,rfl⟩ := from_box ha
  obtain ⟨V,hv,D,hd,rfl,above⟩ := structure_row ok hb
  have e : Z.erase L.length ∪ D = Z := by
    refine Subset.antisymm (union_subset (erase_subset _ _) hd) ?_
    intro i hi
    by_cases h : i = L.length
    · exact mem_union_right _ (above _ hi h.ge)
    · exact mem_union_left _ (mem_erase.mpr ⟨h,hi⟩)
  have he : U.disjSum (Z.erase L.length) ∪ V.disjSum D = (U ∪ V).disjSum Z := by
    calc
      _ = (U ∪ V).disjSum (Z.erase L.length ∪ D) := by ext a; cases a <;> simp
      _ = _ := by rw [e]
  rw [he]
  exact full_layer T Z L (to_box (mem_powerset.mpr (union_subset (hc.2 _ hu) hv)))

private theorem uc_one (Z : Finset ℕ) : UC {Z} := by
  intro A ha B hb
  simp only [mem_singleton] at ha hb
  simp [ha,hb]

theorem assemble_uc (ok : Valid T L) (Z : Finset ℕ) : UC (assemble T Z L) := by
  induction L with
  | nil =>
    apply box_uc _ (uc_one Z)
    intro A ha B hb
    exact mem_powerset.mpr (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb))
  | cons C L ih =>
    have hc := ok C (by simp)
    have rest : Valid T L := fun D hd => ok D (List.mem_cons_of_mem _ hd)
    rw [assemble]
    intro A ha B hb
    rcases mem_union.mp ha with a | a <;> rcases mem_union.mp hb with b | b
    · exact mem_union_left _ (box_uc hc.1 (uc_one _) _ a _ b)
    · exact mem_union_right _ (cross_join hc rest a b)
    · rw [union_comm A B]
      exact mem_union_right _ (cross_join hc rest b a)
    · exact mem_union_right _ (ih rest _ a _ b)

theorem no_collision (ok : Valid T L) (h : L.length ∈ Z) (C : Family α) (S : Finset α) :
    Disjoint (proj (box C {Z.erase L.length}) (marked ℕ S))
      (proj (assemble T Z L) (marked ℕ S)) := by
  apply disjoint_left.mpr
  intro A ha hb
  rw [proj_box] at ha
  obtain ⟨U,_,rfl⟩ := from_box ha
  obtain ⟨B,hB,he⟩ := mem_image.mp hb
  obtain ⟨V,_,D,_,rfl,above⟩ := structure_row ok hB
  have e : V.disjSum D \ marked ℕ S = U.disjSum (Z.erase L.length) := he
  rw [proj_row] at e
  have hd := (disjSum_inj.mp e).2
  exact notMem_erase _ _ (hd ▸ above _ h le_rfl : L.length ∈ Z.erase L.length)

theorem assemble_total (ok : Valid T L) (n : ℕ) (len : L.length ≤ n)
    (S : Finset α) (j : α) (hj : j ∈ T \ S) :
    deficit (proj (assemble T (range n) L) (marked ℕ S)) (.inl j) = total L S j := by
  induction L with
  | nil =>
    rw [assemble,proj_box,proj_cube,deficit_copy,deficit_cube _ _ hj]
    rfl
  | cons C L ih =>
    have rest : Valid T L := fun D hd => ok D (List.mem_cons_of_mem _ hd)
    have lt : L.length < n := by simp only [List.length_cons] at len; omega
    rw [assemble,proj_union,deficit_union (no_collision rest (mem_range.mpr lt) C S),
        proj_box,deficit_copy,ih rest lt.le,cons_total]

theorem assemble_support (T : Finset α) (Z : Finset ℕ) (L : List (Family α)) :
    marked ℕ T ⊆ (assemble T Z L).biUnion id := by
  have ht : T.disjSum Z ∈ assemble T Z L :=
    full_layer T Z L (to_box (mem_powerset.mpr Subset.rfl))
  rintro (x|v) h
  · exact mem_biUnion.mpr ⟨_,ht,inl_mem_disjSum.mpr (inl_mem_disjSum.mp h)⟩
  · exact (notMem_empty v (inr_mem_disjSum.mp h)).elim

theorem realization (T : Finset α) (d : Finset α → α → ℤ) :
    Parity T d ↔ ∃ W : Family (α ⊕ ℕ), UC W ∧ marked ℕ T ⊆ W.biUnion id ∧ Matches T d W := by
  constructor
  · intro par
    obtain ⟨L,ok,val⟩ := interpolate T T Subset.rfl d par
    let n := L.length + 1
    refine ⟨assemble T (range n) L,assemble_uc ok _,assemble_support _ _ _,?_⟩
    intro S hs j hj
    rw [assemble_total ok n (by unfold n; omega) S j hj,val S j hj,inter_eq_left.mpr hs]
  · rintro ⟨W,_,_,hm⟩ S hs i hi j hj
    rw [← hm S hs i hi,← hm S hs j hj]
    unfold deficit
    omega
end Frankl.Profiles
#print axioms Frankl.Profiles.realization
