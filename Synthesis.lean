-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Pulse
import Realize
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Cost
open Profiles
variable {α : Type} [DecidableEq α]

def mass (L : List (Family α)) := (L.map Finset.card).sum

def Thin (T : Finset α) (L : List (Family α)) : Prop :=
  Valid T L ∧ ∀ C ∈ L, C.card ≤ 2

private theorem signal_add (T R S : Finset α) (j : α) (a b : ℤ) :
    signal T R S j a + signal T R S j b = signal T R S j (a+b) := by
  unfold signal
  split <;> split <;> omega

private theorem batch (T R : Finset α) (rt : R ⊆ T)
    (m : ℕ) (u : α → ℤ)
    (bound : ∀ j ∈ T \ R, (u j).natAbs ≤ m ∧ u j % 2 = (m : ℤ) % 2) :
    ∃ L : List (Family α), Thin T L ∧ mass L = weight R * m ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S, total L S j = signal T R S j (u j) := by
  induction m generalizing u with
  | zero =>
    refine ⟨[],by simp [Thin,Valid],by simp [mass],?_⟩
    intro S hs j hj
    by_cases h : j ∈ R
    · have h₁ : ¬ R ⊆ T.erase j := fun p => notMem_erase _ _ (p h)
      have h₂ : ¬ R ⊆ S := fun p => (mem_sdiff.mp hj).2 (p h)
      simp [total,signal,h₁,h₂]
    · have := (bound j (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,h⟩)).1
      have hh : u j = 0 := by omega
      simp [total,signal,hh]
  | succ m ih =>
    let B := (T \ R).filter fun j => u j < 0
    let C : Family α := {B,B ∪ R}
    let v := fun j => u j - signAt B j
    have bt : B ⊆ T := (filter_subset _ _).trans sdiff_subset
    have br : Disjoint R B := disjoint_sdiff.mono_right (filter_subset _ _)
    have diff : (B ∪ R) \ B = R := by
      rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint br]
      simp
    have hv : ∀ j ∈ T \ R, (v j).natAbs ≤ m ∧ v j % 2 = (m : ℤ) % 2 := by
      intro j hj
      have ⟨ha,hb⟩ := bound j hj
      have e : j ∈ B ↔ u j < 0 := by simp only [B,mem_filter,hj,true_and]
      simp only [v,signAt,e]
      split <;> omega
    obtain ⟨L,⟨ok,thin⟩,size,eq⟩ := ih v hv
    have hs : Safe T C := by
      constructor
      · intro A a D d
        simp only [C,mem_insert,mem_singleton] at a d
        rcases a with rfl|rfl <;> rcases d with rfl|rfl <;> simp [C,union_comm]
      · intro A a
        rcases mem_insert.mp a with h|h
        · exact h.symm ▸ bt
        · rw [mem_singleton.mp h]; exact union_subset bt rt
    have card : C.card = weight R := by
      by_cases h : R = ∅
      · simp [C,weight,h]
      · have ne : B ≠ B ∪ R := by
          intro e
          rw [← e] at diff
          exact h (by simpa using diff.symm)
        simp [C,weight,h,ne]
    refine ⟨C :: L,⟨?_,?_⟩,?_,?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl|h
      · exact hs
      · exact ok D h
    · intro D hD
      rcases List.mem_cons.mp hD with h|h
      · rw [h,card]; unfold weight; split <;> omega
      · exact thin D h
    · change C.card + mass L = _
      rw [card,size,Nat.mul_succ,add_comm]
    · intro S hS j hj
      have e : deficit (proj C S) j = signal T R S j (signAt B j) := by
        have h := pair_formula (Function.Embedding.refl α) (A:=B) (B:=B ∪ R)
          subset_union_left (by simpa using diff : (B ∪ R) \ B = R.map (Function.Embedding.refl α)) rt hj
        simpa [data,C] using h
      rw [cons_total,e,eq S hS j hj,signal_add]
      have idv : signAt B j + v j = u j := by unfold v; omega
      rw [idv]

private theorem optimal_batch (T R : Finset α) (rt : R ⊆ T)
    (c : Data α) (par : Parity T c) :
    ∃ L : List (Family α), Thin T L ∧ mass L = weight R * norm T c R ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S, total L S j = signal T R S j (c R j) := by
  apply batch T R rt
  intro j hj
  refine ⟨le_sup (f:=fun i => (c R i).natAbs) hj,?_⟩
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (T \ R) ⟨j,hj⟩ (fun k => (c R k).natAbs)
  unfold norm
  rw [e]
  have := par R rt j hj i hi
  omega

private theorem aggregate (T : Finset α) (c : Data α) (par : Parity T c)
    (I : Family α) (sub : I ⊆ T.powerset) :
    ∃ L : List (Family α), Thin T L ∧ mass L = (∑ R ∈ I, weight R * norm T c R) ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S, total L S j = ∑ R ∈ I, signal T R S j (c R j) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨[],by simp [Thin,Valid],by simp [mass],by simp [total]⟩
  | @insert R I hr ih =>
    obtain ⟨L,⟨ok,h⟩,size,v⟩ := ih ((subset_insert _ _).trans sub)
    obtain ⟨M,⟨ok',h'⟩,size',v'⟩ :=
      optimal_batch T R (mem_powerset.mp (sub (mem_insert_self _ _))) c par
    refine ⟨M ++ L,⟨?_,?_⟩,?_,?_⟩
    · intro C hC
      exact (List.mem_append.mp hC).elim (ok' C) (ok C)
    · intro C hC
      exact (List.mem_append.mp hC).elim (h' C) (h C)
    · rw [sum_insert hr,← size',← size]
      simp only [mass,List.map_append,List.sum_append]
    · intro S hs j hj
      rw [sum_insert hr,← v' S hs j hj,← v S hs j hj]
      simp only [total,List.map_append,List.sum_append]

theorem synthesize (T : Finset α) (d : Data α) (par : Parity T d) :
    ∃ L : List (Family α), Thin T L ∧ mass L = charge T (coeff T d) ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S, total L S j = d S j := by
  obtain ⟨L,ok,n,val⟩ := aggregate T _ (coeff_parity par) T.powerset Subset.rfl
  refine ⟨L,ok,n,?_⟩
  intro S hs j hj
  have aux (U : Finset α) (hu : U ⊆ T) :
      (∑ R ∈ T.powerset, if R ⊆ U then coeff T d R j else 0) = zeta (coeff T d) U j := by
    have he : T.powerset.filter (fun R => R ⊆ U) = U.powerset := by
      ext R
      simp only [mem_filter,mem_powerset]
      exact ⟨fun h => h.2,fun h => ⟨h.trans hu,h⟩⟩
    rw [← sum_filter,he]; rfl
  rw [val S hs j hj]
  unfold signal
  simp only [two_mul,sum_sub_distrib,sum_add_distrib,aux _ (erase_subset _ _),aux _ hs]
  rw [← two_mul]
  exact (fits_coeff T d S hs j hj).symm

end Frankl.Cost
#print axioms Frankl.Cost.synthesize
