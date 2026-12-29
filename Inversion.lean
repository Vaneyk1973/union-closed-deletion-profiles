-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import CostDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Cost
open Profiles
variable {α : Type} [DecidableEq α]

def zeta (c : Data α) (S : Finset α) (j : α) : ℤ :=
  ∑ R ∈ S.powerset, c R j

theorem mob_insert (d : Data α) (j x : α) (S : Finset α) (hx : x ∉ S) :
    mob d (insert x S) j = mob (fun U i => d (insert x U) i - d U i) S j := by
  unfold mob
  rw [sum_powerset_insert hx, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hu
  have sub := mem_powerset.mp hu
  have h := card_le_card sub
  have hn : x ∉ U := fun a => hx (sub a)
  rw [card_insert_of_notMem hx,card_insert_of_notMem hn, Nat.add_sub_add_right,
    show S.card + 1 - U.card = S.card - U.card + 1 by omega, pow_succ]
  rw [mul_neg_one,neg_mul,mul_sub]
  omega

theorem inverted (d : Data α) (S : Finset α) (j : α) : zeta (mob d) S j = d S j := by
  induction S using Finset.induction_on generalizing d with
  | empty => simp [zeta,mob]
  | @insert x S hx ih =>
    unfold zeta
    rw [sum_powerset_insert hx]
    have eq : ∑ R ∈ S.powerset, mob d (insert x R) j =
        zeta (mob (fun U i => d (insert x U) i - d U i)) S j := by
      apply sum_congr rfl
      intro R hr
      exact mob_insert _ _ _ _ (fun h => hx (mem_powerset.mp hr h))
    rw [eq,ih]
    change zeta (mob d) S j + _ = _
    rw [ih]
    omega

theorem coeff_zeta (T : Finset α) (d : Data α) (S : Finset α) (j : α) :
    zeta (coeff T d) S j = 2 * d (T.erase j) j - d S j := by
  have e : ∑ R ∈ S.powerset, (coeff T d R j + mob d R j) = 2 * d (T.erase j) j := by
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [coeff,mob]
    · intro R _ h
      simp [coeff,h]
  rw [sum_add_distrib] at e
  change zeta (coeff T d) S j + zeta (mob d) S j = _ at e
  rw [inverted] at e
  omega

def Fits (T : Finset α) (d c : Data α) : Prop :=
  ∀ S ⊆ T, ∀ j ∈ T \ S, d S j = 2 * zeta c (T.erase j) j - zeta c S j

theorem fits_coeff (T : Finset α) (d : Data α) : Fits T d (coeff T d) := by
  intro S _ j _
  rw [coeff_zeta,coeff_zeta]
  omega

theorem unique {T : Finset α} {d c : Data α} (h : Fits T d c)
    (R : Finset α) (hr : R ⊆ T) (j : α) (hj : j ∈ T \ R) :
    coeff T d R j = c R j := by
  have eq (S : Finset α) (hs : S ⊆ T) (hj' : j ∈ T \ S) :
      zeta (coeff T d) S j = zeta c S j := by
    have q := h (T.erase j) (erase_subset _ _) j
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,notMem_erase _ _⟩)
    have r := h S hs j hj'
    rw [coeff_zeta]
    omega
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    have e := eq R hr hj
    unfold zeta at e
    have r : R ∈ R.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ _ r,← sum_erase_add _ (fun U => c U j) r] at e
    have small : ∑ U ∈ R.powerset.erase R, coeff T d U j =
        ∑ U ∈ R.powerset.erase R, c U j := by
      apply sum_congr rfl
      intro U hu
      obtain ⟨ne,sub⟩ := mem_erase.mp hu
      have hh := mem_powerset.mp sub
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨hh,ne⟩) (hh.trans hr)
        (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun v => (mem_sdiff.mp hj).2 (hh v)⟩)
    rw [small] at e
    exact add_left_cancel e

theorem coeff_parity {T : Finset α} {d : Data α} (h : Parity T d) :
    Parity T (coeff T d) := by
  intro R hr i hi j hj
  have eq (U : Finset α) (hu : U ⊆ R) : d U i % 2 = d U j % 2 := by
    exact h U (hu.trans hr) i (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun v => (mem_sdiff.mp hi).2 (hu v)⟩) j (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
      fun v => (mem_sdiff.mp hj).2 (hu v)⟩)
  have he : mob d R i % 2 = mob d R j % 2 := by
    unfold mob
    suffices ∀ A ⊆ R.powerset,
        (∑ U ∈ A, (-1 : ℤ)^(R.card - U.card) * d U i) % 2 =
        (∑ U ∈ A, (-1 : ℤ)^(R.card - U.card) * d U j) % 2 from this _ Subset.rfl
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert U A ha ih =>
      intro sub
      have e := eq U (mem_powerset.mp (sub (mem_insert_self _ _)))
      have e' := ih ((subset_insert _ _).trans sub)
      rw [sum_insert ha,sum_insert ha,Int.add_emod,Int.add_emod _ (∑ V ∈ A, (-1 : ℤ)^(R.card - V.card)*d V j),
        Int.mul_emod,Int.mul_emod ((-1 : ℤ)^(R.card - U.card)) (d U j),e,e']
  unfold coeff
  have := eq ∅ (empty_subset _)
  split <;> omega
end Frankl.Cost
