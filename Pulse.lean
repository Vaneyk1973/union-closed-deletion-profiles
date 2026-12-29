-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Inversion
import Projection

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Cost
open Profiles
variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
variable {T R S : Finset α} {A B : Finset γ} {j : α}

def signal (T R S : Finset α) (j : α) (v : ℤ) :=
  2 * (if R ⊆ T.erase j then v else 0) - (if R ⊆ S then v else 0)

def signAt (A : Finset γ) (x : γ) : ℤ := if x ∈ A then -1 else 1

theorem single_deficit (A : Finset γ) (x : γ) : deficit {A} x = signAt A x := by
  by_cases h : x ∈ A
  · have eq : freq {A} x = 1 := by
      unfold freq
      rw [filter_true_of_mem (by intro U hu; rwa [mem_singleton.mp hu]),card_singleton]
    simp [deficit,eq,signAt,h]
  · simp [deficit,freq,signAt,h]

theorem pair_formula (e : α ↪ γ) (sub : A ⊆ B) (diff : B \ A = R.map e)
    (rt : R ⊆ T) (hj : j ∈ T \ S) :
    data e {A,B} S j = signal T R S j (signAt A (e j)) := by
  obtain ⟨jt,js⟩ := mem_sdiff.mp hj
  have same : A \ S.map e = B \ S.map e ↔ R ⊆ S := by
    have eq : R ⊆ S ↔ B \ A ⊆ S.map e := by rw [diff,map_subset_map]
    rw [eq]
    constructor
    · intro he z hz
      obtain ⟨zb,za⟩ := mem_sdiff.mp hz
      by_contra hn
      have hh : z ∈ B \ S.map e := mem_sdiff.mpr ⟨zb,hn⟩
      rw [← he] at hh
      exact za (mem_sdiff.mp hh).1
    · intro h
      ext z
      simp only [mem_sdiff]
      exact ⟨fun h' => ⟨sub h'.1,h'.2⟩,fun h' => ⟨by
        by_contra hn
        exact h'.2 (h (mem_sdiff.mpr ⟨h'.1,hn⟩)),h'.2⟩⟩
  have mem : j ∈ R ↔ e j ∈ B ∧ e j ∉ A := by
    rw [← mem_sdiff, diff,mem_map' ]
  have free : R ⊆ T.erase j ↔ j ∉ R := by
    constructor
    · exact fun h h' => notMem_erase j T (h h')
    · intro h z hz
      exact mem_erase.mpr ⟨fun h' => h (h' ▸ hz),rt hz⟩
  unfold data proj signal
  simp only [image_insert,image_singleton,free]
  by_cases h : R ⊆ S
  · have he := same.mpr h
    have hr : j ∉ R := fun p => js (h p)
    rw [← he,insert_eq_of_mem (mem_singleton_self _),single_deficit]
    by_cases ha : e j ∈ A <;> simp [signAt,js,hr,h,ha]
  · have hd : Disjoint ({A \ S.map e} : Family γ) {B \ S.map e} := by
      rw [disjoint_singleton_left,mem_singleton]
      exact mt same.mp h
    rw [← singleton_union,deficit_union hd,single_deficit,single_deficit]
    by_cases jr : j ∈ R
    · obtain ⟨hb,ha⟩ := mem.mp jr
      simp [signAt,js,jr,h,hb,ha]
    · have eq : e j ∈ B ↔ e j ∈ A :=
        ⟨fun hb => by_contra fun ha => jr (mem.mpr ⟨hb,ha⟩), fun ha => sub ha⟩
      by_cases ha : e j ∈ A <;> simp [signAt,js,jr,h,eq,ha]

theorem charge_le {T : Finset α} {d c : Data α} (fit : Fits T d c) :
    charge T (coeff T d) ≤ charge T c := by
  apply sum_le_sum
  intro R hr
  apply Nat.mul_le_mul_left
  apply Finset.sup_le
  intro j hj
  rw [unique fit R (mem_powerset.mp hr) j hj]
  exact le_sup (f:=fun i => (c R i).natAbs) hj

theorem charge_pair (T R : Finset α) (rt : R ⊆ T) (e : α ↪ γ)
    (sub : A ⊆ B) (diff : B \ A = R.map e) :
    charge T (coeff T (data e {A,B})) ≤ weight R := by
  let c : Data α := fun U j => if U = R then signAt A (e j) else 0
  have eq (S : Finset α) (j : α) :
      zeta c S j = if R ⊆ S then signAt A (e j) else 0 := by
    unfold zeta
    by_cases h : R ⊆ S
    · rw [sum_eq_single_of_mem R (mem_powerset.mpr h)]
      · simp [c,h]
      · intro U _ hu; simp [c,hu]
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro U hu
      have ne : U ≠ R := fun eq => h (mem_powerset.mp (eq ▸ hu))
      simp [c,ne]
  have fit : Fits T (data e {A,B}) c := by
    intro S _ j hj
    rw [eq,eq]
    exact pair_formula e sub diff rt hj
  apply le_trans (charge_le fit)
  unfold charge
  rw [sum_eq_single_of_mem R (mem_powerset.mpr rt)]
  · have bound : norm T c R ≤ 1 := by
      apply Finset.sup_le
      intro j _
      simp [c,signAt]
      split <;> simp
    simpa using Nat.mul_le_mul_left (weight R) bound
  · intro U _ hu
    simp [norm,c,hu]

theorem charge_plus {T : Finset α} {d f g : Data α}
    (h : ∀ S ⊆ T, ∀ j ∈ T \ S, d S j = f S j + g S j) :
    charge T (coeff T d) ≤ charge T (coeff T f) + charge T (coeff T g) := by
  let c : Data α := fun R j => coeff T f R j + coeff T g R j
  have eq (S : Finset α) (j : α) : zeta c S j = zeta (coeff T f) S j + zeta (coeff T g) S j := by
    simp only [zeta,c,sum_add_distrib]
  have fit : Fits T d c := by
    intro S hs j hj
    rw [h S hs j hj,eq,eq,fits_coeff T f S hs j hj,fits_coeff T g S hs j hj]
    omega
  apply le_trans (charge_le fit)
  unfold charge
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro R _
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply Finset.sup_le
  intro j hj
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_sup (f:=fun k => (coeff T f R k).natAbs) hj)
    (le_sup (f:=fun k => (coeff T g R k).natAbs) hj))

theorem charge_zero {T : Finset α} {d : Data α}
    (h : ∀ S ⊆ T, ∀ j ∈ T \ S, d S j = 0) : charge T (coeff T d) ≤ 0 := by
  have fit : Fits T d (fun _ _ => 0) := by
    intro S hs j hj
    simp [zeta,h S hs j hj]
  apply le_trans (charge_le fit)
  simp [charge,norm]

end Frankl.Cost
