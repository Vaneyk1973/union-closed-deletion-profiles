-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import ProfileDefs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

open Finset
set_option autoImplicit false
namespace Frankl.Cost
open Profiles
variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
abbrev Data (α : Type) := Finset α → α → ℤ

def mob (d : Data α) (R : Finset α) (j : α) : ℤ :=
  ∑ U ∈ R.powerset, (-1 : ℤ) ^ (R.card - U.card) * d U j

def coeff (T : Finset α) (d : Data α) (R : Finset α) (j : α) : ℤ :=
  if R = ∅ then 2 * d (T.erase j) j - d ∅ j else -mob d R j

def norm (T : Finset α) (c : Data α) (R : Finset α) : ℕ :=
  (T \ R).sup fun j => (c R j).natAbs

def weight (R : Finset α) : ℕ := if R = ∅ then 1 else 2

def charge (T : Finset α) (c : Data α) : ℕ :=
  ∑ R ∈ T.powerset, weight R * norm T c R

def price (T : Finset α) (d : Data α) : ℕ :=
  2 ^ T.card + charge T (coeff T d)

def data (e : α ↪ γ) (F : Family γ) (S : Finset α) (j : α) : ℤ :=
  deficit (proj F (S.map e)) (e j)

def Agrees (T : Finset α) (e : α ↪ γ) (F : Family γ) (d : Data α) : Prop :=
  ∀ S ⊆ T, ∀ j ∈ T \ S, data e F S j = d S j

/-- Labels are computed from the actual family. No canonical labeling is assumed. -/
def bucket (F : Family γ) (M E : Finset γ) := F.filter fun A => A \ M = E

def Small (F : Family γ) (M : Finset γ) : Prop :=
  ∃ E : Finset γ, Disjoint E M ∧ (∀ U ⊆ M, U ∪ E ∈ F) ∧
    ∀ D : Finset γ, D ≠ E → (bucket F M D).card ≤ 2

end Frankl.Cost
