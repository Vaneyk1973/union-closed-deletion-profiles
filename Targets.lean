-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import ChainPair
open Finset
set_option autoImplicit false
namespace Frankl.Cost
open Profiles
variable {α : Type} [DecidableEq α]

theorem expanded (T : Finset α) (d : Data α) :
    price T d = 2 ^ T.card + T.sup (fun j => (2 * d (T.erase j) j - d ∅ j).natAbs)
      + 2 * ∑ R ∈ (T.powerset.erase ∅).erase T, (T \ R).sup
        (fun j => (∑ U ∈ R.powerset, (-1 : ℤ) ^ (R.card-U.card) * d U j).natAbs) := by
  rw [sum_erase _ (by simp)]
  exact formula T d

theorem upper_map (T : Finset α) (d : Data α) (par : Parity T d) :
    ∃ F : Family (α ⊕ ℕ), UC F ∧ T.map Function.Embedding.inl ⊆ F.biUnion id ∧
      Small F (T.map Function.Embedding.inl) ∧ Agrees T Function.Embedding.inl F d ∧
      F.card = price T d := by
  obtain ⟨F,hc,supp,sm,hm,n⟩ := upper T d par
  unfold marked at supp sm
  rw [disjSum_empty] at supp sm
  refine ⟨F,hc,supp,sm,?_,n⟩
  intro S hs j hj
  have hh := hm S hs j hj
  unfold marked at hh
  rw [disjSum_empty] at hh
  exact hh

theorem pair_map {x y : α} (hxy : x ≠ y) (d : Data α) (par : Parity {x,y} d) :
    ∃ F : Family (α ⊕ ℕ), UC F ∧ ({x,y} : Finset α).map Function.Embedding.inl ⊆ F.biUnion id ∧
      Agrees {x,y} Function.Embedding.inl F d ∧ F.card = twoCost x y d := by
  obtain ⟨F,hc,hs,_,h,n⟩ := upper_map _ d par
  exact ⟨F,hc,hs,h,n.trans (two_formula hxy d)⟩
end Frankl.Cost
