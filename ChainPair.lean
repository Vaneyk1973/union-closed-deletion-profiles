-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Variation
import PairCost

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Cost
open Profiles
variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
variable {T S : Finset α} {F : Family γ} {e : α ↪ γ} {d : Data α}

theorem projected_uc {F : Family γ} (hc : UC F) (A : Finset γ) : UC (proj F A) := by
  intro B hB C hC
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hB
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hC
  exact mem_image.mpr ⟨U ∪ V,hc U hu V hv,union_sdiff_distrib U V A⟩

theorem restrict_after (h : Agrees T e F d) (hs : S ⊆ T) {P : Finset α} (hp : P ⊆ T \ S) :
    Agrees P e (proj F (S.map e)) (fun U j => d (S ∪ U) j) := by
  intro U hu j hj
  have sub : S ∪ U ⊆ T := union_subset hs (hu.trans (hp.trans sdiff_subset))
  have mem : j ∈ T \ (S ∪ U) := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    obtain ⟨c,l⟩ := mem_sdiff.mp (hp a)
    exact mem_sdiff.mpr ⟨c,fun q => (mem_union.mp q).elim l b⟩
  have eq : proj (proj F (S.map e)) (U.map e) = proj F ((S ∪ U).map e) := by
    unfold proj
    rw [image_image,map_union]
    apply image_congr
    intro V _
    ext z
    simp only [Function.comp_apply,mem_sdiff,mem_union]; tauto
  unfold data
  rw [eq]
  exact h _ sub _ mem

theorem chain_pair (h : Agrees T e F d) (hc : UC F) (s : ℕ → Finset α) (n : ℕ)
    (chain : ∀ i < n, s i ⊆ s (i+1)) (last : s n ⊆ T)
    (x y : α) (hne : x ≠ y) (hx : x ∈ T \ s n) (hy : y ∈ T \ s n)
    (gx : d (insert y (s n)) x < d (s n) x)
    (gy : d (insert x (s n)) y < d (s n) y) :
    (∑ i ∈ range n, variation T d (s i) (s (i+1))) +
      twoCost x y (fun U j => d (s n ∪ U) j) ≤ F.card := by
  have hp : ({x,y} : Finset α) ⊆ T \ s n := insert_subset hx (singleton_subset_iff.mpr hy)
  have he := restrict_after h last hp
  have cost := pair_lower e hne _ he (projected_uc hc _)
    (by simpa [union_comm] using gx) (by simpa [union_comm] using gy)
  exact (Nat.add_le_add_left cost _).trans (prefix_bound h s n chain last)

end Frankl.Cost
#print axioms Frankl.Cost.chain_pair
