-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Projection
open Finset Frankl.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Profiles
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem projected_estimates (W : Family α) (T : Finset α) (H : Family β)
    (g : Finset α → Finset β) (hf : Frame (labels W T) H g)
    (k : ℕ) (hgap : ∀ v, 2 * freq H v + ((labels W T).card + k + 3) ≤ H.card)
    (hne : ∃ A ∈ H, A.Nonempty) (S : Finset α) (hs : S ⊆ T) :
    let K := extend W T H g T.powerset
    (∀ x ∈ T \ S, deficit (proj K (marked β S)) (.inl x) = deficit (proj W S) x) ∧
    (∀ y : α ⊕ β, y ∉ marked β T →
      2 * freq (proj K (marked β S)) y + (k + 3) + (proj W S).card ≤ (proj K (marked β S)).card) := by
  dsimp only
  rw [proj_extend hs]
  have hfs : Frame (labels (proj W S) (T \ S)) H g := by rw [labels_proj hs]; exact hf
  have hgs : ∀ v, 2 * freq H v + ((labels (proj W S) (T \ S)).card + k + 3) ≤ H.card := by
    rw [labels_proj hs]; exact hgap
  have cube : ∀ A, A ∈ (T \ S).powerset ↔ A ⊆ T \ S := fun _ => mem_powerset
  have hr := extension_exterior_gap hfs cube k hgs
  constructor
  · intro j hj
    have := extension_local_balance hfs cube j hj
    unfold deficit
    omega
  · rintro (j|v) hout
    · have hnot : j ∉ T := fun h => hout (inl_mem_disjSum.mpr h)
      have hz := unused_local_frequency hfs cube j (fun h => hnot (mem_sdiff.mp h).1)
      obtain ⟨_,_,u,_⟩ := hne
      have := hr u
      rw [hz]
      omega
    · exact hr v

/-- One counterexample works for every deletion, including S = T.
    The original ambient type is embedded on the left of the disjoint sum. -/
theorem transfer (fail : ¬ FranklGoal) (W : Family α) (T : Finset α)
    (hw : UC W) (ht : T.Nonempty)
    (hsupp : T ⊆ W.biUnion id)
    (hscarce : ∀ x ∈ T, 2 * freq W x < W.card) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Family (α ⊕ β)),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      marked β T ⊆ K.biUnion id ∧
      (∀ A ⊆ T, marked β A ∈ K ↔ A ∈ W) ∧
      (∀ S ⊆ T, (∀ x ∈ T \ S, deficit (proj K (marked β S)) (.inl x) = deficit (proj W S) x) ∧
        ∀ y : α ⊕ β, y ∉ marked β T →
          2 * freq (proj K (marked β S)) y + (k + 3) + (proj W S).card ≤ (proj K (marked β S)).card) := by
  classical
  unfold FranklGoal at fail
  push Not at fail
  obtain ⟨γ,inst,F,hc,hne,hbad⟩ := fail
  obtain ⟨β,eq,H,g,hf,hH,hgap⟩ :=
    frame_with_slack F hc hne hbad (labels W T) k
  let K := extend W T H g T.powerset
  have cube : ∀ A, A ∈ T.powerset ↔ A ⊆ T := fun _ => mem_powerset
  have ha (x : α) (hx : x ∈ T) : ∃ A ∈ K, Sum.inl x ∈ A := by
    obtain ⟨U,hu,hxU⟩ := mem_biUnion.mp (hsupp hx)
    exact ⟨relabel T g U,mem_union_left _ (mem_image_of_mem _ hu),
      inl_mem_disjSum.mpr (mem_inter.mpr ⟨hxU,hx⟩)⟩
  have hs : marked β T ⊆ K.biUnion id := by
    rintro (x|y) h
    · exact mem_biUnion.mpr (ha x (inl_mem_disjSum.mp h))
    · exact (notMem_empty y (inr_mem_disjSum.mp h)).elim
  obtain ⟨i,hi⟩ := ht
  obtain ⟨A,hA,hAi⟩ := ha i hi
  refine ⟨β,eq,K,extension_uc hw hf cube,⟨A,hA,_,hAi⟩,?_,hs,extension_local_rows hf,
    projected_estimates W T H g hf k hgap hH⟩
  have hext := extension_exterior_gap hf cube k hgap
  rintro ⟨x,hx⟩
  change K.card ≤ 2 * freq K x at hx
  cases x with
  | inl x =>
    by_cases h : x ∈ T
    · have b := extension_local_balance hf cube x h
      have r := hscarce x h
      unfold K at hx
      omega
    · have hz := unused_local_frequency hf cube x h
      have hpos : 0 < K.card := card_pos.mpr ⟨A,hA⟩
      unfold K at hx hpos
      omega
  | inr y =>
    have := hext y
    unfold K at hx
    omega
end Frankl.Profiles
#print axioms Frankl.Profiles.transfer
