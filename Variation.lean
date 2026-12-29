-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Upper

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Cost
open Profiles
variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
variable {T S U : Finset α} {F : Family γ} {e : α ↪ γ} {d : Data α}

def variation (T : Finset α) (d : Data α) (S U : Finset α) : ℕ :=
  (T \ U).sup fun j => (d S j - d U j).natAbs

def floorSize (T : Finset α) (d : Data α) (U : Finset α) : ℕ :=
  (T \ U).sup fun j => max (d U j).natAbs (d U j + 2).toNat

theorem project_twice (F : Family γ) {A B : Finset γ} (h : A ⊆ B) :
    proj (proj F A) B = proj F B := by
  unfold proj
  rw [image_image]
  apply image_congr
  intro V _
  ext x
  have hx : x ∈ A → x ∈ B := fun h' => h h'
  simp only [Function.comp_apply,mem_sdiff]
  tauto

private theorem lost (G : Family γ) (V : Finset γ) (x : γ) (hx : x ∉ V) :
    (deficit G x - deficit (proj G V) x).natAbs + (proj G V).card ≤ G.card := by
  have h₁ : freq (proj G V) x ≤ freq G x := by
    unfold freq proj
    rw [filter_image]
    simp only [mem_sdiff,hx,not_false_eq_true,and_true]
    exact card_image_le
  have h₂ : ((proj G V).filter fun A => x ∉ A).card ≤ (G.filter fun A => x ∉ A).card := by
    unfold proj
    rw [filter_image]
    simp only [mem_sdiff,hx,not_false_eq_true,and_true]
    exact card_image_le
  have h₃ := card_filter_add_card_filter_not (s:=G) (fun A => x ∈ A)
  have h₄ := card_filter_add_card_filter_not (s:=proj G V) (fun A => x ∈ A)
  unfold deficit
  unfold freq at *
  omega

theorem step_bound (h : Agrees T e F d) (sub : S ⊆ U) (hu : U ⊆ T) :
    variation T d S U + (proj F (U.map e)).card ≤ (proj F (S.map e)).card := by
  have mono : (proj F (U.map e)).card ≤ (proj F (S.map e)).card := by
    rw [← project_twice F (map_subset_map.mpr sub : S.map e ⊆ U.map e)]
    exact card_image_le
  suffices variation T d S U ≤ (proj F (S.map e)).card - (proj F (U.map e)).card by omega
  apply Finset.sup_le
  intro j hj
  have hjs : j ∈ T \ S := mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
    fun k => (mem_sdiff.mp hj).2 (sub k)⟩
  have hjv : e j ∉ U.map e := by simpa using (mem_sdiff.mp hj).2
  have eq := lost (proj F (S.map e)) (U.map e) (e j) hjv
  rw [project_twice F (map_subset_map.mpr sub)] at eq
  rw [← h S (sub.trans hu) j hjs,← h U hu j hj]
  unfold data
  omega

theorem terminal_bound (h : Agrees T e F d) (supp : T.map e ⊆ F.biUnion id) (hu : U ⊆ T) :
    floorSize T d U ≤ (proj F (U.map e)).card := by
  apply Finset.sup_le
  intro j hj
  rw [← h U hu j hj]
  obtain ⟨jt,ju⟩ := mem_sdiff.mp hj
  obtain ⟨A,hA,hjA⟩ := mem_biUnion.mp (supp (mem_map.mpr ⟨j,jt,rfl⟩))
  have pos : 0 < freq (proj F (U.map e)) (e j) :=
    card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hA,
      mem_sdiff.mpr ⟨hjA,by simpa⟩⟩⟩
  have hi : freq (proj F (U.map e)) (e j) ≤ (proj F (U.map e)).card := card_filter_le _ _
  unfold data deficit
  omega

theorem prefix_bound (h : Agrees T e F d) (s : ℕ → Finset α) (n : ℕ)
    (chain : ∀ i < n, s i ⊆ s (i+1)) (last : s n ⊆ T) :
    (∑ i ∈ range n, variation T d (s i) (s (i+1))) + (proj F ((s n).map e)).card ≤ F.card := by
  induction n with
  | zero => rw [sum_range_zero,zero_add]; exact card_image_le
  | succ n ih =>
    have step := chain n (by omega)
    have bound := ih (fun i hi => chain i (by omega)) (step.trans last)
    have hv := step_bound h step last
    rw [sum_range_succ]
    omega

theorem chain_bound (h : Agrees T e F d) (supp : T.map e ⊆ F.biUnion id)
    (s : ℕ → Finset α) (n : ℕ) (chain : ∀ i < n, s i ⊆ s (i+1)) (last : s n ⊆ T) :
    (∑ i ∈ range n, variation T d (s i) (s (i+1))) + floorSize T d (s n) ≤ F.card :=
  (Nat.add_le_add_left (terminal_bound h supp last) _).trans (prefix_bound h s n chain last)

private theorem loss_at_one (G : Family γ) (x : γ) :
    2 * (G.card - (proj G {x}).card) + (deficit G x).natAbs ≤ G.card := by
  let P := G.image fun A => A.erase x
  have lo : (G.filter (fun A => x ∉ A)).card ≤ P.card := by
    apply card_le_card
    intro A ha
    obtain ⟨a,b⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨A,a,erase_eq_of_notMem b⟩
  have hi : freq G x ≤ P.card := by
    apply card_le_card_of_injOn (fun A => A.erase x)
    · intro A ha
      exact mem_image_of_mem _ (mem_filter.mp ha).1
    · intro A ha B hb he
      simpa only [insert_erase (mem_filter.mp ha).2,insert_erase (mem_filter.mp hb).2] using
        congrArg (insert x) he
  have cnt : freq G x + (G.filter (fun A => x ∉ A)).card = G.card :=
    card_filter_add_card_filter_not (s:=G) (fun A => x ∈ A)
  have eq : proj G {x} = P := by simp [proj,P,sdiff_singleton_eq_erase]
  rw [eq]
  unfold deficit
  omega

theorem last_step_bound (h : Agrees T e F d) {x : α} (hx : x ∈ T \ S) (hs : S ⊆ T) :
    2 * variation T d S (insert x S) + (d S x).natAbs ≤ (proj F (S.map e)).card := by
  have step := step_bound h (subset_insert x S) (insert_subset (mem_sdiff.mp hx).1 hs)
  have eq : proj (proj F (S.map e)) {e x} = proj F ((insert x S).map e) := by
    unfold proj
    rw [image_image,map_insert]
    apply image_congr
    intro V _
    ext z
    simp only [Function.comp_apply,mem_sdiff,mem_insert,mem_singleton]; tauto
  have hh := loss_at_one (proj F (S.map e)) (e x)
  rw [eq] at hh
  rw [← h S hs x hx]
  unfold data
  omega

theorem chain_last (h : Agrees T e F d) (s : ℕ → Finset α) (n : ℕ)
    (chain : ∀ i < n, s i ⊆ s (i+1)) (last : s n ⊆ T) (x : α) (hx : x ∈ T \ s n) :
    (∑ i ∈ range n, variation T d (s i) (s (i+1))) +
      2 * variation T d (s n) (insert x (s n)) + (d (s n) x).natAbs ≤ F.card := by
  have := prefix_bound h s n chain last
  have := last_step_bound h hx last
  omega
end Frankl.Cost
#print axioms Frankl.Cost.chain_bound
#print axioms Frankl.Cost.chain_last
