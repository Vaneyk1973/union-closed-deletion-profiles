-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Pulse
import Mathlib.Data.Finset.Preimage

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Cost
open Profiles
variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
variable {F : Family γ} {M E : Finset γ} {T : Finset α}

theorem bucket_uc (hc : UC F) (M E : Finset γ) : UC (bucket F M E) := by
  intro A ha B hb
  obtain ⟨a,h⟩ := mem_filter.mp ha
  obtain ⟨b,k⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hc _ a _ b,by rw [union_sdiff_distrib,h,k,union_self]⟩

private theorem one_bucket (e : α ↪ γ) (L : Family γ)
    (label : ∀ A ∈ L, A \ T.map e = E) (hc : UC L) (hp : L.Nonempty)
    (hl : L.card ≤ 2) : charge T (coeff T (data e L)) ≤ L.card := by
  have pos := card_pos.mpr hp
  rcases (show L.card = 1 ∨ L.card = 2 by omega) with n|n
  · obtain ⟨A,rfl⟩ := card_eq_one.mp n
    have h := charge_pair T ∅ (empty_subset _) e (A:=A) (B:=A) Subset.rfl (by simp)
    simpa [weight] using h
  · obtain ⟨U,V,ne,rfl⟩ := card_eq_two.mp n
    have hUV := hc U (by simp) V (by simp)
    have h : ∃ A B, A ⊆ B ∧ ({U,V} : Family γ) = {A,B} := by
      rcases mem_insert.mp hUV with h | h
      · exact ⟨V,U,union_eq_left.mp h,pair_comm _ _⟩
      · exact ⟨U,V,union_eq_right.mp (mem_singleton.mp h),rfl⟩
    obtain ⟨A,B,hsub,he⟩ := h
    have hu : B \ A ⊆ T.map e := by
      intro z hz
      obtain ⟨zb,za⟩ := mem_sdiff.mp hz
      by_contra hn
      have a := label A (by rw [he]; simp)
      have b := label B (by rw [he]; simp)
      have e' : z ∈ B \ T.map e := mem_sdiff.mpr ⟨zb,hn⟩
      rw [b,← a] at e'
      exact za (mem_sdiff.mp e').1
    obtain ⟨R,rt,diff⟩ := Finset.subset_map_iff.mp hu
    rw [n,he]
    exact (charge_pair _ _ rt e hsub diff).trans (by unfold weight; split <;> omega)

theorem bucket_split (F : Family γ) (M E : Finset γ) :
    bucket F M E ∪ (F.filter fun A => A \ M ≠ E) = F :=
  filter_union_filter_not_eq _ _

theorem bucket_card (F : Family γ) (M E : Finset γ) :
    (bucket F M E).card + (F.filter fun A => A \ M ≠ E).card = F.card :=
  card_filter_add_card_filter_not (s:=F) (fun A => A \ M = E)

theorem bucket_rest (F : Family γ) (M E D : Finset γ) :
    bucket (F.filter fun A => A \ M ≠ E) M D = if D = E then ∅ else bucket F M D := by
  ext A
  by_cases h : D = E
  · subst D; simp [bucket]
  · simp [bucket,h]; intro hh _; rwa [hh]

theorem split_charge (F : Family γ) (T : Finset α) (e : α ↪ γ) (E : Finset γ) :
    charge T (coeff T (data e F)) ≤
      charge T (coeff T (data e (bucket F (T.map e) E))) +
      charge T (coeff T (data e (F.filter fun A => A \ T.map e ≠ E))) := by
  apply charge_plus
  intro S hs j _
  have sub : S.map e ⊆ T.map e := map_subset_map.mpr hs
  have erase (A : Finset γ) : (A \ S.map e) \ T.map e = A \ T.map e := by
    ext x
    have : x ∈ S.map e → x ∈ T.map e := fun h => sub h
    simp only [mem_sdiff]; tauto
  have hd : Disjoint (proj (bucket F (T.map e) E) (S.map e))
      (proj (F.filter fun A => A \ T.map e ≠ E) (S.map e)) := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨B,hb,he⟩ := mem_image.mp hv
    change B \ S.map e = A \ S.map e at he
    have eq := congrArg (fun V : Finset γ => V \ T.map e) he
    rw [erase,erase] at eq
    exact (mem_filter.mp hb).2 (eq.trans (mem_filter.mp ha).2)
  unfold data
  rw [← deficit_union hd,← proj_union,bucket_split]

private theorem small_charge (T : Finset α) (e : α ↪ γ) (F : Family γ)
    (h : ∀ D, UC (bucket F (T.map e) D) ∧ (bucket F (T.map e) D).card ≤ 2) :
    charge T (coeff T (data e F)) ≤ F.card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨A,ha⟩ := hF
      let E := A \ T.map e
      let tail := F.filter fun U => U \ T.map e ≠ E
      have hp : (bucket F (T.map e) E).Nonempty := ⟨A,mem_filter.mpr ⟨ha,rfl⟩⟩
      have sm : tail ⊂ F := by
        refine ⟨filter_subset _ _,fun hsub => ?_⟩
        exact (mem_filter.mp (hsub ha)).2 rfl
      have rest := ih tail sm (by
        intro D
        unfold tail
        rw [bucket_rest]
        split
        · simp [UC]
        · exact h D)
      have first := one_bucket (T:=T) (E:=E) e _ (fun _ hu => (mem_filter.mp hu).2)
        (h E).1 hp (h E).2
      exact (split_charge F T e E).trans ((Nat.add_le_add first rest).trans_eq (bucket_card F _ E))
    · rw [not_nonempty_iff_eq_empty.mp hF,card_empty]
      apply charge_zero
      intros
      simp [data,deficit,freq,proj]

private def flat (M E : Finset γ) := M.powerset.image fun U => U ∪ E

private theorem full_bucket (hd : Disjoint E M) (h : ∀ U ⊆ M, U ∪ E ∈ F) :
    bucket F M E = flat M E := by
  ext A
  constructor
  · intro ha
    obtain ⟨_,he⟩ := mem_filter.mp ha
    refine mem_image.mpr ⟨A ∩ M,mem_powerset.mpr inter_subset_right,?_⟩
    rw [← he,union_comm,sdiff_union_inter]
  · intro ha
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
    have H := mem_powerset.mp hu
    exact mem_filter.mpr ⟨h _ H,by
      rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr H,empty_union,sdiff_eq_self_of_disjoint hd]⟩

private theorem flat_inj (hd : Disjoint E M) :
    Set.InjOn (fun U : Finset γ => U ∪ E) ↑M.powerset := by
  intro U hu V hv he
  have huv : Disjoint U E := (hd.symm.mono_left (mem_powerset.mp hu))
  have hvv : Disjoint V E := (hd.symm.mono_left (mem_powerset.mp hv))
  have hh : (U ∪ E) \ E = (V ∪ E) \ E := congrArg (fun A : Finset γ => A \ E) he
  simpa only [union_sdiff_distrib,sdiff_self,sup_bot_eq,union_empty,sdiff_eq_self_of_disjoint huv,
    sdiff_eq_self_of_disjoint hvv] using hh

private theorem flat_size (hd : Disjoint E M) : (flat M E).card = 2 ^ M.card := by
  rw [flat,card_image_of_injOn (flat_inj hd),card_powerset]

private theorem flat_proj {S : Finset γ} (hd : Disjoint E M) (hs : S ⊆ M) :
    proj (flat M E) S = flat (M \ S) E := by
  unfold flat
  rw [← proj_cube]
  unfold proj
  rw [image_image,image_image]
  apply image_congr
  intro U _
  simp only [Function.comp_apply,union_sdiff_distrib,sdiff_eq_self_of_disjoint (hd.mono_right hs)]

private theorem flat_balanced (hd : Disjoint E M) {x : γ} (hx : x ∈ M) :
    deficit (flat M E) x = 0 := by
  have nf : x ∉ E := disjoint_left.mp hd.symm hx
  have e : freq (flat M E) x = freq M.powerset x := by
    unfold freq flat
    rw [filter_image]
    simp only [mem_union,nf,or_false]
    apply card_image_of_injOn
    exact (flat_inj hd).mono (show ↑(M.powerset.filter fun A => x ∈ A) ⊆ (↑M.powerset : Set (Finset γ))
      from fun _ hu => (mem_filter.mp hu).1)
  unfold deficit
  rw [e,flat_size hd,← card_powerset]
  exact deficit_cube M x hx

theorem lower (T : Finset α) (e : α ↪ γ) (F : Family γ) (d : Data α)
    (hc : UC F) (hr : Small F (T.map e)) (h : Agrees T e F d) :
    price T d ≤ F.card := by
  obtain ⟨E,hd,full,small⟩ := hr
  have hb := full_bucket hd full
  have hzero : charge T (coeff T (data e (bucket F (T.map e) E))) ≤ 0 := by
    rw [hb]
    apply charge_zero
    intro S hs j hj
    unfold data
    rw [flat_proj hd (map_subset_map.mpr hs)]
    apply flat_balanced (hd.mono_right sdiff_subset)
    simpa using hj
  let G := F.filter fun A => A \ T.map e ≠ E
  have hsmall : charge T (coeff T (data e G)) ≤ G.card := by
    apply small_charge
    intro D
    unfold G
    rw [bucket_rest]
    split
    · simp [UC]
    · exact ⟨bucket_uc hc _ _,small _ (by assumption)⟩
  have hprice : charge T (coeff T d) ≤ charge T (coeff T (data e F)) := by
    apply charge_le
    intro S hs j hj
    rw [← h S hs j hj]
    exact fits_coeff _ _ _ hs _ hj
  have size := bucket_card F (T.map e) E
  rw [hb,flat_size hd,card_map] at size
  have he := split_charge F T e E
  unfold price
  change _ + G.card = F.card at size
  change _ ≤ _ + charge T (coeff T (data e G)) at he
  omega
end Frankl.Cost
#print axioms Frankl.Cost.lower
