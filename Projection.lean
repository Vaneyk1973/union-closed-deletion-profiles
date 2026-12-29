-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import ProfileDefs
import TransferBase
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

open Finset Frankl.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Profiles
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem proj_union (C D : Family α) (S : Finset α) :
    proj (C ∪ D) S = proj C S ∪ proj D S := image_union _ _

theorem proj_cube (T S : Finset α) : proj T.powerset S = (T \ S).powerset := by
  ext A
  rw [mem_powerset]
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    intro i hi
    obtain ⟨hb,hs⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_powerset.mp hB hb,hs⟩
  · intro h
    exact mem_image.mpr ⟨A,mem_powerset.mpr (h.trans sdiff_subset),
      sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ ha => (mem_sdiff.mp (h ha)).2)⟩

theorem proj_row (U : Finset α) (V : Finset β) (S : Finset α) :
    U.disjSum V \ marked β S = (U \ S).disjSum V := by
  ext z
  cases z <;> simp [marked]

theorem proj_box (C : Family α) (D : Family β) (S : Finset α) :
    proj (box C D) (marked β S) = box (proj C S) D := by
  ext z
  constructor
  · intro h
    obtain ⟨_,ha,rfl⟩ := mem_image.mp h
    obtain ⟨⟨U,V⟩,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(U \ S,V),mem_product.mpr ⟨mem_image_of_mem _ hu,hv⟩,(proj_row U V S).symm⟩
  · intro h
    obtain ⟨⟨U,V⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨A.disjSum V,mem_image.mpr ⟨(A,V),mem_product.mpr ⟨ha,hv⟩,rfl⟩,proj_row A V S⟩

theorem deficit_union {C D : Family α} (hd : Disjoint C D) (j : α) :
    deficit (C ∪ D) j = deficit C j + deficit D j := by
  have hf : Disjoint (C.filter (fun A => j ∈ A)) (D.filter (fun A => j ∈ A)) :=
    disjoint_left.mpr fun _ h h' => disjoint_left.mp hd (mem_filter.mp h).1 (mem_filter.mp h').1
  unfold deficit freq
  rw [filter_union,card_union_of_disjoint hd,card_union_of_disjoint hf]
  omega

theorem deficit_copy (C : Family α) (E : Finset β) (j : α) :
    deficit (box C {E}) (.inl j) = deficit C j := by
  unfold deficit
  rw [box_card,box_freq_left,card_singleton,mul_one,mul_one]

theorem deficit_cube (T : Finset α) (j : α) (h : j ∈ T) :
    deficit T.powerset j = 0 := by
  have hh := balanced_cube T T.powerset (fun _ => mem_powerset) j h
  unfold deficit
  omega

theorem labels_proj {W : Family α} {T S : Finset α} (hs : S ⊆ T) :
    labels (proj W S) (T \ S) = labels W T := by
  unfold labels proj
  rw [image_image]
  congr 1
  apply image_congr
  intro A _
  ext x
  simp only [Function.comp_apply,mem_sdiff]
  have hx : x ∈ S → x ∈ T := fun h => hs h
  tauto

theorem proj_extend {W : Family α} {T S : Finset α} (hs : S ⊆ T)
    (H : Family β) (g : Finset α → Finset β) :
    proj (extend W T H g T.powerset) (marked β S) =
      extend (proj W S) (T \ S) H g (T \ S).powerset := by
  have e (A : Finset α) : (A \ S) \ (T \ S) = A \ T := by
    ext x; simp only [mem_sdiff]
    have hx : x ∈ S → x ∈ T := fun h => hs h
    tauto
  have r (A : Finset α) : relabel T g A \ marked β S = relabel (T \ S) g (A \ S) := by
    unfold relabel
    rw [proj_row,e]
    have h : (A ∩ T) \ S = (A \ S) ∩ (T \ S) := by ext; simp only [mem_sdiff,mem_inter]; tauto
    rw [h]
  unfold extend
  rw [proj_union,proj_box,proj_cube,labels_proj hs]
  congr 1
  unfold proj
  rw [image_image,image_image]
  exact image_congr (fun A _ => r A)

end Frankl.Profiles
