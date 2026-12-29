-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Projection
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Profiles
variable {α : Type} [DecidableEq α]

def Safe (T : Finset α) (C : Family α) : Prop := UC C ∧ ∀ A ∈ C, A ⊆ T

def Valid (T : Finset α) (L : List (Family α)) : Prop := ∀ C ∈ L, Safe T C

def total (L : List (Family α)) (S : Finset α) (j : α) : ℤ :=
  (L.map (fun C => deficit (proj C S) j)).sum

theorem cons_total (C : Family α) (L : List (Family α)) (S : Finset α) (j : α) :
    total (C :: L) S j = deficit (proj C S) j + total L S j := by simp [total]

private def liftRow (x : α) (C : Family α) := C ∪ C.image (insert x)

private theorem safe_lift (T : Finset α) (x : α) (hx : x ∈ T) (C : Family α)
    (h : Safe (T.erase x) C) : Safe T (liftRow x C) := by
  constructor
  · intro U hu V hv
    rcases mem_union.mp hu with a | a <;> rcases mem_union.mp hv with b | b
    · exact mem_union_left _ (h.1 _ a _ b)
    · obtain ⟨B,hB,rfl⟩ := mem_image.mp b
      exact mem_union_right _ (mem_image.mpr ⟨U ∪ B,h.1 _ a _ hB,by simp⟩)
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp a
      exact mem_union_right _ (mem_image.mpr ⟨A ∪ V,h.1 _ hA _ b,by simp⟩)
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp a
      obtain ⟨B,hB,rfl⟩ := mem_image.mp b
      exact mem_union_right _ (mem_image.mpr ⟨A ∪ B,h.1 _ hA _ hB,by ext; simp⟩)
  · intro U hu
    rcases mem_union.mp hu with a | a
    · exact (h.2 _ a).trans (erase_subset _ _)
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp a
      exact insert_subset hx ((h.2 _ hA).trans (erase_subset _ _))

private theorem project_lift (C : Family α) (S : Finset α) (x : α) :
    proj (liftRow x C) S =
      if x ∈ S then proj C S else liftRow x (proj C S) := by
  unfold liftRow proj
  rw [image_union,image_image,image_image]
  split
  next hx =>
    have e : (fun A : Finset α => insert x A \ S) = (fun A => A \ S) := by
      funext U
      ext z
      by_cases hz : z = x
      · subst z; simp [hx]
      · simp [hz]
    simp only [Function.comp_def,e,union_self]
  next hx =>
    have e : (fun A : Finset α => insert x A \ S) = (fun A => insert x (A \ S)) := by
      funext U
      ext z
      by_cases hz : z = x
      · subst z; simp [hx]
      · simp [hz]
    simp only [Function.comp_def,e]

private theorem lift_deficit (C : Family α) (x j : α) (h : ∀ A ∈ C, x ∉ A) :
    deficit (liftRow x C) j = if j = x then 0 else 2 * deficit C j := by
  have hd : Disjoint C (C.image (insert x)) := by
    apply disjoint_left.mpr
    intro U hu hi
    obtain ⟨V,_,rfl⟩ := mem_image.mp hi
    exact h _ hu (mem_insert_self _ _)
  have hinj : Set.InjOn (insert x : Finset α → Finset α) ↑C := by
    intro A a B b he
    simpa only [erase_insert (h A a),erase_insert (h B b)] using
      congrArg (fun U : Finset α => U.erase x) he
  rw [liftRow,deficit_union hd]
  have card := card_image_of_injOn hinj
  by_cases hj : j = x
  · subst j
    have zero : freq C x = 0 := by
      unfold freq
      rw [filter_false_of_mem h,card_empty]
    have full : freq (C.image (insert x)) x = C.card := by
      unfold freq
      rw [filter_image]
      simpa using card
    rw [ite_eq_left rfl]
    unfold deficit
    rw [card,zero,full]
    omega
  · have eq : freq (C.image (insert x)) j = freq C j := by
      unfold freq
      rw [filter_image]
      simp only [mem_insert,hj,false_or]
      apply card_image_of_injOn
      exact hinj.mono (show ↑(C.filter (fun A => j ∈ A)) ⊆ (↑C : Set (Finset α))
        from fun _ hu => (mem_filter.mp hu).1)
    rw [ite_eq_right hj]
    unfold deficit
    rw [card,eq]
    omega

private theorem lifted_total (T S : Finset α) (x j : α) (L : List (Family α))
    (ok : Valid (T.erase x) L) :
    total (L.map (liftRow x)) S j =
      if x ∈ S then total L S j else if j = x then 0 else 2 * total L S j := by
  induction L with
  | nil => simp [total]
  | cons C L ih =>
    have hh : ∀ U ∈ proj C S, x ∉ U := by
      intro U hu
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hu
      exact fun he => notMem_erase x T ((ok C (by simp)).2 A hA (mem_sdiff.mp he).1)
    have hrest := ih (fun D hd => ok D (List.mem_cons_of_mem _ hd))
    rw [List.map_cons,cons_total,cons_total,project_lift,hrest]
    by_cases h : x ∈ S
    · simp [h]
    · rw [ite_eq_right h,lift_deficit _ _ _ hh]
      by_cases he : j = x <;> simp [h,he,mul_add]

/-- The constant case uses singleton layers. Each new layer contributes +1 or -1
    independently at every surviving point. -/
private theorem constant_layers (T : Finset α) (m : ℕ) (u : α → ℤ)
    (bound : ∀ j ∈ T, (u j).natAbs ≤ m ∧ u j % 2 = (m : ℤ) % 2) :
    ∃ L : List (Family α), Valid T L ∧ ∀ S : Finset α, ∀ j ∈ T \ S, total L S j = u j := by
  induction m generalizing u with
  | zero =>
    refine ⟨[],by simp [Valid],?_⟩
    intro S j hj
    have := (bound j (mem_sdiff.mp hj).1).1
    simp only [total,List.map_nil,List.sum_nil]
    omega
  | succ m ih =>
    let B := T.filter fun j => u j < 0
    let v := fun j => if u j < 0 then u j + 1 else u j - 1
    have h : ∀ j ∈ T, (v j).natAbs ≤ m ∧ v j % 2 = (m : ℤ) % 2 := by
      intro j hj
      have ⟨hb,hp⟩ := bound j hj
      dsimp [v]
      split <;> omega
    obtain ⟨L,ok,val⟩ := ih v h
    refine ⟨{B} :: L,?_,?_⟩
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hl
      · constructor
        · intro A ha D hd
          simp only [mem_singleton] at ha hd
          simp [ha,hd]
        · intro A ha
          rw [mem_singleton.mp ha]
          exact filter_subset _ _
      · exact ok C hl
    · intro S j hj
      obtain ⟨ht,hs⟩ := mem_sdiff.mp hj
      rw [cons_total,val S j hj]
      by_cases neg : u j < 0
      · have hb : j ∈ B \ S := mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,neg⟩,hs⟩
        have full : freq {B \ S} j = 1 := by
          unfold freq
          rw [filter_true_of_mem (by intro A ha; rwa [mem_singleton.mp ha]),card_singleton]
        simp [proj,deficit,full,v,neg]
      · have hb : j ∉ B \ S := by simp [B,neg]
        simp [proj,deficit,freq,hb,v,neg]

/-- Only coordinates in I affect the requested deletion pattern. Eliminate
    a coordinate using the inverse of the two by two integer matrix.
    After eliminating x the first list stays fixed and the second list
    acquires a free x. This argument also handles the empty set of marks. -/
theorem interpolate (I T : Finset α) (sub : I ⊆ T) (d : Finset α → α → ℤ)
    (par : ∀ U ⊆ I, ∀ i ∈ T \ U, ∀ j ∈ T \ U, d U i % 2 = d U j % 2) :
    ∃ L : List (Family α), Valid T L ∧
      ∀ S : Finset α, ∀ j ∈ T \ S, total L S j = d (S ∩ I) j := by
  induction I using Finset.induction_on generalizing T d with
  | empty =>
    by_cases h : T.Nonempty
    · obtain ⟨x,hx,maximal⟩ := exists_max_image T (fun j => (d ∅ j).natAbs) h
      have hb : ∀ j ∈ T, (d ∅ j).natAbs ≤ (d ∅ x).natAbs ∧
          d ∅ j % 2 = ((d ∅ x).natAbs : ℤ) % 2 := by
        intro j hj
        have hp := par ∅ (empty_subset _) j (by simpa) x (by simpa)
        exact ⟨maximal j hj,by omega⟩
      obtain ⟨L,hL,v⟩ := constant_layers T _ (d ∅) hb
      exact ⟨L,hL,by simpa using v⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨[],by simp [Valid],by simp⟩
  | @insert x I hx ih =>
    have xt : x ∈ T := sub (mem_insert_self _ _)
    have it : I ⊆ T := (subset_insert x I).trans sub
    have it' : I ⊆ T.erase x := by
      intro i hi
      exact mem_erase.mpr ⟨fun h => hx (h ▸ hi),it hi⟩
    let a := fun U : Finset α => fun j => if j = x then d U j else 2 * d (insert x U) j - d U j
    let b := fun U : Finset α => fun j => d U j - d (insert x U) j
    have pa : ∀ U ⊆ I, ∀ i ∈ T \ U, ∀ j ∈ T \ U, a U i % 2 = a U j % 2 := by
      intro U hu i hi j hj
      have := par U (hu.trans (subset_insert _ _)) i hi j hj
      dsimp only [a]
      split <;> split <;> omega
    have pb : ∀ U ⊆ I, ∀ i ∈ T.erase x \ U, ∀ j ∈ T.erase x \ U, b U i % 2 = b U j % 2 := by
      intro U hu i hi j hj
      have aux (z : α) (hz : z ∈ T.erase x \ U) : z ∈ T \ U ∧ z ∈ T \ insert x U := by
        simp only [mem_sdiff,mem_erase,mem_insert] at hz ⊢
        tauto
      have h₀ := par U (hu.trans (subset_insert _ _)) i (aux i hi).1 j (aux j hj).1
      have h₁ := par (insert x U) (insert_subset_insert x hu) i (aux i hi).2 j (aux j hj).2
      dsimp only [b]
      omega
    obtain ⟨L,hl,el⟩ := ih T it a pa
    obtain ⟨M,hm,em⟩ := ih _ it' b pb
    refine ⟨L ++ M.map (liftRow x),?_,?_⟩
    · intro C hC
      rcases List.mem_append.mp hC with h | h
      · exact hl C h
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h
      exact safe_lift T x xt D (hm _ hD)
    · intro S j hj
      have expansion : total (L ++ M.map (liftRow x)) S j =
          total L S j + total (M.map (liftRow x)) S j := by simp only [total,List.map_append,List.sum_append]
      rw [expansion,el S j hj,lifted_total T S x j M hm]
      obtain ⟨jt,js⟩ := mem_sdiff.mp hj
      by_cases h : j = x
      · subst j
        simp [a,js,inter_insert_of_notMem js]
      · have me := em S j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,jt⟩,js⟩)
        rw [me]
        by_cases xs : x ∈ S
        · rw [inter_insert_of_mem xs]
          simp only [a,b,ite_eq_right h,ite_eq_left xs]
          omega
        · rw [inter_insert_of_notMem xs]
          simp only [a,b,ite_eq_right h,ite_eq_right xs]
          omega

end Frankl.Profiles
#print axioms Frankl.Profiles.interpolate
