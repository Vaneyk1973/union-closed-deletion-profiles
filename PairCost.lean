-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
-- The cell counts and intersection lemmas come from our two-point appendix.
import Upper
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Frankl.Cost
open Profiles
variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
/-- The four collections of exterior sets supporting 0, x, y and xy respectively.
    Membership is tested on all E, so an exterior collection cannot hide extra labels. -/
def Cells (F : Finset (Finset α)) (x y : α) (A B C D : Finset (Finset α)) : Prop :=
  ∀ E : Finset α,
    (E ∈ A ↔ x ∉ E ∧ y ∉ E ∧ E ∈ F) ∧
    (E ∈ B ↔ x ∉ E ∧ y ∉ E ∧ insert x E ∈ F) ∧
    (E ∈ C ↔ x ∉ E ∧ y ∉ E ∧ insert y E ∈ F) ∧
    (E ∈ D ↔ x ∉ E ∧ y ∉ E ∧ insert x (insert y E) ∈ F)

private def lo (F : Finset (Finset α)) (x : α) := F.filter fun E => x ∉ E
private def hi (F : Finset (Finset α)) (x : α) :=
  (F.filter fun E => x ∈ E).image fun E => E.erase x

variable {F A B C D : Finset (Finset α)} {x y : α} {E : Finset α}

private theorem mem_lo : E ∈ lo F x ↔ x ∉ E ∧ E ∈ F := by
  simp [lo, and_comm]

private theorem mem_hi : E ∈ hi F x ↔ x ∉ E ∧ insert x E ∈ F := by
  constructor
  · intro h
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hx⟩ := mem_filter.mp hU
    exact ⟨notMem_erase _ _,by rwa [insert_erase hx]⟩
  · rintro ⟨h,hh⟩
    exact mem_image.mpr ⟨insert x E,mem_filter.mpr ⟨hh,mem_insert_self _ _⟩,erase_insert h⟩

private theorem high_count (F : Finset (Finset α)) (x : α) :
    (hi F x).card = freq F x := by
  apply card_image_of_injOn
  intro U hU V hV h
  have h₁ := (mem_filter.mp hU).2
  have h₂ := (mem_filter.mp hV).2
  change U.erase x = V.erase x at h
  exact (insert_erase h₁).symm.trans ((congrArg (insert x) h).trans (insert_erase h₂))

private theorem split_count (F : Finset (Finset α)) (x : α) :
    F.card = (lo F x).card + (hi F x).card := by
  rw [high_count,add_comm]
  exact (card_filter_add_card_filter_not (s:=F) (fun U => x ∈ U)).symm

private theorem project (F : Finset (Finset α)) (x : α) :
    F.image (fun U => U.erase x) = lo F x ∪ hi F x := by
  ext E
  rw [mem_union,mem_lo,mem_hi]
  constructor
  · intro h
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h
    by_cases h : x ∈ U
    · exact .inr ⟨notMem_erase _ _,by rwa [insert_erase h]⟩
    · exact .inl ⟨notMem_erase _ _,by rwa [erase_eq_of_notMem h]⟩
  · rintro (⟨h,hh⟩|⟨h,hh⟩)
    · exact mem_image.mpr ⟨E,hh,erase_eq_of_notMem h⟩
    · exact mem_image.mpr ⟨insert x E,hh,erase_insert h⟩

private theorem axes (hxy : x ≠ y) :
    Cells F x y (lo (lo F x) y) (lo (hi F x) y) (hi (lo F x) y) (hi (hi F x) y) := by
  intro U
  simp [mem_lo, mem_hi, hxy, and_left_comm]

private theorem reverse (p : Cells F x y A B C D) : Cells F y x A C B D := by
  intro U
  obtain ⟨a,b,c,d⟩ := p U
  rw [a,b,c,d,insert_comm y x]
  simp only [and_left_comm (a := x ∉ U) (b := y ∉ U), iff_self, and_self]

private theorem counts (hxy : x ≠ y) (p : Cells F x y A B C D) :
    F.card = A.card + B.card + C.card + D.card ∧
    freq F x = B.card + D.card ∧
    freq (F.image (fun U => U.erase x)) y = (C ∪ D).card ∧
    (F.image (fun U => U.erase x)).card = (A ∪ B).card + (C ∪ D).card := by
  have v := axes (F:=F) hxy
  have a : A = lo (lo F x) y := by ext U; exact (p U).1.trans (v U).1.symm
  have b : B = lo (hi F x) y := by ext U; exact (p U).2.1.trans (v U).2.1.symm
  have c : C = hi (lo F x) y := by ext U; exact (p U).2.2.1.trans (v U).2.2.1.symm
  have d : D = hi (hi F x) y := by ext U; exact (p U).2.2.2.trans (v U).2.2.2.symm
  have l : lo (F.image (fun U => U.erase x)) y = A ∪ B := by
    rw [project,a,b]; ext U; simp only [mem_lo,mem_union]; tauto
  have h : hi (F.image (fun U => U.erase x)) y = C ∪ D := by
    rw [project,c,d]; ext U; simp only [mem_hi,mem_union]; tauto
  refine ⟨?_,?_,?_,?_⟩
  · rw [split_count F x,split_count (lo F x) y,split_count (hi F x) y, a,b,c,d]
    omega
  · rw [← high_count,split_count (hi F x) y,b,d]
  · rw [← high_count,h]
  · rw [split_count _ y,l,h]

private theorem common_top (hc : UC F) (p : Cells F x y A B C D) :
    B ∩ C ⊆ D := by
  intro U hu
  obtain ⟨hb,hc'⟩ := mem_inter.mp hu
  obtain ⟨hx,hy,hxU⟩ := (p U).2.1.mp hb
  have hyU := ((p U).2.2.1.mp hc').2.2
  refine (p U).2.2.2.mpr ⟨hx,hy,?_⟩
  have e : insert x U ∪ insert y U = insert x (insert y U) := by
    ext z; simp; tauto
  rw [← e]
  exact hc _ hxU _ hyU

private theorem common_bottom (hc : UC F) (p : Cells F x y A B C D)
    (hu : 0 < (A ∩ B).card) (hv : 0 < (A ∩ C).card) :
    0 < ((A ∩ B) ∩ (A ∩ C)).card := by
  obtain ⟨U,hU⟩ := card_pos.mp hu
  obtain ⟨V,hV⟩ := card_pos.mp hv
  obtain ⟨au,bu⟩ := mem_inter.mp hU
  obtain ⟨av,cv⟩ := mem_inter.mp hV
  obtain ⟨ux,uy,u⟩ := (p U).1.mp au
  obtain ⟨vx,vy,v⟩ := (p V).1.mp av
  have u' := ((p U).2.1.mp bu).2.2
  have v' := ((p V).2.2.1.mp cv).2.2
  have nx : x ∉ U ∪ V := by simp [ux,vx]
  have ny : y ∉ U ∪ V := by simp [uy,vy]
  have a := (p (U ∪ V)).1.mpr ⟨nx,ny,hc _ u _ v⟩
  have b := (p (U ∪ V)).2.1.mpr ⟨nx,ny,by simpa using hc _ u' _ v⟩
  have c := (p (U ∪ V)).2.2.1.mpr ⟨nx,ny,by simpa [union_comm] using hc _ u _ v'⟩
  exact card_pos.mpr ⟨U ∪ V,mem_inter.mpr ⟨mem_inter.mpr ⟨a,b⟩,mem_inter.mpr ⟨a,c⟩⟩⟩

def twoCost (x y : α) (d : Data α) : ℕ :=
  4 + max (2*d {y} x - d ∅ x).natAbs (2*d {x} y - d ∅ y).natAbs +
    2 * ((d ∅ x - d {y} x).natAbs + (d ∅ y - d {x} y).natAbs)

private theorem powerset_singleton (x : α) : ({x} : Finset α).powerset = {∅,{x}} := by
  rw [← insert_empty_eq, powerset_insert]
  simp

private theorem pair_power (x y : α) :
    ({x,y} : Finset α).powerset = {∅,{x},{y},{x,y}} := by
  rw [powerset_insert]
  simp [powerset_singleton]
  ext U
  simp only [mem_insert,mem_singleton]; tauto

private theorem mob_one (x j : α) (d : Data α) : mob d {x} j = d {x} j - d ∅ j := by
  unfold mob
  rw [powerset_singleton]
  simp [sum_insert]
  omega

theorem two_formula (h : x ≠ y) (d : Data α) : price {x,y} d = twoCost x y d := by
  have ps : ({x,y} : Finset α).powerset.erase ∅ = {{x},{y},{x,y}} := by
    rw [pair_power,erase_insert]
    simp
  have aa : ({x,y} : Finset α) \ {x} = {y} := by
    ext z; by_cases e : z=x <;> simp [e,h]
  have bb : ({x,y} : Finset α) \ {y} = {x} := by
    ext z; by_cases e : z=y <;> simp [e,h,h.symm]
  have ex : ({x,y} : Finset α).erase x = {y} := by rwa [← sdiff_singleton_eq_erase]
  have ey : ({x,y} : Finset α).erase y = {x} := by rwa [← sdiff_singleton_eq_erase]
  have hx : ({x} : Finset α) ≠ {x,y} := fun e => h.symm (mem_singleton.mp
    (e.symm ▸ (show y ∈ ({x,y} : Finset α) by simp)))
  have hy : ({y} : Finset α) ≠ {x,y} := fun e => h (mem_singleton.mp
    (e.symm ▸ (show x ∈ ({x,y} : Finset α) by simp)))
  rw [formula,ps,sum_insert (by simp [h,hx]),sum_insert (by simp [hy]),sum_singleton]
  simp only [aa,bb,sdiff_self,sup_singleton,sup_insert,ex,ey,
    card_pair h,mob_one,twoCost]
  simp
  omega

private theorem arithmetic {a b c d u v q i j N : ℕ} {dx dy dx' dy' : ℤ}
    (size : N = a+b+c+d) (hu : u ≤ b) (hv : v ≤ c) (hunion : u+v ≤ a+q)
    (hq : 0 < q) (hi : q ≤ i) (hj : q ≤ j) (hd : q ≤ d)
    (fx : dx = (N : ℤ) - 2*((b : ℤ)+d)) (fy : dy = (N : ℤ) - 2*((c : ℤ)+d))
    (px : dx-dx' = (v : ℤ)-j) (py : dy-dy' = (u : ℤ)-i)
    (gx : dx' < dx) (gy : dy' < dy) :
    4 + max (2*dx'-dx).natAbs (2*dy'-dy).natAbs +
      2 * ((dx-dx').natAbs + (dy-dy').natAbs) ≤ N := by
  have lx : 2 * (dx-dx' + (dy-dy')) + 4 + (2*dx'-dx) ≤ N := by omega
  have rx : 2 * (dx-dx' + (dy-dy')) + 4 - (2*dx'-dx) ≤ N := by omega
  have ly : 2 * (dx-dx' + (dy-dy')) + 4 + (2*dy'-dy) ≤ N := by omega
  have ry : 2 * (dx-dx' + (dy-dy')) + 4 - (2*dy'-dy) ≤ N := by omega
  omega

private theorem unrestricted_pair {G A B C D : Family γ} {i k : γ}
    (hc : UC G) (hne : i ≠ k) (p : Cells G i k A B C D)
    {dx dy dx' dy' : ℤ} (fx : dx = deficit G i) (fy : dy = deficit G k)
    (fx' : dx' = deficit (G.image (fun U => U.erase k)) i)
    (fy' : dy' = deficit (G.image (fun U => U.erase i)) k)
    (gx : dx' < dx) (gy : dy' < dy) :
    4 + max (2*dx'-dx).natAbs (2*dy'-dy).natAbs +
      2 * ((dx-dx').natAbs + (dy-dy').natAbs) ≤ G.card := by
  obtain ⟨size,bx,cy',sx⟩ := counts hne p
  obtain ⟨_,cy,bx',sy⟩ := counts hne.symm (reverse p)
  unfold deficit at fx fy fx' fy'
  rw [bx,Nat.cast_add] at fx
  rw [cy,Nat.cast_add] at fy
  rw [bx',sy] at fx'
  rw [cy',sx] at fy'
  have px : dx - dx' = ((A ∩ C).card : ℤ) - (B ∩ D).card := by
    have := card_union_add_card_inter A C
    have := card_union_add_card_inter B D
    omega
  have py : dy - dy' = ((A ∩ B).card : ℤ) - (C ∩ D).card := by
    have := card_union_add_card_inter A B
    have := card_union_add_card_inter C D
    omega
  let Q := (A ∩ B) ∩ (A ∩ C)
  have hq : 0 < Q.card := common_bottom hc p (by omega) (by omega)
  have qb : Q ⊆ B := fun _ h => (mem_inter.mp (mem_inter.mp h).1).2
  have qc : Q ⊆ C := fun _ h => (mem_inter.mp (mem_inter.mp h).2).2
  have qd : Q ⊆ D := fun _ h => common_top hc p (mem_inter.mpr ⟨qb h,qc h⟩)
  have qi : Q ⊆ C ∩ D := fun _ h => mem_inter.mpr ⟨qc h,qd h⟩
  have qj : Q ⊆ B ∩ D := fun _ h => mem_inter.mpr ⟨qb h,qd h⟩
  have hunion : (A ∩ B).card + (A ∩ C).card ≤ A.card + Q.card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (card_le_card (union_subset inter_subset_left inter_subset_left)) _
  exact arithmetic size (card_le_card inter_subset_right) (card_le_card inter_subset_right) hunion
    hq (card_le_card qi) (card_le_card qj) (card_le_card qd) fx fy px py gx gy

theorem pair_lower {G : Family γ} (e : α ↪ γ) (hxy : x ≠ y) (d : Data α)
    (h : Agrees {x,y} e G d) (hc : UC G)
    (gx : d {y} x < d ∅ x) (gy : d {x} y < d ∅ y) :
    twoCost x y d ≤ G.card := by
  have h₁ := h ∅ (empty_subset _) x (by simp)
  have h₂ := h ∅ (empty_subset _) y (by simp)
  have h₃ := h {y} (by simp) x (by simp [hxy])
  have h₄ := h {x} (by simp) y (by simp [hxy.symm])
  simp only [data,proj,map_empty,sdiff_empty,image_id',map_singleton,sdiff_singleton_eq_erase] at h₁ h₂ h₃ h₄
  have ne := e.injective.ne hxy
  exact unrestricted_pair hc ne (axes ne) h₁.symm h₂.symm h₃.symm h₄.symm gx gy

theorem pair_upper (hxy : x ≠ y) (d : Data α) (par : Parity {x,y} d) :
    ∃ G : Family (α ⊕ ℕ), UC G ∧ marked ℕ {x,y} ⊆ G.biUnion id ∧
      Matches {x,y} d G ∧ G.card = twoCost x y d := by
  obtain ⟨G,hc,hs,_,hm,hsize⟩ := upper _ d par
  exact ⟨G,hc,hs,hm,hsize.trans (two_formula hxy d)⟩

end Frankl.Cost
#print axioms Frankl.Cost.pair_lower
#print axioms Frankl.Cost.pair_upper
