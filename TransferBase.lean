-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Definitions


section

/-!
The unrestricted conjecture reduces to the case with a triple.
Two disjoint copies amplify the deficit of each old coordinate.
Only four exterior fibers differ from the full family of eight traces.
-/

open Finset
namespace Frankl.Reduction

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Independent choices of rows on disjoint ground sets. -/
def box (F : Finset (Finset α)) (G : Finset (Finset β)) :
    Finset (Finset (α ⊕ β)) :=
  (F ×ˢ G).image fun p => p.1.disjSum p.2

private theorem join_rows (A B : Finset α) (S R : Finset β) :
    (A ∪ B).disjSum (S ∪ R) = A.disjSum S ∪ B.disjSum R := by
  ext x
  cases x <;> simp

omit [DecidableEq α] [DecidableEq β] in
private theorem encode_injective :
    Function.Injective (fun p : Finset α × Finset β => p.1.disjSum p.2) := by
  intro p q h
  exact Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2

theorem box_uc {F : Finset (Finset α)} {G : Finset (Finset β)}
    (hf : UC F) (hg : UC G) : UC (box F G) := by
  intro A ha B hb
  obtain ⟨⟨a,s⟩,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨b,t⟩,hq,rfl⟩ := mem_image.mp hb
  obtain ⟨ha',hs'⟩ := mem_product.mp hp
  obtain ⟨hb',ht'⟩ := mem_product.mp hq
  exact mem_image.mpr ⟨(a ∪ b, s ∪ t),
    mem_product.mpr ⟨hf a ha' b hb', hg s hs' t ht'⟩, join_rows a b s t⟩

theorem box_card (F : Finset (Finset α)) (G : Finset (Finset β)) :
    (box F G).card = F.card * G.card := by
  rw [box, card_image_of_injective _ encode_injective, card_product]

theorem box_freq_left (F : Finset (Finset α)) (G : Finset (Finset β)) (x : α) :
    freq (box F G) (.inl x) = freq F x * G.card := by
  unfold freq box
  rw [filter_image, card_image_of_injective _ encode_injective]
  simp only [inl_mem_disjSum]
  rw [filter_product_left (s := F) (t := G) (fun S => x ∈ S), card_product]

theorem box_freq_right (F : Finset (Finset α)) (G : Finset (Finset β)) (x : β) :
    freq (box F G) (.inr x) = F.card * freq G x := by
  unfold freq box
  rw [filter_image, card_image_of_injective _ encode_injective]
  simp only [inr_mem_disjSum]
  rw [filter_product_right (s := F) (t := G) (fun S => x ∈ S), card_product]

#print axioms box_uc
#print axioms box_card
#print axioms box_freq_left
#print axioms box_freq_right

/-- Squaring after adjoining the empty row makes the doubled deficit at
least the old family size, and in particular at least three. -/
theorem amplify (F : Finset (Finset α)) (hc : UC F)
    (hne : ∃ A ∈ F, A.Nonempty) (hbad : ¬ Winner F) :
    let G := insert (∅ : Finset α) F
    let H := box G G
    UC H ∧ (∅ : Finset (α ⊕ α)) ∈ H ∧ (∃ A ∈ H, A.Nonempty) ∧
      H.card = G.card * G.card ∧ 3 ≤ G.card ∧
      ∀ v, 2 * freq H v + G.card ≤ H.card := by
  intro G H
  obtain ⟨A, hA, x, hx⟩ := hne
  have ha : A ∈ G := mem_insert_of_mem hA
  have h0 : (∅ : Finset α) ∈ G := mem_insert_self _ _
  have hcg : UC G := by
    intro P hP Q hQ
    rcases mem_insert.mp hP with rfl | hp
    · simpa only [empty_union] using hQ
    rcases mem_insert.mp hQ with rfl | hq
    · rw [union_empty]
      exact mem_insert_of_mem hp
    exact mem_insert_of_mem (hc P hp Q hq)
  have hrare (v : α) : 2 * freq G v + 1 ≤ G.card := by
    have hgv : freq G v = freq F v := by simp [G, freq, filter_insert]
    have hle : F.card ≤ G.card := card_le_card (subset_insert _ _)
    have hlt : 2 * freq F v < F.card := lt_of_not_ge (fun h => hbad ⟨v,h⟩)
    omega
  have hpos : 0 < freq G x := card_pos.mpr ⟨A, mem_filter.mpr ⟨ha,hx⟩⟩
  have h3 : 3 ≤ G.card := by have := hrare x; omega
  refine ⟨box_uc hcg hcg, ?_, ?_, box_card G G, h3, ?_⟩
  · exact mem_image.mpr ⟨(∅,∅), mem_product.mpr ⟨h0,h0⟩, by simp⟩
  · exact ⟨A.disjSum (∅ : Finset α), mem_image.mpr ⟨(A,∅), mem_product.mpr ⟨ha,h0⟩, rfl⟩,
      .inl x, inl_mem_disjSum.mpr hx⟩
  · intro v
    unfold H
    rw [box_card]
    cases v with
    | inl v =>
      rw [box_freq_left]
      simpa only [Nat.add_mul, one_mul, Nat.mul_assoc] using Nat.mul_le_mul_right G.card (hrare v)
    | inr v =>
      rw [box_freq_right, Nat.mul_comm G.card (freq G v)]
      simpa only [Nat.add_mul, one_mul, Nat.mul_assoc] using Nat.mul_le_mul_right G.card (hrare v)

#print axioms amplify

def Atom (H : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ H ∧ A.Nonempty ∧ ∀ B ∈ H, B ⊆ A → B = ∅ ∨ B = A

/-- At least three rows avoid the two prescribed points. An
inclusion-minimal nonempty one is minimal in the entire family. -/
theorem atom_avoiding (H : Finset (Finset α))
    (hgap : ∀ v, 2 * freq H v + 3 ≤ H.card) (x y : α) :
    ∃ P, Atom H P ∧ x ∉ P ∧ y ∉ P := by
  classical
  have hex : ∃ n : ℕ, ∃ P ∈ H, P.Nonempty ∧ x ∉ P ∧ y ∉ P ∧ P.card = n := by
    by_contra hn
    let X := H.filter fun P => x ∈ P
    let Y := H.filter fun P => y ∈ P
    have hsub : H ⊆ insert ∅ (X ∪ Y) := by
      intro A ha
      by_cases h : A = ∅
      · exact mem_insert.mpr (.inl h)
      by_cases hx : x ∈ A
      · exact mem_insert_of_mem (mem_union_left Y (mem_filter.mpr ⟨ha,hx⟩))
      by_cases hy : y ∈ A
      · exact mem_insert_of_mem (mem_union_right X (mem_filter.mpr ⟨ha,hy⟩))
      exact (hn ⟨A.card,A,ha,ne_empty_iff_nonempty.mp h,hx,hy,rfl⟩).elim
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    have h2 := card_union_le X Y
    have h3 : 2 * X.card + 3 ≤ H.card := hgap x
    have h4 : 2 * Y.card + 3 ≤ H.card := hgap y
    omega
  obtain ⟨P,hP,hne,hx,hy,hc⟩ := Nat.find_spec hex
  refine ⟨P,⟨hP,hne,?_⟩,hx,hy⟩
  intro B hB hs
  by_cases h : B = ∅
  · exact Or.inl h
  have hle : Nat.find hex ≤ B.card :=
    Nat.find_min' hex ⟨B,hB,ne_empty_iff_nonempty.mp h,
      (fun hb => hx (hs hb)),(fun hb => hy (hs hb)),rfl⟩
  exact Or.inr (eq_of_subset_of_card_le hs (hc ▸ hle))

theorem three_atoms (H : Finset (Finset α)) (hne : ∃ A ∈ H, A.Nonempty)
    (hgap : ∀ v, 2 * freq H v + 3 ≤ H.card) :
    ∃ P Q R, Atom H P ∧ Atom H Q ∧ Atom H R ∧ P ≠ Q ∧ P ≠ R ∧ Q ≠ R := by
  obtain ⟨_,_,a,_⟩ := hne
  obtain ⟨P,hP,_⟩ := atom_avoiding H hgap a a
  obtain ⟨p,hp⟩ := hP.2.1
  obtain ⟨Q,hQ,hpQ,_⟩ := atom_avoiding H hgap p p
  obtain ⟨q,hq⟩ := hQ.2.1
  obtain ⟨R,hR,hpR,hqR⟩ := atom_avoiding H hgap p q
  exact ⟨P,Q,R,hP,hQ,hR,fun h => hpQ (h ▸ hp),fun h => hpR (h ▸ hp),
    fun h => hqR (h ▸ hq)⟩

#print axioms atom_avoiding
#print axioms three_atoms

/-- The three new labels are disjoint from all coordinates of the base. -/
inductive Mark where
  | a | b | c
  deriving DecidableEq

open Mark

def triple : Finset Mark := {a,b,c}
def ends : Finset (Finset Mark) := {∅, triple}
def one (i : Mark) : Finset (Finset Mark) := insert {i} ends

private def addBit (i : Mark) (U : Finset (Finset Mark)) : Finset (Finset Mark) :=
  U ∪ U.image (insert i)

def cube : Finset (Finset Mark) := addBit c (addBit b (addBit a {∅}))

private theorem mem_addBit (i : Mark) (U : Finset (Finset Mark)) (S : Finset Mark)
    (h : S.erase i ∈ U) : S ∈ addBit i U := by
  by_cases hi : i ∈ S
  · exact mem_union_right _ (mem_image.mpr ⟨_,h,insert_erase hi⟩)
  · rw [erase_eq_of_notMem hi] at h
    exact mem_union_left _ h

theorem mem_cube (S : Finset Mark) : S ∈ cube := by
  apply mem_addBit
  apply mem_addBit
  apply mem_addBit
  rw [mem_singleton]
  ext i
  cases i <;> simp

/-- These are sizes of the three fixed palettes, with no family search. -/
theorem palette_sizes (i : Mark) :
    triple.card = 3 ∧ ends.card = 2 ∧ (one i).card = 3 ∧ cube.card = 8 ∧
    freq ends i = 1 ∧ freq cube i = 4 ∧
    freq (one a) i + freq (one b) i + freq (one c) i = 4 := by
  cases i <;> decide

private theorem ends_uc : UC ends := by
  intro S hs R hr
  rcases mem_insert.mp hs with rfl | hs
  · simpa only [empty_union] using hr
  rcases mem_insert.mp hr with rfl | hr
  · rw [union_empty]
    exact mem_insert_of_mem hs
  have he : S = R := (mem_singleton.mp hs).trans (mem_singleton.mp hr).symm
  subst R
  rw [union_self]
  exact mem_insert_of_mem hs

private theorem one_uc (i : Mark) : UC (one i) := by
  have hi : i ∈ triple := by cases i <;> simp [triple]
  have hjoin (S : Finset Mark) (hs : S ∈ ends) : {i} ∪ S ∈ one i := by
    rcases mem_insert.mp hs with rfl | hs
    · simp [one]
    · rw [mem_singleton] at hs
      simp [hs, singleton_union, insert_eq_of_mem hi, one, ends]
  intro S hs R hr
  rcases mem_insert.mp hs with rfl | hs <;> rcases mem_insert.mp hr with rfl | hr
  · simp [one]
  · exact hjoin R hr
  · rw [union_comm]
    exact hjoin S hs
  · exact mem_insert_of_mem (ends_uc S hs R hr)

#print axioms mem_cube
#print axioms palette_sizes

/-- The palette is the set of allowable traces at an exterior row. -/
def palette (P Q R A : Finset α) : Finset (Finset Mark) :=
  if A = ∅ then ends else
  if A = P then one a else
  if A = Q then one b else
  if A = R then one c else cube

theorem ends_subset (P Q R A : Finset α) : ends ⊆ palette P Q R A := by
  intro S hs
  unfold palette
  split_ifs
  · exact hs
  · exact mem_insert_of_mem hs
  · exact mem_insert_of_mem hs
  · exact mem_insert_of_mem hs
  · exact mem_cube S

theorem palette_uc (P Q R A : Finset α) : UC (palette P Q R A) := by
  unfold palette
  split_ifs
  · exact ends_uc
  · exact one_uc a
  · exact one_uc b
  · exact one_uc c
  · exact fun S _ V _ => mem_cube (S ∪ V)

theorem palette_mono {H : Finset (Finset α)} {P Q R A B : Finset α}
    (hp : Atom H P) (hq : Atom H Q) (hr : Atom H R)
    (ha : A ∈ H) (hab : A ⊆ B) : palette P Q R A ⊆ palette P Q R B := by
  by_cases he : A = ∅
  · subst A
    rw [show palette P Q R ∅ = ends by simp [palette]]
    exact ends_subset P Q R B
  by_cases h : A = B
  · rw [h]
  have hb : B ≠ ∅ := by
    intro heq
    subst B
    exact he (Subset.antisymm hab (empty_subset _))
  have hn (D : Finset α) (hd : Atom H D) : B ≠ D := by
    rintro rfl
    exact h ((hd.2.2 A ha hab).resolve_left he)
  have ht : palette P Q R B = cube := by
    simp [palette, hb, hn P hp, hn Q hq, hn R hr]
  rw [ht]
  exact fun S _ => mem_cube S

/-- Assemble the rows, keeping the exterior as the left summand. -/
def layers (H : Finset (Finset α)) (C : Finset α → Finset (Finset Mark)) :
    Finset (Finset (α ⊕ Mark)) :=
  H.biUnion fun A => (C A).image (fun S => A.disjSum S)

theorem layers_uc {H : Finset (Finset α)} {P Q R : Finset α}
    (hc : UC H) (hp : Atom H P) (hq : Atom H Q) (hr : Atom H R) :
    UC (layers H (palette P Q R)) := by
  intro X hx Y hy
  obtain ⟨A,ha,hX⟩ := mem_biUnion.mp hx
  obtain ⟨B,hb,hY⟩ := mem_biUnion.mp hy
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hX
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hY
  have hs' := palette_mono hp hq hr ha (subset_union_left (s₂ := B)) hs
  have hv' := palette_mono hp hq hr hb (subset_union_right (s₁ := A)) hv
  exact mem_biUnion.mpr ⟨_, hc A ha B hb, mem_image.mpr
    ⟨S ∪ V, palette_uc P Q R (A ∪ B) S hs' V hv', join_rows A B S V⟩⟩

#print axioms layers_uc

theorem layers_card (H : Finset (Finset α)) (C : Finset α → Finset (Finset Mark)) :
    (layers H C).card = ∑ A ∈ H, (C A).card := by
  unfold layers
  rw [card_biUnion]
  · apply sum_congr rfl
    intro A _
    exact card_image_of_injective _ fun _ _ h => (disjSum_inj.mp h).2
  · intro A _ B _ hab
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨S,_,rfl⟩ := mem_image.mp hx
    obtain ⟨V,_,he⟩ := mem_image.mp hy
    exact hab (disjSum_inj.mp he).1.symm

theorem layers_freq_right (H : Finset (Finset α)) (C : Finset α → Finset (Finset Mark))
    (i : Mark) : freq (layers H C) (.inr i) = ∑ A ∈ H, freq (C A) i := by
  let D := fun A => (C A).filter fun S => i ∈ S
  have he : (layers H C).filter (fun X => Sum.inr i ∈ X) = layers H D := by
    unfold layers D
    simp only [filter_biUnion, filter_image, inr_mem_disjSum]
  unfold freq
  rw [he, layers_card]

theorem layers_freq_left_le (H : Finset (Finset α)) (C : Finset α → Finset (Finset Mark))
    (x : α) : freq (layers H C) (.inl x) ≤ 8 * freq H x := by
  have hsub : layers H C ⊆ box H cube := by
    intro X hX
    obtain ⟨A,hA,hX'⟩ := mem_biUnion.mp hX
    obtain ⟨S,_,rfl⟩ := mem_image.mp hX'
    exact mem_image.mpr ⟨(A,S), mem_product.mpr ⟨hA,mem_cube S⟩, rfl⟩
  have hle : freq (layers H C) (.inl x) ≤ freq (box H cube) (.inl x) :=
    card_le_card (filter_subset_filter _ hsub)
  rw [box_freq_left, (palette_sizes a).2.2.2.1, Nat.mul_comm] at hle
  exact hle

#print axioms layers_card
#print axioms layers_freq_right
#print axioms layers_freq_left_le

/-- Separate exactly the four exceptional fibers in a sum. -/
theorem sum_palette {H : Finset (Finset α)} {P Q R : Finset α}
    (h0 : (∅ : Finset α) ∈ H) (hp : Atom H P) (hq : Atom H Q) (hr : Atom H R)
    (hpq : P ≠ Q) (hpr : P ≠ R) (hqr : Q ≠ R)
    (f : Finset (Finset Mark) → ℕ) :
    (∑ A ∈ H, f (palette P Q R A)) + 4 * f cube =
      H.card * f cube + f ends + f (one a) + f (one b) + f (one c) := by
  let W : Finset (Finset α) := {∅,P,Q,R}
  have hP := ne_empty_iff_nonempty.mpr hp.2.1
  have hQ := ne_empty_iff_nonempty.mpr hq.2.1
  have hR := ne_empty_iff_nonempty.mpr hr.2.1
  have h0w : (∅ : Finset α) ∉ ({P,Q,R} : Finset (Finset α)) := by
    simp [hP.symm, hQ.symm, hR.symm]
  have hpw : P ∉ ({Q,R} : Finset (Finset α)) := by simp [hpq,hpr]
  have hqw : Q ∉ ({R} : Finset (Finset α)) := by simp [hqr]
  have hW : W ⊆ H := by
    intro A h
    simp only [W, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact h0
    · exact hp.1
    · exact hq.1
    · exact hr.1
  have hn : W.card = 4 := by
    unfold W
    rw [card_insert_of_notMem h0w, card_insert_of_notMem hpw, card_insert_of_notMem hqw,
      card_singleton]
  have hrest : (∑ A ∈ H \ W, f (palette P Q R A)) = (H \ W).card * f cube := by
    apply sum_const_nat
    intro A hA
    have ne := (mem_sdiff.mp hA).2
    simp only [W, mem_insert, mem_singleton, not_or] at ne
    simp [palette, ne.1, ne.2.1, ne.2.2.1, ne.2.2.2]
  have hsum : (∑ A ∈ W, f (palette P Q R A)) =
      f ends + (f (one a) + (f (one b) + f (one c))) := by
    unfold W
    rw [sum_insert h0w, sum_insert hpw, sum_insert hqw, sum_singleton]
    simp [palette, hP, hQ, hR, hpq.symm, hpr.symm, hqr.symm]
  have hsize := card_sdiff_add_card_eq_card hW
  rw [hn] at hsize
  rw [← sum_sdiff hW, hrest, hsum, ← hsize, Nat.add_mul]
  omega

#print axioms sum_palette

def newTriple (α : Type) : Finset (α ⊕ Mark) :=
  (∅ : Finset α).disjSum triple

theorem newTriple_card (α : Type) : (newTriple α).card = 3 := by
  simp only [newTriple, card_disjSum, card_empty, zero_add, (palette_sizes a).1]

theorem layers_have_triple (H : Finset (Finset α)) (P Q R : Finset α)
    (h0 : (∅ : Finset α) ∈ H) : newTriple α ∈ layers H (palette P Q R) := by
  exact mem_biUnion.mpr ⟨∅,h0,mem_image.mpr
    ⟨triple,ends_subset P Q R ∅ (by simp [ends]),rfl⟩⟩

theorem residual_closed (H : Finset (Finset α)) (P Q R : Finset α)
    (X : Finset (α ⊕ Mark)) (hx : X ∈ layers H (palette P Q R)) :
    X \ newTriple α ∈ layers H (palette P Q R) := by
  obtain ⟨A,ha,hX⟩ := mem_biUnion.mp hx
  obtain ⟨S,_,rfl⟩ := mem_image.mp hX
  refine mem_biUnion.mpr ⟨A,ha,mem_image.mpr
    ⟨∅,ends_subset P Q R A (by simp [ends]),?_⟩⟩
  ext x
  cases x with
  | inl v => simp [newTriple]
  | inr i => cases i <;> simp [newTriple,triple]

theorem layers_counts {H : Finset (Finset α)} {P Q R : Finset α}
    (h0 : (∅ : Finset α) ∈ H) (hp : Atom H P) (hq : Atom H Q) (hr : Atom H R)
    (hpq : P ≠ Q) (hpr : P ≠ R) (hqr : Q ≠ R) :
    let K := layers H (palette P Q R)
    K.card + 21 = 8 * H.card ∧ ∀ i : Mark, freq K (.inr i) + 11 = 4 * H.card := by
  intro K
  constructor
  · have hs := sum_palette h0 hp hq hr hpq hpr hqr Finset.card
    have hc := (palette_sizes a).2.2.2.1
    have he := (palette_sizes a).2.1
    have ha := (palette_sizes a).2.2.1
    have hb := (palette_sizes b).2.2.1
    have hcc := (palette_sizes c).2.2.1
    rw [hc,he,ha,hb,hcc] at hs
    unfold K
    rw [layers_card]
    omega
  · intro i
    have hs := sum_palette h0 hp hq hr hpq hpr hqr (fun L => freq L i)
    obtain ⟨_,_,_,_,he,hc,ho⟩ := palette_sizes i
    rw [he,hc] at hs
    unfold K
    rw [layers_freq_right]
    omega

#print axioms newTriple_card
#print axioms layers_have_triple
#print axioms residual_closed
#print axioms layers_counts

/-- This conclusion concerns an arbitrary counterexample. There is no
claim that the resulting family minimizes incidences. -/
theorem counterexample_with_triple (F : Finset (Finset α)) (hc : UC F)
    (hne : ∃ A ∈ F, A.Nonempty) (hbad : ¬ Winner F) :
    let n := (insert (∅ : Finset α) F).card
    ∃ K : Finset (Finset ((α ⊕ α) ⊕ Mark)), ∃ T ∈ K,
      T.card = 3 ∧ UC K ∧ ¬ Winner K ∧ K.card + 21 = 8 * (n * n) ∧
      (∀ X ∈ K, X \ T ∈ K) ∧
      (∀ i ∈ T, 2 * freq K i + 1 = K.card) ∧
      ∀ v, v ∉ T → 2 * freq K v + 3 ≤ K.card ∧
        2 * freq K v + 8 * n ≤ K.card + 21 := by
  intro n
  let G := insert (∅ : Finset α) F
  let H := box G G
  obtain ⟨hcH,h0,hH,hN,h3,hdef⟩ := amplify F hc hne hbad
  change H.card = n * n at hN
  change 3 ≤ n at h3
  change ∀ v, 2 * freq H v + n ≤ H.card at hdef
  have hgap (v : α ⊕ α) : 2 * freq H v + 3 ≤ H.card := by
    have := hdef v
    omega
  obtain ⟨P,Q,R,hp,hq,hr,hpq,hpr,hqr⟩ := three_atoms H hH hgap
  let K := layers H (palette P Q R)
  let T := newTriple (α ⊕ α)
  obtain ⟨hsize,hmarks⟩ := layers_counts h0 hp hq hr hpq hpr hqr
  change K.card + 21 = 8 * H.card at hsize
  change ∀ i : Mark, freq K (.inr i) + 11 = 4 * H.card at hmarks
  have hex (i : Mark) : 2 * freq K (.inr i) + 1 = K.card := by
    have := hmarks i
    omega
  have hout (v : α ⊕ α) :
      2 * freq K (.inl v) + 3 ≤ K.card ∧
      2 * freq K (.inl v) + 8 * n ≤ K.card + 21 := by
    have hv : freq K (.inl v) ≤ 8 * freq H v := layers_freq_left_le _ _ _
    have := hdef v
    omega
  have hbadK : ¬ Winner K := by
    rintro ⟨v,hv⟩
    change K.card ≤ 2 * freq K v at hv
    cases v with
    | inl v => have := hout v; omega
    | inr i => have := hex i; omega
  refine ⟨K,T,layers_have_triple H P Q R h0,newTriple_card _,layers_uc hcH hp hq hr,
    hbadK,by rw [hsize,hN],residual_closed H P Q R,?_,?_⟩
  · intro v hv
    cases v with
    | inl v => simp [T,newTriple] at hv
    | inr i => exact hex i
  · intro v hv
    cases v with
    | inl v => exact hout v
    | inr i => cases i <;> simp [T,newTriple,triple] at hv

#print axioms counterexample_with_triple

/-- A restricted triple problem. All exteriors occur without the
triple, the three marked points are exact, and all others have gap ≥ 3. -/
def RestrictedTripleGoal : Prop :=
  ∀ {β : Type} [DecidableEq β] (K : Finset (Finset β)), UC K →
    ∀ T ∈ K, T.card = 3 → (∀ X ∈ K, X \ T ∈ K) →
    (∀ i ∈ T, 2 * freq K i + 1 = K.card) →
    (∀ v, v ∉ T → 2 * freq K v + 3 ≤ K.card) → Winner K

theorem frankl_of_restricted_triple (h : RestrictedTripleGoal) : FranklGoal := by
  intro γ _ F hc hne
  by_contra hbad
  obtain ⟨K,T,hT,ht,hcK,hnK,_,hres,hex,hgap⟩ :=
    counterexample_with_triple F hc hne hbad
  exact hnK (h K hcK T hT ht hres hex (fun v hv => (hgap v hv).1))

theorem restricted_triple_of_triple (h : TripleGoal) : RestrictedTripleGoal := by
  intro γ _ K hc T hT ht _ _ _
  exact h K hc T hT ht

theorem triple_of_frankl (h : FranklGoal) : TripleGoal := by
  intro γ _ F hc T hT ht
  exact h F hc ⟨T,hT,card_pos.mp (by omega)⟩

theorem tripleGoal_iff_franklGoal : TripleGoal ↔ FranklGoal :=
  ⟨fun h => frankl_of_restricted_triple (restricted_triple_of_triple h), triple_of_frankl⟩

theorem restrictedTripleGoal_iff_franklGoal : RestrictedTripleGoal ↔ FranklGoal :=
  ⟨frankl_of_restricted_triple, fun h => restricted_triple_of_triple (triple_of_frankl h)⟩

#print axioms frankl_of_restricted_triple
#print axioms restricted_triple_of_triple
#print axioms triple_of_frankl
#print axioms tripleGoal_iff_franklGoal
#print axioms restrictedTripleGoal_iff_franklGoal

end Frankl.Reduction

end

/-!
A general form of the construction. Start with a union-closed family W and
a distinguished finite set T. Assign each of its nonempty exterior sets
to its own minimal exterior row of an amplified hypothetical counterexample.
Full trace families at the other rows add zero net deficit on T.
-/

open Finset
namespace Frankl.Reduction

variable {α β ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

theorem box_atom_left {H : Finset (Finset α)} {P : Finset α}
    (h0 : (∅ : Finset α) ∈ H) (hp : Atom H P) :
    Atom (box H H) (P.disjSum (∅ : Finset α)) := by
  obtain ⟨x,hx⟩ := hp.2.1
  refine ⟨mem_image.mpr ⟨(P,∅),mem_product.mpr ⟨hp.1,h0⟩,rfl⟩,
    ⟨.inl x,inl_mem_disjSum.mpr hx⟩,?_⟩
  intro X hx hsub
  obtain ⟨⟨A,B⟩,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have hAP : A ⊆ P := fun t h => inl_mem_disjSum.mp (hsub (inl_mem_disjSum.mpr h))
  have hB : B = ∅ := Subset.antisymm
    (fun t h => inr_mem_disjSum.mp (hsub (inr_mem_disjSum.mpr h))) (empty_subset _)
  rcases hp.2.2 A ha hAP with rfl | rfl <;> simp [hB]

theorem box_atom_right {H : Finset (Finset α)} {P : Finset α}
    (h0 : (∅ : Finset α) ∈ H) (hp : Atom H P) :
    Atom (box H H) ((∅ : Finset α).disjSum P) := by
  obtain ⟨x,hx⟩ := hp.2.1
  refine ⟨mem_image.mpr ⟨(∅,P),mem_product.mpr ⟨h0,hp.1⟩,rfl⟩,
    ⟨.inr x,inr_mem_disjSum.mpr hx⟩,?_⟩
  intro X hx hsub
  obtain ⟨⟨A,B⟩,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have hBP : B ⊆ P := fun t h => inr_mem_disjSum.mp (hsub (inr_mem_disjSum.mpr h))
  have hA : A = ∅ := Subset.antisymm
    (fun t h => inl_mem_disjSum.mp (hsub (inl_mem_disjSum.mpr h))) (empty_subset _)
  rcases hp.2.2 B hb hBP with rfl | rfl <;> simp [hA]

#print axioms box_atom_left
#print axioms box_atom_right

/-- Reserve one different minimal nonempty row for each of finitely
many labels, with sufficient frequency deficit for all the replacements. -/
theorem labelled_atoms (F : Finset (Finset α)) (hc : UC F)
    (hne : ∃ A ∈ F, A.Nonempty) (hbad : ¬ Winner F) (I : Finset ι) :
    ∃ (γ : Type) (_ : DecidableEq γ) (H : Finset (Finset γ)) (g : ι → Finset γ),
      UC H ∧ (∅ : Finset γ) ∈ H ∧ (∃ A ∈ H, A.Nonempty) ∧
      (∀ v, 2 * freq H v + (I.card + 3) ≤ H.card) ∧
      (∀ i ∈ I, Atom H (g i)) ∧ Set.InjOn g ↑I := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨hu,h0,hH,_,h3,hgap⟩ := amplify F hc hne hbad
    refine ⟨α ⊕ α,inferInstance,_,fun _ => ∅,hu,h0,hH,?_,by simp,?_⟩
    · intro v
      exact (Nat.add_le_add_left (show (∅ : Finset ι).card + 3 ≤ _ by simpa using h3) _).trans
        (hgap v)
    · intro i hi
      exact (notMem_empty i hi).elim
  | @insert i I hi ih =>
    obtain ⟨γ,inst,H,g,hcH,h0,hneH,hgap,hg,hginj⟩ := ih
    obtain ⟨A,hA,x,hx⟩ := hneH
    have h3 (v : γ) : 2 * freq H v + 3 ≤ H.card := by
      have := hgap v
      omega
    obtain ⟨P,hP,_⟩ := atom_avoiding H h3 x x
    let j : ι → Finset (γ ⊕ γ) := fun a =>
      if a = i then (∅ : Finset γ).disjSum P else (g a).disjSum (∅ : Finset γ)
    have hA' := box_atom_right h0 hP
    refine ⟨γ ⊕ γ,inferInstance,box H H,j,box_uc hcH hcH,?_,⟨_,hA'.1,hA'.2.1⟩,?_,?_,?_⟩
    · exact mem_image.mpr ⟨(∅,∅),mem_product.mpr ⟨h0,h0⟩,by simp⟩
    · have hsize : 2 ≤ H.card := by have := h3 x; omega
      have hinc : I.card + 1 + 3 ≤ (I.card + 3) * H.card := by
        have h := Nat.mul_le_mul_left (I.card + 3) hsize
        omega
      have hmul (v : γ) :
          2 * (freq H v * H.card) + (I.card + 1 + 3) ≤ H.card * H.card := by
        have h := Nat.mul_le_mul_right H.card (hgap v)
        rw [Nat.add_mul, Nat.mul_assoc] at h
        omega
      intro v
      rw [box_card,card_insert_of_notMem hi]
      cases v with
      | inl v => rw [box_freq_left]; exact hmul v
      | inr v => rw [box_freq_right,Nat.mul_comm H.card (freq H v)]; exact hmul v
    · intro a ha
      by_cases h : a = i
      · simpa only [j,ite_eq_left h] using hA'
      · simpa only [j,ite_eq_right h] using
          box_atom_left h0 (hg a ((mem_insert.mp ha).resolve_left h))
    · intro a ha b hb heq
      have hpne : P ≠ ∅ := ne_empty_iff_nonempty.mpr hP.2.1
      by_cases hai : a = i <;> by_cases hbi : b = i
      · exact hai.trans hbi.symm
      · simp only [j,ite_eq_left hai,ite_eq_right hbi,disjSum_inj] at heq
        exact (hpne heq.2).elim
      · simp only [j,ite_eq_right hai,ite_eq_left hbi,disjSum_inj] at heq
        exact (hpne heq.2.symm).elim
      · simp only [j,ite_eq_right hai,ite_eq_right hbi,disjSum_inj] at heq
        exact hginj ((mem_insert.mp ha).resolve_left hai) ((mem_insert.mp hb).resolve_left hbi)
          heq.1

#print axioms labelled_atoms

/-- Use only the Finset imports available in the shared environment. -/
theorem finite_cube (T : Finset α) :
    ∃ C : Finset (Finset α), ∀ S, S ∈ C ↔ S ⊆ T := by
  induction T using Finset.induction_on with
  | empty => exact ⟨{∅},by simp⟩
  | @insert x T hx ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C ∪ C.image (insert x),?_⟩
    intro S
    constructor
    · intro h
      rcases mem_union.mp h with hs | hs
      · exact ((hC S).mp hs).trans (subset_insert _ _)
      obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
      exact insert_subset_insert x ((hC R).mp hr)
    · intro hs
      by_cases h : x ∈ S
      · have he : S.erase x ⊆ T := by
          intro y hy
          obtain ⟨hne,hyS⟩ := mem_erase.mp hy
          exact (mem_insert.mp (hs hyS)).resolve_left hne
        exact mem_union_right _ (mem_image.mpr ⟨_,(hC _).mpr he,insert_erase h⟩)
      · exact mem_union_left _ ((hC S).mpr ((subset_insert_iff_of_notMem h).mp hs))

theorem balanced_cube (T : Finset α) (C : Finset (Finset α))
    (hC : ∀ S, S ∈ C ↔ S ⊆ T) (x : α) (hx : x ∈ T) :
    2 * freq C x = C.card := by
  let L := C.filter fun S => x ∈ S
  let R := C.filter fun S => x ∉ S
  have hel : L.card ≤ R.card := by
    apply card_le_card_of_injOn (fun S => S.erase x)
    · intro S hs
      exact mem_filter.mpr ⟨(hC _).mpr ((erase_subset x S).trans
        ((hC _).mp (mem_filter.mp hs).1)), notMem_erase _ _⟩
    · intro S hs A ha he
      simpa only [insert_erase (mem_filter.mp hs).2,insert_erase (mem_filter.mp ha).2] using
        congrArg (insert x) he
  have her : R.card ≤ L.card := by
    apply card_le_card_of_injOn (insert x)
    · intro S hs
      exact mem_filter.mpr ⟨(hC _).mpr (insert_subset hx ((hC _).mp (mem_filter.mp hs).1)),
        mem_insert_self _ _⟩
    · intro S hs A ha he
      simpa only [erase_insert (mem_filter.mp hs).2,erase_insert (mem_filter.mp ha).2] using
        congrArg (fun S : Finset α => S.erase x) he
  have := card_filter_add_card_filter_not (s := C) (fun S => x ∈ S)
  change L.card + R.card = C.card at this
  change 2 * L.card = C.card
  omega

#print axioms finite_cube
#print axioms balanced_cube

/-- Exterior labels to be retained. The bottom is reserved even if
the given family has no member inside T. -/
def labels (W : Finset (Finset α)) (T : Finset α) :=
  insert (∅ : Finset α) (W.image fun A => A \ T)

structure Frame (I : Finset (Finset α)) (H : Finset (Finset β))
    (g : Finset α → Finset β) : Prop where
  closed : UC H
  bottom : (∅ : Finset β) ∈ H
  zero : g ∅ = ∅
  atoms : ∀ X ∈ I, X ≠ ∅ → Atom H (g X)
  inj : Set.InjOn g ↑I

theorem frame_with_slack {γ : Type} [DecidableEq γ]
    (F : Finset (Finset γ)) (hc : UC F) (hne : ∃ A ∈ F, A.Nonempty)
    (hbad : ¬ Winner F) (I : Finset (Finset α)) (k : ℕ) :
    ∃ (δ : Type) (_ : DecidableEq δ) (H : Finset (Finset δ)) (g : Finset α → Finset δ),
      Frame I H g ∧ (∃ A ∈ H, A.Nonempty) ∧
      ∀ v, 2 * freq H v + (I.card + k + 3) ≤ H.card := by
  obtain ⟨δ,inst,H,h,hcH,h0,hH,hgap,ha,hi⟩ :=
    labelled_atoms F hc hne hbad (I.disjSum (range k))
  let g := fun X : Finset α => if X = ∅ then (∅ : Finset δ) else h (.inl X)
  have he (X : Finset α) (hx : X ∈ I) : Atom H (h (.inl X)) :=
    ha _ (inl_mem_disjSum.mpr hx)
  have hm (X : Finset α) (hx : X ∈ I) (hn : X ≠ ∅) : Atom H (g X) := by
    simpa only [g,ite_eq_right hn] using he X hx
  refine ⟨δ,inst,H,g,⟨hcH,h0,by simp [g],hm,?_⟩,hH,?_⟩
  · intro X hx Y hy hxy
    by_cases hX : X = ∅
    · by_cases hY : Y = ∅
      · exact hX.trans hY.symm
      · have : g Y ≠ ∅ := ne_empty_iff_nonempty.mpr (hm Y hy hY).2.1
        exact (this (hxy.symm.trans (by simp [g,hX]))).elim
    by_cases hY : Y = ∅
    · have : g X ≠ ∅ := ne_empty_iff_nonempty.mpr (hm X hx hX).2.1
      exact (this (hxy.trans (by simp [g,hY]))).elim
    simp only [g,ite_eq_right hX,ite_eq_right hY] at hxy
    exact Sum.inl.inj (hi (inl_mem_disjSum.mpr hx) (inl_mem_disjSum.mpr hy) hxy)
  · simpa only [card_disjSum,card_range] using hgap

#print axioms frame_with_slack

def relabel (T : Finset α) (g : Finset α → Finset β) (A : Finset α) : Finset (α ⊕ β) :=
  (A ∩ T).disjSum (g (A \ T))

def spare (I : Finset (Finset α)) (H : Finset (Finset β))
    (g : Finset α → Finset β) := H \ I.image g

def extend (W : Finset (Finset α)) (T : Finset α) (H : Finset (Finset β))
    (g : Finset α → Finset β) (C : Finset (Finset α)) :=
  W.image (relabel T g) ∪ box C (spare (labels W T) H g)

section
variable {I : Finset (Finset α)} {H : Finset (Finset β)} {g : Finset α → Finset β}

theorem Frame.mem (hf : Frame I H g) {X : Finset α} (hx : X ∈ I) : g X ∈ H := by
  by_cases he : X = ∅
  · rw [he,hf.zero]
    exact hf.bottom
  · exact (hf.atoms X hx he).1

theorem Frame.lower (hf : Frame I H g) (h0 : (∅ : Finset α) ∈ I)
    {Y : Finset β} (hy : Y ∈ I.image g) {B : Finset β} (hb : B ∈ H) (hby : B ⊆ Y) :
    B ∈ I.image g ∧ (B = ∅ ∨ B = Y) := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
  have hd : B = ∅ ∨ B = g X := by
    by_cases h : X = ∅
    · rw [h,hf.zero] at hby
      exact Or.inl (Subset.antisymm hby (empty_subset _))
    exact (hf.atoms X hx h).2.2 B hb hby
  refine ⟨?_,hd⟩
  rcases hd with h | h
  · exact mem_image.mpr ⟨∅,h0,hf.zero.trans h.symm⟩
  · exact mem_image.mpr ⟨X,hx,h.symm⟩

theorem Frame.preserve_special_join (hf : Frame I H g) (h0 : (∅ : Finset α) ∈ I)
    {X Y : Finset α} (hx : X ∈ I) (hy : Y ∈ I) (hu : g X ∪ g Y ∈ I.image g) :
    g (X ∪ Y) = g X ∪ g Y := by
  rcases (hf.lower h0 hu (hf.mem hx) subset_union_left).2 with hx0 | hx'
  · have h : X = ∅ := hf.inj hx h0 (hx0.trans hf.zero.symm)
    simp [h,hf.zero]
  rcases (hf.lower h0 hu (hf.mem hy) subset_union_right).2 with hy0 | hy'
  · have h : Y = ∅ := hf.inj hy h0 (hy0.trans hf.zero.symm)
    simp [h,hf.zero]
  have h : X = Y := hf.inj hx hy (hx'.trans hy'.symm)
  simp [h]

end

#print axioms Frame.preserve_special_join

section
variable {W : Finset (Finset α)} {T : Finset α} {H : Finset (Finset β)}
  {g : Finset α → Finset β} {C : Finset (Finset α)}

private theorem ext_label {A : Finset α} (ha : A ∈ W) : A \ T ∈ labels W T :=
  mem_insert_of_mem (mem_image_of_mem _ ha)

theorem mem_extension (hf : Frame (labels W T) H g)
    (hC : ∀ S, S ∈ C ↔ S ⊆ T) (X : Finset (α ⊕ β)) :
    X ∈ extend W T H g C ↔
      ∃ S ⊆ T, ∃ B ∈ H, S.disjSum B = X ∧
        (B ∈ (labels W T).image g → ∃ A ∈ W, A ∩ T = S ∧ g (A \ T) = B) := by
  constructor
  · intro h
    rcases mem_union.mp h with hw | hh
    · obtain ⟨A,ha,rfl⟩ := mem_image.mp hw
      exact ⟨_,inter_subset_right,_,hf.mem (ext_label ha),rfl,fun _ => ⟨A,ha,rfl,rfl⟩⟩
    · obtain ⟨⟨S,B⟩,hp,rfl⟩ := mem_image.mp hh
      obtain ⟨hs,hb⟩ := mem_product.mp hp
      exact ⟨S,(hC S).mp hs,B,(mem_sdiff.mp hb).1,rfl,fun h => ((mem_sdiff.mp hb).2 h).elim⟩
  · rintro ⟨S,hs,B,hb,rfl,hsp⟩
    by_cases h : B ∈ (labels W T).image g
    · obtain ⟨A,ha,rfl,rfl⟩ := hsp h
      exact mem_union_left _ (mem_image_of_mem _ ha)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(S,B),mem_product.mpr ⟨(hC S).mpr hs,mem_sdiff.mpr ⟨hb,h⟩⟩,rfl⟩)

theorem extension_uc (hw : UC W) (hf : Frame (labels W T) H g)
    (hC : ∀ S, S ∈ C ↔ S ⊆ T) : UC (extend W T H g C) := by
  intro X hx Y hy
  obtain ⟨S,hs,B,hb,rfl,hsp⟩ := (mem_extension hf hC X).mp hx
  obtain ⟨R,hr,D,hd,rfl,hrp⟩ := (mem_extension hf hC Y).mp hy
  refine (mem_extension hf hC _).mpr ⟨S ∪ R,union_subset hs hr, B ∪ D,
    hf.closed _ hb _ hd,join_rows S R B D,?_⟩
  intro hbd
  have h0 : (∅ : Finset α) ∈ labels W T := mem_insert_self _ _
  obtain ⟨A,ha,rfl,rfl⟩ := hsp (hf.lower h0 hbd hb subset_union_left).1
  obtain ⟨P,hp,rfl,rfl⟩ := hrp (hf.lower h0 hbd hd subset_union_right).1
  exact ⟨A ∪ P, hw _ ha _ hp,union_inter_distrib_right ..,
    by rw [union_sdiff_distrib]; exact hf.preserve_special_join h0 (ext_label ha) (ext_label hp) hbd⟩

#print axioms mem_extension
#print axioms extension_uc

private theorem relabel_inj (hf : Frame (labels W T) H g) :
    Set.InjOn (relabel T g) ↑W := by
  intro A ha P hp h
  obtain ⟨hl,hr⟩ := disjSum_inj.mp h
  have he := hf.inj (ext_label ha) (ext_label hp) hr
  change A \ T = P \ T at he
  calc
    A = A \ T ∪ A ∩ T := (sdiff_union_inter ..).symm
    _ = P \ T ∪ P ∩ T := by rw [he, hl]
    _ = P := sdiff_union_inter ..

private theorem outside_separation :
    Disjoint (W.image (relabel T g)) (box C (spare (labels W T) H g)) := by
  apply disjoint_left.mpr
  intro S hs hs'
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨⟨R,B⟩,hp,he⟩ := mem_image.mp hs'
  have hb : B ∈ spare (labels W T) H g := (mem_product.mp hp).2
  exact (mem_sdiff.mp hb).2 (mem_image.mpr ⟨A \ T,ext_label ha,(disjSum_inj.mp he).2.symm⟩)

theorem extension_card (hf : Frame (labels W T) H g) :
    (extend W T H g C).card = W.card + C.card * (spare (labels W T) H g).card := by
  rw [extend,card_union_of_disjoint outside_separation,card_image_of_injOn (relabel_inj hf),
    box_card]

theorem extension_local_frequency (hf : Frame (labels W T) H g) (x : α) (hx : x ∈ T) :
    freq (extend W T H g C) (.inl x) =
      freq W x + freq C x * (spare (labels W T) H g).card := by
  let L := W.image (relabel T g)
  let R := box C (spare (labels W T) H g)
  have hdis : Disjoint L R := outside_separation
  have hdis' : Disjoint (L.filter fun A => Sum.inl x ∈ A)
      (R.filter fun A => Sum.inl x ∈ A) := by
    exact disjoint_left.mpr fun _ h h' =>
      disjoint_left.mp hdis (mem_filter.mp h).1 (mem_filter.mp h').1
  have hl : freq L (.inl x) = freq W x := by
    unfold freq L
    rw [filter_image, card_image_of_injOn ((relabel_inj hf).mono
      (show ↑(W.filter (fun S => Sum.inl x ∈ relabel T g S)) ⊆ (↑W : Set (Finset α))
        from fun _ h => (mem_filter.mp h).1))]
    simp only [relabel,inl_mem_disjSum,mem_inter,hx,and_true]
  have hr : freq R (.inl x) = freq C x * (spare (labels W T) H g).card := box_freq_left .. 
  change ((L ∪ R).filter _).card = _
  rw [filter_union,card_union_of_disjoint hdis']
  exact congrArg₂ Nat.add hl hr

#print axioms extension_card
#print axioms extension_local_frequency

theorem extension_local_balance (hf : Frame (labels W T) H g)
    (hC : ∀ S, S ∈ C ↔ S ⊆ T) (x : α) (hx : x ∈ T) :
    (extend W T H g C).card + 2 * freq W x =
      W.card + 2 * freq (extend W T H g C) (.inl x) := by
  rw [extension_card hf, extension_local_frequency hf x hx, ← balanced_cube T C hC x hx,
    Nat.mul_add, Nat.mul_assoc]
  omega

/-- The subfamily supported on T is preserved exactly, including whether
the empty row is present. -/
theorem extension_local_rows (hf : Frame (labels W T) H g) (A : Finset α) (ha : A ⊆ T) :
    A.disjSum (∅ : Finset β) ∈ extend W T H g C ↔ A ∈ W := by
  have h0 : (∅ : Finset α) ∈ labels W T := mem_insert_self _ _
  constructor
  · intro hm
    rcases mem_union.mp hm with hs | hs
    · obtain ⟨B,hb,he⟩ := mem_image.mp hs
      obtain ⟨hl,hr⟩ := disjSum_inj.mp he
      have hb0 : B \ T = ∅ := hf.inj (ext_label hb) h0 (hr.trans hf.zero.symm)
      have hr' := sdiff_union_inter B T
      rw [hb0,empty_union,hl] at hr'
      exact hr'.symm ▸ hb
    · obtain ⟨⟨P,Q⟩,hp,he⟩ := mem_image.mp hs
      have hq : Q ∈ spare (labels W T) H g := (mem_product.mp hp).2
      exact ((mem_sdiff.mp hq).2
        (mem_image.mpr ⟨∅,h0,hf.zero.trans (disjSum_inj.mp he).2.symm⟩)).elim
  · intro hm
    have he : A \ T = ∅ := sdiff_eq_empty_iff_subset.mpr ha
    exact mem_union_left _ (mem_image.mpr ⟨A,hm,
      disjSum_inj.mpr ⟨inter_eq_left.mpr ha,by rw [he,hf.zero]⟩⟩)

theorem extension_subset (hf : Frame (labels W T) H g)
    (hC : ∀ S, S ∈ C ↔ S ⊆ T) : extend W T H g C ⊆ box C H := by
  intro X hx
  obtain ⟨S,hs,B,hb,rfl,_⟩ := (mem_extension hf hC X).mp hx
  exact mem_image.mpr ⟨(S,B),mem_product.mpr ⟨(hC S).mpr hs,hb⟩,rfl⟩

#print axioms extension_local_balance
#print axioms extension_local_rows
#print axioms extension_subset

theorem extension_exterior_gap (hf : Frame (labels W T) H g)
    (hC : ∀ S, S ∈ C ↔ S ⊆ T) (k : ℕ)
    (hgap : ∀ v, 2 * freq H v + ((labels W T).card + k + 3) ≤ H.card) (v : β) :
    2 * freq (extend W T H g C) (.inr v) + (k + 3) + W.card ≤ (extend W T H g C).card := by
  let I := labels W T
  have hsub : I.image g ⊆ H := image_subset_iff.mpr (fun _ hx => hf.mem hx)
  have hc : (spare I H g).card + I.card = H.card := by
    have := card_sdiff_add_card_eq_card hsub
    rw [card_image_of_injOn hf.inj] at this
    exact this
  have hv : 2 * freq H v + (k + 3) ≤ (spare I H g).card := by
    have hh : 2 * freq H v + (I.card + k + 3) ≤ H.card := hgap v
    omega
  have hpos : 1 ≤ C.card := card_pos.mpr ⟨∅,(hC _).mpr (empty_subset _)⟩
  have hmul := Nat.mul_le_mul_left C.card hv
  rw [Nat.mul_add,Nat.mul_left_comm C.card 2] at hmul
  have hslack : k + 3 ≤ C.card * (k + 3) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (k + 3) hpos
  have hle : freq (extend W T H g C) (.inr v) ≤ freq (box C H) (.inr v) :=
    card_le_card (filter_subset_filter _ (extension_subset hf hC))
  rw [box_freq_right] at hle
  rw [extension_card hf]
  change 2 * freq (extend W T H g C) (.inr v) + (k + 3) + W.card ≤
    W.card + C.card * (spare I H g).card
  omega

theorem unused_local_frequency (hf : Frame (labels W T) H g)
    (hC : ∀ S, S ∈ C ↔ S ⊆ T) (x : α) (hx : x ∉ T) :
    freq (extend W T H g C) (.inl x) = 0 := by
  unfold freq
  rw [filter_false_of_mem]
  · exact card_empty
  · intro X hX
    obtain ⟨S,hs,B,hb,rfl,_⟩ := (mem_extension hf hC X).mp hX
    exact fun h => hx (hs (inl_mem_disjSum.mp h))

#print axioms extension_exterior_gap
#print axioms unused_local_frequency
end

/-- Conditional on the failure of FranklGoal, every finite union-closed
witness of scarcity on T can be replaced by a global counterexample with
the same rows supported on T and exactly the same deficits there.
The new coordinates may be required to have arbitrarily large deficits. -/
theorem realize_local_obstruction (hfail : ¬ FranklGoal)
    (W : Finset (Finset α)) (T : Finset α) (hw : UC W)
    (hscarce : ∀ t ∈ T, 2 * freq W t < W.card) (k : ℕ) :
    ∃ (δ : Type) (_ : DecidableEq δ) (K : Finset (Finset (α ⊕ δ))),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      (∀ A ⊆ T, A.disjSum (∅ : Finset δ) ∈ K ↔ A ∈ W) ∧
      (∀ x ∈ T, K.card + 2 * freq W x = W.card + 2 * freq K (.inl x)) ∧
      (∀ x, x ∉ T → freq K (.inl x) = 0) ∧
      (∀ y : δ, 2 * freq K (.inr y) + (k + 3) + W.card ≤ K.card) ∧
      k + 3 + W.card ≤ K.card := by
  classical
  unfold FranklGoal at hfail
  push Not at hfail
  obtain ⟨γ,inst,F,hc,hne,hbad⟩ := hfail
  obtain ⟨δ,inst',H,g,hf,hH,hgap⟩ :=
    frame_with_slack F hc hne hbad (labels W T) k
  obtain ⟨C,hC⟩ := finite_cube T
  let K := extend W T H g C
  have hext := extension_exterior_gap hf hC k hgap
  obtain ⟨_,_,v,_⟩ := hH
  have hsize : k + 3 + W.card ≤ K.card := by
    have := hext v
    unfold K
    omega
  have hnK : ∃ A ∈ K, A.Nonempty := by
    by_contra hn
    have hs : K ⊆ {∅} := by
      intro A ha
      apply mem_singleton.mpr
      by_contra h
      exact hn ⟨A,ha,ne_empty_iff_nonempty.mp h⟩
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  refine ⟨δ,inst',K,extension_uc hw hf hC,hnK,?_,extension_local_rows hf,
    extension_local_balance hf hC,unused_local_frequency hf hC,hext,hsize⟩
  rintro ⟨z,hz⟩
  change K.card ≤ 2 * freq K z at hz
  cases z with
  | inl x =>
    by_cases hx : x ∈ T
    · have hbal : K.card + 2 * freq W x = W.card + 2 * freq K (.inl x) :=
        extension_local_balance hf hC x hx
      have := hscarce x hx
      omega
    · have h0 : freq K (.inl x) = 0 := unused_local_frequency hf hC x hx
      omega
  | inr y =>
    have : 2 * freq K (.inr y) + (k + 3) + W.card ≤ K.card := hext y
    omega

#print axioms realize_local_obstruction

end Frankl.Reduction


open Finset
namespace Frankl.Reduction

variable {α : Type} [DecidableEq α]

/-- Every nontrivial union-closed extension of a copy of L has a winner. -/
def ForcesWinner (L : Finset (Finset α)) : Prop :=
  ∀ {β : Type} [DecidableEq β] (e : α → β), Function.Injective e →
    ∀ W : Finset (Finset β), UC W → (∃ B ∈ W, B.Nonempty) →
      (∀ A ∈ L, A.image e ∈ W) → Winner W

/-- Frankl-completeness. The witness comes from the embedded support. -/
def ForcesSupportWinner (L : Finset (Finset α)) : Prop :=
  ∀ {β : Type} [DecidableEq β] (e : α → β), Function.Injective e →
    ∀ W : Finset (Finset β), UC W → (∃ B ∈ W, B.Nonempty) →
      (∀ A ∈ L, A.image e ∈ W) → ∃ t ∈ L.biUnion id, Abundant W (e t)

/-- The only two ways a fixed pattern can guarantee an unrestricted
winner are a witness on its support or the full conjecture. -/
theorem forcing_dichotomy (L : Finset (Finset α)) :
    ForcesWinner L ↔ ForcesSupportWinner L ∨ FranklGoal := by
  constructor
  · intro hg
    by_cases h : FranklGoal
    · exact Or.inr h
    left
    intro β _ e he W hw hne hL
    by_contra hn
    let T := (L.biUnion id).image e
    have hs (x : β) (hx : x ∈ T) : 2 * freq W x < W.card := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact lt_of_not_ge (fun h => hn ⟨t,ht,h⟩)
    obtain ⟨δ,inst,K,hK,hnK,hbad,hrow,_⟩ := realize_local_obstruction h W T hw hs 0
    let f : α → β ⊕ δ := fun x => Sum.inl (e x)
    have hfinj : Function.Injective f := fun _ _ heq => he (Sum.inl.inj heq)
    apply hbad
    apply hg f hfinj K hK hnK
    intro A ha
    have hsub : A.image e ⊆ T := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem e (mem_biUnion.mpr ⟨A,ha,hx⟩)
    have hmem := (hrow (A.image e) hsub).mpr (hL A ha)
    rw [disjSum_empty,map_eq_image,image_image] at hmem
    exact hmem
  · rintro (hl | hg) β _ e he W hw hne hL
    · obtain ⟨t,_,ht⟩ := hl e he W hw hne hL
      exact ⟨e t,ht⟩
    · exact hg W hw hne

theorem nonFC_restriction_iff_franklGoal (L : Finset (Finset α))
    (h : ¬ ForcesSupportWinner L) : ForcesWinner L ↔ FranklGoal := by
  rw [forcing_dichotomy,or_iff_right h]

#print axioms forcing_dichotomy
#print axioms nonFC_restriction_iff_franklGoal

end Frankl.Reduction



#print axioms Frankl.Reduction.tripleGoal_iff_franklGoal
#check Frankl.Reduction.tripleGoal_iff_franklGoal

#print axioms Frankl.Reduction.restrictedTripleGoal_iff_franklGoal
#check Frankl.Reduction.restrictedTripleGoal_iff_franklGoal

#print axioms Frankl.Reduction.forcing_dichotomy
#check Frankl.Reduction.forcing_dichotomy

#print axioms Frankl.Reduction.nonFC_restriction_iff_franklGoal
#check Frankl.Reduction.nonFC_restriction_iff_franklGoal

#print axioms Frankl.Reduction.realize_local_obstruction
#check Frankl.Reduction.realize_local_obstruction
