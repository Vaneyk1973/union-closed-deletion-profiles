-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Definitions
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LayerAudit

theorem restricted_lower {α : Type} [DecidableEq α] {γ : Type} [DecidableEq γ]
    (T : Finset α) (d : Finset α → α → ℤ) (e : α ↪ γ) (F : Finset (Finset γ))
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F))
    (sm : (∃ E : Finset γ, Disjoint E (T.map e) ∧ (∀ U ⊆ T.map e, U ∪ E ∈ F) ∧
        ∀ D : Finset γ, D ≠ E → (F.filter (fun A => A \ T.map e = D)).card ≤ 2))
    (h : (∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := F.image (fun A => A \ S.map e)
        (P.card : ℤ) - 2 * ((P.filter (fun A => e j ∈ A)).card : ℤ) = d S j)) :
    2 ^ T.card + T.sup (fun j => (2 * d (T.erase j) j - d ∅ j).natAbs)
      + 2 * ∑ R ∈ (T.powerset.erase ∅).erase T, (T \ R).sup
        (fun j => (∑ U ∈ R.powerset, (-1 : ℤ) ^ (R.card - U.card) * d U j).natAbs) ≤ F.card := by
  sorry

theorem restricted_attained {α : Type} [DecidableEq α] (T : Finset α) (d : Finset α → α → ℤ)
    (par : ∀ S ⊆ T, ∀ i ∈ T \ S, ∀ j ∈ T \ S, d S i % 2 = d S j % 2) :
    ∃ F : Finset (Finset (α ⊕ ℕ)), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
      T.map Function.Embedding.inl ⊆ F.biUnion id ∧
      (∃ E : Finset (α ⊕ ℕ), Disjoint E (T.map Function.Embedding.inl) ∧ (∀ U ⊆ T.map Function.Embedding.inl, U ∪ E ∈ F) ∧
        ∀ D : Finset (α ⊕ ℕ), D ≠ E → (F.filter (fun A => A \ T.map Function.Embedding.inl = D)).card ≤ 2) ∧
      (∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := F.image (fun A => A \ S.map Function.Embedding.inl)
        (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl j ∈ A)).card : ℤ) = d S j) ∧
      F.card = 2 ^ T.card + T.sup (fun j => (2 * d (T.erase j) j - d ∅ j).natAbs)
      + 2 * ∑ R ∈ (T.powerset.erase ∅).erase T, (T \ R).sup
        (fun j => (∑ U ∈ R.powerset, (-1 : ℤ) ^ (R.card - U.card) * d U j).natAbs) := by
  sorry

theorem pair_lower {α : Type} [DecidableEq α] {γ : Type} [DecidableEq γ] (x y : α) (ne : x ≠ y) (d : Finset α → α → ℤ)
    (e : α ↪ γ) (F : Finset (Finset γ)) (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F))
    (h : (∀ S ⊆ ({x,y} : Finset α), ∀ j ∈ ({x,y} : Finset α) \ S,
        let P := F.image (fun A => A \ S.map e)
        (P.card : ℤ) - 2 * ((P.filter (fun A => e j ∈ A)).card : ℤ) = d S j))
    (gx : d {y} x < d ∅ x) (gy : d {x} y < d ∅ y) :
    4 + max (2 * d {y} x - d ∅ x).natAbs (2 * d {x} y - d ∅ y).natAbs +
        2 * ((d ∅ x - d {y} x).natAbs + (d ∅ y - d {x} y).natAbs) ≤ F.card := by
  sorry

theorem pair_attained {α : Type} [DecidableEq α] (x y : α) (ne : x ≠ y) (d : Finset α → α → ℤ)
    (par : ∀ S ⊆ ({x,y} : Finset α), ∀ i ∈ ({x,y} : Finset α) \ S, ∀ j ∈ ({x,y} : Finset α) \ S, d S i % 2 = d S j % 2) :
    ∃ F : Finset (Finset (α ⊕ ℕ)), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
      ({x,y} : Finset α).map Function.Embedding.inl ⊆ F.biUnion id ∧
      (∀ S ⊆ ({x,y} : Finset α), ∀ j ∈ ({x,y} : Finset α) \ S,
        let P := F.image (fun A => A \ S.map Function.Embedding.inl)
        (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl j ∈ A)).card : ℤ) = d S j) ∧
      F.card = 4 + max (2 * d {y} x - d ∅ x).natAbs (2 * d {x} y - d ∅ y).natAbs +
        2 * ((d ∅ x - d {y} x).natAbs + (d ∅ y - d {x} y).natAbs) := by
  sorry

theorem chain_floor {α : Type} [DecidableEq α] {γ : Type} [DecidableEq γ]
    (T : Finset α) (d : Finset α → α → ℤ) (e : α ↪ γ) (F : Finset (Finset γ))
    (h : (∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := F.image (fun A => A \ S.map e)
        (P.card : ℤ) - 2 * ((P.filter (fun A => e j ∈ A)).card : ℤ) = d S j))
    (s : ℕ → Finset α) (n : ℕ) (mon : ∀ i < n, s i ⊆ s (i+1)) (hT : s n ⊆ T)
    (supp : T.map e ⊆ F.biUnion id) :
    (∑ i ∈ range n, (T \ s (i+1)).sup (fun j => (d (s i) j - d (s (i+1)) j).natAbs)) +
      (T \ s n).sup (fun j => max (d (s n) j).natAbs (d (s n) j + 2).toNat) ≤ F.card := by
  sorry

theorem chain_last {α : Type} [DecidableEq α] {γ : Type} [DecidableEq γ]
    (T : Finset α) (d : Finset α → α → ℤ) (e : α ↪ γ) (F : Finset (Finset γ))
    (h : (∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := F.image (fun A => A \ S.map e)
        (P.card : ℤ) - 2 * ((P.filter (fun A => e j ∈ A)).card : ℤ) = d S j))
    (s : ℕ → Finset α) (n : ℕ) (mon : ∀ i < n, s i ⊆ s (i+1)) (hT : s n ⊆ T)
    (x : α) (hx : x ∈ T \ s n) :
    (∑ i ∈ range n, (T \ s (i+1)).sup (fun j => (d (s i) j - d (s (i+1)) j).natAbs)) +
      2 * (T \ insert x (s n)).sup (fun j => (d (s n) j - d (insert x (s n)) j).natAbs) +
      (d (s n) x).natAbs ≤ F.card := by
  sorry

theorem chain_pair {α : Type} [DecidableEq α] {γ : Type} [DecidableEq γ]
    (T : Finset α) (d : Finset α → α → ℤ) (e : α ↪ γ) (F : Finset (Finset γ))
    (h : (∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := F.image (fun A => A \ S.map e)
        (P.card : ℤ) - 2 * ((P.filter (fun A => e j ∈ A)).card : ℤ) = d S j))
    (s : ℕ → Finset α) (n : ℕ) (mon : ∀ i < n, s i ⊆ s (i+1)) (hT : s n ⊆ T)
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)) (x y : α) (ne : x ≠ y) (hx : x ∈ T \ s n) (hy : y ∈ T \ s n)
    (gx : d (insert y (s n)) x < d (s n) x) (gy : d (insert x (s n)) y < d (s n) y) :
    (∑ i ∈ range n, (T \ s (i+1)).sup (fun j => (d (s i) j - d (s (i+1)) j).natAbs)) +
      (4 + max (2 * d (insert y (s n)) x - d (s n) x).natAbs (2 * d (insert x (s n)) y - d (s n) y).natAbs +
        2 * ((d (s n) x - d (insert y (s n)) x).natAbs + (d (s n) y - d (insert x (s n)) y).natAbs)) ≤ F.card := by
  sorry

end LayerAudit

open Finset Frankl
set_option autoImplicit false
namespace ProfileAudit

theorem realization {α : Type} [DecidableEq α] (T : Finset α) (d : Finset α → α → ℤ) :
    (∀ S ⊆ T, ∀ i ∈ T \ S, ∀ j ∈ T \ S, d S i % 2 = d S j % 2) ↔
    ∃ W : Finset (Finset (α ⊕ ℕ)),
      (∀ A ∈ W, ∀ B ∈ W, A ∪ B ∈ W) ∧
      T.disjSum (∅ : Finset ℕ) ⊆ W.biUnion id ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := W.image (fun A => A \ S.disjSum (∅ : Finset ℕ))
        (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl j ∈ A)).card : ℤ) = d S j := by
  sorry

theorem necessity {α β : Type} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (d : Finset α → α → ℤ) (W : Finset (Finset (α ⊕ β)))
    (h : ∀ S ⊆ T, ∀ j ∈ T \ S,
      let P := W.image (fun A => A \ S.disjSum (∅ : Finset β))
      (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl j ∈ A)).card : ℤ) = d S j) :
    ∀ S ⊆ T, ∀ i ∈ T \ S, ∀ j ∈ T \ S, d S i % 2 = d S j % 2 := by
  sorry

theorem simultaneous_transfer {α : Type} [DecidableEq α]
    (fail : ¬ FranklGoal) (W : Finset (Finset α)) (T : Finset α)
    (hw : ∀ A ∈ W, ∀ B ∈ W, A ∪ B ∈ W)
    (ht : T.Nonempty) (hs : T ⊆ W.biUnion id)
    (hrare : ∀ j ∈ T, 2 * (W.filter (fun A => j ∈ A)).card < W.card) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Finset (Finset (α ⊕ β))),
      (∀ A ∈ K, ∀ B ∈ K, A ∪ B ∈ K) ∧ (∃ A ∈ K, A.Nonempty) ∧
      (¬ ∃ z, K.card ≤ 2 * (K.filter (fun A => z ∈ A)).card) ∧
      T.disjSum (∅ : Finset β) ⊆ K.biUnion id ∧
      (∀ A ⊆ T, A.disjSum (∅ : Finset β) ∈ K ↔ A ∈ W) ∧
      ∀ S ⊆ T,
        let P := W.image (fun A => A \ S)
        let Q := K.image (fun A => A \ S.disjSum (∅ : Finset β))
        (∀ j ∈ T \ S,
          (Q.card : ℤ) - 2 * ((Q.filter (fun A => Sum.inl j ∈ A)).card : ℤ) =
          (P.card : ℤ) - 2 * ((P.filter (fun A => j ∈ A)).card : ℤ)) ∧
        ∀ y : α ⊕ β, y ∉ T.disjSum (∅ : Finset β) →
          2 * (Q.filter (fun A => y ∈ A)).card + (k+3) + P.card ≤ Q.card := by
  sorry

theorem counterexample_profile {α : Type} [DecidableEq α] (fail : ¬ FranklGoal)
    (T : Finset α) (ht : T.Nonempty) (d : Finset α → α → ℤ)
    (p : ∀ S ⊆ T, ∀ i ∈ T \ S, ∀ j ∈ T \ S, d S i % 2 = d S j % 2)
    (h : ∀ j ∈ T, 0 < d ∅ j) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Finset (Finset ((α ⊕ ℕ) ⊕ β))),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) ⊆ K.biUnion id ∧
      ∀ S ⊆ T,
        let P := K.image (fun A => A \ (S.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β))
        (∀ j ∈ T \ S,
           (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl (Sum.inl j) ∈ A)).card : ℤ) = d S j) ∧
        ∀ y, y ∉ (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) →
          2 * (P.filter (fun A => y ∈ A)).card + k + 3 ≤ P.card := by
  sorry

theorem patterns {α : Type} [DecidableEq α] (T : Finset α) (R : Finset α → α → Prop) :
    ∃ W : Finset (Finset (α ⊕ ℕ)), UC W ∧ T.disjSum (∅ : Finset ℕ) ⊆ W.biUnion id ∧
      ∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := W.image (fun A => A \ S.disjSum (∅ : Finset ℕ))
        P.card ≤ 2 * (P.filter (fun A => Sum.inl j ∈ A)).card ↔ S.Nonempty ∧ R S j := by
  sorry

theorem counterexample_patterns {α : Type} [DecidableEq α] (fail : ¬ FranklGoal)
    (T : Finset α) (ht : T.Nonempty) (R : Finset α → α → Prop) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Finset (Finset ((α ⊕ ℕ) ⊕ β))),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) ⊆ K.biUnion id ∧
      ∀ S ⊆ T,
        let P := K.image (fun A => A \ (S.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β))
        (∀ j ∈ T \ S,
           P.card ≤ 2 * (P.filter (fun A => Sum.inl (Sum.inl j) ∈ A)).card ↔ S.Nonempty ∧ R S j) ∧
        ∀ y, y ∉ (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) →
          2 * (P.filter (fun A => y ∈ A)).card + k + 3 ≤ P.card := by
  sorry

theorem deletion_graph {α : Type} [DecidableEq α] (T : Finset α) (E : α → α → Prop) :
    ∃ W : Finset (Finset (α ⊕ ℕ)), UC W ∧ T.disjSum (∅ : Finset ℕ) ⊆ W.biUnion id ∧
      (∀ j ∈ T, 2 * freq W (.inl j) < W.card) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        (Abundant (W.image (fun A => A.erase (.inl i))) (.inl j) ↔ E i j) := by
  sorry

theorem counterexample_graph {α : Type} [DecidableEq α] (fail : ¬ FranklGoal)
    (T : Finset α) (ht : T.Nonempty) (E : α → α → Prop) (k : ℕ) :
    ∃ (β : Type) (_ : DecidableEq β) (K : Finset (Finset ((α ⊕ ℕ) ⊕ β))),
      UC K ∧ (∃ A ∈ K, A.Nonempty) ∧ ¬ Winner K ∧
      (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) ⊆ K.biUnion id ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        (Abundant (K.image (fun A => A.erase (.inl (.inl i)))) (.inl (.inl j)) ↔ E i j)) ∧
      ∀ S ⊆ T,
        let P := K.image (fun A => A \ (S.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β))
        ∀ y, y ∉ (T.disjSum (∅ : Finset ℕ)).disjSum (∅ : Finset β) →
          2 * freq P y + k + 3 ≤ P.card := by
  sorry

end ProfileAudit
