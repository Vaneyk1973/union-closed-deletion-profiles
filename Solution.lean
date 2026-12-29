-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Targets
import ProfileProof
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
  rw [← Frankl.Cost.expanded T d]
  exact Frankl.Cost.lower T e F d hc sm h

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
  rw [← Frankl.Cost.expanded T d]
  exact Frankl.Cost.upper_map T d par

theorem pair_lower {α : Type} [DecidableEq α] {γ : Type} [DecidableEq γ] (x y : α) (ne : x ≠ y) (d : Finset α → α → ℤ)
    (e : α ↪ γ) (F : Finset (Finset γ)) (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F))
    (h : (∀ S ⊆ ({x,y} : Finset α), ∀ j ∈ ({x,y} : Finset α) \ S,
        let P := F.image (fun A => A \ S.map e)
        (P.card : ℤ) - 2 * ((P.filter (fun A => e j ∈ A)).card : ℤ) = d S j))
    (gx : d {y} x < d ∅ x) (gy : d {x} y < d ∅ y) :
    4 + max (2 * d {y} x - d ∅ x).natAbs (2 * d {x} y - d ∅ y).natAbs +
        2 * ((d ∅ x - d {y} x).natAbs + (d ∅ y - d {x} y).natAbs) ≤ F.card := by
  exact Frankl.Cost.pair_lower e ne d h hc gx gy

theorem pair_attained {α : Type} [DecidableEq α] (x y : α) (ne : x ≠ y) (d : Finset α → α → ℤ)
    (par : ∀ S ⊆ ({x,y} : Finset α), ∀ i ∈ ({x,y} : Finset α) \ S, ∀ j ∈ ({x,y} : Finset α) \ S, d S i % 2 = d S j % 2) :
    ∃ F : Finset (Finset (α ⊕ ℕ)), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
      ({x,y} : Finset α).map Function.Embedding.inl ⊆ F.biUnion id ∧
      (∀ S ⊆ ({x,y} : Finset α), ∀ j ∈ ({x,y} : Finset α) \ S,
        let P := F.image (fun A => A \ S.map Function.Embedding.inl)
        (P.card : ℤ) - 2 * ((P.filter (fun A => Sum.inl j ∈ A)).card : ℤ) = d S j) ∧
      F.card = 4 + max (2 * d {y} x - d ∅ x).natAbs (2 * d {x} y - d ∅ y).natAbs +
        2 * ((d ∅ x - d {y} x).natAbs + (d ∅ y - d {x} y).natAbs) := by
  exact Frankl.Cost.pair_map ne d par

theorem chain_floor {α : Type} [DecidableEq α] {γ : Type} [DecidableEq γ]
    (T : Finset α) (d : Finset α → α → ℤ) (e : α ↪ γ) (F : Finset (Finset γ))
    (h : (∀ S ⊆ T, ∀ j ∈ T \ S,
        let P := F.image (fun A => A \ S.map e)
        (P.card : ℤ) - 2 * ((P.filter (fun A => e j ∈ A)).card : ℤ) = d S j))
    (s : ℕ → Finset α) (n : ℕ) (mon : ∀ i < n, s i ⊆ s (i+1)) (hT : s n ⊆ T)
    (supp : T.map e ⊆ F.biUnion id) :
    (∑ i ∈ range n, (T \ s (i+1)).sup (fun j => (d (s i) j - d (s (i+1)) j).natAbs)) +
      (T \ s n).sup (fun j => max (d (s n) j).natAbs (d (s n) j + 2).toNat) ≤ F.card := by
  exact Frankl.Cost.chain_bound (T:=T) (e:=e) (d:=d) (F:=F) h supp s n mon hT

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
  exact Frankl.Cost.chain_last (T:=T) (e:=e) (d:=d) (F:=F) h s n mon hT x hx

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
  have h' := Frankl.Cost.chain_pair (T:=T) (e:=e) (d:=d) (F:=F) h hc s n mon hT x y ne hx hy gx gy
  simpa only [Frankl.Cost.variation,Frankl.Cost.twoCost,union_empty,union_singleton] using h'

end LayerAudit
#print axioms LayerAudit.restricted_lower
#print axioms LayerAudit.restricted_attained
#print axioms LayerAudit.pair_lower
#print axioms LayerAudit.pair_attained
#print axioms LayerAudit.chain_floor
#print axioms LayerAudit.chain_last
#print axioms LayerAudit.chain_pair
