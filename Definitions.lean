-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases

namespace Frankl
variable {α : Type} [DecidableEq α]

def UC (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def freq (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter fun A => x ∈ A).card

def Abundant (F : Finset (Finset α)) (x : α) : Prop :=
  F.card ≤ 2 * freq F x

def Winner (F : Finset (Finset α)) : Prop :=
  ∃ x, Abundant F x

def TripleGoal : Prop :=
  ∀ {β : Type} [DecidableEq β] (F : Finset (Finset β)), UC F →
    ∀ T ∈ F, T.card = 3 → Winner F

def FranklGoal : Prop :=
  ∀ {β : Type} [DecidableEq β] (F : Finset (Finset β)), UC F →
    (∃ A ∈ F, A.Nonempty) → Winner F

end Frankl
