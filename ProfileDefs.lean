-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import Definitions
open Finset
set_option autoImplicit false
namespace Frankl.Profiles
variable {α β : Type} [DecidableEq α] [DecidableEq β]
abbrev Family (α : Type) := Finset (Finset α)

/-- Equal images are coalesced. -/
def proj (F : Family α) (S : Finset α) : Family α := F.image fun A => A \ S

def marked (β : Type) (S : Finset α) : Finset (α ⊕ β) :=
  S.disjSum (∅ : Finset β)

def deficit (F : Family α) (j : α) : ℤ := (F.card : ℤ) - 2 * (freq F j : ℤ)

def Parity (T : Finset α) (d : Finset α → α → ℤ) : Prop :=
  ∀ S ⊆ T, ∀ i ∈ T \ S, ∀ j ∈ T \ S, d S i % 2 = d S j % 2

def Matches (T : Finset α) (d : Finset α → α → ℤ) (F : Family (α ⊕ β)) : Prop :=
  ∀ S ⊆ T, ∀ j ∈ T \ S, deficit (proj F (marked β S)) (.inl j) = d S j

end Frankl.Profiles
