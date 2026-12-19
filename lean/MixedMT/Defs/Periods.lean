-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Defs.Components

@[expose] public section
namespace MixedMT

/-- A point and its Zariski closure over a specified field in an
isomorphism scheme, with its universal property. -/
structure Point (A : Type) where
  value : A
  closed : Set A → Prop
  locus : Set A
  contains : value ∈ locus
  isClosed : closed locus
  minimal : ∀ Z, closed Z → value ∈ Z → locus ⊆ Z

structure Morphism {A B : Type} (a : Point A) (b : Point B) where
  f : A → B
  maps : f a.value = b.value
  pull : ∀ Z, b.closed Z → a.closed (f ⁻¹' Z)
  closedImage : b.closed (f '' a.locus)

/-- Period comparison with and without the Tate block. The first
morphism is defined on the closed incidence locus for the subquotient.
Both closure problems take place among isomorphisms. The only period
theorem input is for the pair over the algebraic numbers. -/
structure Periods {Γ X : Type} [Group Γ] [Group X] (s : System Γ X) where
  PairIso : Type
  Joint : Type
  Single : Type
  pair : Point PairIso
  jointBar : Point Joint
  joint : Point Joint
  single : Point Single
  samePoint : jointBar.value = joint.value
  pairTorsor : Set PairIso
  periodTheorem : pair.locus = pairTorsor
  subquotient : Morphism pair jointBar
  orbit : X → Joint
  origin : orbit 1 = joint.value
  equivariant : subquotient.f '' pairTorsor = orbit '' (s.mt : Set X)
  conjugate : Γ → Set Joint → Set Joint
  descend : joint.locus = ⋃ t, conjugate t jointBar.locus
  /-- Tensor equations of a conjugate torsor, with its conjugated constants. -/
  equations : ∀ t, conjugate t (orbit '' (s.mt : Set X)) =
    {a | ∃ g, orbit g = a ∧ ∀ h ∈ s.H, s.c (g • h) = t • s.c h}
  forget : Morphism joint single
  FirstBlock : Type
  project : X → FirstBlock
  orbitSingle : FirstBlock → Single
  block : ∀ g, forget.f (orbit g) = orbitSingle (project g)
  Polynomial : Type
  eval : Polynomial → Single → ℂ
  zeroClosed : ∀ f, single.closed {a | eval f a = 0}

end MixedMT
