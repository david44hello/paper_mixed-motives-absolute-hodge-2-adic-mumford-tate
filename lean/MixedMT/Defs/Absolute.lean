-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Defs.Comparison
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Complex.Basic

@[expose] public section
namespace MixedMT

/-- For an arbitrary rational Hodge class h and complex automorphism σ.
H is the rational Hodge space in the conjugate tensor. The targets are
σ applied to the comparison images of h, in each realization. -/
structure Conjugation where
  H : Type
  D : Type
  E : ℕ → Type
  dr : H → D
  et : ∀ p, H → E p
  drMono : Function.Injective dr
  etMono : ∀ p, Function.Injective (et p)
  drTarget : D
  etTarget : ∀ p, E p

def Compatible (W P : ℕ → Prop) (d : Conjugation) (v : d.H) : Prop :=
  d.dr v = d.drTarget ∧ ∀ p, Nat.Prime p → Full W P p → d.et p v = d.etTarget p

/-- The local Hodge span is a predicate on the conjugate étale space.
The two MT comparisons at a number field provide its membership test.
The grade G and rational conjugate z are fixed before choosing p. -/
structure LocalGrade (W P : ℕ → Prop) (d : Conjugation) (G : Type)
    (π : d.H → G) (z : G) (p : ℕ) where
  X : Type
  [grp : Group X]
  src : Fiber X
  dst : Fiber X
  sourceData : NumberField W p src
  targetData : NumberField W p dst
  sourceFix : Subgroup X → Prop
  hodge : sourceFix src.mt
  targetFix : Subgroup X → d.E p → Prop
  transport : sourceFix src.conn → targetFix dst.conn (d.etTarget p)
  span : Set (d.E p)
  observable : ∀ e, targetFix dst.mt e ↔ e ∈ span
  rational : ∀ v, d.et p v ∈ span
  gradeLocal : Type
  mark : G → gradeLocal
  grade : d.E p → gradeLocal
  square : ∀ v, grade (d.et p v) = mark (π v)
  strict : Set.InjOn grade span
  /-- Pure transport, after projecting the smooth projective result to a summand. -/
  pure : (p = 2 ∨ (p ≠ 2 ∧ P p)) → grade (d.etTarget p) = mark z
  /-- Membership of a rational vector in a rational image descends from the local field. -/
  descend : ∀ y, (∃ e ∈ span, grade e = mark y) → ∃ v, π v = y

attribute [instance] LocalGrade.grp

/-- Graph line, after clearing denominators and reducing complex conjugation.
The last coordinate is 1. The step-one vector and the graph have first
coordinates u and v in the two markings. Widths need not agree. -/
structure GraphTest (matched : Prop) where
  V : Type
  [add : AddCommGroup V]
  [space : Module ℂ V]
  u : V
  v : V
  compare : v = u → matched
  radius : ℝ
  eta₁ : ℝ
  eta₂ : ℝ
  positive : 0 < eta₁
  first : ℝ
  second : ℝ
  jump : Prop
  incidence : jump ↔ ∃ a : ℂ, a • u = v ∧ a * 1 = 1
  sizeOne : first = 2 * radius + 2 * eta₁
  sizeHigh : jump → second = 2 * radius + 2 * eta₂
  sizeLow : ¬jump → second = 2 * radius
  paired : first = second

attribute [instance] GraphTest.add GraphTest.space

structure AtNumberField (W P : ℕ → Prop) (d : Conjugation) where
  grade : Type
  proj : d.H → grade
  conjugate : grade
  places : ∀ p, Nat.Prime p → Covered W p → LocalGrade W P d grade proj conjugate p
  graph : ∀ v, d.et 2 v = d.etTarget 2 → GraphTest (d.dr v = d.drTarget)

/-- Finite orbit via the graded polarization sphere, with a marked germ
for continuation and a finite cover attached to a finite orbit. -/
structure Flat where
  everywhere : Prop
  germ : Germ everywhere
  V : Type
  G : Type
  orbit : Set V
  grade : V → G
  sphere : Set G
  bounded : everywhere → Set.MapsTo grade orbit sphere
  positiveDefinite : sphere.Finite
  strict : everywhere → Set.InjOn grade orbit
  global : Prop
  cover : orbit.Finite → global

/-- Comparison along the connected cover. Evaluating a horizontal or
lisse section at the specified algebraic point detects equality.
The regular singular correspondence and fixed part enter separately. -/
structure Family (W P : ℕ → Prop) (d : Conjugation) where
  flat : Flat
  point : Conjugation
  algebraic : flat.global → flat.everywhere → AtNumberField W P point
  horizontal : Type
  atClosed : horizontal → point.D
  atGiven : horizontal → d.D
  conjugateSection : horizontal
  evaluateClosed : atClosed conjugateSection = point.drTarget
  evaluateGiven : atGiven conjugateSection = d.drTarget
  rationalAt : horizontal → point.H → Prop
  betti : ∀ t v, atClosed t = point.dr v → rationalAt t v
  cont : point.H → d.H → Prop
  fixedPart : ∀ t v, rationalAt t v → ∃ w, d.dr w = atGiven t ∧ cont v w
  lisse : flat.global → ∀ v w, cont v w → ∀ p, Nat.Prime p →
    point.et p v = point.etTarget p → d.et p w = d.etTarget p

/-- Exterior injection b ⊗ h ↦ b ∧ h̃. The two generator-level conjugations
are for a twisted determinant vector and its wedge with a lift. The
membership test for the image and strictness are geometric inputs. -/
structure Exterior (W P : ℕ → Prop) (d : Conjugation) where
  det : Conjugation
  wedge : Conjugation
  detFamily : Family W P det
  wedgeFamily : Family W P wedge
  j : det.H → d.H → wedge.H
  spans : det.H → Prop
  detLine : ∀ b, det.dr b = det.drTarget → spans b
  image : ∀ b, spans b → ∀ z, wedge.dr z = wedge.drTarget → ∃ w, j b w = z
  jdr : det.D → d.D → wedge.D
  jet : ∀ p, det.E p → d.E p → wedge.E p
  squareD : ∀ b, spans b → ∀ w, wedge.dr (j b w) = jdr (det.dr b) (d.dr w)
  squareE : ∀ p b, spans b → ∀ w, wedge.et p (j b w) = jet p (det.et p b) (d.et p w)
  targetD : wedge.drTarget = jdr det.drTarget d.drTarget
  targetE : ∀ p, wedge.etTarget p = jet p (det.etTarget p) (d.etTarget p)
  monoD : Function.Injective (jdr det.drTarget)
  monoE : ∀ p, Function.Injective (jet p (det.etTarget p))

end MixedMT
