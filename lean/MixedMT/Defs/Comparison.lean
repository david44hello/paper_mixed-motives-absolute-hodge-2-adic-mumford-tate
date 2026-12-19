-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
namespace MixedMT

/-- W is the transport hypothesis of Definition 4.1. It is indexed only by the prime.
P, used below for smooth projective conjugation, is Definition 3.2. -/
def Covered (W : ℕ → Prop) (p : ℕ) : Prop := p = 2 ∨ (p ≠ 2 ∧ W p)
def Full (W P : ℕ → Prop) (p : ℕ) : Prop := p = 2 ∨ (p ≠ 2 ∧ W p ∧ P p)

/-- Geometric points in the same Betti marking with the Tate factor included.
The group on the right and its radical are already extended to the local field. -/
structure Fiber (X : Type) [Group X] where
  conn : Subgroup X
  mt : Subgroup X
  radical : Subgroup X → Subgroup X
  baseRu : Subgroup X
  ruBaseChange : radical mt = baseRu

variable {X : Type} [Group X]

def Compared (M : Fiber X) : Prop :=
  M.conn = M.mt ∧ M.radical M.conn = M.baseRu

/-- Point presentation at arithmetic level. Theorem 15.3 of Effective Zilber–Pink
is used on the group before projecting to the chosen subquotient. -/
structure Dyadic (M : Fiber X) where
  ambient : Type
  arithmetic : Set ambient
  genericMT : Set ambient
  project : ambient → X
  levelComparison : arithmetic = genericMT
  galoisImage : project '' arithmetic = (M.conn : Set X)
  hodgeImage : project '' genericMT = (M.mt : Set X)

/-- The two observables of one transported test at the same selections. -/
structure Sizes where
  target : ℝ
  joinSize : ℝ

def Sizes.arrow (u : Sizes) : Prop := u.joinSize = u.target

/-- Two simultaneous observations, with a local comparison column
and a cut obtained by taking a difference or a quotient. -/
structure Cut where
  source : Sizes
  moved : Sizes
  original : Sizes
  induced : Sizes
  hot : ℝ
  cold : ℝ

def Cut.transported (c : Cut) : Prop :=
  c.source.target = c.moved.target ∧ c.source.joinSize = c.moved.joinSize

/-- Binary meet before odd restriction and line residue. The last projection
is evaluated only on the split auxiliary intersection. -/
structure Grid where
  Pad : Type
  Wire : Type
  Value : Type
  [padInf : SemilatticeInf Pad]
  [wireInf : SemilatticeInf Wire]
  [resInf : SemilatticeInf Value]
  flag : Pad
  aux : Pad
  split : Pad
  meetFormula : flag ⊓ aux = split
  restrict : Pad → Wire
  resolve : ∀ x y, restrict (x ⊓ y) = restrict x ⊓ restrict y
  residue : Wire → Value
  grade : ∀ x y, residue (x ⊓ y) = residue x ⊓ residue y
  auxTop : residue (restrict flag) ≤ residue (restrict aux)
  marker : Value
  jump : residue (restrict split) = marker

def Grid.resolved (d : Grid) : Prop := d.residue (d.restrict d.flag) = d.marker

/-- Local arrow rules at a putative obstruction. The column test subtracts
the original arrow from the transported one. For an orbit test the original
arrow is the row to the auxiliary cold cut and one composes instead. -/
structure Obstruction (c : Cut) where
  grid : Grid
  atSource : grid.resolved → c.source.arrow
  atTarget : grid.resolved → c.original.arrow
  combine : c.moved.arrow → c.original.arrow → c.induced.arrow
  positive : 0 < c.hot
  zeroSize : c.cold = 0
  sizeBound : c.induced.arrow → c.hot ≤ c.cold

/-- The mark can be an ordinary admissible instruction. Only an obstruction
must have a positive hot cut mapping to a cold cut if transport succeeds. -/
structure Measurements (w : Prop) where
  Mark : Type
  selections : Mark → Set Cut
  transport : w → ∀ m, ∃ c ∈ selections m, c.transported

def Measurements.bad {w : Prop} (tests : Measurements w) : Prop :=
  ∃ m, ∀ c ∈ tests.selections m, Nonempty (Obstruction c)

/-- Data at a fixed sufficiently large degree of the polynomial representation.
The annihilator is written in local coordinates. Rational subspaces of the
degree space are indexed by R. The row bound and the column and orbit cut
constructions are supplied as inputs, separately from the transfer argument. -/
structure OddTests (w : Prop) (M : Fiber X) where
  R : Type
  K : Type
  [field : Field K]
  coeff : Type
  [coeffAdd : AddCommGroup coeff]
  [coeffMod : Module K coeff]
  [coeffFin : FiniteDimensional K coeff]
  extended : R → Submodule K coeff
  ideal : Submodule K coeff
  stable : R → Prop
  approx : ℕ → R
  maximal : ∀ k, stable (approx k) → extended (approx k) ≤ ideal
  reduction : ∀ k, Module.finrank K ideal ≤ Module.finrank K (extended (approx k))
  orbit : Measurements w
  shortRelations : (∀ k, ¬stable (approx k)) → orbit.bad
  line : R → Set X
  plucker : ∀ r, extended r = ideal → line r = (M.conn : Set X)
  weight : R → ℤ
  fixedTwist : R → Prop
  columns : Measurements w
  lineMark : ∀ r, line r = (M.conn : Set X) → ¬fixedTwist r → columns.bad
  purity : ∀ r, fixedTwist r → weight r = 0
  hodgeLine : ∀ r, weight r = 0 → (M.mt : Set X) ⊆ line r
  detector : Type
  fixes : X → detector → Prop
  mt3 : ∀ g, g ∈ M.mt ↔ ∀ h, fixes g h
  vectorMark : ∀ g ∈ M.conn, ∀ h, ¬fixes g h → columns.bad

/-- Smooth affine top cohomology with twists and the Tate line, followed by
the common projection on points of the two groups to a subquotient. -/
structure OddPresentation (w : Prop) (M : Fiber X) where
  Y : Type
  [grp : Group Y]
  sum : Fiber Y
  tests : OddTests w sum
  project : Y → X
  galoisImage : project '' (sum.conn : Set Y) = (M.conn : Set X)
  hodgeImage : project '' (sum.mt : Set Y) = (M.mt : Set X)

structure NumberField (W : ℕ → Prop) (p : ℕ) (M : Fiber X) where
  two : p = 2 → Dyadic M
  odd : p ≠ 2 → W p → OddPresentation (W p) M

/-- Dyadic return along the fine sheet for one marked Hodge vector.
N indexes closed points. The bad-mark obstruction applies to a bad
subsequence. The index upper bound is the eventual subpower estimate
at the chosen positive exponent, from Monodromy, Theorem 6.1. -/
structure ReturnData (hodgeAt : ℕ → Prop) where
  marks : Measurements True
  close : ℕ → Prop
  subsequence : (∀ N, ∃ k ≥ N, ¬close k) → marks.bad
  rank : ℕ → ℕ
  scale : ℕ → ℕ
  index : ℕ → ℕ
  orbitBound : ∃ N, ∀ k ≥ N, index k < 2 ^ scale k
  saturation : ∀ k, close k → 2 ^ (scale k * (rank k - 1)) ≤ index k
  Y : Type
  [grp : Group Y]
  point : ℕ → Fiber Y
  dyadic : ∀ k, Dyadic (point k)
  fixes : ℕ → Y → Prop
  unitColumn : ∀ k, rank k ≤ 1 → ∀ g ∈ (point k).conn, fixes k g
  mt3 : ∀ k, (∀ g ∈ (point k).mt, fixes k g) → hodgeAt k

/-- The marked branch argument. A proper germ gives a nonzero coefficient
over the algebraic numbers in a regular equation. At algebraic points,
linear independence forces each such coefficient function to vanish. -/
structure Germ (continues : Prop) where
  hodgeAt : ℕ → Prop
  returns : ReturnData hodgeAt
  F : Type
  L : Type
  [field : Field L]
  C : Type
  [add : AddCommGroup C]
  [space : Module L C]
  eval : F → ℕ → L
  atGeneric : F → Prop
  nonzero : F → Prop
  bps : ¬continues → ∃ (n : ℕ) (a : Fin n → C) (f : Fin n → F),
    LinearIndependent L a ∧ (∃ i, nonzero (f i)) ∧
    ∃ N, ∀ k ≥ N, hodgeAt k → ∑ i, eval (f i) k • a i = 0
  continuity : ∀ f, (∃ N, ∀ k ≥ N, eval f k = 0) → atGeneric f
  genericity : ∀ f, atGeneric f → ¬nonzero f

attribute [instance] Germ.field Germ.add Germ.space

/-- A spread in one marking. The Hilbert point may depend on the prime.
The two stabilizer descriptions use exactly the same tensor coordinates. -/
structure Spread (W : ℕ → Prop) (p : ℕ) (M : Fiber X) where
  special : Fiber X
  closedPoint : NumberField W p special
  hilbert : special.conn = M.conn
  /-- Positive tensor detectors with twists, sufficient at both fibers. -/
  Tensor : Type
  fixes : X → Tensor → Prop
  genericHodge : Tensor → Prop
  specialHodge : Tensor → Prop
  mtGeneric : ∀ g, g ∈ M.mt ↔ ∀ h, genericHodge h → fixes g h
  mtSpecial : ∀ g, g ∈ special.mt ↔ ∀ h, specialHodge h → fixes g h
  descent : ∀ h, genericHodge h → Germ (specialHodge h)
  flatSection : Tensor → Prop
  monodromy : ∀ h, (∀ g ∈ M.conn, fixes g h) → flatSection h
  fixedPart : ∀ h, flatSection h → specialHodge h → genericHodge h

/-- Projection from the spread of an affine presentation. -/
structure Presentation (W : ℕ → Prop) (p : ℕ) (M : Fiber X) where
  Y : Type
  [grp : Group Y]
  sum : Fiber Y
  spread : Spread W p sum
  project : Y → X
  galoisImage : project '' (sum.conn : Set Y) = (M.conn : Set X)
  hodgeImage : project '' (sum.mt : Set Y) = (M.mt : Set X)

/-- Sections of E → B, encoded by the fiber over the identity in Hom(B,E).
The scalar extension test is just solvability of a rational linear system. -/
structure Extension (M : Fiber X) where
  rational : Type
  hodge : rational → Prop
  sectionQ : rational → Prop
  /-- Local invariant maps, with a common ambient representation. -/
  L : Type
  [field : Field L]
  [char : CharZero L]
  V : Type
  B : Type
  [vadd : AddCommGroup V]
  [badd : AddCommGroup B]
  [vmod : Module L V]
  [bmod : Module L B]
  project : V →ₗ[L] B
  identityMap : B
  fixed : Subgroup X → Submodule L V
  scalarExtension : (∃ f, hodge f ∧ sectionQ f) ↔
    ∃ f ∈ fixed M.mt, project f = identityMap
  quotient : Type
  [groupQ : Group quotient]
  [finiteQ : Fintype quotient]
  /-- Action on the connected invariants, extended by identity on a chosen complement. -/
  act : quotient →* (V ≃ₗ[L] V)
  equivariant : V → Prop
  invariant : ∀ v, equivariant v ↔ v ∈ fixed M.conn ∧ ∀ t, act t v = v
  normal : ∀ t, ∀ v ∈ fixed M.conn, act t v ∈ fixed M.conn
  preserve : ∀ t, ∀ v ∈ fixed M.conn, project v = identityMap → project (act t v) = identityMap

attribute [instance] OddTests.field OddTests.coeffAdd OddTests.coeffMod OddTests.coeffFin
  OddPresentation.grp Presentation.grp ReturnData.grp
  Extension.field Extension.char Extension.vadd Extension.badd Extension.vmod Extension.bmod
  Extension.groupQ Extension.finiteQ

end MixedMT
