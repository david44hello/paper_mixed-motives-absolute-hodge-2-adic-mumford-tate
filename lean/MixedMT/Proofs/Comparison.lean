-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Defs.Comparison
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Push

public section
namespace MixedMT

variable {X : Type} [Group X] {M : Fiber X} {W : ℕ → Prop} {p : ℕ}

theorem projectComparison {Y : Type} {A B : Set Y} (f : Y → X)
    (left : f '' A = (M.conn : Set X)) (right : f '' B = (M.mt : Set X))
    (eq : A = B) : M.conn = M.mt :=
  SetLike.coe_injective (left.symm.trans ((congrArg (f '' ·) eq).trans right))

theorem corollary3_5_proof (d : Dyadic M) : M.conn = M.mt :=
  projectComparison d.project d.galoisImage d.hodgeImage d.levelComparison

theorem lineResidue_proof (d : Grid) : d.resolved := by
  let _ := d.padInf
  let _ := d.wireInf
  let _ := d.resInf
  unfold Grid.resolved
  rw [← d.jump, ← d.meetFormula, d.resolve, d.grade, inf_eq_left.mpr d.auxTop]

theorem arrowTransport_proof (d : Cut) (h : d.transported) :
    d.source.arrow ↔ d.moved.arrow := by
  unfold Sizes.arrow
  rw [h.1, h.2]

/-- Apply the local computation on both sides of a *single* selection.
The induced arrow would carry a positive hot cut to a cut of size zero. -/
theorem noBadMark {w : Prop} (test : Measurements w) (hw : w) : ¬test.bad := by
  rintro ⟨mark, bad⟩
  obtain ⟨c, hc, h⟩ := test.transport hw mark
  obtain ⟨obs⟩ := bad c hc
  have hr := lineResidue_proof obs.grid
  have moved := (arrowTransport_proof c h).mp (obs.atSource hr)
  have bound := obs.sizeBound (obs.combine moved (obs.atTarget hr))
  exact obs.positive.not_ge (obs.zeroSize ▸ bound)

theorem orbitDescent_proof {w : Prop} (hw : w) (d : OddTests w M) :
    ∃ r, d.extended r = d.ideal := by
  obtain ⟨k, hk⟩ : ∃ k, d.stable (d.approx k) := by
    by_contra h
    exact noBadMark d.orbit hw (d.shortRelations (fun k hstable => h ⟨k, hstable⟩))
  exact ⟨d.approx k, Submodule.eq_of_le_of_finrank_le (d.maximal k hk) (d.reduction k)⟩

theorem theorem4_2_proof {w : Prop} (hw : w) (d : OddTests w M) :
    M.conn = M.mt := by
  obtain ⟨r, equation⟩ := orbitDescent_proof hw d
  have line := d.plucker r equation
  have noMove := noBadMark d.columns hw
  have fixed : d.fixedTwist r := by
    by_contra h
    exact noMove (d.lineMark r line h)
  apply le_antisymm
  · intro g hg
    apply (d.mt3 g).mpr
    intro h
    by_contra hmove
    exact noMove (d.vectorMark g hg h hmove)
  · have h := d.hodgeLine r (d.purity r fixed)
    rw [line] at h
    exact h

theorem withRadical (eq : M.conn = M.mt) : Compared M :=
  ⟨eq, (congrArg M.radical eq).trans M.ruBaseChange⟩

theorem corollary4_8_proof {w : Prop} (hw : w) (d : OddPresentation w M) : Compared M :=
  withRadical (projectComparison d.project d.galoisImage d.hodgeImage
    (congrArg (fun G : Subgroup d.Y => (G : Set d.Y)) (theorem4_2_proof hw d.tests)))

theorem theorem5_1_proof (hc : Covered W p) (d : NumberField W p M) :
    M.conn = M.mt := by
  rcases hc with h | ⟨h, hw⟩
  · exact corollary3_5_proof (d.two h)
  · exact (corollary4_8_proof hw (d.odd h hw)).1

/-- The return bound and the small index force an orbit of rank at most
one. The primitive column has a unit coordinate. -/
theorem eventualHodge {hodgeAt : ℕ → Prop} (d : ReturnData hodgeAt) :
    ∃ N, ∀ k ≥ N, hodgeAt k := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, d.close k := by
    by_contra h
    push Not at h
    exact noBadMark d.marks trivial (d.subsequence h)
  obtain ⟨L, hL⟩ := d.orbitBound
  refine ⟨max N L, fun k hk => ?_⟩
  have small := (d.saturation k (hN k (le_of_max_le_left hk))).trans_lt
    (hL k (le_of_max_le_right hk))
  have hr : d.rank k ≤ 1 := by
    by_contra hn
    have big := Nat.lt_of_not_le hn
    have hl : d.scale k ≤ d.scale k * (d.rank k - 1) :=
      Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt big)
    exact small.not_ge (Nat.pow_le_pow_right (by decide) hl)
  apply d.mt3 k
  rw [← corollary3_5_proof (d.dyadic k)]
  exact d.unitColumn k hr

/-- Coefficientwise vanishing at the algebraic points passes to the given
generic point and contradicts the existence of a proper marked germ. -/
theorem germFull {continues : Prop} (d : Germ continues) : continues := by
  obtain ⟨N, hN⟩ := eventualHodge d.returns
  by_contra hproper
  obtain ⟨n, a, f, hlin, ⟨i, hne⟩, L, hL⟩ := d.bps hproper
  apply d.genericity (f i) _ hne
  apply d.continuity
  refine ⟨max N L, fun k hk => ?_⟩
  exact Fintype.linearIndependent_iff.mp hlin (fun j => d.eval (f j) k)
    (hL k (le_of_max_le_right hk) (hN k (le_of_max_le_left hk))) i

/-- The two directions use different arguments. Persistence transports a
generic detector to the closed point. A special detector gives a flat
section via arithmetic fixation and then the theorem of the fixed part. -/
theorem specialize (hc : Covered W p) (s : Spread W p M) : M.conn = M.mt := by
  have eq := theorem5_1_proof hc s.closedPoint
  have groupEq := s.hilbert.symm.trans eq
  refine groupEq.trans (le_antisymm ?_ ?_)
  · intro g hg
    exact (s.mtGeneric g).mpr fun h hh =>
      (s.mtSpecial g).mp hg h (germFull (s.descent h hh))
  · intro g hg
    apply (s.mtSpecial g).mpr
    intro h hh
    have fixes : ∀ a ∈ M.conn, s.fixes a h := by
      rw [groupEq]
      exact fun a ha => (s.mtSpecial a).mp ha h hh
    exact (s.mtGeneric g).mp hg h (s.fixedPart h (s.monodromy h fixes) hh)

theorem theoremA_proof (hc : Covered W p) (d : Presentation W p M) : Compared M :=
  withRadical (projectComparison d.project d.galoisImage d.hodgeImage
    (congrArg (fun G : Subgroup d.Y => (G : Set d.Y)) (specialize hc d.spread)))

end MixedMT
