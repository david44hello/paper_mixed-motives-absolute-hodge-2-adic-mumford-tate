-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Defs.Absolute
public import MixedMT.Proofs.Comparison
import Mathlib.Tactic.Linarith

public section
namespace MixedMT
variable {W P : ℕ → Prop} {p : ℕ} {a : Conjugation}

theorem Full.covered (h : Full W P p) : Covered W p := by
  rcases h with h | ⟨ho, hw, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨ho, hw⟩

theorem Full.projective (h : Full W P p) : p = 2 ∨ (p ≠ 2 ∧ P p) := by
  rcases h with h | ⟨ho, _, hh⟩
  · exact Or.inl h
  · exact Or.inr ⟨ho, hh⟩

theorem persistence_proof (d : Flat) : d.everywhere ∧ d.global := by
  have cont := germFull d.germ
  exact ⟨cont, d.cover (d.positiveDefinite.of_injOn (d.bounded cont) (d.strict cont))⟩

theorem inLocalSpan {G : Type} {π : a.H → G} {z : G}
    (hc : Covered W p) (d : LocalGrade W P a G π z p) : a.etTarget p ∈ d.span := by
  apply (d.observable _).mp
  rw [← theorem5_1_proof hc d.targetData]
  apply d.transport
  rw [theorem5_1_proof hc d.sourceData]
  exact d.hodge

/-- Descend membership once, at two. The fixed rational projection then
identifies every other transported vector by injectivity on the local span. -/
theorem etaleConjugate (d : AtNumberField W P a) :
    ∃ v, ∀ q, Nat.Prime q → Full W P q → a.et q v = a.etTarget q := by
  let two := d.places 2 Nat.prime_two (Or.inl rfl)
  obtain ⟨v, hv⟩ := two.descend d.conjugate
    ⟨a.etTarget 2, inLocalSpan (Or.inl rfl) two, two.pure (Or.inl rfl)⟩
  refine ⟨v, fun q hq h => ?_⟩
  let localData := d.places q hq h.covered
  apply localData.strict (localData.rational v) (inLocalSpan h.covered localData)
  rw [localData.square, hv, localData.pure h.projective]

theorem numberFieldTransport_proof (d : AtNumberField W P a) :
    ∃! v, a.et 2 v = a.etTarget 2 ∧
      ∀ q, Nat.Prime q → Full W P q → a.et q v = a.etTarget q := by
  obtain ⟨v, h⟩ := etaleConjugate d
  have h2 := h 2 Nat.prime_two (Or.inl rfl)
  exact ⟨v, ⟨h2, h⟩, fun w hw => a.etMono 2 (hw.1.trans h2.symm)⟩

theorem graphComparison_proof {matched : Prop} (d : GraphTest matched) : matched := by
  have jump : d.jump := by
    by_contra h
    linarith only [d.positive, d.sizeOne, d.paired, d.sizeLow h]
  obtain ⟨c, hv, he⟩ := d.incidence.mp jump
  have hc : c = 1 := (mul_one c).symm.trans he
  rw [hc, one_smul] at hv
  exact d.compare hv.symm

theorem pointConjugate (d : AtNumberField W P a) : ∃ v, Compatible W P a v := by
  obtain ⟨v, hv⟩ := etaleConjugate d
  exact ⟨v, graphComparison_proof (d.graph v (hv 2 Nat.prime_two (Or.inl rfl))), hv⟩

theorem familyConjugate (d : Family W P a) : ∃ v, Compatible W P a v := by
  obtain ⟨everywhere, global⟩ := persistence_proof d.flat
  obtain ⟨v, hv, et⟩ := pointConjugate (d.algebraic global everywhere)
  have h := d.betti d.conjugateSection v (d.evaluateClosed.trans hv.symm)
  obtain ⟨w, hw, cont⟩ := d.fixedPart d.conjugateSection v h
  exact ⟨w, hw.trans d.evaluateGiven, fun p hp hp' => d.lisse global v w cont p hp (et p hp hp')⟩

/-- Descend from a determinant and a wedge. Only the wedge in the image
is pulled back. No lift of a Hodge vector through a mixed quotient is used. -/
theorem exteriorConjugate (d : Exterior W P a) : ∃ v, Compatible W P a v := by
  obtain ⟨b, hb, bet⟩ := familyConjugate d.detFamily
  obtain ⟨z, hz, zet⟩ := familyConjugate d.wedgeFamily
  have line := d.detLine b hb
  obtain ⟨v, rfl⟩ := d.image b line z hz
  refine ⟨v, d.monoD ?_, fun p hp hc => d.monoE p ?_⟩
  · rw [d.squareD b line, hb, d.targetD] at hz
    exact hz
  · have h := zet p hp hc
    rw [d.squareE p b line, bet p hp hc, d.targetE] at h
    exact h

theorem theoremB_proof (d : Exterior W P a) :
    ∃! v, a.dr v = a.drTarget ∧ a.et 2 v = a.etTarget 2 ∧
      ∀ q, Nat.Prime q → Full W P q → a.et q v = a.etTarget q := by
  obtain ⟨v, hv, et⟩ := exteriorConjugate d
  exact ⟨v, ⟨hv, et 2 Nat.prime_two (Or.inl rfl), et⟩,
    fun w hw => a.drMono (hw.1.trans hv.symm)⟩

end MixedMT
