-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import MixedMT.Proofs.Comparison

/-!
# Descent of a span of covectors from the annihilated subspace

The orbit calculation works with the largest stable subspace of a
kernel. The orbit span itself is recovered by duality. We use the
canonical identification of the extended dual with the dual of the
extended space.
-/

@[expose] public section
open Module TensorProduct
namespace MixedMT.Orbit
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (L : Type) [Field L] [Algebra K L]

noncomputable def compareDual : L ⊗[K] Dual K V ≃ₗ[L] Dual L (L ⊗[K] V) :=
  (TensorProduct.isBaseChange K V L).toDualBaseChange

theorem compare_eval (a : L) (f : Dual K V) (v : V) :
    compareDual L (a ⊗ₜ[K] f) ((1 : L) ⊗ₜ[K] v) = a * algebraMap K L (f v) :=
  (TensorProduct.isBaseChange K V L).toDualBaseChange_tmul a f v

omit [FiniteDimensional K V] in
theorem dimension (B : Submodule K V) : finrank L (B.baseChange L) = finrank K B := by
  rw [← (Submodule.toBaseChange.toLinearEquiv L B).finrank_eq, finrank_baseChange]

theorem annihilator_baseChange (B : Submodule K V) :
    (B.dualAnnihilator.baseChange L).map (compareDual L).toLinearMap =
      (B.baseChange L).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.baseChange_eq_span, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    change compareDual L ((1 : L) ⊗ₜ[K] f) ∈ (B.baseChange L).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator, Submodule.baseChange_eq_span]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨v, hv, rfl⟩ := hm
      change compareDual L ((1 : L) ⊗ₜ[K] f) ((1 : L) ⊗ₜ[K] v) = 0
      rw [compare_eval, (Submodule.mem_dualAnnihilator _).mp hf v hv, map_zero, mul_zero]
    | zero => exact map_zero _
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | smul c _ _ h₁ => rw [map_smul, h₁, smul_zero]
  · rw [LinearEquiv.finrank_map_eq, dimension]
    have hx := Subspace.finrank_add_finrank_dualAnnihilator_eq (B.baseChange L)
    rw [dimension, finrank_baseChange, ← Subspace.finrank_add_finrank_dualAnnihilator_eq B] at hx
    exact le_of_eq (Nat.add_left_cancel hx)

/-- For example, take D to be the span of the arithmetic orbit of a row. -/
theorem rational_span (D : Submodule L (Dual L (L ⊗[K] V)))
    (B : Submodule K V) (descent : D.dualCoannihilator = B.baseChange L) :
    D = (B.dualAnnihilator.baseChange L).map (compareDual L).toLinearMap := by
  rw [annihilator_baseChange, ← descent, Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- The degree-ideal argument in the general linear setting. A sequence
of rational approximants with no stable term would give a bad transport
test. The first stable term suffices. -/
theorem orbitSpan {w : Prop} (hw : w) (tests : Measurements w)
    (D : Submodule L (Dual L (L ⊗[K] V))) (B : ℕ → Submodule K V)
    (stable : ℕ → Prop)
    (rowTest : (∀ k, ¬stable k) → tests.bad)
    (maximal : ∀ k, stable k → (B k).baseChange L ≤ D.dualCoannihilator)
    (reduction : ∀ k, finrank L D.dualCoannihilator ≤ finrank K (B k)) :
    ∃ U : Submodule K (Dual K V),
      D = (U.baseChange L).map (compareDual L).toLinearMap := by
  obtain ⟨k, hk⟩ : ∃ k, stable k := by
    by_contra h
    exact noBadMark tests hw (rowTest fun k h' => h ⟨k, h'⟩)
  refine ⟨(B k).dualAnnihilator, rational_span L D _ ?_⟩
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le (maximal k hk)
  rw [dimension]
  exact reduction k

end MixedMT.Orbit
