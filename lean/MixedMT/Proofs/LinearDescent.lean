-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear descent for Hodge classes

The target of the comparison is a rational vector viewed inside the
extended grade. A vector with arbitrary local coefficients need not descend.
The same image test applies to the rational identity in the section problem.
-/

public section
open scoped TensorProduct
namespace MixedMT
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B] (L : Type) [Field L] [Algebra K L]

theorem rationalEmbedding : Function.Injective (TensorProduct.mk K L V 1) := by
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := V)
    (Algebra.linearMap K L) (algebraMap K L).injective
  intro x y h
  apply (TensorProduct.lid K V).symm.injective
  apply hi
  simpa only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply,
    map_one, TensorProduct.mk_apply] using h

/-- Rational solvability of a linear system can be tested over any extension.
Apply the quotient map before using injectivity on rational points. -/
theorem preimageAfterExtension (f : V →ₗ[K] B) (y : B) :
    (∃ x, f x = y) ↔ ∃ x, f.baseChange L x = (1 : L) ⊗ₜ[K] y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(1 : L) ⊗ₜ[K] x, LinearMap.baseChange_tmul _ _ _⟩
  · rintro ⟨x, hx⟩
    let q := (LinearMap.range f).mkQ
    have hq : q.comp f = 0 := by
      ext z
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    have h : q y = 0 := by
      apply rationalEmbedding (K := K) L
      rw [map_zero, TensorProduct.mk_apply, ← LinearMap.baseChange_tmul, ← hx,
        ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hq]
      simp
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mp h

/-- The scalar extension hypothesis in Remark 1.1, including the restriction
to a subspace, applied there to Hodge maps and the identity endomorphism. -/
theorem sectionAfterExtension (f : V →ₗ[K] B) (H : Submodule K V) (y : B) :
    (∃ x ∈ H, f x = y) ↔ ∃ x ∈ H.baseChange L, f.baseChange L x = (1 : L) ⊗ₜ[K] y := by
  rw [show (∃ x ∈ H, f x = y) ↔ ∃ x, (f.comp H.subtype) x = y from
    ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩, fun ⟨x, he⟩ => ⟨x, x.property, he⟩⟩,
    preimageAfterExtension L, LinearMap.baseChange_comp]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, ⟨x, rfl⟩, hx⟩
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, hx⟩

/-- The injectivity and descent steps of Proposition 7.2 for a rational
Hodge subspace H and its weight-zero projection. -/
theorem projectedHodgeVector (π : V →ₗ[K] B) (H : Submodule K V)
    (mono : Function.Injective (π.comp H.subtype)) (y : B)
    (e : L ⊗[K] V) (he : e ∈ H.baseChange L)
    (hm : π.baseChange L e = (1 : L) ⊗ₜ[K] y) :
    ∃! w, w ∈ H ∧ π w = y ∧ (1 : L) ⊗ₜ[K] w = e := by
  obtain ⟨w, hw, hy⟩ := (sectionAfterExtension L π H y).mpr ⟨e, he, hm⟩
  have hi : Function.Injective ((π.comp H.subtype).baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ mono
  rw [LinearMap.baseChange_comp] at hi
  have heq : (1 : L) ⊗ₜ[K] w = e := by
    obtain ⟨v, rfl⟩ := he
    have hv : (1 : L) ⊗ₜ[K] (⟨w, hw⟩ : H) = v := by
      apply hi
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, hm]
      exact congrArg (fun t => (1 : L) ⊗ₜ[K] t) hy
    exact (LinearMap.baseChange_tmul H.subtype (1 : L) (⟨w, hw⟩ : H)).symm.trans
      (congrArg _ hv)
  exact ⟨w, ⟨hw, hy, heq⟩, fun z hz => rationalEmbedding L (hz.2.2.trans heq.symm)⟩

end MixedMT
