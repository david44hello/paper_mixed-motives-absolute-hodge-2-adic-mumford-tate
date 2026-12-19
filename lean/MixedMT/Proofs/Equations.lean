-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Detecting the mixed group in a single degree space

The vector space V can be any right-translation representation of
functions on the ambient group. The evaluation formula is required for
the group elements under consideration. All matrix blocks, including the
Tate coordinate, can occur in a single function.
-/

@[expose] public section
namespace MixedMT.Equations
variable {K X V : Type} [Field K] [Group X] [AddCommGroup V] [Module K V]

/-- The orbit of evaluation at one consists of evaluations at arithmetic
elements. The equations form the annihilator of its linear span. -/
def equations (ev : X → Module.Dual K V) (A : Subgroup X) : Submodule K V where
  carrier := {f | ∀ L ∈ Submodule.span K (ev '' (A : Set X)), L f = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro f g hf hg L h
    rw [map_add, hf L h, hg L h, add_zero]
  smul_mem' := by
    intro c f hf L h
    rw [map_smul, hf L h, smul_zero]

theorem annihilator (ev : X → Module.Dual K V) (A : Subgroup X) (f : V) :
    f ∈ equations ev A ↔ ∀ a ∈ A, ev a f = 0 := by
  constructor
  · exact fun h a ha => h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h L hL
    induction hL using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact h a ha
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => exact (congrArg₂ (· + ·) h₁ h₂).trans (zero_add _)
    | smul c _ _ h₁ => exact (congrArg (c • ·) h₁).trans (smul_zero c)

/-- A translation preserving the equation space takes the identity to a
zero of all equations. Conversely, translating by any element of the
closure preserves the equations by multiplication in the group. -/
theorem translationCriterion (ev : X → Module.Dual K V) (A H : Subgroup X)
    (right : X → V ≃ₗ[K] V) (formula : ∀ g x f, ev x (right g f) = ev (x*g) f)
    (dense : ∀ f, (∀ a ∈ A, ev a f = 0) ↔ ∀ h ∈ H, ev h f = 0)
    (cuts : ∀ x, (∀ f, (∀ h ∈ H, ev h f = 0) → ev x f = 0) → x ∈ H)
    (g : X) : g ∈ H ↔ ∀ f ∈ equations ev A, right g f ∈ equations ev A := by
  constructor
  · intro hg f hf
    apply (annihilator ev A _).mpr
    apply (dense _).mpr
    intro x hx
    rw [formula]
    exact (dense _).mp ((annihilator ev A f).mp hf) _ (H.mul_mem hx hg)
  · intro h
    apply cuts
    intro f hf
    have translated := h f ((annihilator ev A f).mpr ((dense f).mpr hf))
    have van := (annihilator ev A _).mp translated 1 A.one_mem
    rwa [formula, one_mul] at van

/-- Finite dimensionality upgrades containment to stabilization. This
also handles the zero equation space without choosing an exterior line. -/
theorem stabilizer [FiniteDimensional K V] (ev : X → Module.Dual K V) (A H : Subgroup X)
    (right : X → V ≃ₗ[K] V) (formula : ∀ g x f, ev x (right g f) = ev (x*g) f)
    (dense : ∀ f, (∀ a ∈ A, ev a f = 0) ↔ ∀ h ∈ H, ev h f = 0)
    (cuts : ∀ x, (∀ f, (∀ h ∈ H, ev h f = 0) → ev x f = 0) → x ∈ H)
    (g : X) : g ∈ H ↔ (equations ev A).map (right g).toLinearMap = equations ev A := by
  rw [translationCriterion ev A H right formula dense cuts]
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨f, hf, rfl⟩
      exact h f hf
    · exact le_of_eq ((right g).finrank_map_eq _).symm
  · intro he f hf
    exact he ▸ (show right g f ∈ (equations ev A).map (right g).toLinearMap from
      ⟨f, hf, rfl⟩)

end MixedMT.Equations
