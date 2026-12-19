-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Proofs.Exterior
public import MixedMT.Proofs.Equations

/-!
# The determinant line of the equation space

In the polynomial representation of Theorem 4.2, preserving the top
exterior line is equivalent to preserving the equations. We use the
kernel of right exterior multiplication to reconstruct the subspace.
The criterion includes degree zero.
-/

@[expose] public section

open Module

noncomputable section
namespace MixedMT.DetQuotient

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Submodule K V) [FiniteDimensional K B]

/-- The determinant line in the exterior power of the ambient space. -/
def determinantLine : Submodule K (⋀[K]^(finrank K B) V) :=
  LinearMap.range (exteriorPower.map (finrank K B) B.subtype)

theorem line_finrank : finrank K (determinantLine B) = 1 := by
  rw [determinantLine, LinearMap.finrank_range_of_inj
    (exteriorPower.map_injective_field B.injective_subtype), exteriorPower.finrank_eq,
    Nat.choose_self]

/-- The wedge kernel of *any* nonzero point on the determinant line recovers B. -/
theorem kernel_of_line {v : ⋀[K]^(finrank K B) V}
    (hv : v ∈ determinantLine B) (hne : v ≠ 0) : LinearMap.ker (wedgeOne v) = B := by
  obtain ⟨b, rfl⟩ := hv
  apply wedge_kernel B rfl
  rintro rfl
  exact hne (map_zero _)

variable (g : V ≃ₗ[K] V)

/-- A single nonzero vector mapped back into the determinant line
already forces stabilization of the underlying subspace. -/
theorem stabilize_of_vector {v : ⋀[K]^(finrank K B) V} (hv : v ∈ determinantLine B)
    (hne : v ≠ 0) (hgv : exteriorPower.map (finrank K B) g.toLinearMap v ∈ determinantLine B) :
    B.map g.toLinearMap = B := by
  apply Submodule.eq_of_le_of_finrank_le _ (g.finrank_map_eq B).symm.le
  have hne' : exteriorPower.map (finrank K B) g.toLinearMap v ≠ 0 :=
    (map_ne_zero_iff _ (exteriorPower.map_injective_field g.injective)).mpr hne
  rintro _ ⟨x, hx, rfl⟩
  have hx' : wedgeOne v x = 0 := by
    rw [← LinearMap.mem_ker, kernel_of_line B hv hne]
    exact hx
  rw [← kernel_of_line B hgv hne', LinearMap.mem_ker, ← map_wedgeOne, hx', map_zero]

omit [FiniteDimensional K B] in
/-- Restrict the automorphism to the invariant subspace and then take
the exterior power. Its image still lies on the same line. -/
theorem map_line_le (h : B.map g.toLinearMap = B) :
    (determinantLine B).map (exteriorPower.map (finrank K B) g.toLinearMap) ≤
      determinantLine B := by
  have hf : ∀ x ∈ B, g.toLinearMap x ∈ B := by
    intro x hx
    exact h ▸ (show g.toLinearMap x ∈ B.map g.toLinearMap from ⟨x, hx, rfl⟩)
  let f : B →ₗ[K] B := g.toLinearMap.restrict hf
  have hs : B.subtype.comp f = g.toLinearMap.comp B.subtype := rfl
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  refine ⟨exteriorPower.map (finrank K B) f b, ?_⟩
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hs, exteriorPower.map_comp,
    LinearMap.comp_apply]

/-- Plücker criterion for a finite dimensional subspace of any vector space. -/
theorem stabilizes_line_iff :
    (determinantLine B).map (exteriorPower.map (finrank K B) g.toLinearMap) =
    determinantLine B ↔ B.map g.toLinearMap = B := by
  constructor
  · intro h
    have hne : Nontrivial (determinantLine B) := by
      unfold determinantLine
      apply (Module.finrank_pos_iff (R := K)).mp
      change 0 < finrank K (determinantLine B)
      rw [line_finrank]
      exact Nat.zero_lt_one
    obtain ⟨v, hv⟩ := exists_ne (0 : determinantLine B)
    apply stabilize_of_vector B g v.property (fun hz ↦ hv (Subtype.ext hz))
    exact h.le ⟨v.val, v.property, rfl⟩
  · intro h
    have hle := map_line_le B g h
    unfold determinantLine at hle ⊢
    apply Submodule.eq_of_le_of_finrank_le hle
    have hi : Function.Injective ((exteriorPower.map (finrank K B) g.toLinearMap).comp
        (exteriorPower.map (finrank K B) B.subtype)) :=
      (exteriorPower.map_injective_field (n := finrank K B) (f := g.toLinearMap)
        g.injective).comp (exteriorPower.map_injective_field B.injective_subtype)
    rw [← LinearMap.range_comp, LinearMap.finrank_range_of_inj hi,
      LinearMap.finrank_range_of_inj (exteriorPower.map_injective_field B.injective_subtype)]

/-- Stabilizer in a chosen family of linear automorphisms. -/
def lineStabilizer {X : Type*} (right : X → V ≃ₗ[K] V) : Set X :=
  {g | (determinantLine B).map (exteriorPower.map (finrank K B) (right g).toLinearMap) =
    determinantLine B}

end MixedMT.DetQuotient

namespace MixedMT.Equations

open MixedMT.DetQuotient

variable {K X V : Type} [Field K] [Group X] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The Plücker step of Theorem 4.2. A rational candidate extending to
the equation space has exactly H as the stabilizer of its determinant
line. Density and the degree bound cutting out H are explicit. -/
theorem plucker {R : Type} (extended : R → Submodule K V)
    (ev : X → Module.Dual K V) (A H : Subgroup X)
    (right : X → V ≃ₗ[K] V) (formula : ∀ g x f, ev x (right g f) = ev (x*g) f)
    (dense : ∀ f, (∀ a ∈ A, ev a f = 0) ↔ ∀ h ∈ H, ev h f = 0)
    (cuts : ∀ x, (∀ f, (∀ h ∈ H, ev h f = 0) → ev x f = 0) → x ∈ H)
    (r : R) (hr : extended r = equations ev A) :
    lineStabilizer (extended r) right = (H : Set X) := by
  rw [hr]
  ext g
  exact (stabilizes_line_iff (equations ev A) (right g)).trans
    (stabilizer ev A H right formula dense cuts g).symm

end MixedMT.Equations
