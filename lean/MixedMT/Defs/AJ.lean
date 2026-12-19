-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Integral Abel–Jacobi data

Coefficients for a list of length `s` are `Fin s → ℤ`, extended to the p-adic
integers by the tensor product. The target of the continuous Abel–Jacobi
map uses the torsion-free quotient of the cohomology of the variety.
The geometric inputs below concern the extension with supports, the
comparison marking and the two connecting homomorphisms. They do not
identify the two Abel–Jacobi kernels.
-/

@[expose] public section

open scoped TensorProduct

namespace MixedMT

/-- The local map for a list of cycles, with its cohomology target. -/
structure AJLocal (p : ℕ) [Fact p.Prime] (s : ℕ) where
  target : Type
  [add : AddCommGroup target]
  [mod : Module ℤ_[p] target]
  map : (ℤ_[p] ⊗[ℤ] (Fin s → ℤ)) →ₗ[ℤ_[p]] target

attribute [instance] AJLocal.add AJLocal.mod

/-- Evaluate the continuous map at an integral combination of cycles. -/
noncomputable def AJLocal.atInt {p s : ℕ} [Fact p.Prime] (a : AJLocal p s)
    (n : Fin s → ℤ) : a.target :=
  a.map (1 ⊗ₜ[ℤ] n)

/-- The rational equations for the Hodge subspace, evaluated on lattice
vectors. Their codomain is a rational vector space. -/
noncomputable def hodgeEquations {E : Type} [AddCommGroup E]
    (H : Submodule ℚ (ℚ ⊗[ℤ] E)) : E →ₗ[ℤ] ((ℚ ⊗[ℤ] E) ⧸ H) :=
  (H.mkQ.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℚ E 1)

/-- Intersection of a rational Hodge subspace with its ambient integral lattice. -/
noncomputable def integralHodge {E : Type} [AddCommGroup E]
    (H : Submodule ℚ (ℚ ⊗[ℤ] E)) : Submodule ℤ E :=
  LinearMap.ker (hodgeEquations H)

/-- Rationalization of the completed lattice. -/
noncomputable def ajRationalize (p : ℕ) [Fact p.Prime] (E : Type) [AddCommGroup E] :
    (ℤ_[p] ⊗[ℤ] E) →ₗ[ℤ] (ℚ_[p] ⊗[ℤ] E) :=
  (IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]).toLinearMap.rTensor E

/-- Inputs of the extension argument. Here `GC` is the identity component
of the arithmetic closure on the ambient mixed realization and `MT` is
the scalar extension of the Mumford–Tate group. The ambient group `X`
need not preserve the extension subspace. The arithmetic image does,
and acts trivially on the coefficient quotient.

The comparison of the two groups is a separate theorem input. The
connecting maps and the Hodge interpretation of invariants are used
in the form of Jannsen's Lemmas 9.2 and 9.4 and (MT3), respectively. -/
structure AJExtension {p s : ℕ} [Fact p.Prime] {X : Type} [Group X]
    (GC MT : Subgroup X) {J : Type} [AddCommGroup J]
    (aj : (Fin s → ℤ) →ₗ[ℤ] J) (a : AJLocal p s) where
  E : Type
  [add : AddCommGroup E]
  [free : Module.Free ℤ E]
  [finite : Module.Finite ℤ E]
  proj : E →ₗ[ℤ] (Fin s → ℤ)
  onto : Function.Surjective proj
  hodge : Submodule ℚ (ℚ ⊗[ℤ] E)
  /-- Negative weight of the kernel rules out nonzero Hodge classes there. -/
  weight : ∀ x ∈ hodge, proj.baseChange ℚ x = 0 → x = 0
  betti : LinearMap.ker aj = (integralHodge hodge).map proj
  V : Type
  [action : MulAction X V]
  mark : (ℚ_[p] ⊗[ℤ] E) → V
  injective : Function.Injective mark
  image : Subgroup X
  /-- Zariski closedness of vector stabilizers. -/
  density : ∀ v : V, (∀ g ∈ image, g • v = v) → ∀ c ∈ GC, c • v = v
  normal : ∀ g ∈ image, ∀ c ∈ GC, g⁻¹ * c * g ∈ GC
  equivariant : ∀ g ∈ image, ∀ x, ∃ y, mark y = g • mark x ∧
    proj.baseChange ℚ_[p] y = proj.baseChange ℚ_[p] x
  observable : ∀ x, (∀ g ∈ MT, g • mark x = mark x) ↔
    (hodgeEquations hodge).baseChange ℚ_[p] x = 0
  etale : ∀ n, a.map n = 0 ↔ ∃ e,
    proj.baseChange ℤ_[p] e = n ∧
    ∀ g ∈ image, g • mark (ajRationalize p E e) = mark (ajRationalize p E e)

attribute [instance] AJExtension.add AJExtension.free AJExtension.finite AJExtension.action

end MixedMT
