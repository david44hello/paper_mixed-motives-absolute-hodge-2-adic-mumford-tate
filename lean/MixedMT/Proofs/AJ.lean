-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Defs.AJ
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Stability

/-!
# Abel–Jacobi kernels and orders

The geometric inputs are recorded in `AJExtension`. The argument below uses
the connected group comparison to compute full arithmetic invariants.
Flatness then identifies the integral kernel, without saturating its image
in the coefficient lattice. Finally, tensoring a cyclic presentation
detects exactly the torsion lost at a given prime.
-/

@[expose] public section

open scoped TensorProduct
namespace MixedMT

section Lattices
variable {E F : Type} [AddCommGroup E] [AddCommGroup F]

/-- A flat change of coefficients preserves the kernel as a submodule
of the extended source, even when the target has torsion. -/
private theorem aj_ker_baseChange (R : Type) [CommRing R] [Module.Flat ℤ R] (f : E →ₗ[ℤ] F) :
    LinearMap.ker (f.baseChange R) = (LinearMap.ker f).baseChange R :=
  Module.Flat.ker_lTensor_eq R R f

theorem aj_map_baseChange (R : Type) [CommRing R] (L : Submodule ℤ E) (f : E →ₗ[ℤ] F) :
    (L.map f).baseChange R = (L.baseChange R).map (f.baseChange R) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩

theorem mem_integralHodge (H : Submodule ℚ (ℚ ⊗[ℤ] E)) (x : E) :
    x ∈ integralHodge H ↔ (1 : ℚ) ⊗ₜ[ℤ] x ∈ H :=
  Submodule.Quotient.mk_eq_zero H

/-- A vector in the completed lattice satisfies the rational equations over
the local field precisely when it belongs to the completed integral kernel.
Tensoring the coefficient inclusion with the rational quotient is injective. -/
theorem aj_lattice_intersection (p : ℕ) [Fact p.Prime]
    (H : Submodule ℚ (ℚ ⊗[ℤ] E)) (e : ℤ_[p] ⊗[ℤ] E) :
    (hodgeEquations H).baseChange ℚ_[p] (ajRationalize p E e) = 0 ↔
    e ∈ (integralHodge H).baseChange ℤ_[p] := by
  let Q := (ℚ ⊗[ℤ] E) ⧸ H
  let _ : Module.Flat ℤ Q := Module.Flat.trans ℤ ℚ Q
  let inc := (IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]).toLinearMap
  have hi : Function.Injective inc := fun _ _ h ↦ Subtype.ext h
  have ht : Function.Injective (ajRationalize p Q) :=
    Module.Flat.rTensor_preserves_injective_linearMap inc hi
  have comm : ajRationalize p Q ((hodgeEquations H).baseChange ℤ_[p] e) =
      (hodgeEquations H).baseChange ℚ_[p] (ajRationalize p E e) := by
    exact DFunLike.congr_fun ((LinearMap.rTensor_comp_lTensor ℤ_[p] inc
      (hodgeEquations H)).trans (LinearMap.lTensor_comp_rTensor ℤ_[p] inc
      (hodgeEquations H)).symm) e
  rw [integralHodge, ← aj_ker_baseChange, LinearMap.mem_ker, ← comm]
  exact (ajRationalize p Q).map_eq_zero_iff ht

/-- Tensoring an integral lattice with the rationals does not kill vectors. -/
theorem aj_tmul_one_injective [Module.Free ℤ E] :
    Function.Injective (TensorProduct.mk ℤ ℚ E 1) := by
  have inj : Function.Injective (Algebra.linearMap ℤ ℚ) := Int.cast_injective
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := E)
    (Algebra.linearMap ℤ ℚ) inj
  intro x y hxy
  apply (TensorProduct.lid ℤ E).symm.injective
  apply hi
  simpa only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    Algebra.linearMap_apply, map_one, TensorProduct.mk_apply] using hxy

end Lattices

variable {s : ℕ} {J : Type} [AddCommGroup J]
  {p : ℕ} [Fact p.Prime] {X : Type} [Group X]
  {GC MT : Subgroup X} {aj : (Fin s → ℤ) →ₗ[ℤ] J} {a : AJLocal p s}

namespace AJExtension

/-- The negative weight condition first gives integral injectivity. -/
theorem projection_injective (D : AJExtension GC MT aj a) :
    Function.Injective (D.proj.comp (integralHodge D.hodge).subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change D.proj x.val = 0 at hx
  apply Subtype.ext
  change x.val = 0
  apply aj_tmul_one_injective
  rw [map_zero]
  apply D.weight _ ((mem_integralHodge D.hodge x.val).mp x.property)
  rw [LinearMap.baseChange_tmul, hx, TensorProduct.tmul_zero]

/-- The projection separates local Hodge vectors after scalar extension. -/
theorem projection_rigid (D : AJExtension GC MT aj a) {x y : ℚ_[p] ⊗[ℤ] D.E}
    (hx : (hodgeEquations D.hodge).baseChange ℚ_[p] x = 0)
    (hy : (hodgeEquations D.hodge).baseChange ℚ_[p] y = 0)
    (he : D.proj.baseChange ℚ_[p] x = D.proj.baseChange ℚ_[p] y) :
    x = y := by
  have lift : ∀ z, (hodgeEquations D.hodge).baseChange ℚ_[p] z = 0 →
      z ∈ (integralHodge D.hodge).baseChange ℚ_[p] := by
    rw [integralHodge, ← aj_ker_baseChange]
    exact fun _ hz ↦ hz
  obtain ⟨u, rfl⟩ := lift x hx
  obtain ⟨v, rfl⟩ := lift y hy
  have hinj : Function.Injective
      ((D.proj.comp (integralHodge D.hodge).subtype).baseChange ℚ_[p]) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ D.projection_injective
  rw [LinearMap.baseChange_comp] at hinj
  exact congrArg _ (hinj he)

/-- Normality preserves the connected fixed space. The image of each orbit
under the projection is constant, so injectivity makes each orbit a point. -/
theorem full_invariants (D : AJExtension GC MT aj a) (hcomp : GC = MT)
    (x : ℚ_[p] ⊗[ℤ] D.E) :
    (∀ g ∈ D.image, g • D.mark x = D.mark x) ↔
      (hodgeEquations D.hodge).baseChange ℚ_[p] x = 0 := by
  subst GC
  constructor
  · exact fun h ↦ (D.observable x).mp (D.density _ h)
  intro hx g hg
  obtain ⟨y, hy, hproj⟩ := D.equivariant g hg x
  have hfix : ∀ c ∈ MT, c • D.mark y = D.mark y := by
    intro c hc
    rw [hy]
    have h := (D.observable x).mpr hx _ (D.normal g hg c hc)
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h
    exact h
  rw [← hy, D.projection_rigid ((D.observable y).mp hfix) hx hproj]

/-- The two connecting homomorphisms have the same integral relations
after base change. No saturation of the projected lattice is used. -/
theorem kernel_comparison (D : AJExtension GC MT aj a) (hcomp : GC = MT) :
    LinearMap.ker a.map = (LinearMap.ker aj).baseChange ℤ_[p] := by
  rw [D.betti, aj_map_baseChange]
  ext n
  rw [LinearMap.mem_ker, D.etale, Submodule.mem_map]
  simp only [D.full_invariants hcomp, aj_lattice_intersection, and_comm]

end AJExtension

section Orders

/-- Base change of the cyclic relation module gives the exact vanishing
test. Its generator is zero for an element of infinite order. -/
theorem aj_tmul_eq_zero_iff (p : ℕ) [Fact p.Prime] (x : J) :
    (1 : ℤ_[p]) ⊗ₜ[ℤ] x = 0 ↔ (addOrderOf x).Coprime p := by
  let f := LinearMap.toSpanSingleton ℤ J x
  have hk : LinearMap.ker f = Submodule.span ℤ {(addOrderOf x : ℤ)} := by
    ext n
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton, addOrderOf_dvd_iff_zsmul_eq_zero]
    rfl
  have hfx : f 1 = x := LinearMap.toSpanSingleton_apply_one _ _ _
  have test : (1 : ℤ_[p]) ⊗ₜ[ℤ] x = 0 ↔
      (1 : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ) ∈ LinearMap.ker (f.baseChange ℤ_[p]) := by
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, hfx]
  rw [test, aj_ker_baseChange, hk, Submodule.baseChange_span, Set.image_singleton,
    TensorProduct.mk_apply, Submodule.mem_span_singleton]
  let e := TensorProduct.AlgebraTensorModule.rid ℤ ℤ_[p] ℤ_[p]
  simp only [← e.injective.eq_iff, map_smul, e, TensorProduct.AlgebraTensorModule.rid_tmul,
    zsmul_eq_mul, Int.cast_natCast, mul_one, one_smul, smul_eq_mul]
  rw [Nat.coprime_comm, ← PadicInt.norm_natCast_eq_one_iff,
    ← PadicInt.isUnit_iff, isUnit_iff_dvd_one, dvd_def]
  exact exists_congr fun y ↦ by rw [mul_comm, eq_comm]

/-- Apply the cyclic test to an integral combination of cycles. -/
theorem aj_order_test (hk : LinearMap.ker a.map = (LinearMap.ker aj).baseChange ℤ_[p])
    (n : Fin s → ℤ) :
    a.atInt n = 0 ↔ (addOrderOf (aj n)).Coprime p := by
  rw [AJLocal.atInt, ← LinearMap.mem_ker, hk, ← aj_ker_baseChange,
    LinearMap.mem_ker, LinearMap.baseChange_tmul, aj_tmul_eq_zero_iff]

theorem AJLocal.atInt_nsmul (a : AJLocal p s) (m : ℕ) (n : Fin s → ℤ) :
    a.atInt (m • n) = m • a.atInt n := by
  change a.map (TensorProduct.mk ℤ ℤ_[p] (Fin s → ℤ) 1 (m • n)) = _
  rw [map_nsmul, map_nsmul]
  rfl

/-- A multiple killed locally has a further multiple killed over the
integers. The additional multiplier is prime to the local prime. -/
theorem aj_infinite_order (hk : LinearMap.ker a.map = (LinearMap.ker aj).baseChange ℤ_[p])
    (n : Fin s → ℤ) :
    addOrderOf (aj n) = 0 ↔ addOrderOf (a.atInt n) = 0 := by
  constructor
  · intro h
    let m := addOrderOf (a.atInt n)
    have hm : a.atInt (m • n) = 0 := by
      rw [AJLocal.atInt_nsmul]
      exact addOrderOf_nsmul_eq_zero _
    have hc := (aj_order_test hk _).mp hm
    rw [map_nsmul] at hc
    have hd : addOrderOf (m • aj n) ≠ 0 := by
      intro hz
      rw [hz, Nat.coprime_zero_left] at hc
      exact (Fact.out : p.Prime).ne_one hc
    have he : addOrderOf (aj n) ∣ addOrderOf (m • aj n) * m := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul]
      exact addOrderOf_nsmul_eq_zero _
    rw [h, zero_dvd_iff] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  · intro h
    have hm : a.atInt (addOrderOf (aj n) • n) = 0 := by
      rw [aj_order_test hk, map_nsmul, addOrderOf_nsmul_eq_zero]
      simp
    rw [AJLocal.atInt_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, h, zero_dvd_iff] at hm
    exact hm

end Orders

/-- Finite rank-nullity over the two coefficient domains. The codomain
can be arbitrary since only the source has to be finite. -/
private theorem aj_rank_nullity {R U V : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup U] [Module R U] [Module.Finite R U]
    [AddCommGroup V] [Module R V] (f : U →ₗ[R] V) :
    Module.finrank R (LinearMap.range f) + Module.finrank R (LinearMap.ker f) =
    Module.finrank R U := by
  unfold Module.finrank
  rw [← Cardinal.toNat_add (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _),
    LinearMap.rank_range_add_rank_ker]

/-- Corollary D, including the order assertion for every integral combination. -/
theorem corollaryD_proof (D : AJExtension GC MT aj a) (hcomp : GC = MT) :
    LinearMap.ker a.map = (LinearMap.ker aj).baseChange ℤ_[p] ∧
    ∀ n : Fin s → ℤ, addOrderOf (aj n) = 0 ↔ addOrderOf (a.atInt n) = 0 :=
  ⟨D.kernel_comparison hcomp, aj_infinite_order (D.kernel_comparison hcomp)⟩

/-- Corollary 9.1(1). Infinite order is coded by zero, never coprime to p. -/
theorem corollary9_1_1_proof (D : AJExtension GC MT aj a) (hcomp : GC = MT)
    (n : Fin s → ℤ) :
    a.atInt n = 0 ↔ (addOrderOf (aj n)).Coprime p :=
  aj_order_test (D.kernel_comparison hcomp) n

/-- Corollary 9.1(2). For a nonzero class take a prime dividing its order,
including any prime when the order is infinite. -/
theorem corollary9_1_2_proof (family : ∀ q : ℕ, [Fact q.Prime] → AJLocal q s)
    (hall : ∀ (q : ℕ) [Fact q.Prime],
      LinearMap.ker (family q).map = (LinearMap.ker aj).baseChange ℤ_[q])
    (n : Fin s → ℤ) :
    aj n = 0 ↔ ∀ (q : ℕ) [Fact q.Prime], (family q).atInt n = 0 := by
  constructor
  · intro h q hq
    rw [aj_order_test (hall q), h]
    simp
  · intro h
    apply AddMonoid.addOrderOf_eq_one_iff.mp
    by_contra hn
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
    let _ : Fact q.Prime := ⟨hq⟩
    exact (hq.coprime_iff_not_dvd.mp ((aj_order_test (hall q) n).mp (h q)).symm) hd

/-- Corollary 9.1(3). -/
theorem corollary9_1_3_proof (D : AJExtension GC MT aj a) (hcomp : GC = MT)
    (n : Fin s → ℤ) :
    addOrderOf (aj n) = 0 ↔ addOrderOf (a.atInt n) = 0 :=
  (corollaryD_proof D hcomp).2 n

/-- Corollary 9.1(4). Flatness preserves the kernel rank. Both image
ranks are obtained by subtracting it from the size of the list. -/
theorem corollary9_1_4_proof (D : AJExtension GC MT aj a) (hcomp : GC = MT) :
    Module.finrank ℤ (LinearMap.range aj) =
    Module.finrank ℤ_[p] (LinearMap.range a.map) := by
  have hl := aj_rank_nullity a.map
  rw [D.kernel_comparison hcomp, ← (Submodule.toBaseChange.toLinearEquiv
    ℤ_[p] (LinearMap.ker aj)).finrank_eq, Module.finrank_baseChange,
    Module.finrank_baseChange] at hl
  exact Nat.add_right_cancel ((aj_rank_nullity aj).trans hl.symm)

end MixedMT
