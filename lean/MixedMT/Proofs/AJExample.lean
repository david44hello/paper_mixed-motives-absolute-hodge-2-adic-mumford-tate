-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Proofs.AJ
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# An index-two projection

An algebraic example of the hypotheses of the kernel comparison.
On a rank-two lattice, exchange the two coordinates and project by addition.
The diagonal is saturated, but its image is twice the coefficient lattice.
In coordinates (x,y) given by the sum and the second coordinate, the
involution is (x,y) ↦ (x,x−y). The example concerns the algebraic data
alone and makes no geometric realization claim.
-/

@[expose] public section

open scoped TensorProduct
noncomputable section
namespace MixedMT.IndexTwo

abbrev Coeff := Fin 1 → ℤ
abbrev Plane := Coeff × Coeff

def projection : Plane →ₗ[ℤ] Coeff :=
  LinearMap.fst ℤ Coeff Coeff + LinearMap.snd ℤ Coeff Coeff

def exchange : Plane ≃ₗ[ℤ] Plane := LinearEquiv.prodComm ℤ Coeff Coeff

def difference : Plane →ₗ[ℤ] Plane := exchange.toLinearMap - LinearMap.id

def line : Submodule ℚ (ℚ ⊗[ℤ] Plane) :=
  LinearMap.ker (difference.baseChange ℚ)

/-- The integral fixed vectors are exactly the points of the rational line
that belong to the original lattice. -/
theorem integral_line : integralHodge line = LinearMap.ker difference := by
  ext x
  rw [mem_integralHodge, line, LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker]
  exact (TensorProduct.mk ℤ ℚ Plane 1).map_eq_zero_iff aj_tmul_one_injective

theorem weight (x : ℚ ⊗[ℤ] Plane) (hx : x ∈ line)
    (hz : projection.baseChange ℚ x = 0) : x = 0 := by
  let diag : Coeff →ₗ[ℤ] Plane := LinearMap.id.prod LinearMap.id
  have h : diag.comp projection = exchange.toLinearMap + LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change (a + b, a + b) = (b + a, a + b)
    rw [add_comm b a]
  have e : (diag.comp projection).baseChange ℚ x = 0 := by
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hz, map_zero]
  change difference.baseChange ℚ x = 0 at hx
  rw [difference, LinearMap.baseChange_sub, LinearMap.sub_apply, LinearMap.baseChange_id,
    LinearMap.id_apply, sub_eq_zero] at hx
  rw [h, LinearMap.baseChange_add, LinearMap.add_apply, LinearMap.baseChange_id,
    LinearMap.id_apply, hx, ← two_smul ℚ x] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

def betti := ((LinearMap.ker difference).map projection).mkQ

theorem betti_zero_iff (n : Coeff) : betti n = 0 ↔ ∃ t : Coeff, t + t = n := by
  rw [betti, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨a, b⟩, hfix, hsum⟩
    change (b, a) - (a, b) = (0 : Plane) at hfix
    have hab : b = a := congrArg Prod.fst (sub_eq_zero.mp hfix)
    change a + b = n at hsum
    exact ⟨a, hab ▸ hsum⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t, t), sub_self (t, t), rfl⟩

theorem betti_order : addOrderOf (betti 1) = 2 := by
  rw [addOrderOf_eq_prime_iff, ← map_nsmul, betti_zero_iff, Ne, betti_zero_iff]
  refine ⟨⟨1, (two_smul ℕ (1 : Coeff)).symm⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h : a 0 + a 0 = 1 := congrFun ha 0
  omega

theorem betti_rank : Module.finrank ℤ (LinearMap.range betti) = 0 := by
  apply Module.IsTorsion.finrank_eq_zero
  rintro ⟨_, n, rfl⟩
  refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
  apply Subtype.ext
  change (2 : ℤ) • betti n = 0
  rw [← map_smul, betti_zero_iff]
  exact ⟨n, (two_smul ℤ n).symm⟩

variable (p : ℕ) [Fact p.Prime]

def localMap : AJLocal p 1 where
  target := (ℤ_[p] ⊗[ℤ] Coeff) ⧸
    ((LinearMap.ker (difference.baseChange ℤ_[p])).map (projection.baseChange ℤ_[p]))
  map := ((LinearMap.ker (difference.baseChange ℤ_[p])).map (projection.baseChange ℤ_[p])).mkQ

abbrev Space := ℚ_[p] ⊗[ℤ] Plane

def involution : Equiv.Perm (Space p) :=
  (exchange.baseChange ℤ ℚ_[p] Plane Plane).toEquiv

def symmetry : Subgroup (Equiv.Perm (Space p)) :=
  Subgroup.closure {involution p}

theorem fixed (x : Space p) :
    (∀ g ∈ symmetry p, g • x = x) ↔ difference.baseChange ℚ_[p] x = 0 := by
  rw [difference, LinearMap.baseChange_sub, LinearMap.sub_apply,
    LinearMap.baseChange_id, LinearMap.id_apply, sub_eq_zero]
  change (∀ g ∈ symmetry p, g • x = x) ↔ involution p • x = x
  constructor
  · exact fun h ↦ h _ (Subgroup.subset_closure (Set.mem_singleton _))
  · intro h
    have hle : symmetry p ≤ MulAction.stabilizer (Equiv.Perm (Space p)) x :=
      (Subgroup.closure_le (K := MulAction.stabilizer (Equiv.Perm (Space p)) x)).mpr
        (Set.singleton_subset_iff.mpr h)
    exact fun _ hg ↦ hle hg

theorem invariant (g : Equiv.Perm (Space p)) (hg : g ∈ symmetry p) :
    ∀ x, projection.baseChange ℚ_[p] (g • x) = projection.baseChange ℚ_[p] x := by
  induction hg using Subgroup.closure_induction with
  | mem t ht =>
    obtain rfl : t = involution p := ht
    have h : projection.comp exchange.toLinearMap = projection := by
      apply LinearMap.ext
      rintro ⟨a, b⟩
      exact add_comm b a
    intro x
    have h' := congrArg (fun f : Plane →ₗ[ℤ] Coeff ↦ f.baseChange ℚ_[p] x) h
    rw [LinearMap.baseChange_comp] at h'
    exact h'
  | one => simp
  | mul g h _ _ hg hh => intro x; rw [mul_smul, hg, hh]
  | inv g _ hg => intro x; simpa using (hg (g⁻¹ • x)).symm

theorem observable (x : Space p) :
    (∀ g ∈ symmetry p, g • x = x) ↔
      (hodgeEquations line).baseChange ℚ_[p] x = 0 := by
  rw [fixed, ← LinearMap.mem_ker, ← LinearMap.mem_ker]
  have eqker {N : Type} [AddCommGroup N] (f : Plane →ₗ[ℤ] N) :
      LinearMap.ker (f.baseChange ℚ_[p]) = (LinearMap.ker f).baseChange ℚ_[p] :=
    Module.Flat.ker_lTensor_eq ℚ_[p] ℚ_[p] f
  rw [eqker, eqker, ← integral_line]
  rfl

theorem local_fixed (e : ℤ_[p] ⊗[ℤ] Plane) :
    (∀ g ∈ symmetry p, g • ajRationalize p Plane e = ajRationalize p Plane e) ↔
    e ∈ LinearMap.ker (difference.baseChange ℤ_[p]) := by
  have hker : LinearMap.ker (difference.baseChange ℤ_[p]) =
      (LinearMap.ker difference).baseChange ℤ_[p] :=
    Module.Flat.ker_lTensor_eq ℤ_[p] ℤ_[p] difference
  rw [observable, aj_lattice_intersection, integral_line, hker]

/-- A witness at every prime with the same integral element of order two. -/
def extensionData : AJExtension (symmetry p) (symmetry p) betti (localMap p) where
  E := Plane
  proj := projection
  onto := fun x ↦ ⟨(x, 0), add_zero x⟩
  hodge := line
  weight := weight
  betti := by rw [integral_line, betti, Submodule.ker_mkQ]
  V := Space p
  mark := id
  injective := Function.injective_id
  image := symmetry p
  density := fun _ h ↦ h
  normal := fun _ hg _ hc ↦ (symmetry p).mul_mem
    ((symmetry p).mul_mem ((symmetry p).inv_mem hg) hc) hg
  equivariant := fun g hg x ↦ ⟨g • x, rfl, invariant p g hg x⟩
  observable := observable p
  etale := by
    intro n
    change ((LinearMap.ker (difference.baseChange ℤ_[p])).map
      (projection.baseChange ℤ_[p])).mkQ n = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_map]
    simp only [id_eq, local_fixed, and_comm]

/-- Vanishing at every odd prime but not at two. -/
theorem local_zero_iff : (localMap p).atInt 1 = 0 ↔ p ≠ 2 := by
  rw [corollary9_1_1_proof (extensionData p) rfl, betti_order]
  exact Nat.coprime_comm.trans ((Fact.out : p.Prime).coprime_iff_not_dvd.trans
    (not_congr ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two))))

theorem local_rank : Module.finrank ℤ_[p] (LinearMap.range (localMap p).map) = 0 :=
  (corollary9_1_4_proof (extensionData p) rfl).symm.trans betti_rank

theorem dyadic_order : addOrderOf ((localMap 2).atInt 1) = 2 := by
  rw [addOrderOf_eq_prime_iff, ← AJLocal.atInt_nsmul]
  constructor
  · rw [corollary9_1_1_proof (extensionData 2) rfl, map_nsmul, ← betti_order,
      addOrderOf_nsmul_eq_zero]
    simp
  · exact fun h ↦ ((local_zero_iff 2).mp h) rfl

end MixedMT.IndexTwo
