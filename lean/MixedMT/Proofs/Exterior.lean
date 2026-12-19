-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import MixedMT.Proofs.LinearDescent

/-!
# Exterior multiplication on a subquotient

Linear algebra of Lemma 7.3, over any field. Write `B` for the subspace
of `A` to be divided out, and `i : A →ₗ[K] V` for the ambient inclusion.
Only `B` has to be finite dimensional. No splitting of the quotient
is used in the construction.

The key kernel calculation uses the exterior algebra of a direct sum.
For a vector outside `B`, the injection from `B × K` sending the last
basis vector to that vector preserves nonvanishing in exterior powers.
-/

@[expose] public section

open scoped TensorProduct
open Module

noncomputable section

namespace MixedMT.DetQuotient

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V] {d : ℕ}

/-- Append a vector on the right in the exterior algebra. -/
def wedgeOne : (⋀[K]^d A) →ₗ[K] A →ₗ[K] (⋀[K]^(d+1) A) :=
  (exteriorPower.wedge K A d 1).compl₂ (exteriorPower.oneEquiv K A).symm.toLinearMap

theorem coe_wedgeOne (b : ⋀[K]^d A) (x : A) :
    (wedgeOne b x : ExteriorAlgebra K A) = b.val * ExteriorAlgebra.ι K x := by
  change b.val * ((exteriorPower.oneEquiv K A).symm x).val = _
  simp [exteriorPower.oneEquiv_symm_apply]

/-- Exterior multiplication commutes with every linear map. -/
theorem map_wedgeOne (f : A →ₗ[K] V) (b : ⋀[K]^d A) (x : A) :
    exteriorPower.map (d+1) f (wedgeOne b x) =
      wedgeOne (exteriorPower.map d f b) (f x) := by
  apply Subtype.ext
  rw [exteriorPower.coe_map, coe_wedgeOne, coe_wedgeOne, map_mul,
    ExteriorAlgebra.map_apply_ι, exteriorPower.coe_map]

/-- The extra coordinate detects every exterior vector of the first summand. -/
theorem wedge_last_ne_zero {b : ⋀[K]^d A} (hb : b ≠ 0) :
    wedgeOne (exteriorPower.map d (LinearMap.inl K A K) b)
      (LinearMap.inr K A K 1) ≠ 0 := by
  intro h
  have hz := congrArg (Submodule.subtype (⋀[K]^(d+1) (A × K))) h
  rw [Submodule.subtype_apply, coe_wedgeOne, exteriorPower.coe_map,
    ← ExteriorAlgebra.map_apply_ι, ← ExteriorAlgebra.prodEquivTensor_symm_tmul,
    map_zero] at hz
  have ht : b.val ⊗ₜ[K] (ExteriorAlgebra.ι K (1 : K)) = 0 := by
    apply (GradedTensorProduct.of K (fun i ↦ ⋀[K]^i A) (fun i ↦ ⋀[K]^i K)).injective
    apply (ExteriorAlgebra.prodEquivTensor K A K).symm.injective
    rw [map_zero, map_zero]
    exact hz
  let read := (TensorProduct.rid K (ExteriorAlgebra K A)).toLinearMap.comp
    ((ExteriorAlgebra.ιInv : ExteriorAlgebra K K →ₗ[K] K).lTensor (ExteriorAlgebra K A))
  have he := congrArg read ht
  rw [map_zero] at he
  change (ExteriorAlgebra.ιInv (ExteriorAlgebra.ι K (1 : K))) • b.val = 0 at he
  rw [ExteriorAlgebra.ι_leftInverse _, one_smul] at he
  exact hb (Subtype.ext he)

variable (B : Submodule K A)

/-- Adjoining a vector outside the given subspace. -/
theorem adjoining_injective {x : A} (hx : x ∉ B) :
    Function.Injective (B.subtype.coprod (LinearMap.toSpanSingleton K A x)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨v, c⟩ h
  change v.val + c • x = 0 at h
  have hc : c = 0 := by
    by_contra hne
    apply hx
    apply (B.smul_mem_iff hne).mp
    rw [eq_neg_of_add_eq_zero_right h]
    exact B.neg_mem v.property
  subst c
  simp only [zero_smul, add_zero] at h
  exact Prod.ext (Subtype.ext h) rfl

theorem wedge_ne_zero_of_notMem {b : ⋀[K]^d B} (hb : b ≠ 0)
    {x : A} (hx : x ∉ B) : wedgeOne (exteriorPower.map d B.subtype b) x ≠ 0 := by
  let f := B.subtype.coprod (LinearMap.toSpanSingleton K A x)
  have hi : Function.Injective (exteriorPower.map (d+1) f) :=
    exteriorPower.map_injective_field (adjoining_injective B hx)
  have h := hi.ne (wedge_last_ne_zero hb)
  have left : f.comp (LinearMap.inl K B K) = B.subtype := LinearMap.coprod_inl _ _
  have right : f (LinearMap.inr K B K 1) = x := by
    rw [← LinearMap.comp_apply, show f.comp (LinearMap.inr K B K) =
      LinearMap.toSpanSingleton K A x from LinearMap.coprod_inr _ _,
      LinearMap.toSpanSingleton_apply_one]
  rw [map_zero, map_wedgeOne, right, ← LinearMap.comp_apply (exteriorPower.map d f),
    ← exteriorPower.map_comp, left] at h
  exact h

variable [FiniteDimensional K B]

theorem wedge_vanishes (hd : finrank K B = d) (b : ⋀[K]^d B) :
    B ≤ LinearMap.ker (wedgeOne (exteriorPower.map d B.subtype b)) := by
  have hs : Subsingleton (⋀[K]^(d+1) B) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (finBasis K B)
      (finBasis K B).span_eq _ (by simp [hd])
  intro x hx
  have he := congrArg (exteriorPower.map (d+1) B.subtype)
    (Subsingleton.elim (wedgeOne b (⟨x, hx⟩ : B)) 0)
  rw [map_wedgeOne, map_zero] at he
  exact he

/-- Kernel of exterior multiplication by a nonzero top exterior vector. -/
theorem wedge_kernel (hd : finrank K B = d) {b : ⋀[K]^d B} (hb : b ≠ 0) :
    LinearMap.ker (wedgeOne (exteriorPower.map d B.subtype b)) = B := by
  refine le_antisymm ?_ (wedge_vanishes B hd b)
  intro x hx
  exact by_contra fun hn ↦ wedge_ne_zero_of_notMem B hb hn hx

variable (hd : finrank K B = d)

/-- The descended bilinear pairing, before the inclusion into V. -/
def pairing (hd : finrank K B = d) :
    (⋀[K]^d B) →ₗ[K] (A ⧸ B) →ₗ[K] (⋀[K]^(d+1) A) where
  toFun b := B.liftQ (wedgeOne (exteriorPower.map d B.subtype b)) (wedge_vanishes B hd b)
  map_add' b c := by
    apply B.quot_hom_ext
    intro x
    simp only [Submodule.liftQ_apply, map_add, LinearMap.add_apply]
  map_smul' r b := by
    apply B.quot_hom_ext
    intro x
    simp only [Submodule.liftQ_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem pairing_mk (b : ⋀[K]^d B) (x : A) :
    pairing B hd b (Submodule.Quotient.mk x) =
      wedgeOne (exteriorPower.map d B.subtype b) x :=
  B.liftQ_apply _ _

/-- Independence of the representative, with no condition on its filtration. -/
theorem lift_independence (hd : finrank K B = d) (b : ⋀[K]^d B) {x y : A} (h : x - y ∈ B) :
    wedgeOne (exteriorPower.map d B.subtype b) x =
      wedgeOne (exteriorPower.map d B.subtype b) y := by
  rw [← pairing_mk B hd, ← pairing_mk B hd, (Submodule.Quotient.eq B).mpr h]

theorem pairing_injective {b : ⋀[K]^d B} (hb : b ≠ 0) :
    Function.Injective (pairing B hd b) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B q
  rw [pairing_mk, ← LinearMap.mem_ker, wedge_kernel B hd hb,
    Submodule.Quotient.mk_eq_zero]
  exact id

/-- Every tensor with a determinant line is pure, with any prescribed
nonzero vector in the first factor. -/
theorem determinant_factor (hd : finrank K B = d) {b : ⋀[K]^d B} (hb : b ≠ 0)
    (z : (⋀[K]^d B) ⊗[K] (A ⧸ B)) : ∃ q, z = b ⊗ₜ[K] q := by
  have hr : finrank K (⋀[K]^d B) = 1 := by rw [exteriorPower.finrank_eq, hd, Nat.choose_self]
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_nonzero' b hb).mp hr c
    exact ⟨r • x, TensorProduct.smul_tmul r b x⟩
  | add _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, (TensorProduct.tmul_add _ _ _).symm⟩

/-- The canonical map det(B) ⊗ (A/B) → ∧^(d+1) V associated to i. -/
def inclusion (hd : finrank K B = d) (i : A →ₗ[K] V) :
    (⋀[K]^d B) ⊗[K] (A ⧸ B) →ₗ[K] (⋀[K]^(d+1) V) :=
  (exteriorPower.map (d+1) i).comp (TensorProduct.lift (pairing B hd))

theorem inclusion_tmul_mk (i : A →ₗ[K] V) (b : ⋀[K]^d B) (x : A) :
    inclusion B hd i (b ⊗ₜ[K] Submodule.Quotient.mk x) =
      wedgeOne (exteriorPower.map d (i.comp B.subtype) b) (i x) := by
  rw [inclusion, LinearMap.comp_apply, TensorProduct.lift.tmul, pairing_mk,
    map_wedgeOne, exteriorPower.map_comp, LinearMap.comp_apply]

/-- The injection in Lemma 7.3 on the entire tensor product. -/
theorem inclusion_injective {i : A →ₗ[K] V} (hi : Function.Injective i) :
    Function.Injective (inclusion B hd i) := by
  have hdim : finrank K (⋀[K]^d B) = 1 := by rw [exteriorPower.finrank_eq, hd, Nat.choose_self]
  have hn : Nontrivial (⋀[K]^d B) := Module.finrank_pos_iff.mp (hdim.symm ▸ Nat.zero_lt_one)
  obtain ⟨b, hb⟩ := exists_ne (0 : ⋀[K]^d B)
  intro x y h
  obtain ⟨q, rfl⟩ := determinant_factor B hd hb x
  obtain ⟨r, rfl⟩ := determinant_factor B hd hb y
  apply congrArg (fun t ↦ b ⊗ₜ[K] t)
  apply pairing_injective B hd hb
  apply exteriorPower.map_injective_field hi
  exact h

/-- At a fixed nonzero determinant vector one can recover the quotient
class uniquely from its image. -/
theorem slice_injective {i : A →ₗ[K] V} (hi : Function.Injective i)
    {b : ⋀[K]^d B} (hb : b ≠ 0) :
    Function.Injective (fun q ↦ inclusion B hd i (b ⊗ₜ[K] q)) :=
  (exteriorPower.map_injective_field hi).comp (pairing_injective B hd hb)

/-- No choice of a basis for the determinant is involved in the range test. -/
theorem existsUnique_of_mem_range {i : A →ₗ[K] V} (hi : Function.Injective i)
    {b : ⋀[K]^d B} (hb : b ≠ 0) {z : ⋀[K]^(d+1) V}
    (hz : z ∈ LinearMap.range (inclusion B hd i)) :
    ∃! q, inclusion B hd i (b ⊗ₜ[K] q) = z := by
  obtain ⟨w, rfl⟩ := hz
  obtain ⟨q, rfl⟩ := determinant_factor B hd hb w
  exact ⟨q, rfl, fun _ h ↦ slice_injective B hd hi hb h⟩

section Natural
variable {A' V' : Type*} [AddCommGroup A'] [Module K A']
  [AddCommGroup V'] [Module K V'] (B' : Submodule K A') [FiniteDimensional K B']

/-- Compatibility with maps of presentations over a common field, also
when the map between the two determinant lines is zero. -/
theorem natural (hd' : finrank K B' = d) (i : A →ₗ[K] V) (i' : A' →ₗ[K] V')
    (f : A →ₗ[K] A') (g : V →ₗ[K] V') (hs : g.comp i = i'.comp f)
    (hf : B ≤ B'.comap f) (z : (⋀[K]^d B) ⊗[K] (A ⧸ B)) :
    exteriorPower.map (d+1) g (inclusion B hd i z) =
    inclusion B' hd' i' (TensorProduct.map
      (exteriorPower.map d (f.restrict (p := B) (q := B') (fun _ hx ↦ hf hx)))
      (B.mapQ B' f hf) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul b q =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B q
    rw [TensorProduct.map_tmul, Submodule.mapQ_apply, inclusion_tmul_mk,
      inclusion_tmul_mk, map_wedgeOne]
    have hgi : g (i x) = i' (f x) := DFunLike.congr_fun hs x
    rw [hgi, ← LinearMap.comp_apply (exteriorPower.map d g),
      ← LinearMap.comp_apply (exteriorPower.map d (i'.comp B'.subtype)),
      ← exteriorPower.map_comp, ← exteriorPower.map_comp,
      ← LinearMap.comp_assoc, hs]
    rfl

end Natural

section Descent

variable {K A V : Type} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V] (B : Submodule K A) [FiniteDimensional K B]
  (hd : finrank K B = d)
variable (L : Type) [Field L] [Algebra K L]

/-- Membership in a subspace can be tested after extending the field. -/
theorem membership (S : Submodule K V) (z : V) :
    (1 : L) ⊗ₜ[K] z ∈ S.baseChange L ↔ z ∈ S := by
  change (∃ u, S.subtype.baseChange L u = (1 : L) ⊗ₜ[K] z) ↔ _
  rw [← preimageAfterExtension]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.property, fun h ↦ ⟨⟨z, h⟩, rfl⟩⟩

/-- Once the determinant vector has descended, an image test over the
comparison field gives a unique quotient class over the original field. -/
theorem recover {i : A →ₗ[K] V} (hi : Function.Injective i)
    {b : ⋀[K]^d B} (hb : b ≠ 0) {z : ⋀[K]^(d+1) V}
    (hz : (1 : L) ⊗ₜ[K] z ∈ (LinearMap.range (inclusion B hd i)).baseChange L) :
    ∃! q, inclusion B hd i (b ⊗ₜ[K] q) = z := by
  apply existsUnique_of_mem_range B hd hi hb
  exact (membership (K := K) (V := ⋀[K]^(d+1) V) L
    (LinearMap.range (inclusion B hd i)) z).mp hz

/-- For another scalar extension, equality on the wedge, with the same
nonzero determinant vector, forces equality on the quotient. -/
theorem compare_quotient {i : A →ₗ[K] V} (hi : Function.Injective i)
    {b : ⋀[K]^d B} (hb : b ≠ 0) (q : A ⧸ B) (u : L ⊗[K] (A ⧸ B))
    (h : (((inclusion B hd i).comp (TensorProduct.mk K _ _ b)).baseChange L) u =
      (1 : L) ⊗ₜ[K] inclusion B hd i (b ⊗ₜ[K] q)) :
    u = (1 : L) ⊗ₜ[K] q := by
  let slice := (inclusion B hd i).comp (TensorProduct.mk K _ _ b)
  have hinj : Function.Injective (slice.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap slice (slice_injective B hd hi hb)
  apply hinj
  rw [LinearMap.baseChange_tmul]
  exact h

end Descent

end MixedMT.DetQuotient
