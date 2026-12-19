-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Defs.Absolute
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection

/-!
# Polarized subquotients and pure comparison

The linear algebra in Lemma 7.1 starts after the geometric presentation
as a subquotient of smooth projective cohomology. A reflexive bilinear
form suffices, covering symmetric and alternating polarizations. We
deduce nondegeneracy on the chosen representative subspace from its
restrictions to the two subobjects.

The last part treats projectors in the realizations. Its local conclusion
has precisely the prime condition in `LocalGrade.pure`.
-/

@[expose] public section
noncomputable section
namespace MixedMT.Polarized

open LinearMap

section Splitting

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
  (Q : LinearMap.BilinForm K H) (A B : Submodule K H)

/-- Representatives of the quotient chosen by the polarization. -/
def part : Submodule K H := A ⊓ Q.orthogonal B

/-- The quotient of the subobject A by B, written in the ambient space H. -/
abbrev QuotientSpace := A ⧸ B.comap A.subtype

/-- Pass from the orthogonal representative to its class modulo B. -/
def residue : part Q A B →ₗ[K] QuotientSpace A B :=
  (B.comap A.subtype).mkQ.comp (Submodule.inclusion (show part Q A B ≤ A from inf_le_left))

variable [FiniteDimensional K H]

/-- The orthogonal direct sum inside A. -/
theorem decomposition (hBA : B ≤ A) (hre : Q.IsRefl) (hB : (Q.restrict B).Nondegenerate) :
    Disjoint B (part Q A B) ∧ B ⊔ part Q A B = A := by
  have hb := BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hre hB
  refine ⟨hb.disjoint.mono_right inf_le_right, ?_⟩
  rw [part, inf_comm, ← sup_inf_assoc_of_le _ hBA, hb.sup_eq_top, top_inf_eq]

/-- A vector of the representative space orthogonal to that space is
already orthogonal to all of A. -/
theorem part_nondegenerate (hBA : B ≤ A) (hre : Q.IsRefl)
    (hB : (Q.restrict B).Nondegenerate) (hA : (Q.restrict A).Nondegenerate) :
    (Q.restrict (part Q A B)).Nondegenerate := by
  apply Q.nondegenerate_restrict_of_disjoint_orthogonal hre
  rw [Submodule.disjoint_def]
  intro x hx hor
  have ha := BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hre hA
  apply (Submodule.disjoint_def.mp ha.disjoint) x hx.1
  apply BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  rw [← (decomposition Q A B hBA hre hB).2] at hy
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, LinearMap.add_apply, BilinForm.mem_orthogonal_iff.mp hx.2 b hb,
    BilinForm.mem_orthogonal_iff.mp hor c hc, zero_add]

theorem residue_bijective (hBA : B ≤ A) (hre : Q.IsRefl) (hB : (Q.restrict B).Nondegenerate) :
    Function.Bijective (residue Q A B) := by
  obtain ⟨hdis, hsum⟩ := decomposition Q A B hBA hre hB
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    apply (Submodule.disjoint_def.mp hdis) x.val _ x.property
    exact (Submodule.Quotient.mk_eq_zero (B.comap A.subtype)).mp hx
  · intro q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (B.comap A.subtype) q
    obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp
      (show a.val ∈ B ⊔ part Q A B by rw [hsum]; exact a.property)
    refine ⟨⟨c, hc⟩, ?_⟩
    symm
    apply (Submodule.Quotient.eq (B.comap A.subtype)).mpr
    change a.val - c ∈ B
    rwa [← he, add_sub_cancel_right]

def quotientEquiv (hBA : B ≤ A) (hre : Q.IsRefl) (hB : (Q.restrict B).Nondegenerate) :
    QuotientSpace A B ≃ₗ[K] part Q A B :=
  (LinearEquiv.ofBijective (residue Q A B) (residue_bijective Q A B hBA hre hB)).symm

/-- The two hypotheses required for the ambient orthogonal projection
are reflexivity and nondegeneracy on the representative subspace. -/
theorem part_complement (hre : Q.IsRefl)
    (hc : (Q.restrict (part Q A B)).Nondegenerate) :
    IsCompl (part Q A B) (Q.orthogonal (part Q A B)) :=
  BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hre hc

/-- The projection vanishes on B, so its value on A represents the
original class in A/B. -/
theorem projection_residue (hBA : B ≤ A) (hre : Q.IsRefl) (hB : (Q.restrict B).Nondegenerate)
    (hc : (Q.restrict (part Q A B)).Nondegenerate) (a : A) :
    residue Q A B ((part Q A B).projectionOnto _ (part_complement Q A B hre hc) a.val) =
      (B.comap A.subtype).mkQ a := by
  have ha := (decomposition Q A B hBA hre hB).2.ge a.property
  obtain ⟨b, hb, c, hc', he⟩ := Submodule.mem_sup.mp ha
  have hperp : b ∈ Q.orthogonal (part Q A B) :=
    BilinForm.mem_orthogonal_iff.mpr (fun y hy ↦ hre b y
      (BilinForm.mem_orthogonal_iff.mp hy.2 b hb))
  rw [← he, map_add, Submodule.projectionOnto_apply_of_mem_right _ hperp, zero_add,
    Submodule.projectionOnto_apply_of_mem_left _ hc']
  symm
  apply (Submodule.Quotient.eq (B.comap A.subtype)).mpr
  change a.val - c ∈ B
  rwa [← he, add_sub_cancel_right]

/-- The quotient splits off from H. The retraction restricts on A to
the original quotient map, and the ambient projector is the orthogonal one. -/
theorem direct_summand (hBA : B ≤ A) (hre : Q.IsRefl)
    (hB : (Q.restrict B).Nondegenerate) (hc : (Q.restrict (part Q A B)).Nondegenerate) :
    ∃ (j : QuotientSpace A B →ₗ[K] H) (r : H →ₗ[K] QuotientSpace A B),
      r.comp j = LinearMap.id ∧ r.comp A.subtype = (B.comap A.subtype).mkQ ∧
      LinearMap.range j = part Q A B ∧
      j.comp r = (part Q A B).projection _ (part_complement Q A B hre hc) := by
  let equiv := quotientEquiv Q A B hBA hre hB
  let hcompl := part_complement Q A B hre hc
  refine ⟨(part Q A B).subtype.comp equiv.toLinearMap,
    equiv.symm.toLinearMap.comp ((part Q A B).projectionOnto _ hcompl), ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change equiv.symm ((part Q A B).projectionOnto _ hcompl (equiv x)) = x
    rw [Submodule.projectionOnto_apply_left, LinearEquiv.symm_apply_apply]
  · exact LinearMap.ext (projection_residue Q A B hBA hre hB hc)
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr equiv.surjective),
      Submodule.range_subtype]
  · apply LinearMap.ext
    intro x
    change (equiv (equiv.symm ((part Q A B).projectionOnto _ hcompl x))).val = _
    rw [LinearEquiv.apply_symm_apply, Submodule.coe_projectionOnto_apply]

end Splitting

section Transport

variable {H : Type}

/-- A vector fixed by the projector remains in the conjugate summand.
Only the injectivity of the de Rham comparison and the two projector
squares are used. The transport itself need not be linear. -/
theorem transfer_projector {D₀ D : Type} (dr : H → D) (mono : Function.Injective dr)
    (sigma : D₀ → D) (e₀ : D₀ → D₀) (e : D → D) (project : H → H)
    (transport : ∀ t, e (sigma t) = sigma (e₀ t))
    (comparison : ∀ v, dr (project v) = e (dr v))
    {t : D₀} (fixed : e₀ t = t) {w : H} (matchD : dr w = sigma t) :
    project w = w := by
  apply mono
  rw [comparison, matchD, transport, fixed]

/-- In the ambient smooth projective sum the de Rham comparison
identifies every proposed local conjugate with the dyadic one.
Only the pure odd-prime input P occurs here. -/
theorem ambient_conjugate {D : Type} {T : ℕ → Type} (P : ℕ → Prop)
    (hodge : H → Prop) (dr : H → D) (mono : Function.Injective dr)
    (et : ∀ p, H → T p) (d : D) (u : ∀ p, T p)
    (dyadic : ∃ w, hodge w ∧ dr w = d ∧ et 2 w = u 2)
    (odd : ∀ p, Nat.Prime p → p ≠ 2 → P p → ∃ w, dr w = d ∧ et p w = u p) :
    ∃! w, hodge w ∧ dr w = d ∧
      ∀ p, Nat.Prime p → (p = 2 ∨ (p ≠ 2 ∧ P p)) → et p w = u p := by
  obtain ⟨w, hw, hd, he⟩ := dyadic
  refine ⟨w, ⟨hw, hd, ?_⟩, fun _ h ↦ mono (h.2.1.trans hd.symm)⟩
  rintro p hp (rfl | ⟨hne, hP⟩)
  · exact he
  obtain ⟨v, hv, he'⟩ := odd p hp hne hP
  rwa [mono (hd.trans hv.symm)]

variable {K : Type} [Field K] [AddCommGroup H] [Module K H]

/-- Project the ambient conjugate to the quotient. The result provides
the equality required by `LocalGrade.pure` for every prime, with one
rational z chosen by de Rham comparison. The source and target maps
on the local summands commute with transport. The hypothesis `graded`
is the compatibility of the weight projection with transport, before
identifying the conjugate via the smooth projective input.

Here `hodge` records Hodge membership in the ambient space. For the
summand we test that membership on the orthogonal representative.
The two inputs on ambient classes are the smooth projective theorem
at two and the odd-prime assertion P. -/
theorem pure_transport [FiniteDimensional K H]
    (Q : LinearMap.BilinForm K H) (A B : Submodule K H)
    (hBA : B ≤ A) (hre : Q.IsRefl) (hB : (Q.restrict B).Nondegenerate)
    (hc : (Q.restrict (part Q A B)).Nondegenerate)
    (a : Conjugation) (P : ℕ → Prop) (hodge : H → Prop)
    {D₀ D : Type} (dr : H → D) (mono : Function.Injective dr)
    (sigmaD : D₀ → D) (e₀ : D₀ → D₀) (e : D → D) (t : D₀)
    (fixed : e₀ t = t) (transportD : ∀ x, e (sigmaD x) = sigmaD (e₀ x))
    (comparisonD : ∀ v, dr ((part Q A B).projection _ (part_complement Q A B hre hc) v) =
      e (dr v))
    {S T F L : ℕ → Type} (et : ∀ p, H → T p)
    (sigmaE : ∀ p, S p → T p) (u : ∀ p, S p)
    (r₀ : ∀ p, S p → F p) (r : ∀ p, T p → L p) (sigmaLocal : ∀ p, F p → L p)
    (grade : ∀ p, a.E p → L p) (mark : ∀ p, QuotientSpace A B → L p)
    (transportE : ∀ p x, r p (sigmaE p x) = sigmaLocal p (r₀ p x))
    (comparisonE : ∀ p v, r p (et p v) = mark p (residue Q A B
      ((part Q A B).projectionOnto _ (part_complement Q A B hre hc) v)))
    (graded : ∀ p, Nat.Prime p → grade p (a.etTarget p) = sigmaLocal p (r₀ p (u p)))
    (dyadic : ∃ w, hodge w ∧ dr w = sigmaD t ∧ et 2 w = sigmaE 2 (u 2))
    (odd : ∀ p, Nat.Prime p → p ≠ 2 → P p →
      ∃ w, dr w = sigmaD t ∧ et p w = sigmaE p (u p)) :
    ∃! z : QuotientSpace A B,
      hodge (quotientEquiv Q A B hBA hre hB z).val ∧
      dr (quotientEquiv Q A B hBA hre hB z).val = sigmaD t ∧
      ∀ p, Nat.Prime p → (p = 2 ∨ (p ≠ 2 ∧ P p)) → grade p (a.etTarget p) = mark p z := by
  obtain ⟨w, ⟨hw, hd, he⟩, _⟩ := ambient_conjugate P hodge dr mono et (sigmaD t)
    (fun p ↦ sigmaE p (u p)) dyadic odd
  let orth := part_complement Q A B hre hc
  have hfix : (part Q A B).projection _ orth w = w :=
    transfer_projector dr mono sigmaD e₀ e _ transportD comparisonD fixed hd
  let y := (part Q A B).projectionOnto _ orth w
  let z := residue Q A B y
  have hz : (quotientEquiv Q A B hBA hre hB z).val = w := by
    have eq : quotientEquiv Q A B hBA hre hB z = y :=
      (quotientEquiv Q A B hBA hre hB).apply_symm_apply y
    rw [eq]
    exact hfix
  refine ⟨z, ⟨hz.symm ▸ hw, (congrArg dr hz).trans hd, ?_⟩, ?_⟩
  · intro p hp hcov
    rw [graded p hp, ← transportE, ← he p hp hcov, comparisonE]
  · intro z' h
    apply (quotientEquiv Q A B hBA hre hB).injective
    apply Subtype.ext
    rw [hz]
    exact mono (h.2.1.trans hd.symm)

end Transport

end MixedMT.Polarized
