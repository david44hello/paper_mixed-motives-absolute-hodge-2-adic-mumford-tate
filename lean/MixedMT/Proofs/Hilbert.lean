-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The finite quotient in Lemma 6.1

N denotes the open pro-p congruence subgroup of the arithmetic image Γ.
The homomorphism e is reduction by its open Frattini subgroup.
For a proper closed subgroup of N we use containment in a maximal
proper open subgroup, and that every such maximal subgroup contains
the kernel of e. These are the pro-p inputs.
-/

public section
namespace MixedMT.Hilbert

variable {Γ F : Type} [Group Γ] [TopologicalSpace Γ] [Group F]

/-- Test a closed subgroup of the entire arithmetic image using a
Frattini quotient of an open subgroup. -/
theorem liftImage (N : Subgroup Γ) (e : Γ →* F) (ker : e.ker ≤ N)
    (maximal : ∀ B : Subgroup Γ, IsClosed (B : Set Γ) → B < N →
      ∃ J : Subgroup Γ, B ≤ J ∧ J < N ∧ e.ker ≤ J)
    (D : Subgroup Γ) (hD : IsClosed (D : Set Γ)) (hN : IsClosed (N : Set Γ))
    (lifts : ∀ x, ∃ y ∈ D, e y = e x) : D = ⊤ := by
  have diff : ∀ {x y}, e y = e x → y⁻¹ * x ∈ e.ker := by
    intro x y he
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  have hND : N ≤ D := by
    by_contra hn
    have proper : D ⊓ N < N := lt_of_le_of_ne inf_le_right fun h =>
      hn (h ▸ (show D ⊓ N ≤ D from inf_le_left))
    obtain ⟨J, incl, hlt, phi⟩ := maximal (D ⊓ N) (hD.inter hN) proper
    apply hlt.not_ge
    intro x hx
    obtain ⟨y, hy, eq⟩ := lifts x
    have hyN : y ∈ N := by
      have hm := N.mul_mem hx (N.inv_mem (ker (diff eq)))
      simpa using hm
    have hm := J.mul_mem (incl ⟨hy, hyN⟩) (phi (diff eq))
    simpa using hm
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := lifts x
  have hm := D.mul_mem hy (hND (ker (diff he)))
  simpa using hm

/-- After a Hilbert point has full decomposition group in the finite
Galois closure, intersect with the subgroup corresponding to the base.
The resulting closed point realizes the entire arithmetic image. -/
theorem specialize {A S T : Type} [Group A] [Finite A] [Finite F]
    (N : Subgroup Γ) (e : Γ →* F) (ker : e.ker ≤ N)
    (maximal : ∀ B : Subgroup Γ, IsClosed (B : Set Γ) → B < N →
      ∃ J : Subgroup Γ, B ≤ J ∧ J < N ∧ e.ker ≤ J)
    (hN : IsClosed (N : Set Γ)) (H : Subgroup A) (cover : H →* F)
    (onto : Function.Surjective cover)
    (decomp : T → Subgroup A) (hilbert : ∃ t, decomp t = ⊤)
    (image : S → Subgroup Γ) (closed : ∀ s, IsClosed (image s : Set Γ))
    (restriction : ∀ t, ∃ s, ∀ a : H, (a : A) ∈ decomp t →
      ∃ y ∈ image s, e y = cover a) :
    ∃ s, image s = ⊤ := by
  obtain ⟨t, ht⟩ := hilbert
  obtain ⟨s, hs⟩ := restriction t
  refine ⟨s, liftImage N e ker maximal _ (closed s) hN ?_⟩
  intro x
  obtain ⟨a, ha⟩ := onto (e x)
  obtain ⟨y, hy, he⟩ := hs a (ht.symm ▸ Subgroup.mem_top (a : A))
  exact ⟨y, hy, he.trans ha⟩

end MixedMT.Hilbert
