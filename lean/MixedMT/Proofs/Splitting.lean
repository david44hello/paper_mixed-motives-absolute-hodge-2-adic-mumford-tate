-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Proofs.Comparison
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

public section
namespace MixedMT
variable {X : Type} [Group X] {M : Fiber X} {W : ℕ → Prop} {p : ℕ}

/-- Average all translates. Equivariance of the projection on the fiber
over the identity ensures that the average still projects to the identity. -/
theorem descendSection (e : Extension M) (v : e.V) (hv : v ∈ e.fixed M.conn)
    (hs : e.project v = e.identityMap) :
    ∃ w, e.equivariant w ∧ e.project w = e.identityMap := by
  let N : e.L := Fintype.card e.quotient
  have nz : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let total := ∑ t : e.quotient, e.act t v
  refine ⟨N⁻¹ • total, (e.invariant _).mpr ⟨?_, ?_⟩, ?_⟩
  · apply Submodule.smul_mem
    exact Submodule.sum_mem _ fun i _ => e.normal i v hv
  · intro a
    rw [map_smul]
    congr 1
    unfold total
    rw [map_sum]
    calc
      _ = ∑ t : e.quotient, e.act (a * t) v := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul]
          rfl
      _ = _ := Equiv.sum_comp (Equiv.mulLeft a) (fun t => e.act t v)
  · have proj : e.project total = N • e.identityMap := by
      unfold total
      rw [map_sum]
      simp only [e.preserve _ v hv hs, Finset.sum_const, Finset.card_univ, N, Nat.cast_smul_eq_nsmul]
    rw [map_smul, proj, inv_smul_smul₀ nz]

theorem splitting_proof (hc : Covered W p) (d : Presentation W p M)
    (e : Extension M) :
    (∃ f, e.hodge f ∧ e.sectionQ f) ↔ ∃ v, e.equivariant v ∧ e.project v = e.identityMap := by
  rw [e.scalarExtension, ← (theoremA_proof hc d).1]
  constructor
  · rintro ⟨v, h, r⟩
    exact descendSection e v h r
  · rintro ⟨v, h, r⟩
    exact ⟨v, ((e.invariant v).mp h).1, r⟩

end MixedMT
