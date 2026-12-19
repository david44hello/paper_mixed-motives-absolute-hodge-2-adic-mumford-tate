-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Defs.Components
public import MixedMT.Proofs.Absolute
import Mathlib.Data.Fintype.Pi

public section
namespace MixedMT

variable {Γ X : Type} [Group Γ] [Group X] {s : System Γ X} {W P : ℕ → Prop}

/-- A finite family of finite orbits has a common pointwise stabilizer
of finite index. The action is pulled back along the given homomorphism. -/
theorem finiteDetectorIndex {B Y : Type} [Group B] [MulAction X Y]
    (a : B →* X) (N : Subgroup B) (T : Set Y) (ht : T.Finite)
    (test : ∀ g : B, (∀ h ∈ T, a g • h = h) → g ∈ N)
    (finiteness : ∀ h ∈ T, (Set.range fun g : B => a g • h).Finite) : N.FiniteIndex := by
  let _ : Finite T := ht
  let _ : MulAction B Y := MulAction.compHom Y a
  have hi : (⨅ h : T, MulAction.stabilizer B (h : Y)).FiniteIndex := by
    apply Subgroup.finiteIndex_iInf
    intro h
    have so : (MulAction.orbit B (h : Y)).Finite := finiteness h h.property
    let _ : Finite (MulAction.orbit B (h : Y)) := so
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr
      (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer B (h : Y)))
  apply Subgroup.finiteIndex_of_le (H := ⨅ h : T, MulAction.stabilizer B (h : Y))
  intro g hg
  exact test g fun h hh =>
    MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hg (⟨h, hh⟩ : T))

namespace Geometry
variable (d : Geometry W P s)
include d

theorem connected {p : ℕ} (hp : Nat.Prime p) (hc : Covered W p) :
    s.conn (s.groupAt p ⊤) = s.mt :=
  (d.conn p hp hc).symm.trans
    ((theoremA_proof hc (d.presentation p hp hc)).1.trans (d.mt p hp hc))

/-- Rational action recovered from the dyadic realization. -/
theorem onHodge (t : Γ) {h : s.Y} (hh : h ∈ s.H) :
    s.ρ 2 t • h ∈ s.H ∧ s.c (s.ρ 2 t • h) = t • s.c h := by
  let a := d.comparison t h hh
  obtain ⟨w, hw, h2, _⟩ := (theoremB_proof a.proofData).exists
  rw [← a.compare 2 Nat.prime_two w h2]
  exact ⟨a.rational w, a.coord w hw⟩

theorem sameAction {p : ℕ} (hp : Nat.Prime p) (hf : Full W P p) (t : Γ) :
    s.realizes (s.ρ p t) t := by
  intro h hh
  let a := d.comparison t h hh
  obtain ⟨w, _, h2, he⟩ := (theoremB_proof a.proofData).exists
  exact (a.compare p hp w (he p hp hf)).symm.trans (a.compare 2 Nat.prime_two w h2)

/-- Algebraicity by the triviality of the étale action over the algebraic closure. -/
theorem finiteOrbit {h : s.Y} (hh : h ∈ s.H) :
    (Set.range fun t : Γ => s.ρ 2 t • h).Finite := by
  have hf := d.fixedField (s.c h) (by
    intro t ht
    rw [← (d.onHodge t hh).2, d.etaleTrivial t ht, one_smul])
  apply hf.of_injOn (f := s.c) _ s.injective.injOn
  rintro _ ⟨t, rfl⟩
  exact ⟨t, (d.onHodge t hh).2.symm⟩

theorem memField (t : Γ) :
    t ∈ s.field ↔ ∀ h ∈ s.H, s.ρ 2 t • h = h := by
  rw [System.field, mem_fixingSubgroup_iff]
  constructor
  · intro ht h hh
    exact s.injective ((d.onHodge t hh).2.trans (ht (s.c h) ⟨h, hh, rfl⟩))
  · rintro ht _ ⟨h, hh, rfl⟩
    rw [← (d.onHodge t hh).2, ht h hh]

theorem fieldNormal : s.field.Normal := by
  constructor
  intro t ht u
  apply (d.memField _).mpr
  intro h hh
  rw [map_mul, map_mul, mul_smul, mul_smul,
    (d.memField t).mp ht _ (d.onHodge u⁻¹ hh).1, map_inv, smul_inv_smul]

theorem fieldFinite : s.field.FiniteIndex := by
  obtain ⟨T, ht, sub, detect⟩ := d.detection
  apply finiteDetectorIndex (s.ρ 2) s.field T ht
  · intro t h
    exact (d.memField t).mpr ((d.fixes _).mp (detect _ h))
  · exact fun _ hh => d.finiteOrbit (sub hh)

theorem restrictionKernel {p : ℕ} (hp : Nat.Prime p) (hf : Full W P p) (t : Γ) :
    s.ρ p t ∈ s.mt ↔ t ∈ s.field := by
  rw [d.fixes, d.memField]
  exact forall_congr' fun h => forall_congr' fun hh => by rw [d.sameAction hp hf t h hh]

/-- The tensor test comes from the pointwise stabilizer. -/
theorem testCoset (g x : X) :
    x⁻¹ * g ∈ s.mt ↔ ∀ h ∈ s.H, g • h = x • h := by
  rw [d.fixes]
  exact forall_congr' fun h => forall_congr' fun _ => by rw [mul_smul, inv_smul_eq_iff]

theorem finiteEquations (G : Subgroup X)
    (description : ∀ g, g ∈ G ↔ ∃ t, s.realizes g t) : s.RationalForm G := by
  obtain ⟨T, ht, sub, detect⟩ := d.detection
  let _ : Finite T := ht
  let values : Γ → T → s.Y := fun t h => s.ρ 2 t • (h : s.Y)
  refine ⟨T, Set.range values, ht, sub, ?_, ?_, ?_⟩
  · let allowed := fun h : T => Set.range (fun t : Γ => s.ρ 2 t • (h : s.Y))
    have fin : ∀ h, (allowed h).Finite := fun h => d.finiteOrbit (sub h.property)
    apply (Set.Finite.pi' fin).subset
    rintro _ ⟨t, rfl⟩ h
    exact ⟨t, rfl⟩
  · rintro _ ⟨t, rfl⟩ h
    exact (d.onHodge t (sub h.property)).1
  · intro g
    rw [description]
    constructor
    · rintro ⟨t, matched⟩
      exact ⟨t, funext fun h => (matched h (sub h.property)).symm⟩
    · rintro ⟨t, equal⟩
      refine ⟨t, (d.testCoset g (s.ρ 2 t)).mp (detect _ ?_)⟩
      intro h hh
      rw [mul_smul, inv_smul_eq_iff]
      exact (congrFun equal (⟨h, hh⟩ : T)).symm

end Geometry
end MixedMT
