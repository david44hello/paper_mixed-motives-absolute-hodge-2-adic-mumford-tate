-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Proofs.Tensors

@[expose] public section
namespace MixedMT
namespace Geometry

variable {Γ X : Type} [Group Γ] [Group X] {s : System Γ X}
  {W P : ℕ → Prop} (d : Geometry W P s) {p : ℕ}

/-- The union of those cosets whose action on the rational Hodge tensors
is realized by the indicated subgroup. It is constructed once at two. -/
def matching (U : Subgroup Γ) : Subgroup X where
  carrier := {g | ∃ t ∈ U, s.realizes g t}
  one_mem' := ⟨1, U.one_mem, fun _ _ => by rw [map_one]⟩
  mul_mem' := by
    rintro g f ⟨t, ht, hg⟩ ⟨u, hu, hf⟩
    refine ⟨t * u, U.mul_mem ht hu, fun h hh => ?_⟩
    rw [mul_smul, hf h hh, hg _ (d.onHodge u hh).1, map_mul, mul_smul]
  inv_mem' := by
    rintro g ⟨t, ht, hg⟩
    refine ⟨t⁻¹, U.inv_mem ht, fun h hh => ?_⟩
    rw [inv_smul_eq_iff, hg _ (d.onHodge t⁻¹ hh).1, map_inv, smul_inv_smul]

theorem mt_le_matching (U : Subgroup Γ) : s.mt ≤ d.matching U := by
  intro g hg
  refine ⟨1, U.one_mem, fun h hh => ?_⟩
  rw [(d.fixes g).mp hg h hh, map_one, one_smul]

theorem matchingClosed (U : Subgroup Γ) : s.closure (d.matching U) = d.matching U := by
  apply d.finiteCosets _ (d.mt_le_matching U)
  obtain ⟨T, ht, sub, detect⟩ := d.detection
  apply finiteDetectorIndex (d.matching U).subtype _ T ht
  · intro g hg
    exact detect g hg
  · intro h hh
    apply (d.finiteOrbit (sub hh)).subset
    rintro _ ⟨g, rfl⟩
    obtain ⟨t, _, r⟩ := g.property
    exact ⟨t, (r h (sub hh)).symm⟩

include d

theorem image_mem (p : ℕ) {U : Subgroup Γ} {t : Γ} (ht : t ∈ U) :
    s.ρ p t ∈ s.groupAt p U :=
  d.extensive _ (show s.ρ p t ∈ U.map (s.ρ p) from ⟨t, ht, rfl⟩)

theorem finiteConnected (hp : Nat.Prime p) (hf : Full W P p)
    {U : Subgroup Γ} (hu : U.FiniteIndex) :
    s.conn (s.groupAt p U) = s.mt :=
  (d.openRestriction p hp U hu).trans (d.connected hp hf.covered)

/-- For a finite extension, closure gives one inclusion. For the other,
remove a representative of the same tensor action and apply Theorem A. -/
theorem finiteComparison (hp : Nat.Prime p) (hf : Full W P p)
    {U : Subgroup Γ} (hu : U.FiniteIndex) : s.groupAt p U = d.matching U := by
  apply le_antisymm
  · calc
      s.groupAt p U ≤ s.closure (d.matching U) := by
        apply d.monotone
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨t, ht, d.sameAction hp hf t⟩
      _ = d.matching U := d.matchingClosed U
  · rintro g ⟨t, ht, hg⟩
    have eq : (s.ρ p t)⁻¹ * g ∈ s.mt :=
      (d.testCoset g _).mpr fun h hh => (hg h hh).trans (d.sameAction hp hf t h hh).symm
    rw [← d.finiteConnected hp hf hu] at eq
    have h := (s.groupAt p U).mul_mem (d.image_mem p ht) (d.connLe _ eq)
    rwa [mul_inv_cancel_left] at h

theorem fullGroup : s.FullGroup W P (d.matching ⊤) := by
  have desc : ∀ g, g ∈ d.matching ⊤ ↔ ∃ t, s.realizes g t := by
    intro g
    constructor
    · rintro ⟨t, _, h⟩
      exact ⟨t, h⟩
    · rintro ⟨t, h⟩
      exact ⟨t, Subgroup.mem_top _, h⟩
  refine ⟨d.finiteEquations _ desc, ?_, desc, fun _ hp hf => d.finiteComparison hp hf inferInstance⟩
  have eq : s.groupAt 2 ⊤ = d.matching ⊤ :=
    d.finiteComparison Nat.prime_two (Or.inl rfl) inferInstance
  exact (congrArg s.conn eq).symm.trans (d.connected Nat.prime_two (Or.inl rfl))

theorem quotientOfFinite (hp : Nat.Prime p) (hf : Full W P p)
    {U : Subgroup Γ} (hu : U.FiniteIndex) :
    ComponentsOf (s.ρ p) U (s.groupAt p U) (s.conn (s.groupAt p U)) s.field := by
  let G := s.groupAt p U
  let N := (s.conn G).subgroupOf G
  let _ : N.Normal := d.connNormal G
  let q := QuotientGroup.mk' N
  let lift : U →* G := ((s.ρ p).comp U.subtype).codRestrict G (fun t => d.image_mem p t.property)
  have ker : ∀ x : G, q x = 1 ↔ (x : X) ∈ s.conn G := fun x => QuotientGroup.eq_one_iff x
  refine ⟨G ⧸ N, inferInstance, q, q.comp lift, QuotientGroup.mk'_surjective N, ?_,
    fun t => ⟨lift t, rfl, rfl⟩, ker, ?_⟩
  · intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
    have hg : (g : X) ∈ d.matching U := d.finiteComparison hp hf hu ▸
      (show (g : X) ∈ s.groupAt p U from g.property)
    obtain ⟨t, ht, h⟩ := hg
    refine ⟨⟨t, ht⟩, QuotientGroup.eq.mpr ?_⟩
    change (s.ρ p t)⁻¹ * (g : X) ∈ s.conn (s.groupAt p U)
    rw [d.finiteConnected hp hf hu, d.testCoset]
    exact fun x hx => (h x hx).trans (d.sameAction hp hf t x hx).symm
  · intro t
    change q (lift t) = 1 ↔ _
    rw [ker]
    change s.ρ p t ∈ s.conn (s.groupAt p U) ↔ _
    rw [d.finiteConnected hp hf hu, d.restrictionKernel hp hf]

theorem fieldResult : s.FieldResult W P := by
  refine ⟨d.fieldNormal, d.fieldFinite, d.memField, fun p hp hf =>
    ⟨fun _ hu => d.quotientOfFinite hp hf hu, ?_, ?_⟩⟩
  · intro U eq t ht
    apply (d.restrictionKernel hp hf t).mp
    rw [← d.connected hp hf.covered]
    have hle : s.groupAt p U ≤ s.groupAt p ⊤ :=
      d.monotone (Subgroup.map_mono le_top)
    apply d.connMono hle
    rw [eq]
    exact d.image_mem p ht
  · apply le_antisymm (d.connLe _)
    rw [d.finiteConnected hp hf d.fieldFinite, d.finiteComparison hp hf d.fieldFinite]
    rintro g ⟨t, ht, h⟩
    exact (d.fixes g).mpr fun x hx => (h x hx).trans ((d.memField t).mp ht x hx)

theorem componentsTwo : ComponentsOf (s.ρ 2) ⊤ (s.groupAt 2 ⊤) s.mt s.field := by
  rw [← d.connected Nat.prime_two (Or.inl rfl)]
  exact d.quotientOfFinite Nat.prime_two (Or.inl rfl) inferInstance

theorem corollaryC_proof :
    ∃ G, s.FullGroup W P G ∧ s.groupAt 2 ⊤ = G ∧
      ComponentsOf (s.ρ 2) ⊤ G s.mt s.field ∧ s.FieldResult W P := by
  have eq := d.fullGroup.2.2.2 2 Nat.prime_two (Or.inl rfl)
  exact ⟨d.matching ⊤, d.fullGroup, eq, eq ▸ d.componentsTwo, d.fieldResult⟩

end Geometry
end MixedMT
