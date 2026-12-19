-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Proofs.Cosets
public import MixedMT.Defs.Periods

public section
namespace MixedMT

variable {Γ X X' : Type} [Group Γ] [Group X] [Group X'] {s : System Γ X}
  {t : System Γ X'} {W P : ℕ → Prop} {p : ℕ}

theorem componentPreimage (d : Geometry W P s) (r : Grading s t p)
    {g : X} (hg : g ∈ s.groupAt p ⊤) :
    r.map g ∈ t.conn (t.groupAt p ⊤) ↔ g ∈ s.conn (s.groupAt p ⊤) := by
  rw [← r.ontoConn]
  constructor
  · rintro ⟨x, hx, heq⟩
    have diff := r.unipotent (x⁻¹ * g)
      ((s.groupAt p ⊤).mul_mem ((s.groupAt p ⊤).inv_mem (d.connLe _ hx)) hg)
      (by rw [map_mul, map_inv, heq, inv_mul_cancel])
    have h := (s.conn (s.groupAt p ⊤)).mul_mem hx diff
    rwa [mul_inv_cancel_left] at h
  · exact fun h => ⟨g, h, rfl⟩

theorem gradedComponents (d : Geometry W P s) (e : Geometry W P t)
    (hp : Nat.Prime p) (hf : Full W P p) (r : Grading s t p) :
    OnComponents r ∧ s.field = t.field := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rw [← r.onto] at hy
    exact hy
  · intro x hx y hy
    rw [← map_inv, ← map_mul]
    exact componentPreimage d r ((s.groupAt p ⊤).mul_mem ((s.groupAt p ⊤).inv_mem hx) hy)
  · ext a
    rw [← d.restrictionKernel hp hf, ← e.restrictionKernel hp hf, ← r.commutes,
      ← d.connected hp hf.covered, ← e.connected hp hf.covered]
    exact (componentPreimage d r (d.image_mem p (Subgroup.mem_top a))).symm

/-- Closed image and the inverse-image property give opposite inclusions. -/
theorem Morphism.imageLocus {A B : Type} {a : Point A} {b : Point B}
    (m : Morphism a b) : b.locus = m.f '' a.locus := by
  apply Set.Subset.antisymm
  · exact b.minimal _ m.closedImage ⟨a.value, a.contains, m.maps⟩
  · apply Set.image_subset_iff.mpr
    exact a.minimal _ (m.pull _ b.isClosed) (show m.f a.value ∈ b.locus by
      rw [m.maps]
      exact b.contains)

/-- Identify the conjugate of each geometric torsor separately. -/
theorem jointClosure (d : Geometry W P s) (a : Periods s) :
    a.joint.locus = a.orbit '' (d.matching ⊤ : Set X) := by
  have bar : a.jointBar.locus = a.orbit '' (s.mt : Set X) := by
    rw [a.subquotient.imageLocus, a.periodTheorem, a.equivariant]
  rw [a.descend, bar]
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨u, hu⟩
    rw [a.equations] at hu
    obtain ⟨g, hx, he⟩ := hu
    exact ⟨g, ⟨u, Subgroup.mem_top _, fun h hh =>
      s.injective ((he h hh).trans (d.onHodge u hh).2.symm)⟩, hx⟩
  · rintro ⟨g, ⟨u, _, matchH⟩, hx⟩
    refine ⟨u, ?_⟩
    rw [a.equations]
    exact ⟨g, hx, fun h hh => by rw [matchH h hh, (d.onHodge u hh).2]⟩

theorem periods_proof (d : Geometry W P s) (a : Periods s) :
    ∃ G, s.FullGroup W P G ∧
      a.joint.locus = a.orbit '' (G : Set X) ∧
      a.single.locus = a.orbitSingle '' (a.project '' (G : Set X)) ∧
      ∀ f, a.eval f a.single.value = 0 →
        ∀ g ∈ a.project '' (G : Set X), a.eval f (a.orbitSingle g) = 0 := by
  have joint := jointClosure d a
  have single : a.single.locus = a.orbitSingle '' (a.project '' (d.matching ⊤ : Set X)) := by
    rw [a.forget.imageLocus, joint, Set.image_image, Set.image_image]
    simp only [a.block]
  refine ⟨d.matching ⊤, d.fullGroup, joint, single, ?_⟩
  intro f hf g hg
  apply a.single.minimal _ (a.zeroClosed f) hf
  rw [single]
  exact ⟨g, hg, rfl⟩

end MixedMT
