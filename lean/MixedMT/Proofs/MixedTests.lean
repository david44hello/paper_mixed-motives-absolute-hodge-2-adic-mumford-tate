-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Proofs.Movement
public import MixedMT.Proofs.Plucker
public import MixedMT.Proofs.Duality

/-!
# Recovering the mixed group from rational equations and column tests

This version specializes the abstract comparison of Theorem 4.2 to a
rational coefficient space and its p-adic extension. The approximation
sequence lies in the kernel of evaluation at one. Stability, the
equations, the Plücker line and the lattice displacement are explicit.
Placement of the two types of mark and the weight argument still require
the geometry and measurement assumptions of the paper.
-/

@[expose] public section
open Module TensorProduct
namespace MixedMT
open Equations DetQuotient Columns

/-- A lattice element failing to be fixed, with local test instructions
for arithmetic powers whose primitive differences inject a half-band. -/
def MovedColumn (p : ℕ) [Fact p.Prime] {w : Prop} (tests : Measurements w) : Prop :=
  ∃ (n : ℕ) (v : Fin n → ℤ_[p]) (g : AddMonoid.End (Fin n → ℤ_[p])),
    Level (if p = 2 then p * p else p) g ∧ g v ≠ v ∧
    ((∃ k, ∀ s ≥ k, Tested p s v g) → tests.bad)

theorem MovedColumn.obstruction {p : ℕ} [Fact p.Prime] {w : Prop}
    {tests : Measurements w} (h : MovedColumn p tests) : tests.bad := by
  obtain ⟨_, v, g, level, move, mark⟩ := h
  obtain ⟨k, hk⟩ := allDepths level move
  apply mark
  refine ⟨k, fun s hs => ?_⟩
  obtain ⟨z, hz, _, hinj⟩ := hk s hs
  exact ⟨_, z, hz, hinj⟩

variable {X V : Type} [Group X] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V] {p : ℕ} [Fact p.Prime]

/-- Right translation on the full degree space of polynomials in all
matrix entries, with no weight decomposition of the defining ideal. -/
theorem comparisonFromBands {W : ℕ → Prop} (hw : W p)
    (M : Fiber X) (A : Subgroup X)
    (ev : X → Dual ℚ_[p] (ℚ_[p] ⊗[ℚ] V))
    (right : X → (ℚ_[p] ⊗[ℚ] V) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℚ] V))
    (formula : ∀ g x f, ev x (right g f) = ev (x*g) f)
    (dense : ∀ f, (∀ a ∈ A, ev a f = 0) ↔ ∀ h ∈ M.conn, ev h f = 0)
    (cuts : ∀ x, (∀ f, (∀ h ∈ M.conn, ev h f = 0) → ev x f = 0) → x ∈ M.conn)
    (B : ℕ → Submodule ℚ V)
    (atOne : ∀ k, ∀ f ∈ (B k).baseChange ℚ_[p], ev 1 f = 0)
    (reduction : ∀ k, finrank ℚ_[p] (equations ev A) ≤ finrank ℚ (B k))
    (orbit columns : Measurements (W p))
    (row : (∀ k, ¬∀ a ∈ A, ∀ f ∈ (B k).baseChange ℚ_[p],
      right a f ∈ (B k).baseChange ℚ_[p]) → orbit.bad)
    (wt : Submodule ℚ V → ℤ)
    (twistFixed : Submodule ℚ V → Prop)
    (twistTest : ∀ r : Submodule ℚ V, lineStabilizer (r.baseChange ℚ_[p]) right = (M.conn : Set X) →
      ¬twistFixed r → MovedColumn p columns)
    (purity : ∀ r, twistFixed r → wt r = 0)
    (line : ∀ r, wt r = 0 → (M.mt : Set X) ⊆ lineStabilizer (r.baseChange ℚ_[p]) right)
    {T : Type} (fixes : X → T → Prop)
    (mt3 : ∀ g, g ∈ M.mt ↔ ∀ h, fixes g h)
    (vectorTest : ∀ g ∈ M.conn, ∀ h, ¬fixes g h → MovedColumn p columns) :
    M.conn = M.mt := by
  let extend := fun r : Submodule ℚ V => r.baseChange ℚ_[p]
  let stable := fun r : Submodule ℚ V =>
    ∀ a ∈ A, ∀ f ∈ extend r, right a f ∈ extend r
  have maximal : ∀ k, stable (B k) → extend (B k) ≤ equations ev A := by
    intro k hk f hf
    apply (annihilator ev A f).mpr
    intro a ha
    have h := atOne k _ (hk a ha f hf)
    rwa [formula, one_mul] at h
  apply theorem4_2_proof hw
  exact {
    R := Submodule ℚ V
    K := ℚ_[p]
    coeff := ℚ_[p] ⊗[ℚ] V
    extended := extend
    ideal := equations ev A
    stable := stable
    approx := B
    maximal := maximal
    reduction := fun k => (reduction k).trans_eq (Orbit.dimension ℚ_[p] (B k)).symm
    orbit := orbit
    shortRelations := row
    line := fun r => lineStabilizer (extend r) right
    plucker := plucker extend ev A M.conn right formula dense cuts
    weight := wt
    fixedTwist := twistFixed
    columns := columns
    lineMark := fun r hr h => (twistTest r hr h).obstruction
    purity := purity
    hodgeLine := line
    detector := T
    fixes := fixes
    mt3 := mt3
    vectorMark := fun g hg h hn => (vectorTest g hg h hn).obstruction }

end MixedMT
