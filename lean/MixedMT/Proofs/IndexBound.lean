-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The saturation index in the proof of Proposition 6.3

Use coordinates in the saturated lattice in which the marked column is
the first basis vector. The last n coordinates of every translate vanish
modulo p^s. Residue vectors in those n coordinates inject into the quotient
by the orbit span. The quotient itself may have more elements.
-/

@[expose] public section
namespace MixedMT.Columns

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Number of possible marks on a rank n lattice at precision p^(2s). -/
theorem markCount (p : ℕ) [Fact p.Prime] (n s : ℕ) :
    Nat.card (Fin n → ZMod (p ^ (2*s))) = p ^ (2*n*s) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  congr 1
  ac_rfl

theorem residue_span (s : ℕ) (orbit : Set (Fin (n+1) → ℤ_[p]))
    (close : ∀ v ∈ orbit, ∀ i : Fin n, PadicInt.toZModPow s (v i.succ) = 0)
    (x : Fin (n+1) → ℤ_[p]) (hx : x ∈ Submodule.span ℤ_[p] orbit) :
    ∀ i : Fin n, PadicInt.toZModPow s (x i.succ) = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact close v hv
  | zero => simp
  | add x y _ _ ih jh => intro i; simp [ih i, jh i]
  | smul a x _ ih => intro i; simp [ih i]

/-- Explicit representatives with first coordinate zero. -/
noncomputable def rep (p : ℕ) [Fact p.Prime] (s : ℕ) (v : Fin n → ZMod (p ^ s)) :
    Fin (n+1) → ℤ_[p] := Fin.cons 0 (fun i => ((v i).val : ℤ_[p]))

theorem residue_rep (s : ℕ) (v : Fin n → ZMod (p ^ s)) (i : Fin n) :
    PadicInt.toZModPow s (rep p s v i.succ) = v i := by
  simp [rep]

theorem saturationIndex (s : ℕ) (orbit : Set (Fin (n+1) → ℤ_[p]))
    (close : ∀ v ∈ orbit, ∀ i : Fin n, PadicInt.toZModPow s (v i.succ) = 0)
    [Finite ((Fin (n+1) → ℤ_[p]) ⧸ Submodule.span ℤ_[p] orbit)] :
    p ^ (s * n) ≤ Nat.card ((Fin (n+1) → ℤ_[p]) ⧸ Submodule.span ℤ_[p] orbit) := by
  let A := Submodule.span ℤ_[p] orbit
  let j := fun v : Fin n → ZMod (p ^ s) => A.mkQ (rep p s v)
  have inj : Function.Injective j := by
    intro v w he
    have hm : rep p s v - rep p s w ∈ A := (Submodule.Quotient.eq A).mp he
    funext i
    have hv := residue_span s orbit close _ hm i
    rwa [Pi.sub_apply, map_sub, residue_rep, residue_rep, sub_eq_zero] at hv
  have bound := Nat.card_le_card_of_injective j inj
  rwa [Nat.card_eq_fintype_card (α := Fin n → ZMod (p ^ s)),
    Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul] at bound

/-- A subpower index at a positive logarithmic cut leaves no direction
transverse to the marked column. -/
theorem rankOne (s : ℕ) (orbit : Set (Fin (n+1) → ℤ_[p]))
    (close : ∀ v ∈ orbit, ∀ i : Fin n, PadicInt.toZModPow s (v i.succ) = 0)
    [Finite ((Fin (n+1) → ℤ_[p]) ⧸ Submodule.span ℤ_[p] orbit)]
    (small : Nat.card ((Fin (n+1) → ℤ_[p]) ⧸ Submodule.span ℤ_[p] orbit) < p ^ s) :
    n = 0 := by
  by_contra hn
  have hle : s ≤ s * n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
  exact small.not_ge ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle).trans
    (saturationIndex s orbit close))

end MixedMT.Columns
