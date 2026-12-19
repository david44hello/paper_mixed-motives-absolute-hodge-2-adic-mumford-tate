-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packet and weight bounds

The exponent r counts a fixed number of marked coordinates. Take r equal
to twice the rank in the column test, or its square in the orbit test.
Rounding the logarithmic band length up costs a constant. The bounds are
stated on the real axis so they apply along any unbounded sequence of
measurement scales tending to infinity.
-/

public section
open Filter Asymptotics
namespace MixedMT.Estimates

theorem roundedBand {p k τ : ℝ} (hp : 1 < p) (hk : 1 ≤ k)
    {s : ℕ} (hs : (s : ℝ) ≤ τ * Real.logb p k + 1) :
    p ^ s ≤ p * k ^ τ := by
  have pp := zero_lt_one.trans hp
  have pk := zero_lt_one.trans_le hk
  rw [← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le hp.le hs).trans ?_
  rw [Real.rpow_add pp, Real.rpow_one, mul_comm τ, Real.rpow_mul pp.le,
    Real.rpow_logb pp (Ne.symm (ne_of_lt hp)) pk, mul_comm]

/-- A polynomial lower bound on the smaller packet mass suffices if its
decay exponent is strictly less than one half. -/
theorem enoughMass (δ : ℝ → ℝ) {c r : ℝ} (hc : 0 < c) (hr : r < 1/2)
    (bound : ∀ᶠ k in atTop, 1 ≤ c * k ^ r * δ k) :
    (fun k : ℝ => 1 + Real.log k) =o[atTop] (fun k => k ^ (1/2 : ℝ) * δ k) := by
  have pos := sub_pos.mpr hr
  have one : (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun k => k ^ (1/2 - r)) := by
    apply (isLittleO_const_left_of_ne one_ne_zero).mpr
    exact tendsto_atTop_mono (fun x => le_abs_self _) (tendsto_rpow_atTop pos)
  apply (one.add (isLittleO_log_rpow_atTop pos)).trans_isBigO
  refine isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [bound, eventually_gt_atTop (0 : ℝ)] with k h hk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hk.le _)]
  calc
    _ = k ^ (1/2 - r) * 1 := (mul_one _).symm
    _ ≤ k ^ (1/2 - r) * (c * k ^ r * δ k) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hk.le _)
    _ = c * (k ^ (1/2 - r) * k ^ r * δ k) := by ring
    _ = c * (k ^ (1/2 : ℝ) * δ k) := by rw [← Real.rpow_add hk, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

/-- The degree bound for a mark with r coordinates, including rounding. -/
theorem markDegree {p k τ : ℝ} (hp : 1 < p) (hk : 1 ≤ k)
    {s : ℕ} (hs : (s : ℝ) ≤ τ * Real.logb p k + 1) (r : ℕ) :
    p ^ (r*s) ≤ p ^ r * k ^ (τ * r) := by
  have pp := zero_lt_one.trans hp
  rw [Nat.mul_comm, pow_mul, Real.rpow_mul_natCast (zero_le_one.trans hk), ← mul_pow]
  exact pow_le_pow_left₀ (pow_nonneg pp.le _) (roundedBand hp hk hs) r

/-- Sufficient mass for both odd-prime tests from the lower bound on the
mass of a prescribed mark and the strict exponent inequality. -/
theorem oddPackets {p τ c : ℝ} (hp : 1 < p) (hc : 0 < c) (r : ℕ)
    (gap : τ * r < 1/2) (s : ℝ → ℕ) (δ : ℝ → ℝ)
    (cut : ∀ᶠ k in atTop, (s k : ℝ) ≤ τ * Real.logb p k + 1)
    (mass : ∀ᶠ k in atTop, 0 ≤ δ k ∧ 1 ≤ c * p ^ (r*s k) * δ k) :
    (fun k : ℝ => 1 + Real.log k) =o[atTop] (fun k => k ^ (1/2 : ℝ) * δ k) := by
  have pp := zero_lt_one.trans hp
  apply enoughMass δ (mul_pos hc (pow_pos pp r)) gap
  filter_upwards [cut, mass, eventually_ge_atTop (1 : ℝ)] with k hs hm hk
  refine hm.2.trans (mul_le_mul_of_nonneg_right ?_ hm.1)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (markDegree hp hk hs r) hc.le

/-- For the fine sheet use a downward-rounded cut, so the mark count
introduces no extra constant in the height-over-mass estimate. -/
theorem dyadicReturn {k α₀ α ε cost : ℝ} {s r : ℕ} (hk : 1 ≤ k)
    (cut : (s : ℝ) ≤ ε * Real.logb 2 k) (gap : ε * r < α - α₀)
    (bound : cost ≤ 2 ^ (r*s) * k ^ α₀) : cost ≤ k ^ α := by
  have pk := zero_lt_one.trans_le hk
  have hcut : (2 : ℝ) ^ s ≤ k ^ ε := by
    rw [← Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) cut).trans
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) pk]
  refine bound.trans ?_
  rw [Nat.mul_comm, pow_mul]
  calc
    _ ≤ (k ^ ε) ^ r * k ^ α₀ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hcut r) (by positivity)
    _ = k ^ (ε * r + α₀) := by rw [Real.rpow_add pk, Real.rpow_mul_natCast pk.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk (by linarith)

end MixedMT.Estimates
