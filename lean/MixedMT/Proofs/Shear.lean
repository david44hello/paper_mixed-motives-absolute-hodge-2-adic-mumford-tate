-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mixed scales and bounded shears

Use the sup norm in each fixed basis. The bound is uniform in the
measurement scale. It applies to maps with bounded entries that preserve
weights and to entries of size at most a constant times the scale when
the weight drops by two or more.
-/

@[expose] public section
namespace MixedMT.Shear

/-- The ratio of the two weight scales has exponent (j-i)/2. A drop
of at least two absorbs even linear growth. -/
theorem entry {k i j C D : ℝ} {a r : ℂ}
    (hk : 1 ≤ k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (scale : ‖r‖ ≤ D * k ^ ((j - i) / 2))
    (growth : a = 0 ∨ (j ≤ i ∧ ‖a‖ ≤ C) ∨ (j ≤ i - 2 ∧ ‖a‖ ≤ k * C)) :
    ‖r * a‖ ≤ D * C := by
  have kp := zero_lt_one.trans_le hk
  rcases growth with rfl | ⟨hji, ha⟩ | ⟨hji, ha⟩
  · simpa using mul_nonneg hd hc
  · rw [norm_mul]
    have h := Real.rpow_le_rpow_of_exponent_le hk (show (j - i) / 2 ≤ 0 by linarith)
    rw [Real.rpow_zero] at h
    exact mul_le_mul (scale.trans (mul_le_of_le_one_right hd h)) ha (norm_nonneg _) hd
  · rw [norm_mul]
    have h := Real.rpow_le_rpow_of_exponent_le hk (show (j - i) / 2 ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at h
    refine (mul_le_mul (scale.trans (mul_le_mul_of_nonneg_left h hd)) ha
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc, inv_mul_cancel_left₀ kp.ne']

variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def applyMatrix (B : J → I → ℂ) (x : I → ℂ) (j : J) := ∑ i, B j i * x i

theorem matrixBound {C : ℝ} (hc : 0 ≤ C) (B : J → I → ℂ)
    (hb : ∀ j i, ‖B j i‖ ≤ C) (x : I → ℂ) :
    ‖applyMatrix B x‖ ≤ Fintype.card I * C * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  calc
    _ ≤ ∑ i, ‖B j i * x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, C * ‖x‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (hb j i) (norm_le_pi_norm x i) (norm_nonneg _) hc
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Both sides of the change of frame have the same uniform bound. -/
theorem bounded {C : ℝ} (hc : 0 ≤ C) (B : J → I → ℂ)
    (hb : ∀ j i, ‖B j i‖ ≤ C) (x : I → ℂ) (y : J → ℂ) :
    ‖(x, y + applyMatrix B x)‖ ≤ (1 + Fintype.card I * C) * ‖(x, y)‖ ∧
    ‖(x, y - applyMatrix B x)‖ ≤ (1 + Fintype.card I * C) * ‖(x, y)‖ := by
  have h := (matrixBound hc B hb x).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le (x, y)) (by positivity))
  have hx : ‖x‖ ≤ (1 + Fintype.card I * C) * ‖(x, y)‖ :=
    (norm_fst_le (x, y)).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp; positivity))
  have hs : ‖y‖ + ‖applyMatrix B x‖ ≤ (1 + Fintype.card I * C) * ‖(x, y)‖ := by
    rw [add_mul, one_mul]
    exact add_le_add (norm_snd_le (x, y)) h
  exact ⟨norm_prod_le_iff.mpr ⟨hx, (norm_add_le _ _).trans hs⟩,
    norm_prod_le_iff.mpr ⟨hx, (norm_sub_le _ _).trans hs⟩⟩

end MixedMT.Shear
