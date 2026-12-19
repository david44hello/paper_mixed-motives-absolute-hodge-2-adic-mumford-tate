-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Entropy comparison for two readings of a uniform finite label

In the orbit proof, a is the reading by cells together with the group
coordinate, and b is the reading by marker boxes. The cells need not
have equal sizes. We bound both conditional entropies using a bound on
how many b-values meet a single a-fiber and a pointwise size ratio.
-/

@[expose] public section
open Finset
namespace MixedMT.Readings

variable {Ω A B : Type} [Fintype Ω] [DecidableEq A] [DecidableEq B]

def cell (a : Ω → A) (i : A) : Finset Ω := univ.filter (fun x => a x = i)

def refineCell (a : Ω → A) (b : Ω → B) (i : A) (j : B) : Finset Ω :=
  (cell a i).filter (fun x => b x = j)

noncomputable def ratio (a : Ω → A) (b : Ω → B) (x : Ω) : ℝ :=
  ((cell a (a x)).card : ℝ) / (refineCell a b (a x) (b x)).card

/-- Conditional entropy of b given a, with the uniform measure on labels. -/
noncomputable def conditional (b : Ω → B) (a : Ω → A) : ℝ :=
  (∑ x, Real.log (ratio a b x)) / (Fintype.card Ω : ℝ)

theorem sumRatio (a : Ω → A) (b : Ω → B) (i : A) :
    ∑ x ∈ cell a i, ratio a b x =
      ((cell a i).image b).card * ((cell a i).card : ℝ) := by
  have cover : ∀ x ∈ cell a i, b x ∈ (cell a i).image b :=
    fun x hx => mem_image_of_mem b hx
  rw [← sum_fiberwise_of_maps_to cover]
  calc
    _ = ∑ _j ∈ (cell a i).image b, ((cell a i).card : ℝ) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
      have pos : 0 < (refineCell a b i (b y)).card :=
        card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩
      let part := refineCell a b i (b y)
      change ∑ x ∈ part, ratio a b x = _
      calc
        _ = ∑ _x ∈ part, ((cell a i).card : ℝ) / part.card := by
          apply sum_congr rfl
          intro x hx
          obtain ⟨hx', hj'⟩ := mem_filter.mp hx
          have hi := (mem_filter.mp hx').2
          unfold ratio
          rw [hi, hj']
        _ = _ := by
          have nz : (part.card : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
          rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ nz]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem boundedSum (a : Ω → A) (b : Ω → B) (C : ℕ)
    (overlap : ∀ i, ((cell a i).image b).card ≤ C) :
    ∑ x, ratio a b x ≤ (C : ℝ) * Fintype.card Ω := by
  have cover : ∀ x ∈ (univ : Finset Ω), a x ∈ univ.image a :=
    fun x hx => mem_image_of_mem a hx
  have const : (C : ℝ) * Fintype.card Ω = ∑ _x : Ω, (C : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  rw [const, ← sum_fiberwise_of_maps_to cover, ← sum_fiberwise_of_maps_to cover (fun _ => (C : ℝ))]
  apply sum_le_sum
  intro i _
  change ∑ x ∈ cell a i, ratio a b x ≤ ∑ _ ∈ cell a i, (C : ℝ)
  rw [sumRatio, sum_const, nsmul_eq_mul, mul_comm _ (C : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap i) (by positivity)

theorem entropyBounds [Nonempty Ω] (a : Ω → A) (b : Ω → B) (C : ℕ) (D : ℝ)
    (hd : 0 ≤ D) (overlap : ∀ i, ((cell a i).image b).card ≤ C)
    (size : ∀ x, ((cell b (b x)).card : ℝ) ≤ D * (cell a (a x)).card) :
    conditional b a ≤ C ∧ conditional a b ≤ D * C := by
  have pos : (0 : ℝ) < Fintype.card Ω := by positivity
  have forward := boundedSum a b C overlap
  constructor
  · apply (div_le_iff₀ pos).mpr
    exact (sum_le_sum fun x _ => Real.log_le_self (by unfold ratio; positivity)).trans forward
  · apply (div_le_iff₀ pos).mpr
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left forward hd)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x _
    refine (Real.log_le_self (by unfold ratio; positivity)).trans ?_
    have same : refineCell b a (b x) (a x) = refineCell a b (a x) (b x) := by
      ext z
      simp [refineCell, cell, and_comm]
    unfold ratio
    rw [same, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (size x) (by positivity)

end MixedMT.Readings
