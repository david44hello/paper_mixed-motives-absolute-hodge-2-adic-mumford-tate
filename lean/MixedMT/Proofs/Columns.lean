-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-!
# Raising the displacement of an arithmetic column

The same calculation treats the level-four dyadic argument of Proposition 6.3
and the odd-prime step of Lemma 4.6. No norm comparison or logarithm is needed.
After raising the displacement to a chosen depth, a unit coordinate makes
the column injective on the half-band of that length.
-/

@[expose] public section
namespace MixedMT.Columns
variable {A : Type} [AddCommGroup A] {p s : ℕ} {g : AddMonoid.End A} {x u : A}

/-- At level m, the endomorphism is the identity modulo m. -/
def Level (m : ℕ) (f : AddMonoid.End A) : Prop := ∀ y, ∃ z, f y = y + m • z

def Primitive (p : ℕ) (v : A) : Prop := ¬∃ z, v = p • z

def Moves (p s : ℕ) (f : AddMonoid.End A) (x : A) : Prop :=
  ∃ u, Primitive p u ∧ f x = x + (p ^ s) • u

theorem Level.power {m : ℕ} (hg : Level m g) (n : ℕ) : Level m (g ^ n) := by
  intro y
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := hg ((g ^ n) y)
    refine ⟨z + w, ?_⟩
    rw [pow_succ']
    change g ((g ^ n) y) = _
    rw [hw, hz, smul_add, add_assoc]

theorem Level.weaken {m : ℕ} (hg : Level m g) (h : p ∣ m) : Level p g := by
  obtain ⟨r, rfl⟩ := h
  intro y
  obtain ⟨z, hz⟩ := hg y
  exact ⟨r • z, by rw [hz, mul_smul]⟩

/-- First-order expansion in the displacement of u, keeping the second
order error as a multiple in the original lattice. -/
theorem firstOrder (hg : Level p g) {c : A} (hc : g u = u + p • c) (n : ℕ) :
    ∃ b : A, (g ^ n) u = u + n • (p • c) + p • (p • b) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨z, hz⟩ := hg c
    refine ⟨n • z + g b, ?_⟩
    rw [pow_succ']
    change g ((g ^ n) u) = _
    rw [hb, map_add, map_add, hc, map_nsmul, map_nsmul, hz,
      map_nsmul, map_nsmul, succ_nsmul, smul_add, smul_add, smul_add, smul_add]
    simp only [smul_comm n p]
    abel

/-- The quadratic coefficient is n choose 2. -/
theorem expansion (hg : Level p g) {c : A} (hc : g u = u + p • c)
    (hx : g x = x + (p ^ s) • u) (n : ℕ) :
    ∃ b : A, (g ^ n) x = x + (p ^ s) •
      (n • u + n.choose 2 • (p • c) + p • (p • b)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨z, hz⟩ := firstOrder hg hc n
    refine ⟨b + z, ?_⟩
    rw [pow_succ]
    change (g ^ n) (g x) = _
    rw [hx, map_add, map_nsmul, hb, hz, Nat.choose_succ_succ n 1, Nat.choose_one_right,
      succ_nsmul, add_smul]
    simp only [smul_add]
    abel

theorem rise (hp : p.Prime) (hg : Level (if p = 2 then p * p else p) g)
    (hx : Moves p s g x) : Moves p (s + 1) (g ^ p) x := by
  obtain ⟨v, hv, hx⟩ := hx
  have hl : Level p g := hg.weaken (by split <;> simp)
  obtain ⟨c, hc, z, hz⟩ : ∃ c : A, g v = v + p • c ∧ ∃ z : A, p.choose 2 • c = p • z := by
    by_cases h2 : p = 2
    · rw [ite_eq_left h2] at hg
      obtain ⟨z, ez⟩ := hg v
      exact ⟨p • z, by rw [ez, mul_smul], z, by rw [h2]; simp⟩
    · obtain ⟨c, hc⟩ := hl v
      obtain ⟨a, ea⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) (lt_of_le_of_ne hp.two_le (Ne.symm h2))
      exact ⟨c, hc, a • c, by rw [ea, mul_smul]⟩
  obtain ⟨b, hb⟩ := expansion hl hc hx p
  refine ⟨v + p • (z + b), ?_, ?_⟩
  · rintro ⟨u, hu⟩
    exact hv ⟨u - (z + b), by rw [smul_sub, ← hu, add_sub_cancel_right]⟩
  · rw [hb, pow_succ, mul_smul, smul_comm (p.choose 2) p c, hz]
    simp only [smul_add, add_assoc]

theorem attain (hp : p.Prime) (hg : Level (if p = 2 then p * p else p) g)
    (hx : Moves p s g x) (n : ℕ) : Moves p (s + n) (g ^ (p ^ n)) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ p n, pow_mul, ← Nat.add_assoc]
    exact rise hp (hg.power _) ih

/-- The difference column induces an injection from the hot half
into the lower residue of the target, even in a mixed ambient lattice. -/
theorem halfBand {ι : Type} [Fact p.Prime] {w : ι → ℤ_[p]} (hw : Primitive p w) (s : ℕ) :
    Function.Injective (fun a : ZMod (p ^ s) => fun i => a * PadicInt.toZModPow s (w i)) := by
  obtain ⟨i, hi⟩ : ∃ i, IsUnit (w i) := by
    by_contra h
    push Not at h
    have div : ∀ i, (p : ℤ_[p]) ∣ w i :=
      fun i => (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp (h i))
    choose v hv using div
    exact hw ⟨v, funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, hv]⟩
  intro a b he
  exact (hi.map (PadicInt.toZModPow s)).mul_left_inj.mp (congrFun he i)

/-- Exact displacement in a p-adic lattice. The primitive factor cannot
be lost by cancellation, because the lattice is torsion free. -/
theorem exactDepth {ι : Type} [Fact p.Prime] {f : AddMonoid.End (ι → ℤ_[p])}
    {v : ι → ℤ_[p]} (h : Moves p s f v) :
    (∃ a, f v = v + (p ^ s) • a) ∧ ¬∃ b, f v = v + (p ^ (s+1)) • b := by
  obtain ⟨u, hu, eq⟩ := h
  refine ⟨⟨u, eq⟩, ?_⟩
  rintro ⟨b, hb⟩
  rw [pow_succ, mul_smul] at hb
  apply hu
  refine ⟨b, ?_⟩
  have hpos := pow_ne_zero s (Fact.out : p.Prime).ne_zero
  exact nsmul_right_injective hpos (add_left_cancel (eq.symm.trans hb))

/-- A nonzero displacement has finite depth, even for an infinite product.
Use the separatedness of the p-adic filtration at one coordinate. -/
theorem firstDepth {ι : Type} [Fact p.Prime] {f : AddMonoid.End (ι → ℤ_[p])}
    {v : ι → ℤ_[p]} (h : f v ≠ v) : ∃ k, Moves p k f v := by
  classical
  let divisible := fun n : ℕ => ∃ b, f v = v + (p ^ n) • b
  have finiteDepth : ∃ n, ¬divisible n := by
    by_contra h'
    push Not at h'
    apply h
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨b, hb⟩ := h' n
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton, hb, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply,
      nsmul_eq_mul, Nat.cast_pow]
    exact dvd_mul_right _ _
  have fail := Nat.find_spec finiteDepth
  have hn : Nat.find finiteDepth ≠ 0 := by
    intro hz
    rw [hz] at fail
    exact fail ⟨f v - v, by simp⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlt : k < Nat.find finiteDepth := hk.symm ▸ Nat.lt_succ_self k
  obtain ⟨u, hu⟩ := not_not.mp (Nat.find_min finiteDepth hlt)
  refine ⟨k, u, ?_, hu⟩
  rintro ⟨b, rfl⟩
  rw [hk] at fail
  exact fail ⟨b, by rw [pow_succ, mul_smul]; exact hu⟩

/-- A moved column supplies primitive half-band injections at every
sufficiently large depth, with a power of the original arithmetic operator. -/
theorem allDepths {ι : Type} [Fact p.Prime] {f : AddMonoid.End (ι → ℤ_[p])}
    {v : ι → ℤ_[p]} (hg : Level (if p = 2 then p * p else p) f) (h : f v ≠ v) :
    ∃ k, ∀ n ≥ k, ∃ w : ι → ℤ_[p],
      (f ^ (p ^ (n - k))) v = v + (p ^ n) • w ∧
      (¬∃ z, (f ^ (p ^ (n - k))) v = v + (p ^ (n+1)) • z) ∧
      Function.Injective (fun a : ZMod (p ^ n) => fun i => a * PadicInt.toZModPow n (w i)) := by
  obtain ⟨k, hk⟩ := firstDepth h
  refine ⟨k, fun n hn => ?_⟩
  have movement := attain Fact.out hg hk (n - k)
  rw [Nat.add_sub_of_le hn] at movement
  have depth := exactDepth movement
  obtain ⟨w, hw, he⟩ := movement
  exact ⟨w, he, depth.2, halfBand hw n⟩

end MixedMT.Columns
