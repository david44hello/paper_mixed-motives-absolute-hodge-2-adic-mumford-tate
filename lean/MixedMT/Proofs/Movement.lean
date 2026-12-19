-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Proofs.Columns
public import MixedMT.Proofs.IndexBound
public import MixedMT.Proofs.Comparison

/-!
# From a moved vector to an admissible column

The measurement hypothesis below concerns only columns at a specified
depth whose induced map is injective. The passage from any movement at
all to this test is arithmetic. For varying images we use a cofinal set
of failures and one selection on the whole set, as in Proposition 6.3.
-/

@[expose] public section
namespace MixedMT.Columns
variable {p : ℕ} [Fact p.Prime] {ι : Type}

def Tested (p : ℕ) [Fact p.Prime] (s : ℕ) (v : ι → ℤ_[p])
    (g : AddMonoid.End (ι → ℤ_[p])) : Prop :=
  ∃ (m : ℕ) (w : ι → ℤ_[p]), (g ^ m) v = v + (p ^ s) • w ∧
    Function.Injective (fun a : ZMod (p ^ s) => fun i => a * PadicInt.toZModPow s (w i))

/-- The odd-prime stable-line and Hodge-vector tests share this implication. -/
theorem fixedFromTests {w : Prop} (hw : w) (tests : Measurements w)
    {v : ι → ℤ_[p]} {g : AddMonoid.End (ι → ℤ_[p])}
    (level : Level (if p = 2 then p * p else p) g)
    (mark : (∃ k, ∀ s ≥ k, Tested p s v g) → tests.bad) : g v = v := by
  by_contra moved
  apply noBadMark tests hw
  apply mark
  obtain ⟨k, hk⟩ := allDepths level moved
  refine ⟨k, fun s hs => ?_⟩
  obtain ⟨z, hz, _, hinj⟩ := hk s hs
  exact ⟨_, z, hz, hinj⟩

/-- A displacement not divisible by p^s reaches the specified cut by
taking a power of the given operator. -/
theorem testAtCut (s : ℕ) {v : ι → ℤ_[p]} {g : AddMonoid.End (ι → ℤ_[p])}
    (level : Level (if p = 2 then p * p else p) g)
    (moved : ¬∃ y, g v = v + (p ^ s) • y) : Tested p s v g := by
  obtain ⟨k, hk⟩ := firstDepth (f := g) (v := v) (fun h => moved ⟨0, by simpa using h⟩)
  have hks : k ≤ s := by
    by_contra h
    obtain ⟨u, _, hu⟩ := hk
    obtain ⟨a, ha⟩ := pow_dvd_pow p (le_of_not_ge h)
    rw [ha, mul_smul] at hu
    exact moved ⟨a • u, hu⟩
  have movement := attain Fact.out level hk (s - k)
  rw [Nat.add_sub_of_le hks] at movement
  obtain ⟨z, hz, he⟩ := movement
  exact ⟨_, z, he, halfBand hz s⟩

/-- Varying dyadic images on the return sheets. In contrast to the fixed
operator test, here neither the operator nor its initial depth is fixed. -/
theorem eventuallyClose (v : ι → ℤ_[2]) (scale : ℕ → ℕ)
    (image : ℕ → Set (AddMonoid.End (ι → ℤ_[2]))) (tests : Measurements True)
    (level : ∀ k, ∀ g ∈ image k, Level 4 g)
    (mark : (∀ N, ∃ k ≥ N, ∃ g ∈ image k, Tested 2 (scale k) v g) → tests.bad) :
    ∃ N, ∀ k ≥ N, ∀ g ∈ image k, ∃ y, g v = v + (2 ^ scale k : ℕ) • y := by
  by_contra h
  push Not at h
  apply noBadMark tests trivial
  apply mark
  intro N
  obtain ⟨k, hk, g, hg, hm⟩ := h N
  exact ⟨k, hk, g, hg, testAtCut _ (level k g hg) (fun ⟨y, hy⟩ => hm y hy)⟩

/-- Arithmetic fixation in coordinates on the saturated orbit lattice.
The first coordinate is the unit and the remaining coordinates count
the directions transverse to it. -/
theorem fixedOnReturn (n s : ℕ) (v : Fin (n+1) → ℤ_[2])
    (orbit : Set (Fin (n+1) → ℤ_[2])) (unit : v 0 = 1)
    (adapted : ∀ i : Fin n, v i.succ = 0)
    (first : ∀ x ∈ orbit, x 0 = 1)
    (close : ∀ x ∈ orbit, ∃ y, x = v + (2 ^ s : ℕ) • y)
    [Finite ((Fin (n+1) → ℤ_[2]) ⧸ Submodule.span ℤ_[2] orbit)]
    (small : Nat.card ((Fin (n+1) → ℤ_[2]) ⧸ Submodule.span ℤ_[2] orbit) < 2 ^ s) :
    ∀ x ∈ orbit, x = v := by
  have vanishing : ∀ x ∈ orbit, ∀ i : Fin n, PadicInt.toZModPow s (x i.succ) = 0 := by
    intro x hx i
    obtain ⟨y, rfl⟩ := close x hx
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Pi.add_apply,
      adapted, zero_add, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact dvd_mul_right _ _
  obtain rfl := rankOne s orbit vanishing small
  intro x hx
  funext i
  have hi : i = 0 := by omega
  rw [hi, unit, first x hx]

end MixedMT.Columns
