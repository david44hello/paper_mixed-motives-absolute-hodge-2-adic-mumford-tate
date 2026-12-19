-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedMT.Defs.Periods
public import MixedMT.Defs.AJ
import MixedMT.Proofs.Consequences
import MixedMT.Proofs.Splitting
import MixedMT.Proofs.AJ

@[expose] public section
namespace MixedMT

/- Prime restrictions record the arithmetic domain of the inputs.
The group calculations apply more generally once these inputs are supplied. -/

variable {X Γ : Type} [Group X] [Group Γ] {W P : ℕ → Prop} {p : ℕ} {M : Fiber X}

/-- Corollary 3.5. Project the dyadic comparison at arithmetic level. -/
theorem corollary3_5 (d : Dyadic M) : M.conn = M.mt :=
  corollary3_5_proof d

/-- Lemma 4.4. Meet, restrict, then grade on the line. -/
theorem lineResidue (d : Grid) : d.resolved :=
  lineResidue_proof d

/-- Lemma 4.5. Both sizes must match at the same selections. -/
theorem arrowTransport (d : Cut) (h : d.transported) :
    d.source.arrow ↔ d.moved.arrow :=
  arrowTransport_proof d h

/-- Lemma 4.7. Rationality of the degree ideal in the orbit test. -/
theorem orbitDescent (hp : p.Prime) (ho : p ≠ 2) (hw : W p) (d : OddTests (W p) M) :
    ∃ r, d.extended r = d.ideal :=
  orbitDescent_proof hw d

/-- Theorem 4.2. Equations on the full mixed affine sum. -/
theorem theorem4_2 (hp : p.Prime) (ho : p ≠ 2) (hw : W p) (d : OddTests (W p) M) :
    M.conn = M.mt :=
  theorem4_2_proof hw d

/-- Corollary 4.8. Pass to the subquotient by the two surjections. -/
theorem corollary4_8 (hp : p.Prime) (ho : p ≠ 2) (hw : W p)
    (d : OddPresentation (W p) M) : Compared M :=
  corollary4_8_proof hw d

/-- Theorem 5.1. Number field comparison at a covered prime. -/
theorem theorem5_1 (hp : p.Prime) (hc : Covered W p) (d : NumberField W p M) :
    M.conn = M.mt :=
  theorem5_1_proof hc d

/-- Proposition 6.3. The marked class continues and becomes single-valued
on a finite cover, given the analytic and geometric inputs in Flat. -/
theorem persistence (d : Flat) : d.everywhere ∧ d.global :=
  persistence_proof d

/-- Theorem A. Both the connected group and its unipotent radical in the
chosen marking for a finitely generated field. -/
theorem theoremA (hp : p.Prime) (hc : Covered W p) (d : Presentation W p M) :
    M.conn = M.mt ∧ M.radical M.conn = M.baseRu :=
  theoremA_proof hc d

/-- Remark 1.1. A Hodge section exists exactly when there is a section
equivariant for the entire Galois action. -/
theorem splitting (hp : p.Prime) (hc : Covered W p) (d : Presentation W p M)
    (e : Extension M) :
    (∃ f, e.hodge f ∧ e.sectionQ f) ↔ ∃ v, e.equivariant v ∧ e.project v = e.identityMap :=
  splitting_proof hc d e

/-- Proposition 7.2. A single conjugate, obtained at two, works at every
fully covered prime. -/
theorem numberFieldTransport (a : Conjugation) (d : AtNumberField W P a) :
    ∃! v, a.et 2 v = a.etTarget 2 ∧
      ∀ q, Nat.Prime q → Full W P q → a.et q v = a.etTarget q :=
  numberFieldTransport_proof d

/-- Section 7.3. The graph line test for the mixed de Rham comparison. -/
theorem graphComparison {matched : Prop} (d : GraphTest matched) : matched :=
  graphComparison_proof d

/-- Theorem B. For each class and automorphism, the unique rational Hodge
conjugate matches de Rham, dyadic and every fully covered realization. -/
theorem theoremB (a : Conjugation) (d : Exterior W P a) :
    ∃! v, a.dr v = a.drTarget ∧ a.et 2 v = a.etTarget 2 ∧
      ∀ q, Nat.Prime q → Full W P q → a.et q v = a.etTarget q :=
  theoremB_proof d

/-- Corollary C. One rational form, the Galois action on all Hodge
tensors and the finite Galois field cut out by their coordinates. -/
theorem corollaryC (s : System Γ X) (d : Geometry W P s) :
    ∃ G, s.FullGroup W P G ∧ s.groupAt 2 ⊤ = G ∧
      ComponentsOf (s.ρ 2) ⊤ G s.mt s.field ∧ s.FieldResult W P :=
  d.corollaryC_proof

/-- Theorem 8.1(1). The form is independent of the fully covered prime. -/
theorem theorem8_1_1 (s : System Γ X) (d : Geometry W P s) :
    ∃ G, s.FullGroup W P G ∧ s.groupAt 2 ⊤ = G :=
  ⟨d.matching ⊤, d.fullGroup, d.fullGroup.2.2.2 2 Nat.prime_two (Or.inl rfl)⟩

/-- Theorem 8.1(2). Finite base change, necessity for arbitrary algebraic
extensions and minimality of the coordinate field. -/
theorem theorem8_1_2 (s : System Γ X) (d : Geometry W P s) :
    s.FieldResult W P ∧ ComponentsOf (s.ρ 2) ⊤ (s.groupAt 2 ⊤) s.mt s.field :=
  ⟨d.fieldResult, d.componentsTwo⟩

/-- Theorem 8.1(3). Restriction to the graded realizes a bijection on
components and the two coordinate fields are equal. -/
theorem theorem8_1_3 {X' : Type} [Group X'] (s : System Γ X) (t : System Γ X')
    (d : Geometry W P s) (e : Geometry W P t) (hp : p.Prime) (hc : Full W P p)
    (r : Grading s t p) : OnComponents r ∧ s.field = t.field :=
  gradedComponents d e hp hc r

/-- Corollary 8.3. Closures in the isomorphism schemes and polynomial
vanishing. Only this result uses the period theorem for pairs. -/
theorem periods (s : System Γ X) (d : Geometry W P s) (a : Periods s) :
    ∃ G, s.FullGroup W P G ∧
      a.joint.locus = a.orbit '' (G : Set X) ∧
      a.single.locus = a.orbitSingle '' (a.project '' (G : Set X)) ∧
      ∀ f, a.eval f a.single.value = 0 →
        ∀ g ∈ a.project '' (G : Set X), a.eval f (a.orbitSingle g) = 0 :=
  periods_proof d a

variable {s : ℕ} {J : Type} [AddCommGroup J] {aj : (Fin s → ℤ) →ₗ[ℤ] J}

/-- Corollary D. Integral base change of the kernels, with torsion taken
out of the cohomology lattice before forming continuous cohomology. -/
theorem corollaryD [hp : Fact p.Prime] (hc : Covered W p) (d : Presentation W p M)
    {a : AJLocal p s} (e : AJExtension M.conn M.mt aj a) :
    LinearMap.ker a.map = (LinearMap.ker aj).baseChange ℤ_[p] ∧
    ∀ n : Fin s → ℤ, addOrderOf (aj n) = 0 ↔ addOrderOf (a.atInt n) = 0 :=
  corollaryD_proof e (theoremA hp.out hc d).1

/-- Corollary 9.1(1). The vanishing test on integral combinations. -/
theorem corollary9_1_1 [hp : Fact p.Prime] (hc : Covered W p) (d : Presentation W p M)
    {a : AJLocal p s} (e : AJExtension M.conn M.mt aj a) (n : Fin s → ℤ) :
    a.atInt n = 0 ↔ (addOrderOf (aj n)).Coprime p :=
  corollary9_1_1_proof e (theoremA hp.out hc d).1 n

/-- Corollary 9.1(2). Simultaneous vanishing when every prime is covered. -/
theorem corollary9_1_2 (family : ∀ q : ℕ, [Fact q.Prime] → AJLocal q s)
    (allCovered : ∀ q, Nat.Prime q → Covered W q)
    (data : ∀ (q : ℕ) [Fact q.Prime], ∃ (Y : Type) (_ : Group Y) (N : Fiber Y),
      Nonempty (Presentation W q N) ∧ Nonempty (AJExtension N.conn N.mt aj (family q)))
    (n : Fin s → ℤ) :
    aj n = 0 ↔ ∀ (q : ℕ) [Fact q.Prime], (family q).atInt n = 0 := by
  apply corollary9_1_2_proof family _ n
  intro q hq
  obtain ⟨Y, ig, N, ⟨d⟩, ⟨e⟩⟩ := data q
  exact (corollaryD (allCovered q hq.out) d e).1

/-- Corollary 9.1(3). Infinite order at one covered prime. -/
theorem corollary9_1_3 [hp : Fact p.Prime] (hc : Covered W p) (d : Presentation W p M)
    {a : AJLocal p s} (e : AJExtension M.conn M.mt aj a) (n : Fin s → ℤ) :
    addOrderOf (aj n) = 0 ↔ addOrderOf (a.atInt n) = 0 :=
  corollary9_1_3_proof e (theoremA hp.out hc d).1 n

/-- Corollary 9.1(4). Equality of image ranks over the two coefficient rings. -/
theorem corollary9_1_4 [hp : Fact p.Prime] (hc : Covered W p) (d : Presentation W p M)
    {a : AJLocal p s} (e : AJExtension M.conn M.mt aj a) :
    Module.finrank ℤ (LinearMap.range aj) =
      Module.finrank ℤ_[p] (LinearMap.range a.map) :=
  corollary9_1_4_proof e (theoremA hp.out hc d).1

end MixedMT
