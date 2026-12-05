module

public import TCVFSection2.DoublyBoundedImage
public import TCVFSection2.CanonicalCurveInputs
public import TCVFSection2.Unfoldings
public import Section4.SemilinearBoxDecomposition
public import Section4.SignedValueReflection
public import Section5.CanonicalValueModuleOrder
public import Section5.CanonicalEventuallyConstantValue

/-!
# Lemma 2.31 in a canonical model

The three forms of Lemma 2.31 take a doubly bounded domain `U ⊆ RV^k` in a canonical model
and a graph definable with parameters.

* `CanonicalQEModel.lemma_2_31_rv` gives a doubly bounded image for a function into `RV`.
* `CanonicalQEModel.lemma_2_31_value` gives a doubly bounded image for a function into the
  unsigned group `|Γ|`, represented by the nonzero elements of `O.ValueGroup`.
* `CanonicalQEModel.lemma_2_31_signed` uses `WithZero (SignedValueGroup O)` for the signed
  codomain, with nonzero values on `U`. It applies the unsigned theorem to the absolute values
  of `g(U)`. Boundedness of this set of absolute values on both sides is the meaning of
  double boundedness for a subset of `Γ` in Terminology 2.30.

The paper reduces both claims, by induction on `k`, to `k = 1`, contracts `g` to a function on
`vrv(U)` by weak o-minimality and orthogonality (Lemma 2.10 here, Lemma 2.23 of the first paper),
and bounds that function by Theorem B. The Lean proof uses orthogonality for `RV^(k+1)` at once.

* The first paper's coordinate presentation (`RVValueSection`,
  `canonicalCoordinatePresentation`, `separated_rv_pullback`) writes the graph of `g` in value
  and residue coordinates as a finite union of products of sets definable in the ordered value
  language and sets definable in the residue field. So fixing the residue coordinates leaves only
  finitely many sets of values (`separatedSets_exists_finite_slices`).
* For `t ∈ U`, fixing the residue coordinates of `t` and of one point above `t`, the value `g(t)`
  is the only point above the value coordinates of `t` in one of these finitely many sets.
* By Theorem B these sets are semilinear. Each point of a bounded fiber above `γ` lies between
  the values of two of finitely many affine functions at `γ`
  (`semilinear_bounds_of_bounded_fiber`). The functions are bounded on a box
  (`semilinear_exists_bound_of_bounded_fiber`).

The fields of `ValueGroupLiterature` supply the literature inputs. The proof uses the first
paper's library under the hypotheses of its main theorem.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5

section Positive

variable {W : Type*} [LinearOrder W] [Zero W]

/-- Finitely many positive elements have a common positive lower bound. -/
theorem exists_pos_le_forall {v₀ : W} (hv₀ : 0 < v₀) :
    ∀ {n : ℕ} (P : Fin n → W), (∀ i, 0 < P i) → ∃ δ, 0 < δ ∧ ∀ i, δ ≤ P i
  | 0, _, _ => ⟨v₀, hv₀, fun i => i.elim0⟩
  | n + 1, P, hP => by
    obtain ⟨δ, hδ, hle⟩ := exists_pos_le_forall hv₀ (fun i : Fin n => P i.succ) fun i => hP i.succ
    refine ⟨min δ (P 0), lt_min hδ (hP 0), fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle j)

end Positive

section Sign

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

/-- Adding a smaller element does not change the sign. -/
theorem nonneg_add_iff_of_abs_lt {w e : V} (h : |e| < |w|) : 0 ≤ w + e ↔ 0 ≤ w := by
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw] at h
    have h' : -e < w := (neg_le_abs e).trans_lt h
    exact iff_of_true (neg_lt_iff_pos_add.mp h').le hw
  · rw [abs_of_neg hw] at h
    have h' : e < -w := (le_abs_self e).trans_lt h
    exact iff_of_false (not_le.mpr (lt_neg_iff_add_neg'.mp h')) (not_le.mpr hw)

end Sign

section Semilinear

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]

/-- If a semilinear set `D ⊆ V^(k+1)` contains `(γ, β)` and its fiber above `γ ∈ V^k` is bounded,
then `β` lies between two zeros of the affine tests defining `D` in which the last coordinate
occurs. So `β` lies between the values at `γ` of two of finitely many affine functions, fixed by
`D`. -/
theorem semilinear_bounds_of_bounded_fiber {G : Submodule F V} {k : ℕ}
    {D : Set (Fin (k + 1) → V)} (hD : Polyhedral.SemilinearOver G D) {v₀ : V} (hv₀ : 0 < v₀) :
    ∃ (n : ℕ) (a : Fin n → Fin k → F) (b : Fin n → V), ∀ (γ : Fin k → V) (β : V),
      (Fin.snoc γ β : Fin (k + 1) → V) ∈ D →
      (∃ M, ∀ β', (Fin.snoc γ β' : Fin (k + 1) → V) ∈ D → |β'| ≤ M) →
        (∃ i, β ≤ ∑ j, a i j • γ j + b i) ∧ ∃ i, ∑ j, a i j • γ j + b i ≤ β := by
  classical
  obtain ⟨n, a, b, accept, hacc⟩ := Polyhedral.SemilinearOver.affine_tests hD
  let c (i : Fin n) : F := a i (Fin.last k)
  let u (i : Fin n) (γ : Fin k → V) : V := ∑ j : Fin k, a i j.castSucc • γ j + (b i : V)
  have htest (i : Fin n) (γ : Fin k → V) (β : V) :
      Polyhedral.linearTest (a i) (Fin.snoc γ β : Fin (k + 1) → V) + (b i : V) =
        u i γ + c i • β := by
    rw [linearTest_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, u, c]
    abel
  refine ⟨n, fun i j => -(c i)⁻¹ * a i j.castSucc, fun i => -(c i)⁻¹ • (b i : V), ?_⟩
  rintro γ β hβ ⟨M, hM⟩
  -- the zero of the `i`-th test as a function of the last coordinate
  let r (i : Fin n) : V := -(c i)⁻¹ • u i γ
  have hr (i : Fin n) :
      ∑ j, (-(c i)⁻¹ * a i j.castSucc) • γ j + -(c i)⁻¹ • (b i : V) = r i := by
    simp only [r, u, smul_add, Finset.smul_sum, smul_smul]
  have hsplit (i : Fin n) (hc : c i ≠ 0) (x : V) : u i γ + c i • x = c i • (x - r i) := by
    simp only [r]
    rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_smul, one_smul, sub_neg_eq_add,
      add_comm]
  -- the tests keep their signs while the last coordinate stays on the same side of every zero
  have hmove (β' : V) (hside : ∀ i, c i ≠ 0 →
      (0 < β - r i ∧ 0 < β' - r i) ∨ (β - r i < 0 ∧ β' - r i < 0)) :
      (Fin.snoc γ β' : Fin (k + 1) → V) ∈ D := by
    have hmem := hβ
    rw [hacc] at hmem ⊢
    have hsigns :
        (fun i => decide (0 ≤ Polyhedral.linearTest (a i)
          (Fin.snoc γ β' : Fin (k + 1) → V) + (b i : V))) =
        (fun i => decide (0 ≤ Polyhedral.linearTest (a i)
          (Fin.snoc γ β : Fin (k + 1) → V) + (b i : V))) := by
      funext i
      rw [htest, htest]
      apply decide_eq_decide.mpr
      by_cases hc : c i = 0
      · simp only [hc, zero_smul]
      rw [hsplit i hc, hsplit i hc]
      rcases hside i hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases lt_trichotomy (c i) 0 with hc' | hc' | hc'
      · exact iff_of_false (not_le.mpr (smul_neg_of_neg_of_pos hc' h2))
          (not_le.mpr (smul_neg_of_neg_of_pos hc' h1))
      · exact absurd hc' hc
      · exact iff_of_true (smul_nonneg hc'.le h2.le) (smul_nonneg hc'.le h1.le)
      · exact iff_of_true (smul_pos_of_neg_of_neg hc' h2).le (smul_pos_of_neg_of_neg hc' h1).le
      · exact absurd hc' hc
      · exact iff_of_false (not_le.mpr (smul_neg_of_pos_of_neg hc' h2))
          (not_le.mpr (smul_neg_of_pos_of_neg hc' h1))
    rw [hsigns]
    exact hmem
  constructor
  · -- otherwise the fiber contains every point above `β`
    by_contra hup
    push Not at hup
    have hri (i : Fin n) : r i < β := by
      rw [← hr i]
      exact hup i
    let β' := max β M + v₀
    have hββ' : β < β' := lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ hv₀)
    have hMβ' : M < β' := lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ hv₀)
    have hin := hmove β' fun i _ => Or.inl ⟨sub_pos.mpr (hri i), sub_pos.mpr ((hri i).trans hββ')⟩
    exact absurd ((le_abs_self β').trans (hM β' hin)) (not_le.mpr hMβ')
  · -- otherwise the fiber contains every point below `β`
    by_contra hlow
    push Not at hlow
    have hri (i : Fin n) : β < r i := by
      rw [← hr i]
      exact hlow i
    let β' := min β (-M) - v₀
    have hβ'β : β' < β := lt_of_lt_of_le (sub_lt_self _ hv₀) (min_le_left _ _)
    have hβ'M : β' < -M := lt_of_lt_of_le (sub_lt_self _ hv₀) (min_le_right _ _)
    have hin := hmove β' fun i _ => Or.inr ⟨sub_neg.mpr (hri i), sub_neg.mpr (hβ'β.trans (hri i))⟩
    exact absurd ((neg_le_abs β').trans (hM β' hin)) (not_le.mpr (lt_neg_of_lt_neg hβ'M))

/-- The bound of Lemma 2.31 in the value group: above the box `|γ_j| ≤ R`, the points of the
bounded fibers of a semilinear set are bounded by one bound. -/
theorem semilinear_exists_bound_of_bounded_fiber {G : Submodule F V} {k : ℕ}
    {D : Set (Fin (k + 1) → V)} (hD : Polyhedral.SemilinearOver G D) (R : V) :
    ∃ M : V, ∀ (γ : Fin k → V) (β : V), (∀ j, |γ j| ≤ R) →
      (Fin.snoc γ β : Fin (k + 1) → V) ∈ D →
      (∃ M', ∀ β', (Fin.snoc γ β' : Fin (k + 1) → V) ∈ D → |β'| ≤ M') → |β| ≤ M := by
  by_cases hV : ∃ v₀ : V, 0 < v₀
  · obtain ⟨v₀, hv₀⟩ := hV
    obtain ⟨n, a, b, hab⟩ := semilinear_bounds_of_bounded_fiber hD hv₀
    let term (i : Fin n) : V := ∑ j, |a i j| • |R| + |b i|
    have hterm (i : Fin n) : 0 ≤ term i :=
      add_nonneg (Finset.sum_nonneg fun j _ => smul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)
    have haff (γ : Fin k → V) (hγ : ∀ j, |γ j| ≤ R) (i : Fin n) :
        |∑ j, a i j • γ j + b i| ≤ ∑ i, term i :=
      calc |∑ j, a i j • γ j + b i| ≤ |∑ j, a i j • γ j| + |b i| := abs_add_le _ _
        _ ≤ (∑ j, |a i j • γ j|) + |b i| := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |a i j| • |R| + |b i| := by
            gcongr with j
            rw [abs_smul]
            exact smul_le_smul_of_nonneg_left ((hγ j).trans (le_abs_self R)) (abs_nonneg _)
        _ = term i := rfl
        _ ≤ ∑ i, term i := Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i)
    refine ⟨∑ i, term i, fun γ β hγ hβ hbd => ?_⟩
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hab γ β hβ hbd
    exact abs_le.mpr ⟨(neg_le_neg (haff γ hγ i')).trans ((neg_abs_le _).trans hi'),
      hi.trans ((le_abs_self _).trans (haff γ hγ i))⟩
  · push Not at hV
    exact ⟨0, fun γ β _ _ _ => abs_le.mpr ⟨by simpa using hV (-β), hV β⟩⟩

end Semilinear

section Slices

/-- A finite union of products `U × V` has finitely many slices `{a | (a, b) ∈ D}`, each a finite
union of the first factors. -/
theorem separatedSets_exists_finite_slices {A B : Type*} {left : Set A → Prop}
    {right : Set B → Prop} {D : Set (A × B)} (hEmpty : left ∅)
    (hUnion : ∀ {U U'}, left U → left U' → left (U ∪ U')) (hD : SeparatedSets left right D) :
    ∃ (N : ℕ) (S : Fin N → Set A), (∀ j, left (S j)) ∧
      ∀ b, ∃ j, (fun a => (a, b)) ⁻¹' D = S j := by
  induction hD with
  | empty => exact ⟨1, fun _ => ∅, fun _ => hEmpty, fun _ => ⟨0, preimage_empty⟩⟩
  | @insert U V D hU _ _ ih =>
    obtain ⟨N, S, hS, hb⟩ := ih
    refine ⟨N + N, Fin.append S (fun j => U ∪ S j), fun j => ?_, fun b => ?_⟩
    · induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        exact hS j
      | right j =>
        rw [Fin.append_right]
        exact hUnion hU (hS j)
    · obtain ⟨j, hj⟩ := hb b
      rw [preimage_union, hj]
      by_cases hbV : b ∈ V
      · exact ⟨Fin.natAdd N j, by rw [Fin.append_right, mk_preimage_prod_left hbV]⟩
      · exact ⟨Fin.castAdd N j, by
          rw [Fin.append_left, mk_preimage_prod_left_eq_empty hbV, empty_union]⟩

end Slices

section Constant

/-- A set of tuples all equal to one nonzero constant tuple is doubly bounded. -/
theorem isDoublyValueBounded_of_forall_eq {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {ι : Type*} {x : Γ₀} (hx : x ≠ 0) {I : Set (ι → Γ₀)} (hI : ∀ y ∈ I, y = fun _ => x) :
    IsDoublyValueBounded I := by
  rw [isDoublyValueBounded_iff]
  exact ⟨⟨x, hx, fun y hy _ => by rw [hI y hy]⟩, ⟨x, hx, fun y hy _ => by rw [hI y hy]⟩⟩

end Constant

section Canonical

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
/-- The results from the literature that the proof of Lemma 2.31 uses about the value group of a
canonical model `d`, in the form in which the first paper's main theorem takes them:

* `powerMono`: power functions with positive exponent are strictly increasing in models of `T`
  (van den Dries); the hypothesis `hmono` of the first paper's main theorem. With it the unsigned
  value group is an ordered vector space over the field of exponents
  (`CanonicalQEModel.unsignedValueModule_isStrictOrderedModule`).
* `semilinear`: van den Dries (1997), Theorem B, with quantifier elimination for ordered vector
  spaces (van den Dries, *Tame topology and o-minimal structures*, Chapter 1, §7): every set
  definable with parameters in the ordered value language is semilinear. This is the first
  conjunct of the first paper's `CanonicalEulerGeometryLiterature` for the base of all
  parameters, whose value parameters are the whole value group. -/
structure ValueGroupLiterature (d : CanonicalQEModel T Tv F powerGraph K) : Prop where
  powerMono : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
    InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
    ∀ (g : NamedFieldPowers A powerGraph) (e : E), 0 < e → StrictMono (g.pow e)
  semilinear :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := unsignedValueModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul d.rvPowers.units
    ∀ {n : ℕ} (D : Set (Fin n → Additive d.ring.ValueGroupˣ)),
      (univ : Set (Additive d.ring.ValueGroupˣ)).Definable (orderedValueLanguage E) D →
        Polyhedral.SemilinearOver (⊤ : Submodule E (Additive d.ring.ValueGroupˣ)) D

omit [LinearOrder E] [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- The named power functions of a canonical model are continuous. This is the first paper's
private lemma `canonical_powers_continuous` (in `CanonicalValueRetraction`), with its proof. -/
private theorem powers_continuous (d : CanonicalQEModel T Tv F powerGraph K)
    (continuousPowers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
        ∃ g : NamedFieldPowers A powerGraph, ∀ e,
          Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := Preorder.topology K
    ∀ e, Continuous (fun x : PositiveField K => (d.powers.pow e x : K)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := Preorder.topology K
  obtain ⟨g, continuous⟩ := continuousPowers K d.orderedTerms d.models
  intro e
  have eq (x : PositiveField K) : (d.powers.pow e x : K) = g.pow e x := by
    let a : Fin 2 → K := ![x.val, (g.pow e x : K)]
    have h := (d.powers.defines e a).mp ((g.defines e a).mpr (totalFieldPower_positive _ x))
    exact (totalFieldPower_positive _ x).symm.trans h
  rw [funext eq]
  exact continuous e

set_option linter.style.haveILetI false in
/-- The core of Lemmas 2.31 and 2.35. Let `D ⊆ RV^(k+1)` be definable and `U ⊆ RV^k` doubly
bounded, and suppose that above every `t ∈ U` the values of the points of `D` form a doubly bounded
set. Then all these values together form a doubly bounded set.

The proof uses quantifier elimination and the coordinate presentation of orthogonality
(Lemma 2.10 here, Lemma 2.23 of the first paper), together with the literature inputs
`ValueGroupLiterature`. -/
theorem CanonicalQEModel.value_bound_of_fibers [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (lit : ValueGroupLiterature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {k : ℕ} (D : Set (Fin (k + 1) → RV0 d.ring)),
      SortedDefinableOver d.structureOn (fun _ => univ)
        {x : ∀ s, RVVariables (Fin (k + 1)) s → CanonicalSort d.ring s | x .rv ∈ D} →
      ∀ U : Set (Fin k → RV0 d.ring), IsDoublyBoundedRV d.ring U →
      (∀ t ∈ U, IsDoublyValueBounded ((fun s (_ : Unit) => unsignedValue d.ring s) ''
        {s | (Fin.snoc t s : Fin (k + 1) → RV0 d.ring) ∈ D})) →
      IsDoublyValueBounded ((fun s (_ : Unit) => unsignedValue d.ring s) ''
        {s | ∃ t ∈ U, (Fin.snoc t s : Fin (k + 1) → RV0 d.ring) ∈ D}) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  intro k D hD U hU hfib
  classical
  let O := d.ring
  let M := d.structureOn
  let I := presentation.interpretation powerGraph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨-, -, -, models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ, q, eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation
      pair residueModel powers pullback wilkie exchange φ
    exact ⟨ψ, q, fun v => (eq (⟨_, M, v, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel W)).symm⟩
  -- Value and residue coordinates for orthogonality (Lemma 2.10 here, Lemma 2.23 of the first paper).
  have residueTerms := d.residueOrderedTerms hd
  obtain ⟨residuePowers, _⟩ := powers (Residue O) residueTerms hd.1.residueModel
  let g := d.powers
  let Pw := d.rvPowers
  letI := unsignedValueModule O g.pow Pw.pow Pw.agrees g.zero g.one g.add g.mul Pw.units
  letI := positiveRVModule O g.pow Pw.pow Pw.agrees g.zero g.one g.add g.mul
  haveI := CanonicalQEModel.unsignedValueModule_isStrictOrderedModule lit.powerMono d
  obtain ⟨σ, _, commutes⟩ := exists_rvValueSection_preserving_base_and_powers O g.pow Pw.pow
    Pw.agrees g.zero g.one g.add g.mul Pw.units (⊥ : Submodule E (Additive (PositiveRV O)))
  have dpow (e : E) (r : Fin 2 → Residue O) :
      (powerGraph e).Realize r ↔ rvResidue O (Pw.pow e (residueRV O (r 0))) = r 1 := by
    rw [namedRVPower_residue_eq O d.convex d.orderedTerms g Pw (powers_continuous d powers)
      hd.1.matching residuePowers residueTerms]
    exact residuePowers.defines e r
  let defCoords := nativeRVCoordinateDefinability O d.convex univ univ (mem_univ _) (mem_univ _)
    (mem_univ _) Pw.pow powerGraph residueTerms dpow
  let coords := σ.canonicalCoordinatePresentation defCoords g.pow Pw.agrees Pw.offPositive
    Pw.units commutes
  have henc (t : RV0 O) : coords.encode t = σ.encode t :=
    congrFun (canonicalCoordinatePresentation_encode σ defCoords g.pow Pw.agrees Pw.offPositive
      Pw.units commutes) t
  have hdec (x : O.ValueGroupˣ × Residue O) : coords.decode x = σ.join x.1 x.2 :=
    canonicalCoordinatePresentation_decode σ defCoords g.pow Pw.agrees Pw.offPositive Pw.units
      commutes x
  have hinput (i : Fin (k + 1)) : SplitDefinable (orderedValueLanguage E) L univ univ
      (splitTermGraph (fun x : SplitAssignment O.ValueGroupˣ (Residue O) (Fin (k + 1)) =>
        coords.encode (coords.decode (x.1 i, x.2 i)))) := by
    simp only [henc, hdec]
    exact σ.separated_decoded_coordinate_graph defCoords i
  let top : SortedSubstructure M := topSubstructure
  have hsep := coords.separated_rv_pullback top hD (fun φ => qe φ)
    (fun _ => ⟨mem_univ _, mem_univ _⟩) hinput
  -- finitely many sets of values after fixing the residue coordinates
  obtain ⟨N, S, hS, hslice⟩ := separatedSets_exists_finite_slices
    (Set.definable_empty (A := (univ : Set O.ValueGroupˣ)) (L := orderedValueLanguage E))
    (fun h h' => h.union h') hsep
  let S' (j : Fin N) : Set (Fin (k + 1) → Additive O.ValueGroupˣ) :=
    (fun x i => Additive.toMul (x i)) ⁻¹' S j
  have hS' (j : Fin N) := lit.semilinear (S' j) (hS j)
  -- the bound on the value coordinates of `U`
  obtain ⟨γU, hγU, hUb⟩ := hU
  have hne (t : Fin k → RV0 O) (ht : t ∈ U) (i : Fin k) : t i ≠ 0 := by
    intro h0
    have := (hUb _ ⟨t, ht, rfl⟩ i).1
    simp only [h0, map_zero] at this
    exact hγU (le_antisymm this zero_le)
  let WU : Set (Additive O.ValueGroupˣ) :=
    {x | ∃ t ∈ U, ∃ i, x = Additive.ofMul (RVValueSection.valueCoordinate (t i))}
  obtain ⟨R, hR⟩ := (isAbsBounded_iff_isDoublyValueBounded WU).mpr (by
    refine ⟨γU, hγU, ?_⟩
    rintro _ ⟨_, ⟨t, ht, i, rfl⟩, rfl⟩ -
    simp only [toMul_ofMul, RVValueSection.coe_valueCoordinate (hne t ht i)]
    exact hUb _ ⟨t, ht, rfl⟩ i)
  choose Mj hMj using fun j => semilinear_exists_bound_of_bounded_fiber (hS' j) R
  -- every point of `D` above a point of `U` is nonzero
  have hfib0 (t : Fin k → RV0 O) (ht : t ∈ U) (s : RV0 O)
      (hs : (Fin.snoc t s : Fin (k + 1) → RV0 O) ∈ D) : s ≠ 0 := by
    obtain ⟨γt, hγt, hb⟩ := hfib t ht
    intro h0
    have := (hb _ ⟨s, hs, rfl⟩ ()).1
    simp only [h0, map_zero] at this
    exact hγt (le_antisymm this zero_le)
  -- the values above `U` are bounded by the bounds of the finitely many sets
  let Z : Set (Additive O.ValueGroupˣ) :=
    {x | ∃ t ∈ U, ∃ s, (Fin.snoc t s : Fin (k + 1) → RV0 O) ∈ D ∧
      x = Additive.ofMul (RVValueSection.valueCoordinate s)}
  have hZ : IsAbsBounded Z := by
    refine ⟨∑ j, |Mj j|, ?_⟩
    rintro _ ⟨t, ht, s, hs, rfl⟩
    -- the bound of the values above `t`
    let Zt : Set (Additive O.ValueGroupˣ) :=
      {x | ∃ s', (Fin.snoc t s' : Fin (k + 1) → RV0 O) ∈ D ∧
        x = Additive.ofMul (RVValueSection.valueCoordinate s')}
    obtain ⟨Mt, hMt⟩ := (isAbsBounded_iff_isDoublyValueBounded Zt).mpr (by
      refine (hfib t ht).subset ?_
      rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
      refine ⟨s', hs', ?_⟩
      funext _
      simp only [toMul_ofMul, RVValueSection.coe_valueCoordinate (hfib0 t ht s' hs')]
      rfl)
    have hs0 := hfib0 t ht s hs
    let a₀ := σ.residueCoordinate s
    have ha₀ : a₀ ≠ 0 := fun h => hs0 (σ.residueCoordinate_eq_zero.mp h)
    let b : Fin (k + 1) → Residue O := Fin.snoc (fun i => σ.residueCoordinate (t i)) a₀
    obtain ⟨j, hj⟩ := hslice b
    let γ : Fin k → Additive O.ValueGroupˣ :=
      fun i => Additive.ofMul (RVValueSection.valueCoordinate (t i))
    let β := Additive.ofMul (RVValueSection.valueCoordinate s)
    have hdecode (β' : Additive O.ValueGroupˣ) :
        (fun i => coords.decode
          ((fun i => Additive.toMul ((Fin.snoc γ β' : Fin (k + 1) → Additive O.ValueGroupˣ) i))
            i, b i)) =
          (Fin.snoc t (σ.join (Additive.toMul β') a₀) : Fin (k + 1) → RV0 O) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [hdec, Fin.snoc_last, b]
      · simp only [hdec, Fin.snoc_castSucc, b, γ, toMul_ofMul, σ.join_coordinates]
    -- the fiber of the `j`-th set above the values of `t` is the set of values of the points of
    -- `D` above `t` with the residue coordinate of `s`
    have hfiber (β' : Additive O.ValueGroupˣ) :
        (Fin.snoc γ β' : Fin (k + 1) → Additive O.ValueGroupˣ) ∈ S' j ↔
          (Fin.snoc t (σ.join (Additive.toMul β') a₀) : Fin (k + 1) → RV0 O) ∈ D := by
      change (fun i => Additive.toMul ((Fin.snoc γ β' : Fin (k + 1) → _) i)) ∈ S j ↔ _
      rw [← hj]
      change (fun i => coords.decode
          ((fun i => Additive.toMul ((Fin.snoc γ β' : Fin (k + 1) → _) i)) i, b i)) ∈ D ↔ _
      rw [hdecode]
    have hβ : (Fin.snoc γ β : Fin (k + 1) → Additive O.ValueGroupˣ) ∈ S' j := by
      rw [hfiber]
      change (Fin.snoc t (σ.join (RVValueSection.valueCoordinate s) a₀) : Fin (k + 1) → _) ∈ D
      rw [σ.join_coordinates]
      exact hs
    have hbd : ∃ M', ∀ β', (Fin.snoc γ β' : Fin (k + 1) → Additive O.ValueGroupˣ) ∈ S' j →
        |β'| ≤ M' := by
      refine ⟨Mt, fun β' hβ' => ?_⟩
      rw [hfiber] at hβ'
      have hv := σ.valueCoordinate_join (Additive.toMul β') ha₀
      have := hMt _ ⟨_, hβ', rfl⟩
      rw [hv] at this
      exact this
    have hγ (i : Fin k) : |γ i| ≤ R := hR _ ⟨t, ht, i, rfl⟩
    exact (hMj j γ β hγ hβ hbd).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Mj j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)))
  have hbound := (isAbsBounded_iff_isDoublyValueBounded Z).mp hZ
  refine hbound.subset ?_
  rintro _ ⟨s, ⟨t, ht, hs⟩, rfl⟩
  refine ⟨Additive.ofMul (RVValueSection.valueCoordinate s), ⟨t, ht, s, hs, rfl⟩, ?_⟩
  funext _
  simp only [toMul_ofMul, RVValueSection.coe_valueCoordinate (hfib0 t ht s hs)]

set_option linter.style.haveILetI false in
/-- **Lemma 2.31** for the unsigned codomain `|Γ|` in a canonical model.
If `U ⊆ RV^k` is doubly bounded and the graph `{(t, s) : t ∈ U, |vrv(s)| = g(t)}` of a nonzero
unsigned-valued function `g` is definable with parameters, then `g(U)` is doubly bounded.
For the signed codomain see `CanonicalQEModel.lemma_2_31_signed`. -/
theorem CanonicalQEModel.lemma_2_31_value [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (lit : ValueGroupLiterature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {k : ℕ} (U : Set (Fin k → RV0 d.ring)) (g : (Fin k → RV0 d.ring) → d.ring.ValueGroup),
      IsDoublyBoundedRV d.ring U → (∀ t ∈ U, g t ≠ 0) →
      SortedDefinableOver d.structureOn (fun _ => univ)
        {x : ∀ s, RVVariables (Fin (k + 1)) s → CanonicalSort d.ring s |
          Fin.init (x .rv) ∈ U ∧
            unsignedValue d.ring (x .rv (Fin.last k)) = g (Fin.init (x .rv))} →
      IsDoublyValueBounded ((fun t (_ : Unit) => g t) '' U) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro k U g hU hg hdef
  let D : Set (Fin (k + 1) → RV0 d.ring) :=
    {y | Fin.init y ∈ U ∧ unsignedValue d.ring (y (Fin.last k)) = g (Fin.init y)}
  have hmem (t : Fin k → RV0 d.ring) (s : RV0 d.ring) :
      (Fin.snoc t s : Fin (k + 1) → RV0 d.ring) ∈ D ↔ t ∈ U ∧ unsignedValue d.ring s = g t := by
    simp only [D, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  have hpoint (t : Fin k → RV0 d.ring) (ht : t ∈ U) :
      ∃ s₀, unsignedValue d.ring s₀ = g t ∧ s₀ ≠ 0 := by
    obtain ⟨x, hx⟩ := d.ring.valuation_surjective (g t)
    refine ⟨rv d.ring x, by rw [unsignedValue_rv, hx], fun h0 => hg t ht ?_⟩
    rw [rv_eq_zero_iff] at h0
    rw [← hx, h0, map_zero]
  have h := CanonicalQEModel.value_bound_of_fibers d hd hQE hQEv hOM presentation pair
    residueModel powers pullback wilkie exchange lit D hdef U hU (fun t ht =>
      isDoublyValueBounded_of_forall_eq (hg t ht) (by
        rintro _ ⟨s, hs, rfl⟩
        funext _
        exact ((hmem t s).mp hs).2))
  refine h.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s₀, hs₀, -⟩ := hpoint t ht
  refine ⟨s₀, ⟨t, ht, (hmem t s₀).mpr ⟨ht, hs₀⟩⟩, ?_⟩
  funext _
  exact hs₀

set_option linter.style.haveILetI false in
/-- **Lemma 2.31** for the signed codomain, represented by `WithZero (SignedValueGroup O)`.
If `U ⊆ RV^k` is doubly bounded, `g` takes nonzero values on `U`, and its graph
`{(t, s) : t ∈ U, vrv(s) = g(t)}` is definable with parameters, then the absolute values of
`g(U)` form a doubly bounded set. This is double boundedness in `Γ` by Terminology 2.30. -/
theorem CanonicalQEModel.lemma_2_31_signed [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (lit : ValueGroupLiterature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {k : ℕ} (U : Set (Fin k → RV0 d.ring))
      (g : (Fin k → RV0 d.ring) → WithZero (SignedValueGroup d.ring)),
      IsDoublyBoundedRV d.ring U → (∀ t ∈ U, g t ≠ 0) →
      SortedDefinableOver d.structureOn (fun _ => univ)
        {x : ∀ s, RVVariables (Fin (k + 1)) s → CanonicalSort d.ring s |
          Fin.init (x .rv) ∈ U ∧
            signedValue d.ring d.convex (x .rv (Fin.last k)) = g (Fin.init (x .rv))} →
      IsDoublyValueBounded ((fun t (_ : Unit) => signedToUnsignedWithZero d.ring (g t)) '' U) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro k U g hU hg hdef
  let O := d.ring
  refine CanonicalQEModel.lemma_2_31_value d hd hQE hQEv hOM presentation pair residueModel powers
    pullback wilkie exchange lit U (fun t => signedToUnsignedWithZero O (g t)) hU
    (fun t ht => (map_ne_zero (signedToUnsignedWithZero O)).mpr (hg t ht)) ?_
  let Var := RVVariables (Fin (k + 1))
  let W := AddSortedVar Var .rv
  let rename : ∀ s, Var s → W s
    | .vf => Sum.inl
    | .rv => Fin.lastCases (.inr ⟨rfl⟩) (fun i => .inl i.castSucc)
  have hvalue : SortedDefinableOver d.structureOn (fun _ => univ)
      {x : ∀ s, W s → CanonicalSort O s |
        unsignedValue O (x .rv (.inl (Fin.last k))) = unsignedValue O (x .rv (.inr ⟨rfl⟩))} := by
    let V (s : TCsort) := ((univ : Set (CanonicalSort O s)) : Type u) ⊕ W s
    let a : SortedTerm L E V .rv := .var (.inr (.inl (Fin.last k)))
    let b : SortedTerm L E V .rv := .var (.inr (.inr ⟨rfl⟩))
    exact ⟨rvSameUnsignedValueFormula a b,
      fun x => (realize_rvSameUnsignedValueFormula O d.convex d.rvPowers.pow a b
        (fun s => Sum.elim Subtype.val (x s))).symm⟩
  have hproj := SortedDefinableOver.project_one .rv ((hdef.pullback_relabel rename).inter hvalue)
  convert hproj using 1
  ext x
  have hrename (y : RV0 O) :
      extendSortedAssignment x y .rv ∘ rename .rv = Fin.snoc (Fin.init (x .rv)) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [rename, extendSortedAssignment, Fin.init]
  change (_ ∧ _) ↔ ∃ y : RV0 O,
    (Fin.init (extendSortedAssignment x y .rv ∘ rename .rv) ∈ U ∧
      signedValue O d.convex ((extendSortedAssignment x y .rv ∘ rename .rv) (Fin.last k)) =
        g (Fin.init (extendSortedAssignment x y .rv ∘ rename .rv))) ∧
      unsignedValue O (x .rv (Fin.last k)) = unsignedValue O y
  simp only [hrename, Fin.init_snoc, Fin.snoc_last]
  constructor
  · rintro ⟨ht, hval⟩
    obtain ⟨y, hy0, hlabel⟩ := signedLabel_rep O d.convex (WithZero.unzero (hg _ ht))
    have hy : signedValue O d.convex y = g (Fin.init (x .rv)) := by
      rw [← signedLabel_coe O d.convex hy0, hlabel, WithZero.coe_unzero]
    exact ⟨y, ⟨ht, hy⟩, hval.trans (by rw [← hy, signedToUnsigned_signedValue])⟩
  · rintro ⟨y, ⟨ht, hy⟩, hval⟩
    exact ⟨ht, hval.trans (by rw [← signedToUnsigned_signedValue O d.convex y, hy])⟩

set_option linter.style.haveILetI false in
/-- **Lemma 2.31** for the codomain `RV` in a canonical model. If `U ⊆ RV^k` is doubly bounded
and `f` takes nonzero RV values on `U` and has a graph definable with parameters, then `f(U)`
is doubly bounded. The model hypotheses are those of `CanonicalQEModel.value_bound_of_fibers`. -/
theorem CanonicalQEModel.lemma_2_31_rv [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (lit : ValueGroupLiterature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {k : ℕ} (U : Set (Fin k → RV0 d.ring)) (f : (Fin k → RV0 d.ring) → RV0 d.ring),
      IsDoublyBoundedRV d.ring U → (∀ t ∈ U, f t ≠ 0) →
      SortedDefinableOver d.structureOn (fun _ => univ)
        {x : ∀ s, RVVariables (Fin (k + 1)) s → CanonicalSort d.ring s |
          Fin.init (x .rv) ∈ U ∧ x .rv (Fin.last k) = f (Fin.init (x .rv))} →
      IsDoublyBoundedRV d.ring ((fun t (_ : Unit) => f t) '' U) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro k U f hU hf hdef
  let D : Set (Fin (k + 1) → RV0 d.ring) := {y | Fin.init y ∈ U ∧ y (Fin.last k) = f (Fin.init y)}
  have hmem (t : Fin k → RV0 d.ring) (s : RV0 d.ring) :
      (Fin.snoc t s : Fin (k + 1) → RV0 d.ring) ∈ D ↔ t ∈ U ∧ s = f t := by
    simp only [D, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  have h := CanonicalQEModel.value_bound_of_fibers d hd hQE hQEv hOM presentation pair
    residueModel powers pullback wilkie exchange lit D hdef U hU (fun t ht =>
      isDoublyValueBounded_of_forall_eq (x := unsignedValue d.ring (f t))
        ((map_ne_zero (G₀ := RV0 d.ring) (M₀' := d.ring.ValueGroup) (unsignedValue d.ring)).mpr
          (hf t ht)) (by
        rintro _ ⟨s, hs, rfl⟩
        funext _
        rw [((hmem t s).mp hs).2]))
  refine h.subset ?_
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨f t, ⟨t, ht, (hmem t (f t)).mpr ⟨ht, rfl⟩⟩, rfl⟩

end Canonical

end IntegrationTCVF.Section2
