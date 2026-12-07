module

public import TCVFSection2.Standing
public import TCVFSection2.Cited
public import TCVFSection2.SignedValueQuotient
public import TCVFSection2.DefinableOPartition
public import TCVFSection2.ValuativeDerivative
public import TCVFSection2.Unfoldings
public import Section4.FixedBaseFiberPartition
public import Section2.SortedFormulaSubstitution
public import Section3.FiniteAuxiliaryForm
public import Section5.CanonicalPreparation

/-!
# Further numbered statements of Section 2

## Notation, conventions and definitions

* **Notation 2.1.** `coordinateProjection` restricts to coordinates enumerated by an embedding.
  `sortedFiber` fixes the complementary block. A function fiber is a fiber of its graph.
* **Remark 2.2.** `signedValuation` factors through `RV₀`. `signedValueSignQuotientEquiv` and
  `nonnegSignedValueOrderIso` give the sign quotient and its order, and `tupleSign` takes
  the sign of the product.
* **Convention 2.4.** `convention_2_4` writes a formula using an RV-only formula whose new
  arguments are leading terms of pure field terms.
* **Remark 2.5.** `projectionDimension` counts the largest projection with interior in the
  product order topology. `vfDimension` takes this maximum within individual RV fibers.
  `signedValueSet` in `Section2.LinearCellCharts` represents the signed value set using
  a finite sign factor and the ordered value coordinates. The variants
  `projectionDimensionWithBot` and `vfDimensionWithBot` give the empty set dimension `⊥`.
* **Terminology 2.7.** `SortDefinable` describes sets of arbitrary finite arity in one sort.
* **Notation 2.13.** `signedSharp` and `GeneralizedEuler.Section4.sharp` pull value sets back
  to nonzero RV tuples along the signed or unsigned value map. `fieldLiftDomain` pulls RV labels back along
  `fieldLead`, and composing the two gives the pullback to the field.
* **Definition 2.14.** `openDisc`, `closedDisc`, `DiscDescription`, `PolydiscDescription`
  and `rvPolydisc` encode discs and polydiscs. `IsThinAnnulus` uses a maximal open child
  of the closed parent. The `RV₀` labels in `rvHull` include the zero fiber, so the hull
  of the singleton zero in one field coordinate is that singleton.
* **Definition 2.15.** `valuativeInterval` uses optional end-discs and inclusion flags for the
  four endpoint choices and unbounded ends. `IsEndDisc` includes point and RV ends.
  `annulusSide` and `annulus_parent_least` give half thin annuli and their closed parents.
  Disconnectedness means that the union fails `IsValuativeInterval`.
* **Terminology 2.22.** `sortedFiber`, `IsFiberwiseOpen` and `IsFiberwiseContinuous`
  use the field topology on the fibers, fixing both RV labels for a function graph.
* **Definition 2.23.** `IsDiscToDiscOnFibers` uses `DiscToDiscOn` on the exact graph fibers.
* **Definition 2.25.** `rvBoundary` and `rvInterior` give the partially and fully contained
  RV fibers, respectively. `rvBoundary_eq_empty_iff` characterizes RV pullbacks.
* **Definition 2.27.** `Contractible` describes descent through the labels, and
  `definition_2_27` gives the unique commuting map into the image of the target label map.
* **Terminology 2.30.** `IsGammaBounded` and `IsDoublyGammaBounded` use finite bounds.
  The corresponding mixed predicates apply them to `absGammaImage`.
* **Definition 2.34.** `IsDefinableOPartition` is a definable open-polydisc partition.
* **Definition 2.39.** `HasValDerivAt` expresses valuative little-o for a linear map between
  finite field powers, using the maximum of the coordinate values in multiplicative order.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set Cardinal
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5

namespace Paper

set_option linter.unusedSectionVars false

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [T.IsUniversal]
  {d : CanonicalQEModel T Tv F powerGraph K}

set_option linter.style.haveILetI false

/-- **Notation 2.1.** Reindex a tuple by a block and its complement, and fix the
complementary tuple. The resulting projection identifies the slice with its fiber. -/
def coordinateFiberEquiv {I J H X : Type*} (e : J ⊕ H ≃ I) (A : Set (I → X)) (a : H → X) :
    {x : A // x.val ∘ e ∘ Sum.inr = a} ≃
      {b : J → X // Sum.elim b a ∘ e.symm ∈ A} where
  toFun x := ⟨x.val.val ∘ e ∘ Sum.inl, by
    have h : Sum.elim (x.val.val ∘ e ∘ Sum.inl) a ∘ e.symm = x.val.val := by
      funext i
      obtain ⟨j, rfl⟩ := e.surjective i
      cases j with
      | inl j => simp
      | inr j => simpa using (congrFun x.property j).symm
    rw [h]
    exact x.val.property⟩
  invFun b := ⟨⟨_, b.property⟩, by funext j; simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl j => simp
    | inr j => simpa using (congrFun x.property j).symm
  right_inv b := by apply Subtype.ext; funext j; simp

/-- **Terminology 2.7.** A set in sort `s` of arity `n` is defined by a formula
with `n` free variables in that sort and names from both sorts of the base. -/
@[expose]
def SortDefinable {X : TCsort → Type u} (M : SortedStructure L E X)
    (B : ∀ s, Set (X s)) (s : TCsort) {n : ℕ} (A : Set (Fin n → X s)) : Prop :=
  BlockDefinable M (fun s (b : B s) => b.val) s A

/-- **Notation 2.13.** Pull back a signed value set along the coordinatewise
signed value map on nonzero RV tuples. -/
@[expose]
def signedSharp {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (ring : ValuationSubring k) (hO : IsOrderConvex ring) {I : Type*}
    (D : Set (I → SignedValueGroup ring)) : Set (I → RV0 ring) :=
  {t | (∀ i, t i ≠ 0) ∧ signedLabel ring hO ∘ t ∈ D}

/-- **Definition 2.14.** A thin annulus is a closed disc of nonzero radius with the
open disc of the same radius through a point of the parent removed. -/
@[expose]
def IsThinAnnulus {k : Type*} [Field k] (O : ValuationSubring k) (A : Set k) : Prop :=
  ∃ (c b : k) (r : O.ValueGroup), r ≠ 0 ∧ b ∈ closedDisc O c r ∧ A = thinAnnulus O c b r

/-- **Terminology 2.22.** A mixed set is open when all its field fibers are open. -/
@[expose]
def IsFiberwiseOpen {X Y : Type*} [TopologicalSpace X] {n : ℕ}
    (A : Set ((Fin n → X) × Y)) : Prop :=
  ∀ t, IsOpen (sortedFiber A t)

/-- **Terminology 2.22.** A map is continuous on each graph fiber, with the input and
output RV labels held fixed. -/
@[expose]
def IsFiberwiseContinuous {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n m : ℕ} (A : Set ((Fin n → X) × Z)) (f : (Fin n → X) × Z → (Fin m → Y) × W) : Prop :=
  ∀ t u, ContinuousOn (fun x => (f (x, t)).1) {x | (x, t) ∈ A ∧ (f (x, t)).2 = u}

/-- **Definition 2.23.** On each graph fiber of the restriction to `P`, the map
and its inverse take every contained open disc to an open disc. -/
@[expose]
def IsDiscToDiscOnFibers {k : Type*} [Field k] (O : ValuationSubring k)
    {I J : Type} {A : Set (k × (I → RV0 O))} {B : Set (k × (J → RV0 O))}
    (e : A ≃ B) (P : Set (k × (I → RV0 O))) : Prop :=
  ∀ t u, ∃ f g : k → k,
    let D := unaryChartSourceFiber O e P t u
    DiscToDiscOn O D (f '' D) f g ∧
      ∀ x : A, x.val ∈ P → x.val.2 = t → (e x).val.2 = u →
        f x.val.1 = (e x).val.1

omit [Field E] [LinearOrder E] [IsStrictOrderedRing E] in
/-- **Definition 2.25.** The RV boundary and interior of a definable field set are
definable over the same base. -/
theorem definition_2_25 {X : TCsort → Type u} (M : SortedStructure L E X)
    (B : ∀ s, Set (X s)) {n : ℕ} {A : Set (Fin n → X .vf)}
    (hA : SortDefinable M B .vf A) :
    SortedDefinableOver M B
      {t : ∀ s, RVVariables (Fin n) s → X s | t .rv ∈ rvBoundary (fun a => M.rvMap ∘ a) A} ∧
    SortedDefinableOver M B
      {t : ∀ s, RVVariables (Fin n) s → X s |
        t .rv ∈ (fun a => M.rvMap ∘ a) '' A \ rvBoundary (fun a => M.rvMap ∘ a) A} := by
  let names s (b : B s) := b.val
  have boundary := (blockDefinable_boundary M names hA).sortedDefinableOver_rv M names
    (fun _ b => b.property)
  have image := (blockDefinable_rv_image M names hA).sortedDefinableOver_rv M names
    (fun _ b => b.property)
  exact ⟨boundary, image.inter boundary.compl⟩

/-- **Definition 2.27.** A function is contractible precisely when there is a unique
map between the label images commuting with the given function. The labels may be
leading terms, residues or values. -/
theorem definition_2_27 {X Y U V : Type*} (p : X → U) (q : Y → V) (f : X → Y) :
    Contractible p q f ↔ ∃! g : Set.range p → Set.range q,
      ∀ x, (g ⟨p x, x, rfl⟩).val = q (f x) := by
  constructor
  · intro hf
    obtain ⟨g, hg, _⟩ := (contractible_iff_unique_contraction p q f).mp hf
    let k (u : Set.range p) : Set.range q :=
      ⟨(g u).val, by obtain ⟨x, hx⟩ := (g u).property; exact ⟨f x, hx⟩⟩
    refine ⟨k, hg, fun l hl => ?_⟩
    funext ⟨_, x, rfl⟩
    exact Subtype.ext ((hl x).trans (hg x).symm)
  · rintro ⟨g, hg, _⟩ x y h
    exact (hg x).symm.trans ((congrArg (fun u => (g u).val) (Subtype.ext h)).trans (hg y))

section Bounds

variable {G I : Type*} [LinearOrderedCommGroupWithZero G]

/-- **Terminology 2.30.** A fixed upper bound in multiplicative value order is nonzero. -/
@[expose]
def IsGammaBounded (γ : G) (A : Set (I → G)) : Prop :=
  γ ≠ 0 ∧ IsBoundedBy γ A

/-- **Terminology 2.30.** A fixed double bound in multiplicative value order is nonzero. -/
@[expose]
def IsDoublyGammaBounded (γ : G) (A : Set (I → G)) : Prop :=
  γ ≠ 0 ∧ IsDoublyBoundedBy γ A

variable {k : Type*} [Field k] (O : ValuationSubring k) {n m l : Type*}

/-- **Terminology 2.30.** A mixed set is bounded by a finite value when the
unsigned values of its coordinates are bounded by it. -/
@[expose]
def IsMixedGammaBounded (γ : O.ValueGroup)
    (A : Set ((n → k) × (m → RV0 O) × (l → WithZero (SignedValueGroup O)))) : Prop :=
  IsGammaBounded γ (absGammaImage O A)

/-- **Terminology 2.30.** A mixed set is doubly bounded by a finite value when the
unsigned values of its coordinates are doubly bounded by it. -/
@[expose]
def IsMixedDoublyGammaBounded (γ : O.ValueGroup)
    (A : Set ((n → k) × (m → RV0 O) × (l → WithZero (SignedValueGroup O)))) : Prop :=
  IsDoublyGammaBounded γ (absGammaImage O A)

end Bounds

omit [IsStrictOrderedRing E] in
/-- Quantifier elimination in the interpreted valued theory. -/
private theorem interpreted_qe (std : Section2Standing d)
    {W : TCsort → Type u} (φ : SortedFormula L E W) :
    ∃ ψ, ψ.IsQF ∧
      ∀ P : (interpretedValuedTheory (std.presentation.interpretation powerGraph)
        F.minusOne Tv).PointedModel W, P.realizes φ ↔ P.realizes ψ :=
  exists_qf_equivalent_of_proper_tconvex_inputs std.qe std.qeConvex std.omin std.presentation
    std.pair std.residueModel std.powers std.pullback std.wilkie std.exchange φ

omit [IsStrictOrderedRing E] in
/-- Quantifier elimination in the canonical model. -/
private theorem canonical_qe (std : Section2Standing d) :
    ∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro W φ
  obtain ⟨ψ, hψ, eq⟩ := interpreted_qe std φ
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact ⟨ψ, hψ, fun v =>
    (eq ⟨CanonicalSort d.ring, d.structureOn, v, fun s => by cases s <;> exact ⟨0⟩, models⟩).symm⟩

omit [IsStrictOrderedRing E] in
/-- The unsigned valuation of the ambient model is nontrivial. -/
private theorem ambient_valuation_nontrivial (std : Section2Standing d) :
    letI := d.field
    d.ring.valuation.IsNontrivial := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  exact std.tcvf.1.nontrivial

omit [IsStrictOrderedRing E] in
/-- **Theorem 2.3.** Every formula has a quantifier-free equivalent uniform over models
of the TCVF axioms. Unary definable field sets are finite unions of convex sets. -/
theorem theorem_2_3 (std : Section2Standing d) (lit2 : Section2Literature d) :
    (∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ {X : TCsort → Type u} (M : SortedStructure L E X)
          [Field (X .vf)] [LinearOrder (X .vf)] [IsStrictOrderedRing (X .vf)]
          [L.Structure (X .vf)] [CommGroupWithZero (X .rv)] [LinearOrder (X .rv)]
          (O : ValuationSubring (X .vf)), TCVFAxioms T F powerGraph M O →
          ∀ v : ∀ s, W s → X s, φ.realize M v ↔ ψ.realize M v) ∧
    (letI := d.field
     letI := d.order
     letI := d.orderedRing
     letI := d.languageStructure
     letI := d.residueStructure
     ∀ (S : SortedSubstructure d.structureOn) (U : Set K),
       SortedDefinableOver d.structureOn S.carrier
         {v : ∀ s, MixedVariables 1 Empty s → CanonicalSort d.ring s | v .vf 0 ∈ U} →
       FiniteConvexUnion U) := by
  constructor
  · intro W φ
    exact Cited.theorem_2_3 std.qe std.qeConvex std.omin std.presentation std.pair std.residueModel
      std.powers std.pullback std.wilkie std.exchange std.only lit2.pairModels φ
  · letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    intro S U hU
    exact (d.canonical_unaryValuativeSet std.tcvf std.presentation std.residueModel std.powers
      std.tyne std.vanDenDries S U hU).finiteConvexUnion d.ring d.convex

/-- **Convention 2.4.** A sorted formula is equivalent to an RV-only formula with the
leading terms of finitely many pure field terms substituted for its auxiliary variables. -/
theorem convention_2_4 (std : Section2Standing d) {W : TCsort → Type u}
    (φ : SortedFormula L E W) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∃ A : Finset (L.Term (W .vf)), ∃ θ : SortedFormula L E (RVVariables (W .rv ⊕ A)),
      θ.IsRVOnly ∧
      let r : ∀ s, RVVariables (W .rv ⊕ A) s → SortedTerm L E W s
        | .vf => PEmpty.elim
        | .rv => Sum.elim SortedTerm.var (fun a =>
            rvOfVF (liftValuedTerm SortedTerm.var
              ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm a.val)))
      ∀ v, φ.realize d.structureOn v ↔ (substituteSortedTerms r θ).realize d.structureOn v := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  obtain ⟨A, θ, hθ, eq⟩ := finite_auxiliary_normal_form d.ring d.convex d.rvPowers.pow
    F d.orderedTerms std.only φ (canonical_qe std φ)
  refine ⟨A, θ, hθ, fun v => (eq v).trans ?_⟩
  rw [realize_substituteSortedTerms]
  apply Iff.of_eq
  congr 1
  funext s i
  cases s with
  | vf => exact i.elim
  | rv =>
    rcases i with i | a
    · rfl
    · change rv d.ring (a.val.realize (v .vf)) =
        rv d.ring ((liftValuedTerm SortedTerm.var
          ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm a.val)).realize d.structureOn v)
      congr 1
      rw [realize_liftValuedTerm d.structureOn (recoveredRing d.structureOn F.minusOne),
        show valuedStructureOfSorted d.structureOn (recoveredRing d.structureOn F.minusOne) =
          convexStructure d.ring L from recoveredValuedStructure_canonical_eq
            d.ring d.convex d.rvPowers.pow F.minusOne d.orderedTerms.realize_minusOne]
      letI := convexStructure d.ring L
      letI := convexStructure_expansion (L := L) d.ring
      exact (LHom.realize_onTerm (LHom.sumInl : L →ᴸ convexLanguage L) a.val (v .vf)).symm

omit [IsStrictOrderedRing E] in
/-- **Lemma 2.6.** A definable subset of `RV^n` of dimension `k` has a fiber of
dimension `k` over a signed value tuple in its image. -/
theorem lemma_2_6 (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := rvOrderTopology d.ring d.convex
    ∀ (S : SortedSubstructure d.structureOn) {n : ℕ} (U : Set (Fin n → RV0 d.ring)) (k : ℕ),
      SortedDefinableOver d.structureOn S.carrier
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ U} →
      (∀ x ∈ U, ∀ i, x i ≠ 0) → projectionDimensionWithBot U = k →
      ∃ γ ∈ (fun x : Fin n → RV0 d.ring => signedValue d.ring d.convex ∘ x) '' U,
        projectionDimensionWithBot
          (U ∩ (fun x : Fin n → RV0 d.ring => signedValue d.ring d.convex ∘ x) ⁻¹' {γ}) = k :=
  Cited.lemma_2_6 d std.tcvf std.qe std.qeConvex std.omin std.presentation std.pair
    std.residueModel std.powers std.pullback std.wilkie std.exchange std.tyne std.vanDenDries
    lit2.mms44 lit2.mms47

omit [IsStrictOrderedRing E] in
/-- **Corollary 2.18.** A definable unary map admits a finite partition into definable
valuative intervals on which it is quasi-field-definable, continuous and monotone, and
whose images are valuative intervals. -/
theorem corollary_2_18 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ std.μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ (A : Set K) (f : K → K),
        DefinableRelation d.structureOn S.carrier
          (fun a b : fieldAssignment 1 (CanonicalSort d.ring) => a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) →
        ∃ (m : ℕ) (D : Fin m → Set K), (∀ x ∈ A, ∃! i, x ∈ D i) ∧ ∀ i,
          D i ⊆ A ∧
          SortedDefinableOver d.structureOn S.carrier
            {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ D i} ∧
          IsValuativeInterval d.ring (D i) ∧
          (∃ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) ∧
            EqOn g f (D i)) ∧
          ContinuousOn f (D i) ∧ MonotonePiece f (D i) ∧
          IsValuativeInterval d.ring (f '' D i) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  intro S hS _
  exact Cited.corollary_2_18 d std.tcvf std.qe std.qeConvex std.omin std.presentation std.pair
    std.residueModel std.powers std.pullback std.wilkie std.exchange std.tyne std.vanDenDries
    std.only std.calculus std.aleph0_le std.saturated S hS

omit [IsStrictOrderedRing E] in
/-- **Lemma 2.20.** A closed disc definable over a small base contains a field point
of that base. -/
theorem lemma_2_20 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ std.μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ (b : K) (r : d.ring.ValueGroup),
        SortedDefinableOver d.structureOn S.carrier
          {v : ∀ s, UnaryVFVariables s → CanonicalSort d.ring s | v .vf 0 ∈ closedDisc d.ring b r} →
        (S.carrier .vf ∩ closedDisc d.ring b r).Nonempty := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  letI := d.powers.value_denselyOrdered d.ring (ambient_valuation_nontrivial std)
  letI := convexStructure d.ring L
  intro S hS _
  exact Cited.lemma_2_20 d
    (d.adjunctionInputs_of_residue_sections d std.qe std.tcvf std.tcvf std.pullback std.wilkie
      std.exchange) std.omin std.qe std.qeConvex F.valued.toFieldTerms
    std.aleph0_le std.small std.functions_le (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
    (fun _ h => std.saturatedModel.realizesFieldTypes h)
    (detects_new_RV_of_tyne F d.orderedTerms d.ring (std.tyne d std.tcvf)) S hS

omit [IsStrictOrderedRing E] in
/-- The small immediate automorphisms of the canonical model, obtained from saturation. -/
private theorem ambient_small_immediate_automorphisms (std : Section2Standing d) :
    HasSmallImmediateAutomorphisms d.structureOn (#K) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro S small e he
  exact d.exists_small_immediate_automorphism
    (d.adjunctionInputs_of_residue_sections d std.qe std.tcvf std.tcvf std.pullback std.wilkie
      std.exchange) std.omin std.qe std.qeConvex F.valued.toFieldTerms
    (std.aleph0_le.trans (le_max_left _ _)) (max_lt std.small small)
    (std.functions_le.trans (le_max_left _ _))
    (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
    (fun _ h => std.saturatedModel.realizesFieldTypes h) S (le_max_right _ _) e he

omit [IsStrictOrderedRing E] in
/-- A field singleton defined using the base field and any RV parameters belongs to the base. -/
private theorem field_singleton_mem (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ std.μ →
      ∀ (B : ∀ s, Set (CanonicalSort d.ring s)), B .vf ⊆ S.carrier .vf →
      ∀ a : K, SortedDefinableOver d.structureOn B
        {x : ∀ s, UnaryVFVariables s → CanonicalSort d.ring s | x .vf 0 = a} →
      a ∈ S.carrier .vf := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S hS B hB a ha
  exact vf_definable_point_mem d.structureOn S
    (immediate_move_outside_small_base d
      (d.adjunctionInputs_of_residue_sections d std.qe std.tcvf std.tcvf std.pullback std.wilkie
        std.exchange) std.omin std.qe std.aleph0_le std.small std.functions_le
      (ambient_small_immediate_automorphisms std) (ambient_valuation_nontrivial std)
      std.saturatedModel (detects_new_RV_of_tyne F d.orderedTerms d.ring (std.tyne d std.tcvf)) S hS)
    B hB a ha

omit [Field E] [LinearOrder E] [IsStrictOrderedRing E] in
/-- An elementary base contains a tuple in every nonempty definable mixed set. -/
private theorem mixed_point_of_elementary {X : TCsort → Type u} {M : SortedStructure L E X}
    (S : SortedSubstructure M)
    (elem : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → S.carrier s),
      φ.realize S.structureOn v ↔ φ.realize M (fun s i => (v s i).val))
    {n m : ℕ} (A : Set (∀ s, MixedVariables n (Fin m) s → X s))
    (hA : SortedDefinableOver M S.carrier A) (hne : A.Nonempty) :
    ∃ v ∈ A, ∀ s i, v s i ∈ S.carrier s := by
  obtain ⟨φ, hφ⟩ := hA
  let W (s : TCsort) := (S.carrier s : Type u)
  let rename (s : TCsort) : W s ⊕ MixedVariables n (Fin m) s →
      AddSortedBlock (AddSortedBlock W .vf n) .rv m s :=
    Sum.elim (fun a => .inl (.inl a)) (fun i => match s, i with
      | .vf, j => .inl (.inr ⟨j, ⟨rfl⟩⟩)
      | .rv, j => .inr ⟨j, ⟨rfl⟩⟩)
  let ψ := φ.relabel rename
  let names (s : TCsort) (i : W s) := i.val
  let assign (x : Fin n → X .vf) (t : Fin m → X .rv) :
      ∀ s, MixedVariables n (Fin m) s → X s
    | .vf => x
    | .rv => t
  have realize (x : Fin n → X .vf) (t : Fin m → X .rv) :
      ψ.realize M (appendSortedBlock (appendSortedBlock names x) t) ↔ assign x t ∈ A := by
    rw [show ψ = φ.relabel rename from rfl, SortedFormula.realize_relabel, hφ]
    apply Iff.of_eq
    congr 1
    funext s i
    cases s <;> cases i <;> rfl
  let θ := (ψ.exBlock .rv m).exBlock .vf n
  obtain ⟨v, hv⟩ := hne
  have hs : θ.realize M names := by
    rw [show θ = _ from rfl, SortedFormula.realize_exBlock]
    refine ⟨v .vf, (SortedFormula.realize_exBlock _ _ _ _).mpr ⟨v .rv, ?_⟩⟩
    exact (realize _ _).mpr (show assign (v .vf) (v .rv) ∈ A from
      (show assign (v .vf) (v .rv) = v by funext s; cases s <;> rfl).symm ▸ hv)
  have h := (elem θ (fun _ => id)).mpr hs
  simp only [θ, SortedFormula.realize_exBlock] at h
  obtain ⟨x, t, ht⟩ := h
  have hm := (elem ψ _).mp ht
  have eq : (fun s i => ((appendSortedBlock (appendSortedBlock (fun _ => id) x) t) s i).val) =
      appendSortedBlock (appendSortedBlock names (fun i => (x i).val)) (fun j => (t j).val) := by
    funext s i
    rcases i with (i | ⟨j, ⟨h⟩⟩)
    · rcases i with (i | ⟨j, ⟨h⟩⟩)
      · rfl
      · cases h
        rfl
    · cases h
      rfl
  rw [eq] at hm
  exact ⟨_, (realize _ _).mp hm, fun s => match s with
    | .vf => fun i => (x i).property
    | .rv => fun i => (t i).property⟩

omit [IsStrictOrderedRing E] in
/-- Saturation over one named field element. -/
private theorem realizes_one_parameter (std : Section2Standing d) :
    letI := d.field
    letI := d.languageStructure
    letI := convexStructure d.ring L
    RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Unit := by
  letI := d.field
  letI := d.languageStructure
  letI := convexStructure d.ring L
  classical
  intro v Δ finite
  let e : Unit ⊕ Unit ≃ ULift.{u} Unit ⊕ Unit := Equiv.sumCongr Equiv.ulift.symm (Equiv.refl _)
  let code : (convexLanguage L).Formula (Unit ⊕ Unit) ≃
      (convexLanguage L).Formula (ULift.{u} Unit ⊕ Unit) := BoundedFormula.relabelEquiv e
  have eval (φ : (convexLanguage L).Formula (Unit ⊕ Unit)) (x : K) :
      (code φ).Realize (Sum.elim (v ∘ ULift.down) (fun _ => x)) ↔
        φ.Realize (Sum.elim v (fun _ => x)) := by
    refine (Formula.boundedFormula_realize_eq_realize _ _ Fin.elim0).symm.trans ?_
    change (BoundedFormula.relabelEquiv e φ).Realize _ Fin.elim0 ↔ _
    rw [BoundedFormula.realize_relabelEquiv, Formula.boundedFormula_realize_eq_realize]
    apply Iff.of_eq
    congr 1
    funext i
    cases i <;> rfl
  obtain ⟨b, hb⟩ := std.saturated (ULift.{u} Unit) (by simpa using one_le_aleph0.trans std.aleph0_le)
    (v ∘ ULift.down) (code '' Δ) (by
      intro U hU
      have sub : (↑(U.image code.symm) : Set _) ⊆ Δ := by
        intro ψ hψ
        obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hψ
        obtain ⟨χ, hχ, rfl⟩ := hU hθ
        simpa only [Equiv.symm_apply_apply] using hχ
      obtain ⟨x, hx⟩ := finite (U.image code.symm) sub
      refine ⟨x, fun θ hθ => ?_⟩
      rw [← code.apply_symm_apply θ]
      exact (eval _ _).mpr (hx _ (Finset.mem_image_of_mem _ hθ)))
  exact ⟨b, fun φ hφ => (eval _ _).mp (hb _ ⟨φ, hφ, rfl⟩)⟩

/-- **Remark 2.8.** The base is definably closed in both sorts. A VF-generated
base with nontrivial value group is elementary, and each nonempty definable set
over it contains a tuple from the base. -/
theorem remark_2_8 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ std.μ →
      (∀ a : K, SortedDefinableOver d.structureOn S.carrier
        {v : ∀ s, UnaryVFVariables s → CanonicalSort d.ring s | v .vf 0 = a} → a ∈ S.carrier .vf) ∧
      (∀ t : RV0 d.ring, SortedDefinableOver d.structureOn S.carrier
        {v : ∀ s, RVVariables Unit s → CanonicalSort d.ring s | v .rv () = t} → t ∈ S.carrier .rv) ∧
      (S.structureOn.IsVFGenerated →
        (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
        (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → S.carrier s),
          φ.realize S.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val)) ∧
        ∀ {n m : ℕ} (A : Set (∀ s, MixedVariables n (Fin m) s → CanonicalSort d.ring s)),
          SortedDefinableOver d.structureOn S.carrier A → A.Nonempty →
          ∃ v ∈ A, ∀ s i, v s i ∈ S.carrier s) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := std.universal
  let Tc := interpretedValuedTheory (std.presentation.interpretation powerGraph) F.minusOne Tv
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have proper := models_interpretedValuedTheory_of_universal_and_proper d.ring d.convex d.rvPowers.pow
    F d.orderedTerms F.minusOne d.orderedTerms.realize_minusOne (std.presentation.interpretation powerGraph)
    Tv std.universalPart std.qeConvex std.axioms models
  have closed := d.rvDefinablyClosed_of_saturation std.tcvf std.presentation std.qe std.omin
    (d.adjunctionInputs_of_residue_sections d std.qe std.tcvf std.tcvf std.pullback std.wilkie
      std.exchange) Tc (fun φ => interpreted_qe std φ) models
    (realizes_one_parameter std)
    (fun S gen value => proper S gen (by
      obtain ⟨t, ht, hv⟩ := value
      exact ⟨⟨t, ht⟩, hv⟩))
  intro S hS
  refine ⟨field_singleton_mem std S hS _ Subset.rfl,
    rv_definable_point_mem d.structureOn S (closed S) (fun φ => canonical_qe std φ), ?_⟩
  intro gen value
  have elem {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → S.carrier s) :
      φ.realize S.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val) :=
    (canonical_elementary_field_bases d std.qe Tc (fun φ => interpreted_qe std φ) models
      (ambient_valuation_nontrivial std) (d.residueRestrictions_of_sections std.qe std.tcvf std.pullback)
      proper S gen value).1 φ v
  exact ⟨fun φ v => elem φ v, fun A hA hne => mixed_point_of_elementary S (fun φ v => elem φ v) A hA hne⟩

/-- **Lemma 2.19.** Adjoining RV parameters leaves the base field definably closed.
Adjoining signed values leaves the base RV sort definably closed, where a definition
using signed values is pulled back uniformly to their representatives. -/
theorem lemma_2_19 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ std.μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      (∀ {n : ℕ} (t : Fin n → RV0 d.ring) (a : K),
        SortedDefinableOver d.structureOn
          (fun s => match s with | .vf => S.carrier .vf | .rv => S.carrier .rv ∪ range t)
          {v : ∀ s, UnaryVFVariables s → CanonicalSort d.ring s | v .vf 0 = a} →
        a ∈ S.carrier .vf) ∧
      (∀ {n : ℕ} (γ : Fin n → SignedValueGroup d.ring) (x : RV0 d.ring),
        (∃ φ : SortedFormula L E (fun s => (S.carrier s : Type u) ⊕ RVVariables (Fin n ⊕ Unit) s),
          ∀ z : Fin n → RV0 d.ring, (∀ i, signedValue d.ring d.convex (z i) = γ i) →
          ∀ y : RV0 d.ring, y = x ↔ φ.realize d.structureOn
            (fun s => Sum.elim Subtype.val (rvTermAssignment (Sum.elim z (fun _ => y)) s))) →
        x ∈ S.carrier .rv) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := std.universal
  intro S hS val
  have hvf : #(S.carrier .vf) ≤ std.μ :=
    (Cardinal.mk_le_of_injective (f := fun i : S.carrier .vf =>
      (⟨.vf, i⟩ : TaggedVar (fun s => (S.carrier s : Type u)))) (by
        intro x y eq
        cases eq
        rfl)).trans hS
  exact ⟨fun t => field_singleton_mem std S hvf _ Subset.rfl,
    canonical_rv_point_over_signed_value_parameters_of_saturation d std.tcvf std.qe std.qeConvex
      std.universalPart std.axioms std.omin std.presentation std.pair std.residueModel std.powers
      std.pullback std.wilkie std.exchange std.aleph0_le std.small std.functions_le std.saturatedModel
      S hS val⟩

omit [IsStrictOrderedRing E] in
/-- **Lemma 2.26.** The RV boundary of a definable subset of `VF^n` has RV dimension
strictly less than `n`. -/
theorem lemma_2_26 (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := rvOrderTopology d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {n : ℕ} (A : Set (Fin n → K)),
      SortDefinable d.structureOn B .vf A →
      projectionDimensionWithBot (rvBoundary (fun a => d.structureOn.rvMap ∘ a) A) < (n : WithBot ℕ) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  intro B n A hA
  let Tc := interpretedValuedTheory (std.presentation.interpretation powerGraph) F.minusOne Tv
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have extend {X : TCsort → Type u} (M : SortedStructure L E X)
      (_ : ∀ s, Nonempty (X s)) (hM : ∀ φ ∈ Tc, φ.realize M) :
      Nonempty (CanonicalBoundaryExtension T Tv F powerGraph M) :=
    canonical_boundary_extension_of_interpreted_model std.presentation std.pair std.residueModel
      std.powers std.qe std.pullback std.wilkie std.exchange (fun c hc => by
        letI := c.field
        letI := c.order
        letI := c.languageStructure
        exact detects_new_RV_of_tyne F c.orderedTerms c.ring (std.tyne c hc))
      (fun φ => interpreted_qe std φ) M hM
  exact Cited.lemma_2_26 std.omin std.qe Tc (fun M ne hM => extend M ne hM) d
    (rv_denselyOrdered d.ring d.convex) (rv_noEndpoints d.ring d.convex).1
    (rv_noEndpoints d.ring d.convex).2 models lit2.residueDefinability lit2.residueTame
    (fun s (b : B s) => b.val) n A hA

omit [IsStrictOrderedRing E] in
/-- **Lemma 2.28.** A definable scalar field map is RV-contractible outside the pullback
of an RV set definable over the same base and of dimension strictly less than the input arity. -/
theorem lemma_2_28 (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := rvOrderTopology d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {n : ℕ} (f : (Fin n → K) → K),
      (∃ G : SortedFormula L E (AddSortedBlock (AddSortedBlock (fun s => (B s : Type u)) .vf n) .vf 1),
        ∀ a (y : Fin 1 → K),
          G.realize d.structureOn (appendSortedBlock (appendSortedBlock
            (fun s (b : B s) => b.val) a) y) ↔ y 0 = f a) →
      ∃ U : Set (Fin n → RV0 d.ring), SortDefinable d.structureOn B .rv U ∧
        projectionDimensionWithBot U < (n : WithBot ℕ) ∧
        Contractible (fun a : {a : Fin n → K // d.structureOn.rvMap ∘ a ∉ U} =>
          d.structureOn.rvMap ∘ a.val) d.structureOn.rvMap (fun a => f a.val) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  rintro B n f ⟨G, hG⟩
  exact Cited.lemma_2_28 d std.tcvf std.qe std.qeConvex std.omin std.presentation std.pair
    std.residueModel std.powers std.pullback std.wilkie std.exchange std.tyne
    lit2.residueDefinability lit2.residueTame
    (fun s (b : B s) => b.val) f G hG

omit [LinearOrder E] [IsStrictOrderedRing E] [T.IsUniversal] in
/-- Pure unary maps are continuous on finitely many unary cells. -/
private theorem pure_continuity_cells (d : CanonicalQEModel T Tv F powerGraph K)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    (∀ (B : SortedSubstructure d.structureOn) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    ∀ g : K → K, (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => g (v 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = Set.univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn g B := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  classical
  intro calculus g defg
  let B : SortedSubstructure d.structureOn := ⟨fun _ => Set.univ, fun _ _ _ => Set.mem_univ _⟩
  have defUnit : (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) := by
    change (Set.univ : Set K).DefinableFun L _
    unfold Set.DefinableFun at defg ⊢
    exact defg.preimage_comp (Option.map (fun _ : Fin 1 => ()))
  obtain ⟨m, C, derivative, covers, pieces⟩ := calculus B g defUnit
  have omin := IsOMinimalFieldTheory.isOMinimal hOM K F d.orderedTerms
  choose cells unary equality using fun i => omin (C i) (pieces i).1
  let all := Finset.univ.biUnion cells
  refine ⟨all, Set.eq_univ_of_forall ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := (covers x).exists
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.mp ((equality i) ▸ hi)
    exact Set.mem_iUnion₂.mpr ⟨D, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hD⟩, hx⟩
  · intro D hD
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hD
    have sub : D ⊆ C i := fun x hx => (equality i).symm ▸ Set.mem_iUnion₂.mpr ⟨D,hi,hx⟩
    refine ⟨unary i D hi, ?_⟩
    obtain ⟨_, _, diff, mvt, _⟩ := pieces i
    rcases diff with diff | zero
    · exact fun x hx => (continuousAt_of_hasOrderDerivativeAt (diff x (sub hx))).continuousWithinAt
    · intro x hx
      have convex : Set.OrdConnected D := by
        rcases unary i D hi with h | ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨a,b,h⟩
        · rw [h]; exact Set.ordConnected_univ
        · rw [h]; exact Set.ordConnected_singleton
        · rw [h]; infer_instance
        · rw [h]; infer_instance
        · rw [h]; infer_instance
      have same (y : K) (hy : y ∈ D) : g y = g x := by
        by_cases eq : y = x
        · rw [eq]
        · obtain ⟨z, hz, h⟩ := mvt y (sub hy) x (sub hx) eq
          rwa [zero z (sub (convex.uIcc_subset hy hx hz)), zero_mul, sub_eq_zero] at h
      exact ((continuousOn_const : ContinuousOn (fun _ : K => g x) D).congr same) x hx

set_option linter.style.haveILetI false in
omit [T.IsUniversal] in
omit [LinearOrder E] [IsStrictOrderedRing E] in
/-- Restrict a pure field family to the finitely many variables used by
its formula, and apply fixed-base saturation to its unary fibers. -/
private theorem pure_uniform_finiteness (d : CanonicalQEModel T Tv F powerGraph K)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := convexStructure d.ring L
    let M := d.structureOn
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    RealizesQuotientInterpretation I (A := K) M →
    ∀ S : SortedSubstructure M, #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    ∀ {P : Type u} (U : (P → K) → Finset K),
      (∅ : Set K).Definable L {w : Option P → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  letI : incl.IsExpansionOn K := convexStructure_expansion d.ring
  classical
  intro M sat R S hS P U defU
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp defU
  let Q := {p : P // some p ∈ φ.freeVarFinset}
  let : Finite Q := Finite.of_injective (fun p : Q => (⟨some p.val, p.property⟩ : φ.freeVarFinset))
    (fun _ _ eq => Subtype.ext (Option.some.inj (congrArg Subtype.val eq)))
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin Q
  let Z := CanonicalSort d.ring
  let A := MixedVariables n Empty
  let B := MixedVariables 1 Empty
  let W := SumVariables A B
  let restore (p : Fin n → K) (j : P) : K :=
    if h : some j ∈ φ.freeVarFinset then p (num ⟨j,h⟩) else 0
  let D : Set (SortedAssignment Z W) :=
    {w | w .vf (.inr 0) ∈ U (restore (w .vf ∘ Sum.inl))}
  let code (i : φ.freeVarFinset) : WithBase S.carrier W .vf :=
    match i with
    | ⟨none, _⟩ => .inr (.inr 0)
    | ⟨some p, hp⟩ => .inr (.inl (num ⟨p,hp⟩))
  have membership (p : P → K) (x : K) :
      x ∈ U p ↔ φ.Realize (fun i => i.elim x p) := by
    have h := Set.ext_iff.mp hφ (fun i => i.elim x p)
    change (x ∈ U ((fun i => i.elim x p) ∘ some)) ↔ φ.Realize (fun i => i.elim x p) at h
    exact h
  have defD : SortedDefinableOver M S.carrier D := by
    let τ := incl.onFormula (φ.restrictFreeVar code)
    refine ⟨liftValuedFormula F.minusOne τ (Sum.elim SortedTerm.var Fin.elim0), fun w => ?_⟩
    rw [realize_liftValuedFormula,
      show valuedStructureOfSorted M (recoveredRing M F.minusOne) = convexStructure d.ring L from
        recoveredValuedStructure_canonical_eq d.ring d.convex d.rvPowers.pow F.minusOne
          d.orderedTerms.realize_minusOne, Formula.boundedFormula_realize_eq_realize, LHom.realize_onFormula]
    change _ ↔ Formula.Realize (φ.restrictFreeVar code) (Sum.elim Subtype.val (w .vf))
    rw [Formula.Realize, BoundedFormula.realize_restrictFreeVar
      (fun i => i.elim (w .vf (.inr 0)) (restore (w .vf ∘ Sum.inl))) (by
        rintro ⟨(_ | j), h⟩
        · rfl
        · simp [code, restore, h])]
    exact membership _ _
  have inj : Function.Injective (fun w : SortedAssignment Z B => w .vf 0) := by
    intro x y eq
    funext s i
    cases s with
    | vf => rw [Subsingleton.elim i (0 : Fin 1)]; exact eq
    | rv => exact i.elim
  obtain ⟨N, bound⟩ := uniform_finite_fiber_bound
    (realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS A)
    Set.univ (⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => Set.mem_univ _⟩⟩)
    D defD (fun p _ => by
      change ((fun w : SortedAssignment Z B => w .vf 0) ⁻¹' (U (restore (p .vf)) : Set K)).Finite
      exact (U (restore (p .vf))).finite_toSet.preimage inj.injOn)
  refine ⟨N, fun a => ?_⟩
  by_contra! big
  let p : SortedAssignment Z A
    | .vf => fun i => a (num.symm i).val
    | .rv => Empty.elim
  obtain ⟨embed⟩ : Nonempty (Fin (N + 1) ↪ ↥(U a)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.succ_le_of_lt big)
  let w (i : Fin (N+1)) : SortedAssignment Z B
    | .vf => fun _ => (embed i).val
    | .rv => Empty.elim
  apply bound p (Set.mem_univ _) w
  · intro i
    change (embed i).val ∈ U (restore (p .vf))
    apply (membership _ _).mpr
    have old := (membership a (embed i).val).mp (embed i).property
    let ev (o : Option P) := o.elim (embed i).val (restore (p .vf))
    have he : φ.Realize ev ↔ φ.Realize (fun o => o.elim (embed i).val a) := by
      have eq : ∀ j : φ.freeVarFinset,
          ev j.val = j.val.elim (embed i).val a := by
        rintro ⟨(_ | j), hj⟩
        · rfl
        · simp [ev, restore, hj, p]
      unfold Formula.Realize
      exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) (v := ev ∘ Subtype.val)
        ev (fun _ => rfl)).symm.trans
        (BoundedFormula.realize_restrictFreeVar _ eq)
    exact he.mpr old
  · intro i j eq
    apply embed.injective
    exact Subtype.ext (congrFun (congrFun eq .vf) 0)

omit [IsStrictOrderedRing E] in
/-- A definable family of finite pure field sets has uniformly bounded cardinalities by
the standing saturation hypothesis. This supplies the uniform bound in Lemma 2.44. -/
theorem _root_.IntegrationTCVF.Section2.Section2Standing.pureUniformFiniteness
    (std : Section2Standing d) :
    letI := d.field
    letI := d.languageStructure
    ∀ {P : Type u} (U : (P → K) → Finset K),
      (∅ : Set K).Definable L {w : Option P → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro P U hU
  obtain ⟨R, _, _, _⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  obtain ⟨S, hS, _, _⟩ := std.exists_base
  exact pure_uniform_finiteness d std.aleph0_le std.saturated R S hS U hU

omit [IsStrictOrderedRing E] in
/-- Critical points of the unary field terms form a uniformly finite definable family. -/
private theorem pure_critical_family (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ std.μ →
      ∀ {P : Type u} (U : Finset (L.Term (Option P))), ∃ (n : ℕ) (C : (P → K) → Finset K),
        (∅ : Set K).Definable L {v : Option P → K | v none ∈ C (v ∘ some)} ∧
        (∀ a, (C a).card ≤ n) ∧
        ∀ a (j : U), criticalSet (fun y => j.val.realize (fun i => i.elim y a)) ⊆ C a := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  intro S hS P U
  obtain ⟨R, _, _, _⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have omin := IsOMinimalFieldTheory.isOMinimal std.omin K F d.orderedTerms
  exact critical_family_of_ominimality F d.orderedTerms U omin
    (pure_continuity_cells d std.omin std.calculus)
    (pure_uniform_finiteness d std.aleph0_le std.saturated R S hS)

omit [IsStrictOrderedRing E] in
/-- A nonzero positive infinitesimal in the ambient model. -/
private theorem exists_positive_infinitesimal (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    ∃ e : K, 0 < e ∧ d.ring.valuation e < 1 := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  obtain ⟨e, he, hval⟩ :=
    (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp (ambient_valuation_nontrivial std)
  exact ⟨|e|, abs_pos.mpr he, by rwa [valuation_abs]⟩

/-- **Lemma 2.24.** A definable mixed bijection with one field coordinate on each side
has a definable finite partition on whose pieces it is disc-to-disc. -/
theorem lemma_2_24 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ std.μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ {I J : Type} [Finite I] [Finite J]
        {A : Set (K × (I → RV0 d.ring))} {B : Set (K × (J → RV0 d.ring))} (e : A ≃ B),
        UnaryMixedGraphDefinable d.ring d.convex d.rvPowers.pow S e →
        ∃ (m : ℕ) (D : Fin m → Set (K × (I → RV0 d.ring))),
          (∀ x ∈ A, ∃! i, x ∈ D i) ∧ ∀ i,
            D i ⊆ A ∧ UnaryPullbackDefinable d.ring d.convex d.rvPowers.pow S (D i) ∧
            IsDiscToDiscOnFibers d.ring e (D i) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.powers.value_denselyOrdered d.ring (ambient_valuation_nontrivial std)
  letI := convexStructure d.ring L
  intro S hS _ I J _ _ A B e graph
  obtain ⟨R, _, _, _⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have charts := canonical_positioning_charts d
    (d.adjunctionInputs_of_residue_sections d std.qe std.tcvf std.tcvf std.pullback std.wilkie
      std.exchange) std.omin std.qe std.only (fun φ => canonical_qe std φ) std.aleph0_le
    std.saturated (detects_new_RV_of_tyne F d.orderedTerms d.ring (std.tyne d std.tcvf)) R
    (exists_positive_infinitesimal std) (fun U => pure_critical_family std S hS U)
    (d.canonical_unaryValuativeSet std.tcvf std.presentation std.residueModel std.powers
      std.tyne std.vanDenDries) std.calculus S hS
  have fixed := realizes_fixed_base_types_of_field_saturation R std.aleph0_le std.saturated
    S.carrier hS
  obtain ⟨H, finite, ⟨P⟩⟩ := charts.unary_chart_partition S F.valued.toFieldTerms
    F.minusOne d.orderedTerms.realize_minusOne (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
    e (fun _ _ => fixed _) graph
  letI := Fintype.ofFinite H
  let idx := (Fintype.equivFin H).symm
  let D (i : Fin (Fintype.card H)) := A ∩ P.piece (idx i)
  have defA : UnaryPullbackDefinable d.ring d.convex d.rvPowers.pow S A := by
    haveI : Finite (MixedVariables 1 J .vf) := inferInstanceAs (Finite (Fin 1))
    haveI : Finite (MixedVariables 1 J .rv) := inferInstanceAs (Finite J)
    have hp := definable_project_mixed (show DefinableRelation _ _ _ from graph)
    convert hp using 1
    ext x
    change (x .vf 0, x .rv) ∈ A ↔
      ∃ y : SortedAssignment (CanonicalSort d.ring) (MixedVariables 1 J),
        ∃ ha : (x .vf 0, x .rv) ∈ A, (e ⟨_, ha⟩).val = ((y .vf 0), y .rv)
    constructor
    · intro ha
      let b := (e ⟨_, ha⟩).val
      exact ⟨(fun s => match s with | .vf => fun _ => b.1 | .rv => b.2), ha, rfl⟩
    · rintro ⟨_, ha, _⟩
      exact ha
  refine ⟨_, D, ?_, fun i => ⟨inter_subset_left, defA.inter (P.definable (idx i)), ?_⟩⟩
  · intro x hx
    obtain ⟨j, hj, unique⟩ := P.partition ⟨x, hx⟩
    exact ⟨idx.symm j, ⟨hx, by simpa using hj⟩,
      fun i hi => idx.injective (by simpa using unique (idx i) hi.2)⟩
  · intro t u
    obtain ⟨f, g, disc, agree⟩ := P.exactCharts (idx i) t u
    have eq : unaryChartSourceFiber d.ring e (D i) t u =
        unaryChartSourceFiber d.ring e (P.piece (idx i)) t u := by
      ext x
      change (∃ z : A, z.val = (x, t) ∧ z.val ∈ D i ∧ (e z).val.2 = u) ↔
        ∃ z : A, z.val = (x, t) ∧ z.val ∈ P.piece (idx i) ∧ (e z).val.2 = u
      exact ⟨fun ⟨z, hz, hp, h⟩ => ⟨z, hz, hp.2, h⟩,
        fun ⟨z, hz, hp, h⟩ => ⟨z, hz, ⟨z.property, hp⟩, h⟩⟩
    exact ⟨f, g, eq.symm ▸ disc, fun x hx => agree x hx.2⟩

/-- **Lemma 2.10.** Definable maps from signed values to residues and from residues
to signed values have finite range. Definability is expressed on the RV representatives. -/
theorem lemma_2_10 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s))
      (f : SignedValueGroup d.ring → Residue d.ring) (g : Residue d.ring → SignedValueGroup d.ring),
      (SortedDefinableOver d.structureOn B
        {x : ∀ s, RVVariables Bool s → CanonicalSort d.ring s |
          x .rv false ≠ 0 ∧ x .rv true = residueRV d.ring (f (signedLabel d.ring d.convex (x .rv false)))} →
        (range f).Finite) ∧
      (SortedDefinableOver d.structureOn B
        {x : ∀ s, RVVariables Bool s → CanonicalSort d.ring s |
          x .rv false ≠ 0 ∧ ∃ r : Residue d.ring,
            x .rv true = residueRV d.ring r ∧ signedLabel d.ring d.convex (x .rv false) = g r} →
        (range g).Finite) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  classical
  intro B f g
  let O := d.ring
  let lab := signedLabel O d.convex
  let pw := d.powers
  let P := d.rvPowers
  letI := unsignedValueModule O pw.pow P.pow P.agrees pw.zero pw.one pw.add pw.mul P.units
  letI := positiveRVModule O pw.pow P.pow P.agrees pw.zero pw.one pw.add pw.mul
  haveI := CanonicalQEModel.unsignedValueModule_isStrictOrderedModule std.valueGroup.powerMono d
  obtain ⟨σ, _, commutes⟩ := exists_rvValueSection_preserving_base_and_powers O pw.pow P.pow
    P.agrees pw.zero pw.one pw.add pw.mul P.units (⊥ : Submodule E (Additive (PositiveRV O)))
  have residueTerms := d.residueOrderedTerms std.tcvf
  obtain ⟨q, _⟩ := std.powers (Residue O) residueTerms std.tcvf.1.residueModel
  obtain ⟨pw', continuous⟩ := std.powers K d.orderedTerms d.models
  have cont e : Continuous (fun x : PositiveField K => (pw.pow e x : K)) := by
    have eq (x : PositiveField K) : (pw.pow e x : K) = pw'.pow e x := by
      let a : Fin 2 → K := ![x.val, (pw'.pow e x : K)]
      have h := (pw.defines e a).mp ((pw'.defines e a).mpr (totalFieldPower_positive _ x))
      exact (totalFieldPower_positive _ x).symm.trans h
    rw [funext eq]
    exact continuous e
  have dpow (e : E) (r : Fin 2 → Residue O) :
      (powerGraph e).Realize r ↔ rvResidue O (P.pow e (residueRV O (r 0))) = r 1 := by
    rw [namedRVPower_residue_eq O d.convex d.orderedTerms pw P cont
      std.tcvf.1.matching q residueTerms]
    exact q.defines e r
  let prim := nativeRVCoordinateDefinability O d.convex univ univ (mem_univ _) (mem_univ _)
    (mem_univ _) P.pow powerGraph residueTerms dpow
  let coords := σ.canonicalCoordinatePresentation prim pw.pow P.agrees P.offPositive P.units commutes
  have dec (x : O.ValueGroupˣ × Residue O) : coords.decode x = σ.join x.1 x.2 :=
    canonicalCoordinatePresentation_decode σ prim pw.pow P.agrees P.offPositive P.units commutes x
  have input (i : Bool) : SplitDefinable (orderedValueLanguage E) L univ univ
      (splitTermGraph (fun x : SplitAssignment O.ValueGroupˣ (Residue O) Bool =>
        coords.encode (coords.decode (x.1 i, x.2 i)))) := by
    simp only [dec, show coords.encode = σ.encode from
      canonicalCoordinatePresentation_encode σ prim pw.pow P.agrees P.offPositive P.units commutes]
    exact σ.separated_decoded_coordinate_graph prim i
  obtain ⟨rb, _, reps⟩ := exists_signed_representatives O d.convex σ
  let rvPair (b : SignTypeˣ) (γ : O.ValueGroupˣ) (r : Residue O) : Bool → RV0 O
    | false => σ.join γ (rb b)
    | true => residueRV O r
  have slice (D : Set (Bool → RV0 O))
      (hD : SortedDefinableOver d.structureOn B
        {x : ∀ s, RVVariables Bool s → CanonicalSort O s | x .rv ∈ D}) (b : SignTypeˣ) :
      SeparatedSets (fun _ => True) (fun _ => True)
        {x : O.ValueGroupˣ × Residue O | rvPair b x.1 x.2 ∈ D} := by
    let top : SortedSubstructure d.structureOn := topSubstructure
    have sep := coords.separated_rv_pullback top
      (hD.mono fun _ => subset_univ _) (fun φ => canonical_qe std φ)
      (fun _ => ⟨mem_univ _, mem_univ _⟩) input
    let left (γ : O.ValueGroupˣ) : Bool → O.ValueGroupˣ := fun i => if i then 1 else γ
    let right (r : Residue O) : Bool → Residue O := fun i => if i then r else rb b
    have sep' := SeparatedSets.preimage left right
      (left' := fun _ => True) (right' := fun _ => True) (fun _ => trivial) (fun _ => trivial) sep
    convert sep' using 1
    ext ⟨γ, r⟩
    change rvPair b γ r ∈ D ↔ (fun i => coords.decode (left γ i, right r i)) ∈ D
    have eq : rvPair b γ r = fun i => coords.decode (left γ i, right r i) := by
      funext i
      cases i <;> simp [rvPair, left, right, dec, σ.join_one]
    rw [eq]
  letI : Finite SignTypeˣ := Finite.of_injective Units.val Units.val_injective
  constructor
  · intro h
    let D : Set (Bool → RV0 O) := {t | t false ≠ 0 ∧ t true = residueRV O (f (lab (t false)))}
    have graph (b : SignTypeˣ) (γ : O.ValueGroupˣ) (r : Residue O) :
        rvPair b γ r ∈ D ↔ r = f (b, γ) := by
      change σ.join γ (rb b) ≠ 0 ∧ residueRV O r = residueRV O (f (lab (σ.join γ (rb b)))) ↔ _
      have hrep : σ.join γ (rb b) ≠ 0 ∧ lab (σ.join γ (rb b)) = (b, γ) := reps (b, γ)
      rw [hrep.2, and_iff_right hrep.1]
      exact (residueRV_injective O).eq_iff
    have finite (b : SignTypeˣ) := (slice D h b).finite_snd_of_functional (by
      intro γ r r' hr hr'
      exact ((graph b γ r).mp hr).trans ((graph b γ r').mp hr').symm)
    refine (Set.finite_iUnion finite).subset ?_
    rintro _ ⟨⟨b, γ⟩, rfl⟩
    exact mem_iUnion.mpr ⟨b, ⟨(γ, f (b, γ)), (graph _ _ _).mpr rfl, rfl⟩⟩
  · intro h
    let D : Set (Bool → RV0 O) := {t | t false ≠ 0 ∧
      ∃ r : Residue O, t true = residueRV O r ∧ lab (t false) = g r}
    have graph (b : SignTypeˣ) (γ : O.ValueGroupˣ) (r : Residue O) :
        rvPair b γ r ∈ D ↔ (b, γ) = g r := by
      change σ.join γ (rb b) ≠ 0 ∧ (∃ s, residueRV O r = residueRV O s ∧
        lab (σ.join γ (rb b)) = g s) ↔ _
      have hrep : σ.join γ (rb b) ≠ 0 ∧ lab (σ.join γ (rb b)) = (b, γ) := reps (b, γ)
      rw [hrep.2, and_iff_right hrep.1]
      exact ⟨fun ⟨s, hs, eq⟩ => (residueRV_injective O hs).symm ▸ eq, fun eq => ⟨r, rfl, eq⟩⟩
    have finite (b : SignTypeˣ) := (slice D h b).finite_fst_of_functional (by
      intro γ γ' r hr hr'
      exact congrArg Prod.snd (((graph b γ r).mp hr).trans ((graph b γ' r).mp hr').symm))
    refine (Set.finite_iUnion (fun b => (finite b).image (fun γ => (b, γ)))).subset ?_
    rintro _ ⟨r, rfl⟩
    let b := (g r).1
    let γ := (g r).2
    exact mem_iUnion.mpr ⟨b, γ, ⟨(γ, r), (graph b γ r).mpr rfl, rfl⟩, rfl⟩

/-- **Lemma 2.17.** A definable scalar field function agrees on the pieces of a finite
definable partition with total pure field functions over the field part of the base. -/
theorem lemma_2_17 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ std.μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ {n : ℕ} (f : (Fin n → K) → K),
        DefinableRelation d.structureOn S.carrier
          (fun a : fieldAssignment n (CanonicalSort d.ring) =>
            fun b : fieldAssignment 1 (CanonicalSort d.ring) => f (a .vf) = b .vf 0) →
        ∃ (m : ℕ) (A : Fin m → Set (Fin n → K)) (g : Fin m → (Fin n → K) → K),
          (∀ x, ∃! i, x ∈ A i) ∧ ∀ i,
            SortedDefinableOver d.structureOn S.carrier
              {x : fieldAssignment n (CanonicalSort d.ring) | x .vf ∈ A i} ∧
            (S.carrier .vf).DefinableFun L (g i) ∧ EqOn f (g i) (A i) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  letI : incl.IsExpansionOn K := convexStructure_expansion d.ring
  intro S hS _ n f graph
  let I := (S.carrier .vf : Type u) ⊕ Fin n
  let J := (S.carrier .rv : Type u)
  let X := CanonicalSort d.ring
  let U := MixedVariables n Empty
  let V := MixedVariables 1 Empty
  let W := SumVariables U V
  let M := d.structureOn
  let ren : ∀ s, WithBase S.carrier W s → FunctionGraphVars I J s
    | .vf => Sum.elim (fun b => some (.inl b)) (Sum.elim (fun i => some (.inr i)) (fun _ => none))
    | .rv => Sum.elim id (Sum.elim Empty.elim Empty.elim)
  have defF := graph
  obtain ⟨φ, hφ⟩ := graph
  obtain ⟨eps, he, hval⟩ := exists_positive_infinitesimal std
  obtain ⟨m, g₀, pure, selects⟩ := pure_field_candidates_of_qe d.ring d.convex d.rvPowers.pow
    F d.orderedTerms std.only (φ.relabel ren) (canonical_qe std _) he hval
    (fun P => pure_critical_family std S hS P)
  let args (x : Fin n → K) : I → K := Sum.elim Subtype.val x
  let g (i : Fin m) (x : Fin n → K) := g₀ i (args x)
  have defg (i : Fin m) : (S.carrier .vf).DefinableFun L (g i) := by
    obtain ⟨ψ, eval⟩ := empty_definable_iff.mp (pure i)
    apply definable_iff_exists_formula_sum.mpr
    let rename : Option I → (S.carrier .vf : Type u) ⊕ Option (Fin n)
      | none => .inr none
      | some (.inl c) => .inl c
      | some (.inr j) => .inr (some j)
    refine ⟨ψ.relabel rename, Set.ext fun v => ?_⟩
    rw [Set.mem_ofPred_eq, Formula.realize_relabel]
    have eq : Sum.elim Subtype.val v ∘ rename = (fun j => j.elim (v none) (args (v ∘ some))) := by
      funext j
      rcases j with _ | (c | j) <;> rfl
    rw [eq]
    exact Set.ext_iff.mp eval (fun j : Option I => j.elim (v none) (args (v ∘ some)))
  have cover (x : Fin n → K) : ∃ i, g i x = f x := by
    apply selects (args x) Subtype.val (f x)
    intro y
    let v : SortedAssignment X W := appendAssignments (fieldTupleAssignment x)
      (fieldTupleAssignment (fun _ => y))
    have asn : (fun s => graphAssignment d.ring (args x) Subtype.val y s ∘ ren s) =
        (fun s => Sum.elim Subtype.val (v s)) := by
      funext s j
      rcases j with c | (i | i)
      · cases s <;> rfl
      · cases s
        · rfl
        · exact i.elim
      · cases s
        · rfl
        · exact i.elim
    rw [SortedFormula.realize_relabel, asn]
    exact (hφ v).symm.trans eq_comm
  have pureGraph (i : Fin m) :
      DefinableRelation M S.carrier (fun (a : fieldAssignment n X) (b : fieldAssignment 1 X) =>
        g i (a .vf) = b .vf 0) := by
    obtain ⟨ψ, eval⟩ := definable_iff_exists_formula_sum.mp (defg i)
    let names : S.carrier .vf ⊕ Option (Fin n) → SortedTerm L E (WithBase S.carrier W) .vf :=
      Sum.elim (fun c => .var (.inl c))
        (fun j => j.elim (.var (.inr (.inr 0))) (fun j => .var (.inr (.inl j))))
    refine ⟨liftValuedFormula F.minusOne (incl.onFormula ψ) (Sum.elim names Fin.elim0), fun w => ?_⟩
    rw [realize_liftValuedFormula,
      show valuedStructureOfSorted M (recoveredRing M F.minusOne) = convexStructure d.ring L from
        recoveredValuedStructure_canonical_eq d.ring d.convex d.rvPowers.pow F.minusOne
          d.orderedTerms.realize_minusOne, Formula.boundedFormula_realize_eq_realize, LHom.realize_onFormula]
    let x (j : Option (Fin n)) : K := j.elim (w .vf (.inr 0)) (w .vf ∘ Sum.inl)
    have eq : (fun j => (names j).realize M (fun s => Sum.elim Subtype.val (w s))) =
        Sum.elim Subtype.val x := by
      funext j
      rcases j with c | (_ | j) <;> rfl
    exact (Set.ext_iff.mp eval x).trans (Iff.of_eq (congrArg ψ.Realize eq.symm))
  let A (i : Fin m) := {x | g i x = f x ∧ ∀ j < i, g j x ≠ f x}
  have agree (i : Fin m) :
      SortedDefinableOver M S.carrier {x : fieldAssignment n X | g i (x .vf) = f (x .vf)} := by
    have proj := definable_project_mixed (SortedDefinableOver.inter defF (pureGraph i))
    convert proj using 1
    ext x
    change g i (x .vf) = f (x .vf) ↔
      ∃ y : fieldAssignment 1 X, f (x .vf) = y .vf 0 ∧ g i (x .vf) = y .vf 0
    exact ⟨fun h => ⟨fieldTupleAssignment (fun _ => f (x .vf)), rfl, h⟩,
      fun ⟨_, h, h'⟩ => h'.trans h.symm⟩
  refine ⟨m, A, g, ?_, fun i => ⟨?_, defg i, fun _ h => h.1.symm⟩⟩
  · intro x
    have h : ∃ j : ℕ, ∃ h : j < m, g ⟨j, h⟩ x = f x :=
      let ⟨i, hi⟩ := cover x
      ⟨i.val, i.isLt, hi⟩
    obtain ⟨hj, eq⟩ := Nat.find_spec h
    have least : x ∈ A ⟨Nat.find h, hj⟩ := by
      exact ⟨eq, fun j hj hEq => Nat.find_min h hj ⟨j.isLt, hEq⟩⟩
    refine ⟨⟨Nat.find h, hj⟩, least, fun i hi => ?_⟩
    apply le_antisymm
    · exact le_of_not_gt (fun hlt => hi.2 _ hlt eq)
    · exact Nat.find_min' h ⟨i.isLt, hi.1⟩
  · have no := SortedDefinableOver.iInter (fun j : {j : Fin m // j < i} => (agree j.val).compl)
    convert (agree i).inter no using 1
    ext x
    change (_ ∧ _) ↔ _ ∧ x ∈ ⋂ j : {j : Fin m // j < i}, {x | g j.val (x .vf) = f (x .vf)}ᶜ
    rw [mem_iInter]
    exact and_congr_right fun _ => ⟨fun h j => h j.val j.property, fun h j hj => h ⟨j, hj⟩⟩

/-- **Lemma 2.31.** A definable map from a doubly bounded RV set to the RV sort
has a doubly bounded image. -/
theorem lemma_2_31_rv (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {n : ℕ}
      (U : Set (Fin n → RV0 d.ring)) (f : (Fin n → RV0 d.ring) → RV0 d.ring),
      IsDoublyBoundedRV d.ring U → (∀ t ∈ U, f t ≠ 0) →
      SortedDefinableOver d.structureOn B
        {x : ∀ s, RVVariables (Fin (n + 1)) s → CanonicalSort d.ring s |
          Fin.init (x .rv) ∈ U ∧ x .rv (Fin.last n) = f (Fin.init (x .rv))} →
      IsDoublyBoundedRV d.ring ((fun t (_ : Unit) => f t) '' U) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro B n U f hU hf hG
  exact CanonicalQEModel.lemma_2_31_rv d std.tcvf std.qe std.qeConvex std.omin
    std.presentation std.pair std.residueModel std.powers std.pullback std.wilkie std.exchange
    std.valueGroup U f hU hf (hG.mono fun _ => subset_univ _)

/-- **Lemma 2.31.** A definable map from a doubly bounded RV set to the signed value group
has a doubly bounded image. -/
theorem lemma_2_31_signed (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {n : ℕ}
      (U : Set (Fin n → RV0 d.ring)) (f : (Fin n → RV0 d.ring) → WithZero (SignedValueGroup d.ring)),
      IsDoublyBoundedRV d.ring U → (∀ t ∈ U, f t ≠ 0) →
      SortedDefinableOver d.structureOn B
        {x : ∀ s, RVVariables (Fin (n + 1)) s → CanonicalSort d.ring s |
          Fin.init (x .rv) ∈ U ∧ signedValue d.ring d.convex (x .rv (Fin.last n)) = f (Fin.init (x .rv))} →
      IsDoublyValueBounded ((fun t (_ : Unit) => signedToUnsignedWithZero d.ring (f t)) '' U) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro B n U f hU hf hG
  exact CanonicalQEModel.lemma_2_31_signed d std.tcvf std.qe std.qeConvex std.omin
    std.presentation std.pair std.residueModel std.powers std.pullback std.wilkie std.exchange
    std.valueGroup U f hU hf (hG.mono fun _ => subset_univ _)

end Paper

end IntegrationTCVF.Section2
