module

public import Section3.CanonicalDifferentialPolynomial
public import Section3.FixedBaseOrientation
public import Section5.FixedBaseResidueCalculus

public section

namespace IntegrationTCVF.Section2

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set
open GeneralizedEuler.Section5 (ResidueDefinableOver residue_guard_definable)

universe u

section NamedResidueFormulas

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] (O : ValuationSubring K)
  (hO : IsOrderConvex O) [L.Structure (Residue O)]
  {E : Type u} (power : E → RV0 O → RV0 O)
  {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort O s)

local notation "M₀" => canonicalStructure (L := L) O hO power

/-- A formula in residue coordinates defines its embedded set over the original names.
The coordinate guards restrict all free RV variables to the embedded residue field. -/
private theorem named_residue_set {I : Type} [Finite I] (D : Set (I → Residue O))
    (φ : SortedFormula L E (fun s => V s ⊕ ScalarVariables .rv I s))
    (meaning : ∀ b, φ.realize M₀
      (namedScalarAssignment v ⟨residueRV O, residueRV_injective O⟩ b) ↔ b ∈ D) :
    SortedDefinableOver M₀ (fun s => range (v s))
      {a : ∀ s, RVVariables I s → CanonicalSort O s | a .rv ∈ embeddedResidueSet O D} := by
  let Vars (s : TCsort) := range (v s) ⊕ RVVariables I s
  let rename (s : TCsort) : V s ⊕ ScalarVariables .rv I s → Vars s
    | .inl p => .inl ⟨v s p, mem_range_self p⟩
    | .inr ⟨i, ⟨h⟩⟩ => h ▸ Sum.inr i
  let test := φ.relabel rename
  let assign (a : ∀ s, RVVariables I s → CanonicalSort O s) (s : TCsort) : Vars s → CanonicalSort O s :=
    Sum.elim Subtype.val (a s)
  have defTest : SortedDefinableOver M₀ (fun s => range (v s))
      {a | test.realize M₀ (assign a)} := ⟨test, fun _ => Iff.rfl⟩
  convert defTest.inter (residue_guard_definable O hO power (fun s => range (v s))) using 1
  ext a
  rw [mem_ofPred_eq, mem_inter_iff, embeddedResidueSet_eq_image]
  have eval (b : I → Residue O) (eq : residueRV O ∘ b = a .rv) :
      test.realize M₀ (assign a) ↔ b ∈ D := by
    change (φ.relabel rename).realize M₀ (assign a) ↔ _
    rw [SortedFormula.realize_relabel]
    have eqAssign : (fun s => assign a s ∘ rename s) =
        namedScalarAssignment v ⟨residueRV O, residueRV_injective O⟩ b := by
      funext s j
      rcases j with p | ⟨i, ⟨rfl⟩⟩
      · rfl
      · exact (congrFun eq i).symm
    rw [eqAssign, meaning]
  constructor
  · rintro ⟨b, hb, eq⟩
    exact ⟨(eval b eq).mpr hb, fun i => ⟨b i, congrFun eq i⟩⟩
  · rintro ⟨h, all⟩
    choose b hb using all
    exact ⟨b, (eval b (funext hb)).mp h, funext hb⟩

/-- An embedded residue set definable in the two-sorted language is ordinarily definable
in the induced residue structure. -/
private theorem ordinary_residue_set {I : Type} [Finite I] {D : Set (I → Residue O)}
    (induced : HasInducedResidueDefinability O M₀) {S : ∀ s, Set (CanonicalSort O s)}
    (hD : SortedDefinableOver M₀ S
      {a : ∀ s, RVVariables I s → CanonicalSort O s | a .rv ∈ embeddedResidueSet O D}) :
    (univ : Set (Residue O)).Definable L D :=
  ResidueDefinableOver.toDefinable (S := ⟨fun _ => univ, fun _ _ _ => mem_univ _⟩)
    (Q := fun x => x ∈ D) induced (hD.mono (fun _ => subset_univ _))

/-- On residue tuples with nonzero coordinates, taking the interior preserves
definability over the original two-sorted parameters. -/
private theorem named_residue_interior {n : ℕ} {D : Set (Fin n → Residue O)}
    (nz : ∀ t ∈ D, ∀ i, t i ≠ 0) {S : ∀ s, Set (CanonicalSort O s)}
    (hD : SortedDefinableOver M₀ S
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | a .rv ∈ embeddedResidueSet O D}) :
    letI := residueOrderTopology O hO
    SortedDefinableOver M₀ S
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | a .rv ∈ embeddedResidueSet O (interior D)} := by
  let left : ∀ s, RVVariables (Fin n) s → RVVariables (Fin n ⊕ Fin n) s
    | .vf => id
    | .rv => Sum.inl
  let right : ∀ s, RVVariables (Fin n) s → RVVariables (Fin n ⊕ Fin n) s
    | .vf => id
    | .rv => Sum.inr
  apply sorted_residue_fiber_interior O hO power S (fun _ y => y ∈ D) nz
  convert ((residue_guard_definable O hO power S).pullback_relabel left).inter
    (hD.pullback_relabel right) using 1
  ext a
  change a .rv ∈ embeddedResidueSet O {r | r ∘ Sum.inr ∈ D} ↔
    (∀ i, a .rv (.inl i) ∈ range (residueRV O)) ∧
      a .rv ∘ Sum.inr ∈ embeddedResidueSet O D
  simp only [embeddedResidueSet_eq_image, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, eq⟩
    exact ⟨fun i => ⟨r (.inl i), congrFun eq (.inl i)⟩,
      ⟨r ∘ Sum.inr, hr, funext fun i => congrFun eq (.inr i)⟩⟩
  · rintro ⟨hl, r, hr, eq⟩
    choose l he using hl
    refine ⟨Sum.elim l r, hr, funext fun i => ?_⟩
    cases i with
    | inl i => exact he i
    | inr i => exact congrFun eq i

set_option linter.style.haveILetI false in
/-- Actual existence of every residue partial in a word is expressed by a single formula
over the same names as the residue function graph. -/
private theorem named_residue_word_formula (F : OrderedFieldTerms L)
    (only : ∀ {m} (r : L.Relations m), ∃ e : m = 2, e ▸ r = F.le)
    {n : ℕ} (g : (Fin n → Residue O) → Residue O)
    (G : ScalarFunctionGraphFormula L E V .rv n)
    (defG : ∀ b : Option (Fin n) → Residue O,
      G.realize M₀ (namedScalarAssignment v ⟨residueRV O, residueRV_injective O⟩ b) ↔
        b none = g (b ∘ some)) (w : List (Fin n)) :
    letI := residueLinearOrder O hO
    letI := residue_isOrderedRing O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    ∃ D : ScalarDomainFormula L E V .rv n, ∀ b : Fin n → Residue O,
      D.realize M₀ (namedScalarAssignment v ⟨residueRV O, residueRV_injective O⟩ b) ↔
        HasActualWordAt g b w := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  intro hF
  induction w with
  | nil =>
    exact ⟨SortedFormula.falsum.neg, fun b => by
      rw [SortedFormula.realize_neg, HasActualWordAt]
      exact iff_of_true not_false trivial⟩
  | cons i w ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨G', hG'⟩ := canonical_residue_word_formula O hO power v F only g G defG w hF
    obtain ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ := canonical_residue_orderPartial_formula O hO power v F only
      (iteratedOrderPartial g w) G' hG' i hF
    obtain ⟨H, hH⟩ := canonical_residue_word_formula O hO power v F only g G defG (i :: w) hF
    -- A common residue output of the two graphs identifies the derivative with the word value.
    let Vars (s : TCsort) := V s ⊕ ScalarVariables .rv (Fin n) s
    let rename (s : TCsort) : V s ⊕ ScalarVariables .rv (Option (Fin n)) s → AddSortedBlock Vars .rv 1 s
      | .inl p => .inl (.inl p)
      | .inr ⟨none, h⟩ => .inr ⟨0, h⟩
      | .inr ⟨some j, h⟩ => .inl (.inr ⟨j, h⟩)
    let r : SortedTerm L E (AddSortedBlock Vars .rv 1) .rv := .var (.inr ⟨0, ⟨rfl⟩⟩)
    let guard : SortedFormula L E (AddSortedBlock Vars .rv 1) :=
      (SortedFormula.equal r rvZeroTerm).disjunction (.rel .residueNonzero (Fin.cases r fun j => j.elim0))
    let agree := (guard.conjunction ((P.relabel rename).conjunction (H.relabel rename))).exBlock .rv 1
    refine ⟨D.conjunction (Q.conjunction agree), fun b => ?_⟩
    rw [SortedFormula.realize_conjunction, hD, SortedFormula.realize_conjunction, hQ, HasActualWordAt]
    let e : Residue O ↪ RV0 O := ⟨residueRV O, residueRV_injective O⟩
    let assignment := namedScalarAssignment (s := .rv) v e b
    have guard_iff (y : Fin 1 → RV0 O) :
        guard.realize M₀ (appendSortedBlock assignment y) ↔ y 0 ∈ range (residueRV O) := by
      dsimp only [guard]
      rw [SortedFormula.realize_disjunction, range_residueRV]
      simp only [mem_ofPred_eq, SortedFormula.realize, realize_rvZeroTerm, r, SortedTerm.realize]
      rfl
    have eqAssign (slope : Residue O) :
        (fun s => appendSortedBlock (s := .rv) assignment (fun _ => residueRV O slope) s ∘ rename s) =
          namedScalarAssignment (s := .rv) v e (fun j => j.elim slope b) := by
      funext s j
      rcases j with p | ⟨(_ | j), ⟨rfl⟩⟩ <;> rfl
    have agree_iff : agree.realize M₀ assignment ↔
        orderPartial i (iteratedOrderPartial g w) b = iteratedOrderPartial g (i :: w) b := by
      rw [show agree = _ from rfl, SortedFormula.realize_exBlock]
      simp only [SortedFormula.realize_conjunction, guard_iff, SortedFormula.realize_relabel]
      constructor
      · rintro ⟨y, ⟨slope, he⟩, hp, hh⟩
        have hy : y = fun _ => residueRV O slope := funext fun j => Fin.eq_zero j ▸ he.symm
        subst y
        rw [eqAssign, hP] at hp
        rw [eqAssign, hH] at hh
        exact hp.symm.trans hh
      · intro h
        refine ⟨fun _ => residueRV O (orderPartial i (iteratedOrderPartial g w) b),
          ⟨_, rfl⟩, ?_, ?_⟩
        · rw [eqAssign, hP]
          rfl
        · rw [eqAssign, hH]
          exact h
    rw [agree_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨⟨s, hs⟩, eq⟩
      rwa [← eq, orderPartial_eq_of_derivative (f := iteratedOrderPartial g w) hs]
    · intro hs
      exact ⟨⟨_, hs⟩, orderPartial_eq_of_derivative (f := iteratedOrderPartial g w) hs⟩

end NamedResidueFormulas

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- **Lemma 2.44.** Outside one lower-dimensional exceptional set over the original field and
RV names, all the partials of the given words exist in the valued field and the residue field,
and differential-polynomial evaluation commutes with residue on every lift. The hypothesis that,
in the residue field as a model of `T`, the set where a word of partial derivatives of a definable
function does not exist has empty interior is the derivative-existence consequence of the generic
smoothness theorem for definable functions in models of the o-minimal theory `T` (van den Dries,
*Tame topology and o-minimal structures*, Chapter 7, §3). Unlike `Cited.lemma_2_44`, the theorem
does not assume that the frontier of `W` is nowhere dense. -/
theorem lemma_2_44_actual [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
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
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N graph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F graph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F graph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (only : ∀ {k} (r : L.Relations k), ∃ eq : k = 2, eq ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasValuedUnaryConvexity L d.ring →
    HasPureUnaryCalculus (K := K) L →
    HasInducedResidueDefinability d.ring d.structureOn →
    (∀ n (B : Set (Fin n → Residue d.ring)), (univ : Set (Residue d.ring)).Definable L B →
      interior B = ∅ → IsNowhereDense B) →
    (Residue d.ring ⊨ T → ∀ {n : ℕ} (h : (Fin n → Residue d.ring) → Residue d.ring),
      (univ : Set (Residue d.ring)).DefinableFun L h → ∀ w : List (Fin n),
        interior {a | ¬ HasActualWordAt h a w} = ∅) →
    (∀ h : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => h (a 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn h B) →
    ∀ {n : ℕ}, HasGenericResidueContinuity (L := L) d.ring n →
      (∀ U : (((univ : Set K) ⊕ Fin n) → K) → Finset K,
        (∅ : Set K).Definable L {w : Option ((univ : Set K) ⊕ Fin n) → K | w none ∈ U (w ∘ some)} →
        ∃ N, ∀ a, (U a).card ≤ N) →
    ∀ {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort d.ring s)
      {J : Type u} [Finite J] (W : Set (Fin n → Residue d.ring)),
      SortedDefinableOver d.structureOn (fun s => range (v s))
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring W} →
      (∀ t ∈ W, ∀ j, t j ≠ 0) →
    ∀ (f : J → (Fin n → K) → K) (g : J → (Fin n → Residue d.ring) → Residue d.ring),
      (∀ j, ∃ G' : ScalarFunctionGraphFormula L E V .vf n,
        ∀ b : Option (Fin n) → K, G'.realize d.structureOn
          (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f j (b ∘ some)) →
      (∀ j, ∃ G' : ScalarFunctionGraphFormula L E V .rv n,
        ∀ b : Option (Fin n) → Residue d.ring, G'.realize d.structureOn
          (namedScalarAssignment v ⟨residueRV d.ring,residueRV_injective d.ring⟩ b) ↔
          b none = g j (b ∘ some)) →
      (∀ j, ReducesOn d.ring W (f j) (g j)) →
    ∀ (w : J → List (Fin n))
      (poly : (Fin n → d.ring) → MvPolynomial J d.ring)
      (coeff : (Fin n → Residue d.ring) → MvPolynomial J (Residue d.ring)),
      (∀ a, IsLocalRing.residue d.ring ∘ a ∈ W → MvPolynomial.map (IsLocalRing.residue d.ring) (poly a) =
        coeff (IsLocalRing.residue d.ring ∘ a)) →
    ∃ V ⊆ W, (univ : Set (Residue d.ring)).Definable L V ∧
      SortedDefinableOver d.structureOn (fun s => range (v s))
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring V} ∧
      IsOpen (W \ V) ∧ projectionDimensionWithBot (embeddedResidueSet d.ring V) < (n : WithBot ℕ) ∧
      ∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ W \ V →
        ∃ x : J → d.ring, (∀ j, (x j : K) = iteratedOrderPartial (f j) (w j) (Subtype.val ∘ a) ∧
          HasActualWordAt (f j) (Subtype.val ∘ a) (w j) ∧
          HasActualWordAt (g j) (IsLocalRing.residue d.ring ∘ a) (w j) ∧
          IsLocalRing.residue d.ring (x j) =
            iteratedOrderPartial (g j) (w j) (IsLocalRing.residue d.ring ∘ a)) ∧
          IsLocalRing.residue d.ring (MvPolynomial.eval x (poly a)) =
            MvPolynomial.eval (fun j => iteratedOrderPartial (g j) (w j) (IsLocalRing.residue d.ring ∘ a))
              (coeff (IsLocalRing.residue d.ring ∘ a)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro weak pure induced tame differentiability continuity n generic uniform Names v J finite W fixedW nz f g source
    target red w poly coeff contract
  have terms := d.residueOrderedTerms hd
  have dW : (univ : Set (Residue d.ring)).Definable L W :=
    ordinary_residue_set d.ring d.convex d.rvPowers.pow induced fixedW
  have dInt : (univ : Set (Residue d.ring)).Definable L (interior W) :=
    ordinary_residue_set d.ring d.convex d.rvPowers.pow induced
      (named_residue_interior d.ring d.convex d.rvPowers.pow nz fixedW)
  have emptyRemainder : interior (W \ interior W) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx =>
      (interior_subset hx).2 (interior_mono sdiff_subset hx)
  have thinRemainder := tame n _ (dW.sdiff dInt) emptyRemainder
  have front : IsNowhereDense (frontier W) := by
    apply isClosed_frontier.isNowhereDense_iff.mpr
    have sub : W ∩ interior (frontier W) ⊆ W \ interior W :=
      fun _ hx => ⟨hx.1, (interior_subset hx.2).2⟩
    have inc : interior (frontier W) ⊆ closure (W \ interior W) :=
      fun _ hx => closure_mono sub
        (isOpen_interior.closure_inter ⟨frontier_subset_closure (interior_subset hx), hx⟩)
    exact eq_empty_of_subset_empty ((interior_maximal inc isOpen_interior).trans thinRemainder.subset)
  obtain ⟨D, _, dD, fixedD, openD, smallD, good⟩ :=
    canonical_residue_differential_polynomial d hd hQE hQEv hOM presentation pair residueModel
      powers pullback wilkie exchange tyne only weak pure induced tame continuity generic uniform
      v W fixedW front nz f g source target red w poly coeff contract
  have model : Residue d.ring ⊨ T := by
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.residueModel
  let bad (j : J) := {t | ¬ HasActualWordAt (g j) t (w j)}
  have dg (j : J) : (univ : Set (Residue d.ring)).DefinableFun L (g j) := by
    obtain ⟨G, hG⟩ := target j
    exact ordinary_residue_set d.ring d.convex d.rvPowers.pow induced
      (named_residue_set d.ring d.convex d.rvPowers.pow v (Function.tupleGraph (g j)) G
        (fun b => (hG b).trans eq_comm))
  have fixedBad (j : J) : SortedDefinableOver d.structureOn (fun s => range (v s))
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s |
        a .rv ∈ embeddedResidueSet d.ring (bad j)} := by
    obtain ⟨G, hG⟩ := target j
    obtain ⟨P, hP⟩ := named_residue_word_formula d.ring d.convex d.rvPowers.pow v F only
      (g j) G hG (w j) terms
    exact named_residue_set d.ring d.convex d.rvPowers.pow v (bad j) P.neg
      (fun b => by rw [SortedFormula.realize_neg, hP]; rfl)
  have thinBad : IsNowhereDense (⋃ j, bad j) := IsNowhereDense.iUnion fun j =>
    tame n (bad j) (ordinary_residue_set d.ring d.convex d.rvPowers.pow induced (fixedBad j))
      (differentiability model (g j) (dg j) (w j))
  let B := ⋃ j, bad j
  let A := (W \ D) \ B
  have inj : Function.Injective (fun t : Fin n → Residue d.ring => residueRV d.ring ∘ t) :=
    fun _ _ eq => funext fun i => residueRV_injective d.ring (congrFun eq i)
  have fixedA : SortedDefinableOver d.structureOn (fun s => range (v s))
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s |
        a .rv ∈ embeddedResidueSet d.ring A} := by
    convert (fixedW.inter fixedD.compl).inter (SortedDefinableOver.iUnion fixedBad).compl using 1
    ext a
    simp only [A, B, embeddedResidueSet_eq_image, Set.image_sdiff inj, image_iUnion, mem_sdiff,
      mem_iUnion, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
  have fixedInt := named_residue_interior d.ring d.convex d.rvPowers.pow
    (fun t ht => nz t ht.1.1) fixedA
  let V := W \ interior A
  have fixedV : SortedDefinableOver d.structureOn (fun s => range (v s))
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s |
        a .rv ∈ embeddedResidueSet d.ring V} := by
    convert fixedW.inter fixedInt.compl using 1
    ext u
    simp only [V, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, embeddedResidueSet_eq_image,
      Set.image_sdiff inj, mem_sdiff]
  have openGood : W \ V = interior A :=
    sdiff_sdiff_eq_self (interior_subset.trans (sdiff_subset.trans sdiff_subset))
  have sub : V ⊆ D ∪ closure B := by
    have inc : (W \ D) \ closure B ⊆ A := fun _ hx => ⟨hx.1, fun hb => hx.2 (subset_closure hb)⟩
    have inInt := interior_maximal inc (openD.sdiff isClosed_closure)
    intro t ht
    by_contra h
    have ⟨hD, hB⟩ := not_or.mp (show ¬ (t ∈ D ∨ t ∈ closure B) from h)
    exact ht.2 (inInt ⟨⟨ht.1, hD⟩, hB⟩)
  rw [embedded_projectionDimensionWithBot d.ring d.convex] at smallD
  have thin : IsNowhereDense V :=
    ((tame n D dD (dimensionWithBot_lt_arity_iff.mp smallD)).union thinBad.closure).mono sub
  refine ⟨V, sdiff_subset, ordinary_residue_set d.ring d.convex d.rvPowers.pow induced fixedV, fixedV,
    openGood ▸ isOpen_interior, ?_, ?_⟩
  · rw [embedded_projectionDimensionWithBot d.ring d.convex]
    exact dimensionWithBot_lt_arity_iff.mpr (eq_empty_of_subset_empty
      ((interior_mono subset_closure).trans thin.subset))
  · intro a ha
    have h := interior_subset (openGood ▸ ha)
    obtain ⟨x, hx, hp⟩ := good a h.1
    refine ⟨x, fun j => ⟨(hx j).1, (hx j).2.1, ?_, (hx j).2.2⟩, hp⟩
    by_contra missing
    exact h.2 (mem_iUnion_of_mem j missing)

end IntegrationTCVF.Section2
