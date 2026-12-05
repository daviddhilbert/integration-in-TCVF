module

public import TCVFSection4.Covariance
public import TCVFSection2.DoublyBoundedImageDerived
public import TCVFSection2.InvariantBoundedDerived
public import TCVFSection2.OPartitionBoundedDerived
public import TCVFSection2.OMinimalFacts
public import Section2.CanonicalHollyNormalForm
public import Section5.CanonicalVFRank

/-!
# The results of Section 2 used in §4.1

The lemmas of §4.1 rest on Lemmas 2.31, 2.33 and 2.35, on Corollary 2.37 and on the Holly normal
form of definable subsets of `VF` (Theorem 2.3). Section 2 proves them in the canonical models of
the first paper (`CanonicalQEModel`). `CovarianceInputs` restates them for the canonical structure
`canonicalStructure O hO P` of an ordered valued field, together with `Section2Inputs` (which
contains the curve inputs of Corollary 2.37) and the translation of definable sets of field tuples
into the one-sorted valued field; `CanonicalQEModel.covarianceInputs` derives all of it in a
canonical model from the hypotheses under which Section 2 proves these lemmas.

`ValueGraphDefinable` is the coding of the graph of a map `U → |Γ|`, `U ⊆ RV^k`, used by
Lemma 2.31: an `RV`-coordinate whose unsigned value is the value of the map.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 FirstOrder FirstOrder.Language Set

universe u

section Statement

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} (P : E → RV0 O → RV0 O)

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The graph of `g : U → |Γ|`, `U ⊆ RV^k`, coded by an `RV`-coordinate whose unsigned value is
`g`, is definable with parameters (the hypothesis of Lemma 2.31). -/
@[expose]
def ValueGraphDefinable {k : ℕ} (U : Set (Fin k → RV0 O))
    (g : (Fin k → RV0 O) → O.ValueGroup) : Prop :=
  SortedDefinableOver M₀ (fun _ => univ)
    {x : ∀ s, RVVariables (Fin (k + 1)) s → CanonicalSort O s |
      Fin.init (x .rv) ∈ U ∧ unsignedValue O (x .rv (Fin.last k)) = g (Fin.init (x .rv))}

/-- The graph of `p : A → |Γ|`, `A ⊆ VF^n × RV^m`, coded by a field coordinate whose value is `p`,
is definable with parameters (the hypothesis of Lemmas 2.33 and 2.35). -/
@[expose]
def MixedValueGraphDefinable {n m : ℕ} (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (p : (Fin n → K) × (Fin m → RV0 O) → O.ValueGroup) : Prop :=
  SortedDefinableOver M₀ (fun _ => univ)
    {x : ∀ s, MixedVariables (n + 1) (Fin m) s → CanonicalSort O s |
      (Fin.init (x .vf), x .rv) ∈ A ∧
        O.valuation (x .vf (Fin.last n)) = p (Fin.init (x .vf), x .rv)}

/-- The results of Section 2 and of the first paper used in §4.1, for the canonical structure
`M₀` over the field `K` with the named field terms `F`. -/
structure CovarianceInputs (F : OrderedFieldTerms L) : Prop where
  /-- What Section 2 uses from the first paper about the field sort, among it the curve inputs of
  Corollary 2.37. -/
  section2 : letI := Preorder.topology K; Section2Inputs K L O hO.out P F
  /-- Lemma 2.31, with codomain `|Γ|`. -/
  value_bound : ∀ {k : ℕ} (U : Set (Fin k → RV0 O)) (g : (Fin k → RV0 O) → O.ValueGroup),
    IsDoublyBoundedRV O U → (∀ t ∈ U, g t ≠ 0) → ValueGraphDefinable (L := L) O P U g →
      IsDoublyValueBounded ((fun t (_ : Unit) => g t) '' U)
  /-- Lemma 2.33. -/
  const_bound : ∀ {n m : ℕ} (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (f : (Fin n → K) × (Fin m → RV0 O) → O.ValueGroup) (γ : O.ValueGroup),
    γ ≠ 0 → (∀ x ∈ A, f x ≠ 0) → (∀ t, IsConstOnDiscs {a | (a, t) ∈ A} γ (fun a => f (a, t))) →
    MixedValueGraphDefinable (L := L) O P A f → IsBoundedVF O {a | ∃ t, (a, t) ∈ A} →
    IsDoublyBoundedRV O {t | ∃ a, (a, t) ∈ A} →
    IsDoublyValueBounded ((fun x (_ : Unit) => f x) '' A)
  /-- Lemma 2.35. -/
  partition_bound : letI := Preorder.topology K
    ∀ {n m : ℕ} (A : Set ((Fin n → K) × (Fin m → RV0 O)))
      (p : (Fin n → K) × (Fin m → RV0 O) → O.ValueGroup),
      IsOPartition O A p → MixedValueGraphDefinable (L := L) O P A p →
      (∀ t, (∃ a, (a, t) ∈ A) → IsClosed {a | (a, t) ∈ A} ∧ IsBoundedVF O {a | (a, t) ∈ A}) →
      IsDoublyBoundedRV O {t | ∃ a, (a, t) ∈ A} →
      IsDoublyValueBounded ((fun x (_ : Unit) => p x) '' A)
  /-- Theorem 2.3: a definable subset of `VF` (with parameters) is a finite union of valuative
  intervals (Holly normal form). -/
  holly : ∀ U : Set K, SortedDefinableOver M₀ (fun _ => univ)
    {v : ∀ s, MixedVariables 1 Empty s → CanonicalSort O s | v .vf 0 ∈ U} → UnaryValuativeSet O U
  /-- A definable set of field tuples (with parameters) is definable in the one-sorted valued
  field (with parameters). -/
  toConvex : ∀ {n : ℕ} (D : Set (Fin n → K)), SortedDefinableOver M₀ (fun _ => univ)
    {v : fieldAssignment n (CanonicalSort O) | v .vf ∈ D} →
      letI := convexStructure O L; (univ : Set K).Definable (convexLanguage L) D

end Statement

section Canonical

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

/-- **The inputs of §4.1 hold in a canonical model**, under the hypotheses with which Section 2
proves Lemmas 2.31, 2.33 and 2.35 (`CanonicalQEModel.lemma_2_31_value`, `lemma_2_33`,
`lemma_2_35`), together with those of the Holly normal form
(`CanonicalQEModel.canonical_unaryValuativeSet`: Tyne's valuation property and van den Dries'
Proposition 7.6). -/
theorem CanonicalQEModel.covarianceInputs [T.IsUniversal]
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
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F powerGraph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T F)
    (lit : ValueGroupLiterature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    (letI := Preorder.topology K; Section2Inputs K L d.ring d.convex d.rvPowers.pow F) →
      CovarianceInputs (L := L) d.ring d.rvPowers.pow F := by
  let := d.field
  let := d.order
  let := d.orderedRing
  let := d.languageStructure
  let := d.residueStructure
  let : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro h2
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
  · exact CanonicalQEModel.lemma_2_31_value d hd hQE hQEv hOM presentation pair residueModel
      powers pullback wilkie exchange lit
  · exact CanonicalQEModel.lemma_2_33 d hd hQE hQEv hOM presentation pair residueModel
      powers pullback wilkie exchange lit h2
  · exact CanonicalQEModel.lemma_2_35 d hd hQE hQEv hOM presentation pair residueModel
      powers pullback wilkie exchange lit h2
  · intro U hU
    exact CanonicalQEModel.canonical_unaryValuativeSet d hd presentation residueModel powers tyne
      vanDenDries ⟨fun _ => univ, fun _ _ _ => mem_univ _⟩ U hU
  · intro n D hD
    obtain ⟨R, repVF, -, -⟩ := d.realizes_interpretedTheory hd presentation
    exact convexDefinable_of_sortedDefinable R repVF hD

end Canonical

end IntegrationTCVF.Section4
