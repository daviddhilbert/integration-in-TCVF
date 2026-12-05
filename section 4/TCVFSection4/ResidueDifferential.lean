module

public import TCVFSection4.Inputs
public import TCVFSection3.GenericVFRegularity
public import Section3.CanonicalDifferentialPolynomial
import all Section2.ResidueClassification
import all Section2.ResidueTopology
import all Section3.IteratedReduction

/-!
# Corollary 3.32 of the first paper, as a named input of Section 4

`ResidueDifferentialInputs` states, for the canonical structure `canonicalStructure O hO P`, the
conclusion of the first paper's Corollary 3.32 (differential operators commute with `res`) for
functions whose graphs are definable over a substructure `S`, the exceptional set being
definable over `S`. `CanonicalQEModel.residueDifferentialInputs` derives it in a canonical model
from the first paper's `canonical_residue_differential_polynomial`, under that theorem's hypotheses
(its hypothesis that the frontier of `W` is nowhere dense is proved from the others).

`ResidueDifferentialInputs.partials` is the case of first partial derivatives.
-/


public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  IntegrationTCVF.Section3 FirstOrder FirstOrder.Language Set

universe u

section Statement

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} (P : E → RV0 O → RV0 O)

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Corollary 3.32 of the first paper** for `M₀`, for functions definable over a substructure
`S`: let `W ⊆ kⁿ` be a set of residue labels with nonzero coordinates, definable over `S`; let
`f_j : VFⁿ → VF` (`j ∈ J`, finite) reduce on `W` (`ReducesOn`) to `g_j : kⁿ → k`, all graphs
definable over `S`; let `P` be a differential polynomial with coefficients `poly a ∈ O[X_J]`
contracting to `coeff (res a)` on `W`. Then off a set of labels `V ⊆ W`, definable over `S`, of
`RV`-dimension less than `n`, at every `a ∈ Oⁿ` with `res a ∈ W ∖ V` the derivatives
`∂^{w_j} f_j(a)` exist, lie in `O`, reduce to `∂^{w_j} g_j(res a)`, and
`res (P(∂^w f)(a)) = P_↓(∂^w g)(res a)`. -/
@[expose]
def ResidueDifferentialInputs : Prop :=
  letI := residueLinearOrder O hO.out
  letI := residueOrderTopology O hO.out
  letI := rvOrderTopology O hO.out
  ∀ (S : SortedSubstructure M₀) {n : ℕ} {J : Type} [Finite J] (W : Set (Fin n → Residue O)),
    isRVSet M₀ S (embeddedResidueSet O W) → (∀ t ∈ W, ∀ j, t j ≠ 0) →
    ∀ (f : J → (Fin n → K) → K) (g : J → (Fin n → Residue O) → Residue O),
      (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = f j (v ∘ Sum.inl))) →
      (∀ j, isRVSet M₀ S (embeddedResidueSet O
        {w : Fin n ⊕ Unit → Residue O | w (.inr ()) = g j (w ∘ Sum.inl)})) →
      (∀ j, ReducesOn O W (f j) (g j)) →
    ∀ (w : J → List (Fin n)) (poly : (Fin n → O) → MvPolynomial J O)
      (coeff : (Fin n → Residue O) → MvPolynomial J (Residue O)),
      (∀ a, IsLocalRing.residue O ∘ a ∈ W →
        MvPolynomial.map (IsLocalRing.residue O) (poly a) = coeff (IsLocalRing.residue O ∘ a)) →
    ∃ V ⊆ W, (univ : Set (Residue O)).Definable L V ∧ isRVSet M₀ S (embeddedResidueSet O V) ∧
      IsOpen (W \ V) ∧ projectionDimensionWithBot (embeddedResidueSet O V) < (n : WithBot ℕ) ∧
      ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W \ V →
        ∃ x : J → O, (∀ j, (x j : K) = iteratedOrderPartial (f j) (w j) (Subtype.val ∘ a) ∧
          HasActualWordAt (f j) (Subtype.val ∘ a) (w j) ∧
          IsLocalRing.residue O (x j) =
            iteratedOrderPartial (g j) (w j) (IsLocalRing.residue O ∘ a)) ∧
          IsLocalRing.residue O (MvPolynomial.eval x (poly a)) =
            MvPolynomial.eval
              (fun j => iteratedOrderPartial (g j) (w j) (IsLocalRing.residue O ∘ a))
              (coeff (IsLocalRing.residue O ∘ a))

/-- The parameters `A`, each named by itself. -/
private abbrev graphNames (A : ∀ s, Set (CanonicalSort O s)) : TCsort → Type u := fun s => A s

/-- Each parameter of `graphNames` names itself. -/
private abbrev graphNamesVal (A : ∀ s, Set (CanonicalSort O s)) :
    ∀ s, graphNames O A s → CanonicalSort O s :=
  fun _ p => p.val

/-- A field function whose graph is definable over `S` has a graph formula over `S`, in the form of
the first paper's Corollary 3.32. -/
private theorem exists_vf_graphFormula (S : SortedSubstructure M₀) {n : ℕ} {f : (Fin n → K) → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl))) :
    ∃ G : ScalarFunctionGraphFormula L E (graphNames O S.carrier) .vf n, ∀ b : Option (Fin n) → K,
      G.realize M₀ (namedScalarAssignment (graphNamesVal O S.carrier) (Function.Embedding.refl K)
        b) ↔ b none = f (b ∘ some) := by
  obtain ⟨φ, hφ⟩ := hf
  let ρ : ∀ s, (S.carrier s ⊕ VRVars (Fin n ⊕ Unit) Empty s) →
      (graphNames O S.carrier s ⊕ ScalarVariables .vf (Option (Fin n)) s)
    | .vf, .inl p => .inl p
    | .vf, .inr (.inl i) => .inr (some i, ⟨rfl⟩)
    | .vf, .inr (.inr _) => .inr (none, ⟨rfl⟩)
    | .rv, .inl p => .inl p
    | .rv, .inr e => e.elim
  refine ⟨φ.relabel ρ, fun b => ?_⟩
  rw [SortedFormula.realize_relabel]
  let x : ∀ s, VRVars (Fin n ⊕ Unit) Empty s → CanonicalSort O s :=
    vrPoint (Sum.elim (b ∘ some) fun _ => b none) Empty.elim
  have ass : (fun s => namedScalarAssignment (Z := CanonicalSort O) (s := .vf)
      (graphNamesVal O S.carrier) (Function.Embedding.refl K) b s ∘ ρ s) =
      fun s => Sum.elim Subtype.val (x s) := by
    funext s q
    cases s
    · rcases q with p | i | i
      · rfl
      · rfl
      · rfl
    · rcases q with p | e
      · rfl
      · exact e.elim
  rw [ass, ← hφ x]
  rfl

/-- A residue function whose graph, embedded in `RV`, is definable over `S` has a graph formula
over `S`, in the form of the first paper's Corollary 3.32. -/
private theorem exists_rv_graphFormula (S : SortedSubstructure M₀) {n : ℕ}
    {g : (Fin n → Residue O) → Residue O}
    (hg : isRVSet M₀ S (embeddedResidueSet O
      {w : Fin n ⊕ Unit → Residue O | w (.inr ()) = g (w ∘ Sum.inl)})) :
    ∃ G : ScalarFunctionGraphFormula L E (graphNames O S.carrier) .rv n,
      ∀ b : Option (Fin n) → Residue O,
        G.realize M₀ (namedScalarAssignment (Z := CanonicalSort O) (s := .rv)
          (graphNamesVal O S.carrier) ⟨residueRV O, residueRV_injective O⟩ b) ↔
          b none = g (b ∘ some) := by
  obtain ⟨φ, hφ⟩ := hg
  let ρ : ∀ s, (S.carrier s ⊕ RVVariables (Fin n ⊕ Unit) s) →
      (graphNames O S.carrier s ⊕ ScalarVariables .rv (Option (Fin n)) s)
    | .vf, .inl p => .inl p
    | .vf, .inr e => e.elim
    | .rv, .inl p => .inl p
    | .rv, .inr (.inl i) => .inr (some i, ⟨rfl⟩)
    | .rv, .inr (.inr _) => .inr (none, ⟨rfl⟩)
  refine ⟨φ.relabel ρ, fun b => ?_⟩
  rw [SortedFormula.realize_relabel]
  let c : Fin n ⊕ Unit → Residue O := Sum.elim (b ∘ some) fun _ => b none
  let x : ∀ s, RVVariables (Fin n ⊕ Unit) s → CanonicalSort O s
    | .vf => PEmpty.elim
    | .rv => residueRV O ∘ c
  have ass : (fun s => namedScalarAssignment (Z := CanonicalSort O) (s := .rv)
      (graphNamesVal O S.carrier) ⟨residueRV O, residueRV_injective O⟩ b s ∘ ρ s) =
      fun s => Sum.elim Subtype.val (x s) := by
    funext s q
    cases s
    · rcases q with p | e
      · rfl
      · exact e.elim
    · rcases q with p | i | i
      · rfl
      · rfl
      · rfl
  rw [ass, ← hφ x]
  change residueRV O ∘ c ∈ embeddedResidueSet O _ ↔ _
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨c', hc', eq⟩
    have : c' = c := funext fun i => residueRV_injective O (congrFun eq i)
    subst this
    exact hc'
  · intro h
    exact ⟨c, h, rfl⟩

end Statement

section Canonical

variable {L : Language.{u, u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- **Corollary 3.32 holds in a canonical model**, for functions definable over parameters: the
first paper's `canonical_residue_differential_polynomial`, under its hypotheses (those on the
generic continuity of definable residue functions and on uniform finiteness for every arity). -/
theorem CanonicalQEModel.residueDifferentialInputs [T.IsUniversal]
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
    (∀ h : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => h (a 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn h B) →
    (∀ n, HasGenericResidueContinuity (L := L) d.ring n) →
    (∀ {n : ℕ} (U : (((univ : Set K) ⊕ Fin n) → K) → Finset K),
      (∅ : Set K).Definable L {w : Option ((univ : Set K) ⊕ Fin n) → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N) →
    ResidueDifferentialInputs (L := L) d.ring d.rvPowers.pow := by
  let := d.field
  let := d.order
  let := d.orderedRing
  let := d.languageStructure
  let := d.residueStructure
  let := Preorder.topology K
  let := residueLinearOrder d.ring d.convex
  let := residue_isOrderedRing d.ring d.convex
  let := residueOrderTopology d.ring d.convex
  let := rvOrderTopology d.ring d.convex
  let : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro weak pure induced tame continuity generic uniform
  dsimp only [ResidueDifferentialInputs]
  intro S n J _ W hW nz f g hf hg red w poly coeff contract
  have dW : (univ : Set (Residue d.ring)).Definable L W :=
    (induced W).mpr (SortedDefinableOver.mono hW fun _ => subset_univ _)
  have : OrderTopology (Residue d.ring) := ⟨rfl⟩
  have dI : (univ : Set (Residue d.ring)).Definable L (interior W) :=
    definable_fiber_interior F (d.residueOrderedTerms hd) (fun _ y => y ∈ W)
      (dW.preimage_comp Sum.inr)
  have thin : IsNowhereDense (W \ interior W) := by
    apply tame n _ (dW.sdiff dI)
    apply eq_empty_of_subset_empty
    intro x hx
    exact (interior_subset hx).2 (interior_mono sdiff_subset hx)
  have front : IsNowhereDense (frontier W) := by
    have fU : IsNowhereDense (frontier (interior W)) := by
      rw [← frontier_compl]
      exact isClosed_frontier.isNowhereDense_iff.mpr
        (interior_frontier isOpen_interior.isClosed_compl)
    refine (fU.union thin.closure).mono ?_
    intro x hx
    by_cases hi : x ∈ closure (interior W)
    · exact Or.inl ⟨hi, fun h => hx.2 (by rwa [interior_interior] at h)⟩
    · right
      have hc := hx.1
      rw [show W = interior W ∪ (W \ interior W) by
        rw [union_sdiff_cancel interior_subset], closure_union] at hc
      exact hc.resolve_left hi
  -- the first paper's statement, with the parameters `A` named and the components indexed by
  -- `ULift J`
  let v : ∀ s, graphNames d.ring S.carrier s → CanonicalSort d.ring s :=
    graphNamesVal d.ring S.carrier
  have hW' : SortedDefinableOver d.structureOn (fun s => range (v s))
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s |
        a .rv ∈ embeddedResidueSet d.ring W} :=
    SortedDefinableOver.mono hW fun s x hx => ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨V, sub, dV, fixedV, oV, dimV, good⟩ := canonical_residue_differential_polynomial d hd hQE
    hQEv hOM presentation pair residueModel powers pullback wilkie exchange tyne only weak pure
    induced tame continuity (generic n) (uniform (n := n)) v (J := ULift.{u} J) W hW' front nz
    (fun j => f j.down) (fun j => g j.down)
    (fun j => exists_vf_graphFormula d.ring d.rvPowers.pow S (hf j.down))
    (fun j => exists_rv_graphFormula d.ring d.rvPowers.pow S (hg j.down))
    (fun j => red j.down) (fun j => w j.down)
    (fun a => MvPolynomial.rename ULift.up (poly a))
    (fun t => MvPolynomial.rename ULift.up (coeff t))
    (fun a ha => by rw [MvPolynomial.map_rename, contract a ha])
  refine ⟨V, sub, dV, SortedDefinableOver.mono fixedV fun s => by rintro _ ⟨p, rfl⟩; exact p.2,
    oV, dimV, fun a ha => ?_⟩
  obtain ⟨x, hx, hP⟩ := good a ha
  refine ⟨x ∘ ULift.up, fun j => hx (ULift.up j), ?_⟩
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hP
  exact hP

end Canonical

section Partials

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Corollary 3.32 for first partial derivatives**: if the coordinates `f_i` of a map
`VFⁿ → VFⁿ` reduce on `W` to the coordinates `g_i` of a map `kⁿ → kⁿ`, then off a set `V ⊆ W` with
empty interior, definable over `S`, at every `a ∈ Oⁿ` over `W ∖ V` the partial derivatives
`∂_j f_i(a)` exist, lie in `O` and reduce to `∂_j g_i(res a)`. -/
theorem ResidueDifferentialInputs.partials (h : ResidueDifferentialInputs (L := L) O P)
    (S : SortedSubstructure M₀) {n : ℕ} (W : Set (Fin n → Residue O))
    (hW : isRVSet M₀ S (embeddedResidueSet O W)) (nz : ∀ t ∈ W, ∀ j, t j ≠ 0)
    (f : Fin n → (Fin n → K) → K) (g : Fin n → (Fin n → Residue O) → Residue O)
    (hf : ∀ i, MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f i (v ∘ Sum.inl)))
    (hg : ∀ i, isRVSet M₀ S (embeddedResidueSet O
      {w : Fin n ⊕ Unit → Residue O | w (.inr ()) = g i (w ∘ Sum.inl)}))
    (red : ∀ i, ReducesOn O W (f i) (g i)) :
    letI := residueLinearOrder O hO.out
    letI := residueOrderTopology O hO.out
    ∃ V ⊆ W, isRVSet M₀ S (embeddedResidueSet O V) ∧ interior V = ∅ ∧
      ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W \ V →
        ∃ X : Fin n → Fin n → O, ∀ i j,
          HasOrderDerivativeAt (fun y => f i (Function.update (Subtype.val ∘ a) j y)) (a j : K)
            (X i j) ∧
          IsLocalRing.residue O (X i j) = orderPartial j (g i) (IsLocalRing.residue O ∘ a) := by
  let := residueLinearOrder O hO.out
  let := residueOrderTopology O hO.out
  let := rvOrderTopology O hO.out
  obtain ⟨V, sub, -, dV, -, dimV, good⟩ := h S (J := Fin n × Fin n) W hW nz
    (fun p => f p.1) (fun p => g p.1) (fun p => hf p.1) (fun p => hg p.1) (fun p => red p.1)
    (fun p => [p.2]) (fun _ => 0) (fun _ => 0) (fun _ _ => map_zero _)
  rw [embedded_projectionDimensionWithBot] at dimV
  refine ⟨V, sub, dV, dimensionWithBot_lt_arity_iff.mp dimV, fun a ha => ?_⟩
  obtain ⟨x, hx, -⟩ := good a ha
  refine ⟨fun i j => x (i, j), fun i j => ⟨?_, (hx (i, j)).2.2⟩⟩
  rw [(hx (i, j)).1]
  exact (hx (i, j)).2.1.2

end Partials

end IntegrationTCVF.Section4
