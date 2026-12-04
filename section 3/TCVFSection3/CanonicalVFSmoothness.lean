module

public import TCVFSection3.GenericVFRegularity
public import Section3.CanonicalPureBranches
public import Section5.CanonicalVFRank
public import Section2.CanonicalRecovery
import all Section3.TorsorRegularity

/-!
# Generic smoothness of definable maps of `VF`, from the canonical setting

In the first paper's canonical models, a map `Kⁿ → Kⁿ` whose coordinates have definable graphs
has strict partial derivatives at some point of every nonempty open set
(`CanonicalQEModel.vfGenericSmoothness`). The coordinates are definable in the one-sorted
`T`-convex valued field (`convexDefinable_of_sortedDefinable`), where they agree piecewise with
functions definable in the language of `T` (the first paper's Lemma 3.3,
`canonical_pure_branches_of_valued_definability`). Off a set of empty interior the map agrees,
near each point, with such a function that is continuously differentiable
(`definable_mixed_order_jets`, from o-minimal generic smoothness `HasOMinimalGenericSmoothness` and
the finite union law for sets of empty interior); there it has strict partial derivatives, by the
one-variable mean value theorem `HasPureUnaryCalculus` (`OrderJetOn.hasStrictPartialsAt`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5 FirstOrder
  FirstOrder.Language Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- **In a canonical model, definable maps of `VF` are generically smooth**, from the hypotheses
of the first paper's `canonical_generic_mixed_smoothness` (Remark 3.29 there): the inputs of its
Lemma 3.3, the monotonicity theorem and uniform finiteness, the finite union law for definable sets
of empty interior, and the o-minimal generic smoothness and the one-variable mean value theorem of
the field. -/
theorem CanonicalQEModel.vfGenericSmoothness [T.IsUniversal]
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
    (only : ∀ {k} (r : L.Relations k), ∃ eq : k = 2, eq ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := Preorder.topology K
    haveI : OrderTopology K := ⟨rfl⟩
    letI := convexStructure d.ring L
    (∀ h : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => h (a 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn h B) →
    (∀ {n : ℕ} (U : (((univ : Set K) ⊕ Fin n) → K) → Finset K),
      (∅ : Set K).Definable L {w : Option ((univ : Set K) ⊕ Fin n) → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N) →
    (∀ {n k : ℕ} (D : Fin k → Set (Fin n → K)),
      (∀ i, (univ : Set K).Definable (convexLanguage L) (D i)) →
      (∀ i, interior (D i) = ∅) → interior (⋃ i, D i) = ∅) →
    HasOMinimalGenericSmoothness L K → HasPureUnaryCalculus (K := K) L →
    VFGenericSmoothness d.ring d.structureOn := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  intro continuity uniform unions hsm pure n f graphs W hW hne
  obtain ⟨R, repVF, -, -⟩ := d.realizes_interpretedTheory hd presentation
  -- the coordinates of `f` are definable in the one-sorted valued field
  have df : (univ : Set K).DefinableMap (convexLanguage L) f := fun j => by
    have h := (convexDefinable_of_sortedDefinable R repVF (graphs j)).preimage_comp
      (Fin.lastCases none some : Fin (n + 1) → Option (Fin n))
    show (univ : Set K).Definable (convexLanguage L) (Function.tupleGraph fun x => f x j)
    convert h using 1
    ext v
    change f (v ∘ some) j = v none ↔ (v ∘ Fin.lastCases none some) (Fin.last n) =
      f ((v ∘ Fin.lastCases none some) ∘ Fin.castSucc) j
    simp only [Function.comp_apply, Fin.lastCases_last]
    rw [eq_comm]
    exact Iff.of_eq (congrArg (fun a => v none = f a j)
      (funext fun i => by simp only [Function.comp_apply, Fin.lastCases_castSucc]))
  have branches := canonical_pure_branches_of_valued_definability d hd hQE hQEv hOM presentation
    pair residueModel powers pullback wilkie exchange only continuity (P := univ) (n := n) uniform
  obtain ⟨U, -, -, hUc, jets⟩ := definable_mixed_order_jets d.ring F d.orderedTerms 1 f
    (fun g dg => hsm 1 g dg) branches df (fun D => unions D)
  -- `W` meets the smooth locus
  obtain ⟨b, hbW, hbU⟩ : (W ∩ U).Nonempty := by
    by_contra hno
    have hsub : W ⊆ Uᶜ := fun x hx hu => hno ⟨x, hx, hu⟩
    have hint := interior_maximal hsub hW
    rw [dimensionWithBot_lt_arity_iff.mp hUc] at hint
    exact hne.ne_empty (eq_empty_of_subset_empty hint)
  obtain ⟨V, -, hV, hbV, g, dg, hgf, ⟨Jg⟩⟩ := jets b hbU
  obtain ⟨δ, hδ, hbox⟩ := exists_box_subset (hV.mem_nhds hbV)
  exact ⟨b, hbW, _, (OrderJetOn.hasStrictPartialsAt pure dg hV le_rfl
    Jg hbV).congr_nhds hδ fun y hy => hgf (hbox y hy)⟩

end IntegrationTCVF.Section3
