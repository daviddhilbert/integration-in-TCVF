module

public import TCVFSection2.OPartitionBounded
public import TCVFSection2.FiberwiseBounds

/-!
# Lemma 2.35 in a canonical model

Lemma 2.35: let `p` be an `𝔬`-partition of `A ⊆ VF^n × RV^m`. If `A_t` is closed and bounded for
every `t ∈ A_RV` and `A_RV` is doubly bounded, then `p(A)` is doubly bounded.

The case without `RV`-coordinates is `IsOPartitionVF.isDoublyValueBounded`. The paper says that
the general case follows from it and Lemma 2.31. The Lean proof applies the case without
`RV`-coordinates to every fiber `A_t`, so that the values of `p` above every `t` form a doubly
bounded set, and then `CanonicalQEModel.isDoublyValueBounded_of_fibers`, the core of Lemma 2.31,
which turns these pointwise bounds into one bound over the doubly bounded set `A_RV`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5

section Canonical

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
/-- **Lemma 2.35** in a canonical model. Let `p` be an `𝔬`-partition of
`A ⊆ VF^n × RV^m` whose graph is definable with parameters. If every fiber `A_t`, `t ∈ A_RV`, is
closed and bounded and `A_RV` is doubly bounded, then `p(A)` is doubly bounded.

The hypotheses are those of `CanonicalQEModel.value_bound_of_fibers` and `Section2Inputs`, which
`CanonicalQEModel.section2Inputs` derives. -/
theorem CanonicalQEModel.lemma_2_35 [T.IsUniversal]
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
    letI := Preorder.topology K
    Section2Inputs K L d.ring d.convex d.rvPowers.pow F →
    ∀ {n m : ℕ} (A : Set ((Fin n → K) × (Fin m → RV0 d.ring)))
      (p : (Fin n → K) × (Fin m → RV0 d.ring) → d.ring.ValueGroup),
      IsOPartition d.ring A p →
      SortedDefinableOver d.structureOn (fun _ => univ)
        {x : ∀ s, MixedVariables (n + 1) (Fin m) s → CanonicalSort d.ring s |
          (Fin.init (x .vf), x .rv) ∈ A ∧
            d.ring.valuation (x .vf (Fin.last n)) = p (Fin.init (x .vf), x .rv)} →
      (∀ t, (∃ a, (a, t) ∈ A) →
        IsClosed {a | (a, t) ∈ A} ∧ IsBoundedVF d.ring {a | (a, t) ∈ A}) →
      IsDoublyBoundedRV d.ring {t | ∃ a, (a, t) ∈ A} →
      IsDoublyValueBounded ((fun x (_ : Unit) => p x) '' A) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  intro h2 n m A p hp hG hfib hU
  obtain ⟨c, hc0, hc⟩ := h2.nontrivial
  have hval := def_valuation_lt F.toFieldTerms h2.terms.toInterpretsFieldTerms d.ring
  refine CanonicalQEModel.isDoublyValueBounded_of_fibers d hd hQE hQEv hOM presentation pair
    residueModel powers pullback wilkie exchange lit A p hG hU (fun t ht => ?_)
  -- the case without `RV`-coordinates on the fiber `A_t`
  obtain ⟨hcl, hbd⟩ := hfib t ht
  exact IsOPartitionVF.isDoublyValueBounded h2.curve d.convex hc0 hc hval (hp.fiber t)
    (CanonicalQEModel.def_fiber_graph d hd presentation A p hG t) hcl
    ((isOrderBounded_iff_isBoundedVF d.convex (exists_not_mem_of_valuation_lt_one hc0 hc) _).mpr
      hbd)

end Canonical

end IntegrationTCVF.Section2
