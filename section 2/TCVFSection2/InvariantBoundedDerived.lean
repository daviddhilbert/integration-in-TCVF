module

public import TCVFSection2.InvariantBounded
public import TCVFSection2.FiberwiseBounds

/-!
# Lemma 2.33 in a canonical model

Lemma 2.33 gives a double bound for the image of a definable map into `|Γ|`. The map is
constant on the part of each open polydisc of a fixed radius in its domain, whose field
projection is bounded and whose `RV` projection is doubly bounded.

The paper reduces the lemma to `A ⊆ VF^n` by Lemma 2.31 and o-minimality in the `Γ`-sort. The Lean
proof applies the case without `RV`-coordinates (`IsConstOnDiscs.isDoublyValueBounded`) to every
fiber `A_t`, which lies in the bounded set `A_VF`, and then
`CanonicalQEModel.isDoublyValueBounded_of_fibers`, the core of Lemma 2.31, which turns these
pointwise bounds into one bound over the doubly bounded set `A_RV`. The polydiscs of `VF^n × RV^m`
keep the `RV`-coordinates fixed, so the constancy hypothesis is stated fiber by fiber.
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
/-- **Lemma 2.33** in a canonical model. A map into `|Γ|` with a graph definable with
parameters has a doubly bounded image when its domain has a bounded field projection and a
doubly bounded `RV` projection, and the map is constant on the part of each open polydisc
of a fixed radius in the domain.

The hypotheses are those of `CanonicalQEModel.value_bound_of_fibers` and `Section2Inputs`, which
`CanonicalQEModel.section2Inputs` derives. -/
theorem CanonicalQEModel.lemma_2_33 [T.IsUniversal]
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
      (f : (Fin n → K) × (Fin m → RV0 d.ring) → d.ring.ValueGroup) (γ : d.ring.ValueGroup),
      γ ≠ 0 → (∀ x ∈ A, f x ≠ 0) →
      (∀ t, IsConstOnDiscs {a | (a, t) ∈ A} γ (fun a => f (a, t))) →
      SortedDefinableOver d.structureOn (fun _ => univ)
        {x : ∀ s, MixedVariables (n + 1) (Fin m) s → CanonicalSort d.ring s |
          (Fin.init (x .vf), x .rv) ∈ A ∧
            d.ring.valuation (x .vf (Fin.last n)) = f (Fin.init (x .vf), x .rv)} →
      IsBoundedVF d.ring {a | ∃ t, (a, t) ∈ A} →
      IsDoublyBoundedRV d.ring {t | ∃ a, (a, t) ∈ A} →
      IsDoublyValueBounded ((fun x (_ : Unit) => f x) '' A) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  intro h2 n m A f γ hγ hf0 hf hG hAb hU
  obtain ⟨c, hc0, hc⟩ := h2.nontrivial
  have hval := def_valuation_lt F.toFieldTerms h2.terms.toInterpretsFieldTerms d.ring
  have hbd := (isOrderBounded_iff_isBoundedVF d.convex
    (exists_not_mem_of_valuation_lt_one hc0 hc) _).mpr hAb
  refine CanonicalQEModel.isDoublyValueBounded_of_fibers d hd hQE hQEv hOM presentation pair
    residueModel powers pullback wilkie exchange lit A f hG hU (fun t _ => ?_)
  -- the case without `RV`-coordinates on the fiber `A_t`
  exact IsConstOnDiscs.isDoublyValueBounded h2.curve d.convex hc0 hc hval hγ (hf t)
    (fun a ha => hf0 _ ha) (CanonicalQEModel.def_fiber_graph d hd presentation A f hG t)
    (hbd.subset fun a ha => ⟨t, ha⟩)

end Canonical

end IntegrationTCVF.Section2
