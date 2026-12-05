module

public import TCVFSection2.DoublyBoundedImageDerived

/-!
# From bounds on the fibers to one bound

Lemmas 2.33 and 2.35 are about a set `A ⊆ VF^n × RV^m` and a definable function `p : A → |Γ|`.
In both, the paper proves the case without `RV`-coordinates and says that the general case follows
by Lemma 2.31. This module provides the two steps of that reduction in a canonical model:

* `CanonicalQEModel.def_fiber_graph` gives definability of the graph of `p` on a fixed fiber
  `A_t` in the field sort, with all field elements available as parameters.
* `CanonicalQEModel.isDoublyValueBounded_of_fibers`: if `A_RV` is doubly bounded and the values of
  `p` on every fiber `A_t` form a doubly bounded set, then `p(A)` is doubly bounded. This is the
  core of Lemma 2.31 (`CanonicalQEModel.value_bound_of_fibers`) applied to the set of `(t, s)` with
  `|vrv(s)|` a value of `p` above `t`.

Definability of `p` is that of its graph, with the value `p(a, t)` represented by a field element
of that valuation.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5

section Proper

/-- A nonzero element of the maximal ideal shows that the valuation ring is proper. -/
theorem exists_not_mem_of_valuation_lt_one {K : Type*} [Field K] {O : ValuationSubring K}
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) : ∃ s : K, s ∉ O := by
  refine ⟨c⁻¹, fun hmem => ?_⟩
  have h1 := (O.valuation_le_one_iff c⁻¹).mpr hmem
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hc0))] at h1
  exact absurd hc (not_lt.mpr h1)

end Proper

section Canonical

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

omit [LinearOrder E] [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- On a fixed fiber `A_t`, the graph of a definable `p : A → |Γ|`, `A ⊆ VF^n × RV^m`, is
definable in the field sort with all field elements available as parameters. The value coordinate
is represented by a field element of the specified valuation. -/
theorem CanonicalQEModel.def_fiber_graph (d : CanonicalQEModel T Tv F powerGraph K)
    (hd : d.satisfiesTCVF) {G : ℕ → Type u}
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    ∀ {n m : ℕ} (A : Set ((Fin n → K) × (Fin m → RV0 d.ring)))
      (p : (Fin n → K) × (Fin m → RV0 d.ring) → d.ring.ValueGroup),
      SortedDefinableOver d.structureOn (fun _ => univ)
        {x : ∀ s, MixedVariables (n + 1) (Fin m) s → CanonicalSort d.ring s |
          (Fin.init (x .vf), x .rv) ∈ A ∧
            d.ring.valuation (x .vf (Fin.last n)) = p (Fin.init (x .vf), x .rv)} →
      ∀ t : Fin m → RV0 d.ring, Def (convexLanguage L)
        {v : Option (Fin n) → K | v ∘ some ∈ {a | (a, t) ∈ A} ∧
          d.ring.valuation (v none) = p (v ∘ some, t)} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro n m A p hG t
  let O := d.ring
  obtain ⟨R, repVF, -, -⟩ := d.realizes_interpretedTheory hd presentation
  let f : ∀ s, MixedVariables (n + 1) (Fin m) s →
      (MixedVariables (n + 1) Empty s ⊕ RVVariables (Fin m) s)
    | .vf => Sum.inl
    | .rv => Sum.inr
  let y : ∀ s, RVVariables (Fin m) s → CanonicalSort O s
    | .vf => PEmpty.elim
    | .rv => t
  have h3 := convexDefinable_of_sortedDefinable R repVF
    (((hG.pullback_relabel f).fix_right y).mono (fun _ => subset_univ _))
  let e : Fin (n + 1) → Option (Fin n) := Fin.lastCases none some
  have h4 := h3.preimage_comp e
  have hinit (v : Option (Fin n) → K) : Fin.init (v ∘ e) = v ∘ some := by
    funext i
    simp only [Fin.init, Function.comp_apply, e, Fin.lastCases_castSucc]
  have hlast (v : Option (Fin n) → K) : (v ∘ e) (Fin.last n) = v none := by
    simp only [Function.comp_apply, e, Fin.lastCases_last]
  convert h4 using 1
  ext v
  change _ ↔ (Fin.init (v ∘ e), t) ∈ A ∧ O.valuation ((v ∘ e) (Fin.last n)) =
    p (Fin.init (v ∘ e), t)
  rw [hinit, hlast]
  rfl

set_option linter.style.haveILetI false in
/-- If `A_RV` is doubly bounded and the values of a definable `p : A → |Γ|` on every fiber `A_t`
form a doubly bounded set, then `p(A)` is doubly bounded. The hypotheses are those of
`CanonicalQEModel.value_bound_of_fibers`. -/
theorem CanonicalQEModel.isDoublyValueBounded_of_fibers [T.IsUniversal]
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
    ∀ {n m : ℕ} (A : Set ((Fin n → K) × (Fin m → RV0 d.ring)))
      (p : (Fin n → K) × (Fin m → RV0 d.ring) → d.ring.ValueGroup),
      SortedDefinableOver d.structureOn (fun _ => univ)
        {x : ∀ s, MixedVariables (n + 1) (Fin m) s → CanonicalSort d.ring s |
          (Fin.init (x .vf), x .rv) ∈ A ∧
            d.ring.valuation (x .vf (Fin.last n)) = p (Fin.init (x .vf), x .rv)} →
      IsDoublyBoundedRV d.ring {t | ∃ a, (a, t) ∈ A} →
      (∀ t, (∃ a, (a, t) ∈ A) →
        IsDoublyValueBounded ((fun a (_ : Unit) => p (a, t)) '' {a | (a, t) ∈ A})) →
      IsDoublyValueBounded ((fun x (_ : Unit) => p x) '' A) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro n m A p hG hU hpoint
  classical
  let O := d.ring
  let M := d.structureOn
  -- the set of `(t, s)` with `|vrv(s)|` a value of `p` above `t` is definable
  let D : Set (Fin (m + 1) → RV0 O) :=
    {y | ∃ a, (a, Fin.init y) ∈ A ∧ unsignedValue O (y (Fin.last m)) = p (a, Fin.init y)}
  have hD : SortedDefinableOver M (fun _ => univ)
      {x : ∀ s, RVVariables (Fin (m + 1)) s → CanonicalSort O s | x .rv ∈ D} := by
    let Var := SumVariables (RVVariables (Fin (m + 1))) (MixedVariables (n + 1) Empty)
    let g : ∀ s, MixedVariables (n + 1) (Fin m) s → Var s
      | .vf => fun i => Sum.inr i
      | .rv => fun j => Sum.inl j.castSucc
    have g₁ := hG.pullback_relabel g
    let T' := fun s => ((univ : Set (CanonicalSort O s)) : Type u) ⊕ Var s
    let t₀ : SortedTerm L E T' .rv := .var (.inr (.inl (Fin.last m)))
    let yT : SortedTerm L E T' .vf := .var (.inr (.inr (Fin.last n)))
    have g₂ : SortedDefinableOver M (fun _ => univ)
        {w : ∀ s, Var s → CanonicalSort O s | unsignedValue O (w .rv (.inl (Fin.last m))) =
          unsignedValue O (rv O (w .vf (.inr (Fin.last n))))} := by
      refine ⟨rvSameUnsignedValueFormula t₀ (rvOfVF yT), fun w => Iff.trans ?_
        (realize_rvSameUnsignedValueFormula (L := L) O d.convex d.rvPowers.pow _ _ _).symm⟩
      rw [eval_rvOfVF O d.convex d.rvPowers.pow]
      rfl
    have proj := definable_project_mixed (g₁.inter g₂)
    convert proj using 1
    ext x
    constructor
    · rintro ⟨a, ha, hv⟩
      obtain ⟨b, hb⟩ := O.valuation_surjective (p (a, Fin.init (x .rv)))
      refine ⟨fieldTupleAssignment (Fin.snoc a b : Fin (n + 1) → K), ⟨?_, ?_⟩⟩
      · change (Fin.init (Fin.snoc a b : Fin (n + 1) → K), Fin.init (x .rv)) ∈ A ∧
          O.valuation ((Fin.snoc a b : Fin (n + 1) → K) (Fin.last n)) =
            p (Fin.init (Fin.snoc a b : Fin (n + 1) → K), Fin.init (x .rv))
        rw [Fin.init_snoc, Fin.snoc_last]
        exact ⟨ha, hb⟩
      · change unsignedValue O (x .rv (Fin.last m)) =
          unsignedValue O (rv O ((Fin.snoc a b : Fin (n + 1) → K) (Fin.last n)))
        rw [Fin.snoc_last, unsignedValue_rv, hb]
        exact hv
    · rintro ⟨y, ⟨h1a, h1b⟩, h2'⟩
      change (Fin.init (y .vf), Fin.init (x .rv)) ∈ A at h1a
      change O.valuation (y .vf (Fin.last n)) = p (Fin.init (y .vf), Fin.init (x .rv)) at h1b
      change unsignedValue O (x .rv (Fin.last m)) =
        unsignedValue O (rv O (y .vf (Fin.last n))) at h2'
      refine ⟨Fin.init (y .vf), h1a, ?_⟩
      rw [h2', unsignedValue_rv, h1b]
  -- Lemma 2.31 turns the pointwise bounds into one bound
  have hcore := CanonicalQEModel.value_bound_of_fibers d hd hQE hQEv hOM presentation pair
    residueModel powers pullback wilkie exchange lit D hD {t | ∃ a, (a, t) ∈ A} hU
    (fun t ht => by
      refine (hpoint t ht).subset ?_
      rintro _ ⟨s, ⟨a, ha, hv⟩, rfl⟩
      rw [Fin.init_snoc] at ha hv
      rw [Fin.snoc_last] at hv
      exact ⟨a, ha, funext fun _ => hv.symm⟩)
  refine hcore.subset ?_
  rintro _ ⟨⟨a, t⟩, hat, rfl⟩
  obtain ⟨b, hb⟩ := O.valuation_surjective (p (a, t))
  refine ⟨rv O b, ⟨t, ⟨a, hat⟩, a, ?_, ?_⟩, ?_⟩
  · rw [Fin.init_snoc]
    exact hat
  · rw [Fin.init_snoc, Fin.snoc_last, unsignedValue_rv, hb]
  · funext _
    exact (unsignedValue_rv O b).trans hb

end Canonical

end IntegrationTCVF.Section2
