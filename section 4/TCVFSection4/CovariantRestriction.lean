module

public import TCVFSection4.ContinuousCovariance

/-!
# Corollary 4.6 · Restrictions of continuous proper covariant bijections

Corollary 4.6: let `f : A → B` be a continuous proper covariant bijection and `A' ⊆ A` proper
invariant. Then `f ↾ A'` is proper covariant (`IsProperCovariant.restrict`).

As in the paper, by Lemmas 4.3 and 4.5 it is enough that `f(A')` is clopen. Every `VF`-fiber
`f_t` is a continuous injection on the closed bounded set `dom(f_t)`, hence a homeomorphism onto
`ran(f_t)` by Corollary 2.37 (`exists_homeomorph_fiber`); this is the step the paper phrases as
"since `f` is continuous". So `f_t` maps `dom(f_t) ∩ A'` onto a relatively clopen subset of the
clopen set `ran(f_t)`. The fiber `f(A')_{s'}` is the union over `s` of these images; it is open,
and it is closed since its complement in the clopen set `f(A)_{s'}` is the union of the open
images of `dom(f_t) ∖ A'` (the ranges for different `s` are disjoint, `f` being injective).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {n n' m m' : ℕ} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

/-- Fixing the `RV`-coordinates of a relation definable with parameters gives a set of field
tuples definable with parameters. -/
theorem mixedPred_fix_rv {k : ℕ} {R : Type} {Q : (Fin k → K) → (R → RV0 O) → Prop}
    (h : MixedPred ⊤ₛ Q) (t₀ : R → RV0 O) :
    SortedDefinableOver M₀ (fun _ => univ)
      {v : fieldAssignment k (CanonicalSort O) | Q (v .vf) t₀} := by
  let ρ : ∀ s, VRVars (Fin k) R s → (MixedVariables k Empty s ⊕ RVVariables R s)
    | .vf => Sum.inl
    | .rv => Sum.inr
  let y : ∀ s, RVVariables R s → CanonicalSort O s
    | .vf => PEmpty.elim
    | .rv => t₀
  have h1 := SortedDefinableOver.pullback_relabel h ρ
  exact (h1.fix_right y).mono (fun _ => subset_univ _)

/-- The graph of a `VF`-fiber of a definable map is definable in the one-sorted valued field. -/
theorem def_fiberMap_graph (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred ⊤ₛ (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (fun v t =>
      (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A ∧
        f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)))
    (s : Fin m → RV0 O) (s' : Fin m' → RV0 O) :
    letI := convexStructure O L
    Def (convexLanguage L) (graphOn (fiberDom A f s s') (fiberMap f s)) := by
  let := convexStructure O L
  have hS := mixedPred_fix_rv (hf.comap (finSumFinEquiv : Fin n ⊕ Fin n' → Fin (n + n')) id)
    (Sum.elim s s')
  have h' := I.toConvex {w : Fin (n + n') → K |
    ((w ∘ finSumFinEquiv) ∘ Sum.inl, (Sum.elim s s' ∘ id) ∘ Sum.inl) ∈ A ∧
      f ((w ∘ finSumFinEquiv) ∘ Sum.inl, (Sum.elim s s' ∘ id) ∘ Sum.inl) =
        ((w ∘ finSumFinEquiv) ∘ Sum.inr, (Sum.elim s s' ∘ id) ∘ Sum.inr)} hS
  have h'' := Def.preimage h' (finSumFinEquiv.symm : Fin (n + n') → Fin n ⊕ Fin n')
  convert h'' using 1
  ext w
  have e : (w ∘ finSumFinEquiv.symm) ∘ (finSumFinEquiv : Fin n ⊕ Fin n' → Fin (n + n')) = w := by
    funext i
    simp
  change _ ↔ (((w ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv) ∘ Sum.inl, s) ∈ A ∧ _
  rw [e]
  simp only [Function.comp_id, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨⟨hA', hfs⟩, hfv⟩
    exact ⟨hA', Prod.ext hfv hfs⟩
  · rintro ⟨hA', hfe⟩
    exact ⟨⟨hA', congrArg Prod.snd hfe⟩, congrArg Prod.fst hfe⟩

/-- **Corollary 2.37 for the `VF`-fibers**: a continuous injective `VF`-fiber with closed bounded
domain is a homeomorphism onto its range. -/
theorem exists_fiberMap_homeomorph (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred ⊤ₛ (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (fun v t =>
      (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A ∧
        f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)))
    (s : Fin m → RV0 O) (s' : Fin m' → RV0 O)
    (hcont : ContinuousOn (fiberMap f s) (fiberDom A f s s'))
    (hinj : InjOn (fiberMap f s) (fiberDom A f s s')) (hclosed : IsClosed (fiberDom A f s s'))
    (hbd : IsBoundedVF O (fiberDom A f s s')) :
    ∃ e : fiberDom A f s s' ≃ₜ fiberRan A f s s', ∀ a, (e a : Fin n' → K) = fiberMap f s a := by
  let := convexStructure O L
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  exact exists_homeomorph_image I.section2.curve
    (IntegrationTCVF.Section4.def_fiberMap_graph I hf s s') hcont hinj
    hclosed ((isOrderBounded_iff_isBoundedVF hO.out
      (exists_not_mem_of_valuation_lt_one hc0 hc) _).mpr hbd)

/-- The graph of a `VF`-fiber of a definable map is definable in the one-sorted valued field. -/
theorem def_graphOn_fiberMap (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f)
    (s : Fin m → RV0 O) (s' : Fin m' → RV0 O) :
    letI := convexStructure O L
    Def (convexLanguage L) (graphOn (fiberDom A f s s') (fiberMap f s)) :=
  IntegrationTCVF.Section4.def_fiberMap_graph I ((hA.comap Sum.inl Sum.inl).and hf) s s'

/-- **Corollary 2.37 for the `VF`-fibers**: a continuous injective `VF`-fiber with closed bounded
domain is a homeomorphism onto its range. -/
theorem exists_homeomorph_fiber (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f)
    (s : Fin m → RV0 O) (s' : Fin m' → RV0 O)
    (hcont : ContinuousOn (fiberMap f s) (fiberDom A f s s'))
    (hinj : InjOn (fiberMap f s) (fiberDom A f s s')) (hclosed : IsClosed (fiberDom A f s s'))
    (hbd : IsBoundedVF O (fiberDom A f s s')) :
    ∃ e : fiberDom A f s s' ≃ₜ fiberRan A f s s', ∀ a, (e a : Fin n' → K) = fiberMap f s a :=
  IntegrationTCVF.Section4.exists_fiberMap_homeomorph I ((hA.comap Sum.inl Sum.inl).and hf)
    s s' hcont hinj hclosed hbd

/-- A homeomorphism of a set onto an open set maps relatively open subsets to open sets. -/
theorem isOpen_image_inter_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set X} {R : Set Y} {g : X → Y} (e : D ≃ₜ R) (he : ∀ a, (e a : Y) = g a) (hR : IsOpen R)
    {W : Set X} (hW : IsOpen W) : IsOpen (g '' (D ∩ W)) := by
  have h1 : IsOpen ((e : D → R) '' (Subtype.val ⁻¹' W)) :=
    e.isOpenMap _ (hW.preimage continuous_subtype_val)
  have h2 := hR.isOpenMap_subtype_val _ h1
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨a, ⟨haD, haW⟩, rfl⟩
    exact ⟨e ⟨a, haD⟩, ⟨⟨a, haD⟩, haW, rfl⟩, he _⟩
  · rintro ⟨_, ⟨⟨a, haD⟩, haW, rfl⟩, rfl⟩
    exact ⟨a, ⟨haD, haW⟩, (he ⟨a, haD⟩).symm⟩

/-- **Corollary 4.6.** The restriction of a continuous proper covariant bijection `f : A → f(A)`
to a proper invariant subset `A' ⊆ A` is proper covariant. -/
theorem IsProperCovariant.restrict (I : CovarianceInputs (L := L) O P F)
    {A A' : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hA' : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A'))
    (hf : MapDefinable (L := L) (P := P) f) (hcov : IsProperCovariant (L := L) O P A f)
    (hinj : InjOn f A) (hcont : ∀ s s', ContinuousOn (fiberMap f s) (fiberDom A f s s'))
    (hA'i : IsProperInvariant O A') (hA'A : A' ⊆ A) :
    IsProperCovariant (L := L) O P A' f := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hunif⟩ := hcov.exists_uniform I
  have hinvR : ∀ s s', IsInvariant O (fun _ : Fin n' => γ) (fiberRan A f s s') := by
    intro s s'
    rcases (fiberDom A f s s').eq_empty_or_nonempty with h | h
    · rw [fiberRan, h, image_empty]
      exact isInvariant_iff.mpr fun _ _ _ => Iff.rfl
    · exact (hunif s s' h).choose_spec.2.2.2
  have hclopen := IntegrationTCVF.Section4.diamond_fibers_clopen I hcov
  have hbdD : ∀ s s', IsBoundedVF O (fiberDom A f s s') := by
    intro s s'
    obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hcov.bounded_dom
    exact (isBoundedVF_iff _).mpr ⟨β, hβ, fun a ha i => hb a ⟨(a, s), ha.1, rfl⟩ i⟩
  have hinjF : ∀ s s', InjOn (fiberMap f s) (fiberDom A f s s') := by
    intro s s' a ha b hb hab
    have := hinj ha.1 hb.1 (Prod.ext hab (ha.2.trans hb.2.symm))
    exact congrArg Prod.fst this
  have hhomeo := fun s s' => exists_homeomorph_fiber I hA hf s s' (hcont s s') (hinjF s s')
    (hclopen s s').1.isClosed (hbdD s s')
  obtain ⟨γ', hγ', hinv'⟩ := hA'i.radius
  have hA'open : ∀ s, IsOpen (vfFiber A' s) := fun s => (hinv' s).isOpen hO.out hc0 hc hγ'
  have hA'closed : ∀ s, IsClosed (vfFiber A' s) := fun s => (hinv' s).isClosed hO.out hc0 hc hγ'
  -- the domains on `A'`
  have hdomA' : ∀ s s', fiberDom A' f s s' = fiberDom A f s s' ∩ vfFiber A' s := by
    intro s s'
    ext a
    exact ⟨fun h => ⟨⟨hA'A h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  -- the ranges on `A'` are open
  have hranA' : ∀ s s', IsOpen (fiberRan A' f s s') := by
    intro s s'
    obtain ⟨e, he⟩ := hhomeo s s'
    rw [fiberRan, hdomA']
    exact isOpen_image_inter_of_homeomorph e he (hclopen s s').2.isOpen (hA'open s)
  -- `f(A')` is proper invariant (Lemma 4.3)
  have hB' : IsProperInvariant O (f '' A') := by
    have hdefB : MixedPred ⊤ₛ (fun v t => (v, t) ∈ f '' A') := by
      have h := ((hA'.comap Sum.inr Sum.inr).and (hf.comap (Sum.elim Sum.inr Sum.inl)
        (Sum.elim Sum.inr Sum.inl))).exists_mixed (I := Fin n') (R := Fin m') (Y := Fin n)
        (Z := Fin m)
      refine h.congr fun v t => ?_
      constructor
      · rintro ⟨a, s, hA'', hfe⟩
        exact ⟨(a, s), hA'', hfe⟩
      · rintro ⟨⟨a, s⟩, hA'', hfe⟩
        exact ⟨a, s, hA'', hfe⟩
    refine (IntegrationTCVF.Section4.isProperInvariant_iff_isClopen I hdefB ?_ ?_).mpr
      fun s' => ⟨?_, ?_⟩
    · obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hcov.bounded_ran
      exact (isBoundedVF_iff _).mpr ⟨β, hβ, fun b ⟨x, ⟨y, hy, hyx⟩, hb'⟩ i =>
        hb b ⟨x, ⟨y, hA'A hy, hyx⟩, hb'⟩ i⟩
    · obtain ⟨β, hβ, hb⟩ := (isDoublyBoundedRV_iff _).mp hcov.doublyBounded_ran
      exact (isDoublyBoundedRV_iff _).mpr ⟨β, hβ, fun t ⟨x, ⟨y, hy, hyx⟩, ht⟩ j =>
        hb t ⟨x, ⟨y, hA'A hy, hyx⟩, ht⟩ j⟩
    · -- closed: the complement in the clopen fiber of `f(A)` is open
      have hfib : vfFiber (f '' A') s' = vfFiber (f '' A) s' \
          ⋃ s, fiberMap f s '' (fiberDom A f s s' ∩ (vfFiber A' s)ᶜ) := by
        ext b
        constructor
        · rintro ⟨⟨a, s⟩, ha', hfa⟩
          refine ⟨⟨(a, s), hA'A ha', hfa⟩, fun hmem => ?_⟩
          obtain ⟨s'', a'', ⟨⟨ha''A, hfa''⟩, ha''⟩, hb⟩ := mem_iUnion.mp hmem |>.imp fun _ h => h
          have heq : f (a'', s'') = f (a, s) := Prod.ext (hb.trans (congrArg Prod.fst hfa).symm)
            (hfa''.trans (congrArg Prod.snd hfa).symm)
          have := hinj ha''A (hA'A ha') heq
          rw [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          exact ha'' ha'
        · rintro ⟨⟨⟨a, s⟩, haA, hfa⟩, hnot⟩
          by_cases ha' : (a, s) ∈ A'
          · exact (⟨(a, s), ha', hfa⟩ : (b, s') ∈ f '' A')
          · refine absurd ?_ hnot
            have hmem : b ∈ fiberMap f s '' (fiberDom A f s s' ∩ (vfFiber A' s)ᶜ) :=
              ⟨a, ⟨⟨haA, congrArg Prod.snd hfa⟩, ha'⟩, congrArg Prod.fst hfa⟩
            exact mem_iUnion.mpr ⟨s, hmem⟩
      rw [hfib]
      refine IsClosed.sdiff ?_ (isOpen_iUnion fun s => ?_)
      · -- the fiber of `f(A)` is `γ`-invariant
        refine IsInvariant.isClosed hO.out hc0 hc hγ ((isInvariant_const_iff hγ).mpr ?_)
        rintro b ⟨⟨a, s⟩, haA, hfa⟩ y hy
        have hb : b ∈ fiberRan A f s s' := ⟨a, ⟨haA, congrArg Prod.snd hfa⟩, congrArg Prod.fst hfa⟩
        obtain ⟨a', ⟨ha'A, hfa'⟩, rfl⟩ := (isInvariant_const_iff hγ).mp (hinvR s s') b hb hy
        exact ⟨(a', s), ha'A, Prod.ext rfl hfa'⟩
      · obtain ⟨e, he⟩ := hhomeo s s'
        exact isOpen_image_inter_of_homeomorph e he
          (hclopen s s').2.isOpen (hA'closed s).isOpen_compl
    · -- open: a union of the open ranges on `A'`
      have hfib : vfFiber (f '' A') s' = ⋃ s, fiberRan A' f s s' := by
        ext b
        constructor
        · rintro ⟨⟨a, s⟩, ha', hfa⟩
          exact mem_iUnion.mpr ⟨s, a, ⟨ha', congrArg Prod.snd hfa⟩, congrArg Prod.fst hfa⟩
        · intro hb
          obtain ⟨s, a, ⟨ha', hfa⟩, rfl⟩ := mem_iUnion.mp hb
          exact ⟨(a, s), ha', Prod.ext rfl hfa⟩
      rw [hfib]
      exact isOpen_iUnion fun s => hranA' s s'
  -- Lemma 4.5 for the bijection `A' → f(A')`
  refine IntegrationTCVF.Section4.isProperCovariant_of_bijective I hA' hf hA'i hB' rfl
    (hinj.mono hA'A)
    (fun s s' => (hcont s s').mono fun a ha => ⟨hA'A ha.1, ha.2⟩) (fun s s' => ?_) hranA'
  rw [hdomA']
  exact (hclopen s s').1.isOpen.inter (hA'open s)

end IntegrationTCVF.Section4
