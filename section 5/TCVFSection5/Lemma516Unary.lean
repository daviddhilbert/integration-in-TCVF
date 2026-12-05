module

public import TCVFSection5.Lemma515
public import Section5.RelativeRVGraphNaming
public import Section5.UniformFiberBijections
public import TCVFSection3.DegreeZeroCategories
public import TCVFSection4.Definability
public import Section4.LexicographicTags
public import Section5.DefinableFiberBounds
public import Mathlib.Data.Finset.Sort
public import TCVFSection5.Lemma516FieldFixed
public import TCVFSection5.DefinableFunctions
public import Section2.CanonicalQuantifierElimination
public import Section2.ElementaryGenerated
public import Section2.RVReduct
public import TCVFSection5.ContractionComparison
public import Section5.NestedGeneratedBases

/-!
# Degree-zero contractions and descent

Compares ordinary and proper unary degree-zero contractions using finite
fiber matching and Lemma 5.15. Also treats the case of no field coordinates
and descends measured blowup witnesses along bases with the same RV sort.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### Degree-zero fibers and the application of Lemma 5.15 -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
attribute [local instance] Preorder.topology

private theorem ordinary_zero_blowup_eq {U V : MuRVObject M₀ S 0} {d : ℕ}
    (h : IsBlowupOfLength d U V) : U = V := by
  cases d with
  | zero => exact h
  | succ d => obtain ⟨_, h, _⟩ := h; exact h.elim

private theorem isp_zero_isomorphic {U V : MuRVObject M₀ S 0} (h : Isp U V) :
    U.Isomorphic V := by
  obtain ⟨U', V', _, _, hU, hV, hi⟩ := h
  rwa [← ordinary_zero_blowup_eq hU, ← ordinary_zero_blowup_eq hV] at hi

namespace ContractionPair

variable {n m l : ℕ} (A : ContractionPair S n m 0) (B : ContractionPair S n l 0)

private theorem mem_fiberComponent_zero_iff (a : Fin n → K) (t : Fin (m + 1) → RV0 O) :
    t ∈ (A.fiberComponent a 0).carrier ↔ (a, t) ∈ A.graphFamily.carrier := by
  change t ∈ (A.fiberLe a).degreeSet 0 ↔ _
  rw [(A.fiberLe a).degreeSet_self_of_ne_zero (fun _ j => j.elim0)]
  rfl

private theorem graphFamily_fst_image : Prod.fst '' A.graphFamily.carrier = Prod.fst '' A.carrier := by
  ext a
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨formGraph A.form p, ⟨p, hp, rfl⟩, rfl⟩

private theorem sharp_zero_mem (p : SortedAssignment Z (MixedVariables n (Fin (m + 1)))) :
    p ∈ A.sharp.carrier ↔ (p .vf, p .rv) ∈ A.graphFamily.carrier := by
  have hcast : Fin.castAdd 0 = (id : Fin n → Fin n) := funext fun _ => Fin.ext rfl
  change ((p .vf ∘ Fin.castAdd 0, p .rv) ∈ A.graphFamily.carrier ∧
    rv O ∘ p .vf ∘ Fin.natAdd n = p .rv ∘ A.graphFamily.select) ↔ _
  rw [hcast, Function.comp_id]
  exact ⟨And.left, fun h => ⟨h, funext fun i => i.elim0⟩⟩

private abbrev FieldVars (n : ℕ) := MixedVariables n Empty
private abbrev Tags (m : ℕ) := RVVariables (Fin (m + 1))

private def familyTags (A : ContractionPair S n m 0) :
    Set (SortedAssignment Z (SumVariables (FieldVars n) (Tags m))) :=
  {x | (x .vf ∘ Sum.inl, x .rv ∘ Sum.inr) ∈ A.graphFamily.carrier}

private theorem familyTags_definable : SortedDefinableOver M₀ S.carrier (familyTags A) := by
  let ρ : ∀ s, MixedVariables n (Fin (m + 1)) s → SumVariables (FieldVars n) (Tags m) s
    | .vf => Sum.inl
    | .rv => Sum.inr
  exact A.graph.pullback_relabel ρ

private abbrev FiberGraphVars (n m l : ℕ) := SumVariables (SumVariables (FieldVars n) (Tags m)) (Tags l)

private def EqualForms : Set (SortedAssignment Z (FiberGraphVars n m l)) :=
  {w | w .rv (.inl (.inr (Fin.last m))) = w .rv (.inr (Fin.last l))}

private theorem equalForms_definable :
    SortedDefinableOver M₀ S.carrier (EqualForms (O := O) (n := n) (m := m) (l := l)) :=
  SortedDefinableOver.coordinate_eq _ _ _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rv_eta {r : ℕ} (t : SortedAssignment Z (Tags r)) : rvTupleAssignment (t .rv) = t := by
  funext s j
  cases s
  · exact j.elim
  · rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem mixed_ext {q : ℕ} {x y : SortedAssignment Z (MixedVariables n (Fin q))}
    (hv : x .vf = y .vf) (hr : x .rv = y .rv) : x = y := by
  funext s
  cases s
  · exact hv
  · exact hr

/-- Isomorphic degree-zero fibers give a field-fixed measured isomorphism over the original base. -/
theorem sharp_isomorphic_of_isp_zero_fibers (I : ContractionComparisonInputs S)
    (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier, Isp (A.fiberComponent a 0) (B.fiberComponent a 0)) :
    A.sharp.Isomorphic B.sharp := by
  classical
  let D : Set (SortedAssignment Z (FieldVars n)) := {p | p .vf ∈ Prod.fst '' A.carrier}
  have hD : SortedDefinableOver M₀ S.carrier D := by
    convert definable_project_mixed (familyTags_definable A) using 1
    ext p
    change (p .vf ∈ Prod.fst '' A.carrier) ↔
      (∃ t : SortedAssignment Z (Tags m), (p .vf, t .rv) ∈ A.graphFamily.carrier)
    rw [← A.graphFamily_fst_image]
    exact ⟨fun ⟨⟨a, t⟩, ht, he⟩ => ⟨rvTupleAssignment t, he ▸ ht⟩,
      fun ⟨t, ht⟩ => ⟨(p .vf, t .rv), ht, rfl⟩⟩
  let Index := {G : Set (SortedAssignment Z (FiberGraphVars n m l)) //
    SortedDefinableOver M₀ S.carrier G}
  let G (i : Index) := i.val ∩ EqualForms
  have candidates (p : SortedAssignment Z (FieldVars n)) (hp : p ∈ D) :
      ∃ i : Index, p ∈ (univ : Set (SortedAssignment Z (FieldVars n))) ∧
        FiberBijectionScheme (familyTags A) (familyTags B) (G i) p := by
    have ep : fieldTupleAssignment (p .vf) = p := fieldAssignment_ext fun _ => rfl
    have hp' : p .vf ∈ Prod.fst '' A.carrier := hp
    obtain ⟨e, he, hform⟩ := MuRVObject.isomorphic_zero_iff.mp
      (isp_zero_isomorphic (fibers _ hp'))
    let U := (A.fiberComponent (p .vf) 0).carrier
    let V := (B.fiberComponent (p .vf) 0).carrier
    have hsource (t : SortedAssignment Z (Tags m)) :
        appendAssignments p t ∈ familyTags A ↔ t .rv ∈ U :=
      (A.mem_fiberComponent_zero_iff (p .vf) (t .rv)).symm
    have htarget (t : SortedAssignment Z (Tags l)) :
        appendAssignments p t ∈ familyTags B ↔ t .rv ∈ V :=
      (B.mem_fiberComponent_zero_iff (p .vf) (t .rv)).symm
    have hdef := ObjectLift.relation_of_rvGraph he
    have ebase : baseAt S (p .vf) = (M₀).termGenerated (namedTuple S p) := by
      unfold baseAt
      rw [ep]
    let R₀ (u : SortedAssignment Z (Tags m)) (v : SortedAssignment Z (Tags l)) :=
      ∃ x : U, x.val = u .rv ∧ (e x).val = v .rv
    have hdef' : DefinableRelation M₀ ((M₀).termGenerated (namedTuple S p)).carrier R₀ :=
      Eq.mp (congrArg (fun T : SortedSubstructure M₀ => DefinableRelation M₀ T.carrier R₀) ebase) hdef
    obtain ⟨W, hW, hmatch⟩ := definable_relation_fiber_as_scheme p R₀ hdef'
    refine ⟨⟨W, hW⟩, mem_univ _, ?_⟩
    have matchForms (u : SortedAssignment Z (Tags m)) (v : SortedAssignment Z (Tags l)) :
        appendAssignments (appendAssignments p u) v ∈ G ⟨W, hW⟩ ↔
          ∃ x : U, x.val = u .rv ∧ (e x).val = v .rv := by
      change (_ ∧ u .rv (Fin.last m) = v .rv (Fin.last l)) ↔ _
      rw [hmatch]
      refine ⟨And.left, ?_⟩
      rintro ⟨x, hx, hy⟩
      refine ⟨⟨x, hx, hy⟩, ?_⟩
      rw [← hx, ← hy]
      exact hform x
    unfold FiberBijectionScheme
    simp only [hsource, htarget, matchForms]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      exact ⟨fun hu => ⟨rvTupleAssignment (e ⟨_, hu⟩).val, ⟨_, hu⟩, rfl, rfl⟩,
        fun ⟨_, x, hx, _⟩ => hx ▸ x.property⟩
    · intro v
      refine ⟨fun hv => ?_, fun ⟨_, x, _, hx⟩ => hx ▸ (e x).property⟩
      let x := e.symm ⟨v .rv, hv⟩
      exact ⟨rvTupleAssignment x.val, x, rfl, congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro u v w ⟨x, hx, hv⟩ ⟨y, hy, hw⟩
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      rw [← rv_eta v, ← rv_eta w, ← hv, ← hw, hxy]
    · rintro v u w ⟨x, hu, hx⟩ ⟨y, hw, hy⟩
      have hxy : x = y := e.injective (Subtype.ext (hx.trans hy.symm))
      rw [← rv_eta u, ← rv_eta w, ← hu, ← hw, hxy]
  obtain ⟨_, G', _, hG', hvalid⟩ := uniform_fiber_bijection_schemes (I.lift.satVF n) D
    (familyTags A) (fun _ : Index => familyTags B) G (fun _ => univ) hD
    (familyTags_definable A) (fun _ => familyTags_definable B)
    (fun i => i.property.inter equalForms_definable)
    (fun _ => ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => mem_univ _⟩⟩) candidates
  have complete (p : SortedAssignment Z (FieldVars n)) (hp : p ∈ D) :
      FiberBijectionScheme (familyTags A) (familyTags B) G' p := by
    obtain ⟨hv, i, hi, hB_eq, _⟩ := hvalid p hp
    simpa only [FiberBijectionScheme, hB_eq] using hv
  let R (x : SortedAssignment Z (MixedVariables n (Fin (m + 1))))
      (y : SortedAssignment Z (MixedVariables n (Fin (l + 1)))) : Prop :=
    y .vf = x .vf ∧ appendAssignments (appendAssignments (fieldTupleAssignment (x .vf))
      (rvTupleAssignment (x .rv))) (rvTupleAssignment (y .rv)) ∈ G'
  have hR : DefinableRelation M₀ S.carrier R := by
    let vars := SumVariables (MixedVariables n (Fin (m + 1))) (MixedVariables n (Fin (l + 1)))
    let relabel (s : TCsort) : FiberGraphVars n m l s → vars s := match s with
      | .vf => Sum.elim (Sum.elim Sum.inl PEmpty.elim) PEmpty.elim
      | .rv => Sum.elim (Sum.elim Empty.elim Sum.inl) Sum.inr
    have hg := hG'.pullback_relabel relabel
    have he := SortedDefinableOver.iInter (fun i : Fin n =>
      SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := vars) .vf (.inr i) (.inl i))
    unfold DefinableRelation
    convert he.inter hg using 1
    ext p
    have hr : (fun s => p s ∘ relabel s) = appendAssignments
        (appendAssignments (fieldTupleAssignment (p .vf ∘ Sum.inl)) (rvTupleAssignment (p .rv ∘ Sum.inl)))
        (rvTupleAssignment (p .rv ∘ Sum.inr)) := by
      funext s j
      cases s <;> rcases j with (j | j) | j <;> first | rfl | exact j.elim
    change R (fun s => p s ∘ Sum.inl) (fun s => p s ∘ Sum.inr) ↔
      p ∈ (⋂ i : Fin n, {q : SortedAssignment Z vars | q .vf (.inr i) = q .vf (.inl i)}) ∧ _
    simp only [R, mem_iInter, mem_ofPred_eq, hr]
    exact and_congr ⟨fun h => congrFun h, fun h => funext h⟩ Iff.rfl
  have pA (x : A.sharp.carrier) : fieldTupleAssignment (x.val .vf) ∈ D := by
    change x.val .vf ∈ Prod.fst '' A.carrier
    rw [← A.graphFamily_fst_image]
    exact ⟨(x.val .vf, x.val .rv), (A.sharp_zero_mem x.val).mp x.property, rfl⟩
  have pB (y : B.sharp.carrier) : fieldTupleAssignment (y.val .vf) ∈ D := by
    change y.val .vf ∈ Prod.fst '' A.carrier
    rw [projection, ← B.graphFamily_fst_image]
    exact ⟨(y.val .vf, y.val .rv), (B.sharp_zero_mem y.val).mp y.property, rfl⟩
  have total (x : A.sharp.carrier) : ∃ y : B.sharp.carrier, R x.val y.val := by
    let p := fieldTupleAssignment (x.val .vf)
    let u := rvTupleAssignment (x.val .rv)
    have valid := complete p (pA x)
    obtain ⟨v, hv⟩ := (valid.1 u).mp ((A.sharp_zero_mem x.val).mp x.property)
    let y := mixedPoint (x.val .vf) (v .rv)
    refine ⟨⟨y, (B.sharp_zero_mem y).mpr ((valid.2.1 v).mpr ⟨u, hv⟩)⟩, rfl, ?_⟩
    change appendAssignments (appendAssignments p u) (rvTupleAssignment (v .rv)) ∈ G'
    rwa [rv_eta]
  have onto (y : B.sharp.carrier) : ∃ x : A.sharp.carrier, R x.val y.val := by
    let p := fieldTupleAssignment (y.val .vf)
    let v := rvTupleAssignment (y.val .rv)
    have valid := complete p (pB y)
    obtain ⟨u, hu⟩ := (valid.2.1 v).mp ((B.sharp_zero_mem y.val).mp y.property)
    let x := mixedPoint (y.val .vf) (u .rv)
    refine ⟨⟨x, (A.sharp_zero_mem x).mpr ((valid.1 u).mpr ⟨v, hu⟩)⟩, rfl, ?_⟩
    change appendAssignments (appendAssignments p (rvTupleAssignment (u .rv))) v ∈ G'
    rwa [rv_eta]
  have functional {x : A.sharp.carrier} {y z : B.sharp.carrier}
      (hxy : R x.val y.val) (hxz : R x.val z.val) : y = z := by
    apply Subtype.ext
    exact mixed_ext (hxy.1.trans hxz.1.symm)
      (congrFun ((complete _ (pA x)).2.2.1 _ _ _ hxy.2 hxz.2) .rv)
  have injective {x z : A.sharp.carrier} {y : B.sharp.carrier}
      (hxy : R x.val y.val) (hzy : R z.val y.val) : x = z := by
    apply Subtype.ext
    have hv := hxy.1.symm.trans hzy.1
    have hz := hzy.2
    rw [← hv] at hz
    exact mixed_ext hv (congrFun ((complete _ (pA x)).2.2.2 _ _ _ hxy.2 hz) .rv)
  let e : A.sharp.carrier ≃ B.sharp.carrier := Equiv.ofBijective (fun x => (total x).choose) (by
    constructor
    · intro x z hz
      change (total x).choose = (total z).choose at hz
      have hz' := (total z).choose_spec
      rw [← hz] at hz'
      exact injective (total x).choose_spec hz'
    · intro y
      obtain ⟨x, hxy⟩ := onto y
      exact ⟨x, functional (total x).choose_spec hxy⟩)
  have he (x : A.sharp.carrier) : R x.val (e x).val := (total x).choose_spec
  have hgraph : DefinableRelation M₀ S.carrier
      (fun x y => ∃ hx : x ∈ A.sharp.carrier, (e ⟨x, hx⟩).val = y) := by
    refine (hR.inter_left A.sharp.definable).congr ?_
    intro x y
    constructor
    · rintro ⟨hr, hx⟩
      have hy : y ∈ B.sharp.carrier := by
        have hv := ((complete _ (pA ⟨x, hx⟩)).2.1 (rvTupleAssignment (y .rv))).mpr ⟨_, hr.2⟩
        exact (B.sharp_zero_mem y).mpr (hr.1.symm ▸ hv)
      exact ⟨hx, congrArg Subtype.val (functional (he ⟨x, hx⟩) (y := e ⟨x, hx⟩) (z := ⟨y, hy⟩) hr)⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨he ⟨x, hx⟩, hx⟩
  have hform (x : A.sharp.carrier) : A.sharp.form x = B.sharp.form (e x) := by
    obtain ⟨_, i, _, _, hm⟩ := hvalid _ (pA x)
    exact ((hm _ _).mp (he x).2).2
  exact ⟨MuVFObject.Hom.of_fieldFixed I.vf
    (EssentialBijection.ofEquiv A.sharp.definable B.sharp.definable e hgraph)
    (fun x => (he x).1) hform⟩

/-- The unary comparison when the head start is empty. -/
theorem lemma_5_16_unary_zero (I : ContractionComparisonInputs S)
    (A : ContractionPair S 1 m 0) (B : ContractionPair S 1 l 0)
    (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier, Isp (A.fiberComponent a 0) (B.fiberComponent a 0))
    {σ τ : Equiv.Perm (Fin 1)} (C : StandardContraction .pseudo A.graphFamily σ)
    (D : StandardContraction .pseudo B.graphFamily τ) : Isp (A.measured C) (B.measured D) :=
  lemma_5_15 I A B ((muVFLevels O L P S).lpcls_eq_of_iso
    (A.sharp_isomorphic_of_isp_zero_fibers B I projection fibers)) C D

end ContractionPair

end

/-! ### Canonical matching of finite fibers with a recorded form coordinate -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local instance lemma516FiniteMatchingRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem fiberCardBound_iff_ncard_le {W : TCsort → Type} {r : ℕ}
    {D : Set (SortedAssignment Z (SumVariables W (RVVariables (Fin r))))}
    (p : SortedAssignment Z W) (b : ℕ)
    (hfin : {t : Fin r → RV0 O | appendAssignments p (rvTupleAssignment t) ∈ D}.Finite) :
    FiberCardBound D b p ↔ {t : Fin r → RV0 O | appendAssignments p (rvTupleAssignment t) ∈ D}.ncard ≤ b := by
  classical
  let T := {t : Fin r → RV0 O | appendAssignments p (rvTupleAssignment t) ∈ D}
  let : Fintype T := hfin.fintype
  have eta (v : SortedAssignment Z (RVVariables (Fin r))) : rvTupleAssignment (v .rv) = v := by
    funext s i
    cases s with
    | vf => exact i.elim
    | rv => rfl
  change FiberCardBound D b p ↔ T.ncard ≤ b
  rw [← Set.fintypeCard_eq_ncard]
  constructor
  · intro h
    by_contra! hlt
    let e := (Fintype.equivFin T).symm
    let f (i : Fin (b + 1)) := e (Fin.castLE (Nat.succ_le_of_lt hlt) i)
    apply h (fun i => rvTupleAssignment (f i).val) (fun i => (f i).property)
    intro i j hij
    exact (Fin.castLE_injective _) (e.injective (Subtype.ext (congrFun hij .rv)))
  · intro h f hf hi
    let g (i : Fin (b + 1)) : T := ⟨f i .rv, by
      change appendAssignments p (rvTupleAssignment (f i .rv)) ∈ D
      rw [eta]
      exact hf i⟩
    have hg : Function.Injective g := by
      intro i j he
      apply hi
      have h : f i .rv = f j .rv := congrArg Subtype.val he
      rw [← eta (f i), ← eta (f j), h]
    have hcard := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin] at hcard
    omega

private theorem mixedPred_fiber_ncard_le {I J : Type} [Finite I] [Finite J] {r : ℕ}
    {Q : (I → K) → (J ⊕ Fin r → RV0 O) → Prop} (hQ : MixedPred S Q)
    (fin : ∀ a t, {u | Q a (Sum.elim t u)}.Finite) (b : ℕ) :
    MixedPred S (fun a t => {u | Q a (Sum.elim t u)}.ncard ≤ b) := by
  let W := VRVars I J
  let ρ : ∀ s, VRVars I (J ⊕ Fin r) s → SumVariables W (RVVariables (Fin r)) s
    | .vf => Sum.inl
    | .rv => id
  let D : Set (SortedAssignment Z (SumVariables W (RVVariables (Fin r)))) :=
    {w | Q (w .vf ∘ Sum.inl) (w .rv)}
  have hD : SortedDefinableOver M₀ S.carrier D := hQ.pullback_relabel ρ
  obtain ⟨φ, hφ⟩ := fiberCardBound_definable hD b
  exact ⟨φ, fun p => (fiberCardBound_iff_ncard_le p b (fin (p .vf) (p .rv))).symm.trans (hφ p)⟩

private theorem finiteFiber_ncard_bound {n r : ℕ}
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (MixedVariables n Empty))
      (BaseAssignments S.carrier (MixedVariables n Empty)))
    {Q : (Fin n → K) → (Fin r → RV0 O) → Prop}
    (hQ : MixedPred S Q) (fin : ∀ a, {t | Q a t}.Finite) :
    ∃ b, ∀ a, {t | Q a t}.ncard ≤ b := by
  let W := MixedVariables n Empty
  let ρ : ∀ s, VRVars (Fin n) (Fin r) s → SumVariables W (RVVariables (Fin r)) s
    | .vf => Sum.inl
    | .rv => Sum.inr
  let D : Set (SortedAssignment Z (SumVariables W (RVVariables (Fin r)))) :=
    {w | Q (w .vf ∘ Sum.inl) (w .rv ∘ Sum.inr)}
  have hD : SortedDefinableOver M₀ S.carrier D := hQ.pullback_relabel ρ
  have hfin (p : SortedAssignment Z W) :
      {v : SortedAssignment Z (RVVariables (Fin r)) | appendAssignments p v ∈ D}.Finite := by
    change ((fun v : SortedAssignment Z (RVVariables (Fin r)) => v .rv) ⁻¹' {t | Q (p .vf) t}).Finite
    apply (fin (p .vf)).preimage
    intro a _ b _ he
    funext s i
    cases s with
    | vf => exact i.elim
    | rv => exact congrFun he i
  have hall : SortedDefinableOver M₀ S.carrier (univ : Set (SortedAssignment Z W)) :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => mem_univ _⟩⟩
  obtain ⟨b, hb⟩ := uniform_finite_fiber_bound sat univ hall D hD
    (fun p _ => hfin p)
  exact ⟨b, fun a => (fiberCardBound_iff_ncard_le (fieldTupleAssignment a) b (fin a)).mp
    (hb (fieldTupleAssignment a) (mem_univ _))⟩

private theorem existsUnique_eq_ncard_below {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    {U : Set X} {V : Set Y} (hU : U.Finite) (hV : V.Finite) (hc : U.ncard = V.ncard)
    {x : X} (hx : x ∈ U) :
    ∃! y, y ∈ V ∧ {z ∈ U | z < x}.ncard = {z ∈ V | z < y}.ncard := by
  classical
  let := hU.fintype
  let := hV.fintype
  have hc' : Fintype.card V = Fintype.card U := by simpa using hc.symm
  let e := (Fintype.orderIsoFinOfCardEq U rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq V hc')
  let x' : U := ⟨x, hx⟩
  let y := (e x').val
  have hrank : {z ∈ U | z < x}.ncard = {z ∈ V | z < y}.ncard := by
    apply Set.ncard_congr'
    exact
      { toFun := fun z => ⟨(e ⟨z.val, z.property.1⟩).val,
          (e ⟨z.val, z.property.1⟩).property, e.strictMono (show (⟨z.val, z.property.1⟩ : U) < x' from z.property.2)⟩
        invFun := fun z => ⟨(e.symm ⟨z.val, z.property.1⟩).val,
          (e.symm ⟨z.val, z.property.1⟩).property, e.symm.strictMono (show (⟨z.val, z.property.1⟩ : V) < e x' from z.property.2) |>.trans_le
            (by rw [e.symm_apply_apply])⟩
        left_inv := by
          intro z
          apply Subtype.ext
          exact congrArg (fun t : U => t.val) (e.symm_apply_apply ⟨z.val, z.property.1⟩)
        right_inv := by
          intro z
          apply Subtype.ext
          exact congrArg (fun t : V => t.val) (e.apply_symm_apply ⟨z.val, z.property.1⟩) }
  refine ⟨y, ⟨(e x').property, hrank⟩, fun w hw => ?_⟩
  have strict (v w : Y) (hv : v ∈ V) (hvw : v < w) :
      {z ∈ V | z < v}.ncard < {z ∈ V | z < w}.ncard :=
    Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.mpr
      ⟨fun _ hz => ⟨hz.1, hz.2.trans hvw⟩, fun h => lt_irrefl v ((h ⟨hv, hvw⟩).2)⟩)
      (hV.subset fun _ hz => hz.1)
  rcases lt_trichotomy w y with h | h | h
  · exact False.elim ((strict w y hw.1 h).ne (hw.2.symm.trans hrank))
  · exact h
  · exact False.elim ((strict y w (e x').property h).ne (hrank.symm.trans hw.2))

private theorem existsUnique_eq_lex_rank {r q : ℕ}
    {U : Set (Fin r → RV0 O)} {V : Set (Fin q → RV0 O)}
    (hU : U.Finite) (hV : V.Finite) (hc : U.ncard = V.ncard)
    {x : Fin r → RV0 O} (hx : x ∈ U) :
    ∃! y, y ∈ V ∧ {z ∈ U | toLex z < toLex x}.ncard =
      {z ∈ V | toLex z < toLex y}.ncard := by
  let Lu := (ofLex : Lex (Fin r → RV0 O) → Fin r → RV0 O) ⁻¹' U
  let Lv := (ofLex : Lex (Fin q → RV0 O) → Fin q → RV0 O) ⁻¹' V
  have hLu := hU.preimage (f := ofLex) ofLex.injective.injOn
  have hLv := hV.preimage (f := ofLex) ofLex.injective.injOn
  have hnc {d : ℕ} (T : Set (Fin d → RV0 O)) :
      ((ofLex : Lex (Fin d → RV0 O) → Fin d → RV0 O) ⁻¹' T).ncard = T.ncard :=
    Set.ncard_preimage_of_injective_subset_range ofLex.injective
      (by rw [ofLex.surjective.range_eq]; exact subset_univ _)
  have he : Lu.ncard = Lv.ncard := (hnc U).trans (hc.trans (hnc V).symm)
  obtain ⟨y, hy, hu⟩ := existsUnique_eq_ncard_below hLu hLv he (x := toLex x) hx
  refine ⟨ofLex y, ⟨hy.1, ?_⟩, fun w hw => ?_⟩
  · exact (hnc {z ∈ U | toLex z < toLex x}).symm.trans
      (hy.2.trans (hnc {z ∈ V | toLex z < toLex (ofLex y)}))
  · have eq := hu (toLex w) ⟨hw.1, (hnc _).trans (hw.2.trans (hnc _).symm)⟩
    exact congrArg ofLex eq

/-- Match finite fibers in lexicographic order within each fixed value of the form coordinate. -/
theorem exists_orderedFiniteFiberMatching {n m l : ℕ}
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (MixedVariables n Empty))
      (BaseAssignments S.carrier (MixedVariables n Empty)))
    {A : (Fin n → K) → (Fin m → RV0 O) → Prop} {B : (Fin n → K) → (Fin l → RV0 O) → Prop}
    (hA : MixedPred S A) (hB : MixedPred S B) (i : Fin m) (j : Fin l)
    (finA : ∀ a, {u | A a u}.Finite) (finB : ∀ a, {v | B a v}.Finite)
    (hcard : ∀ a w, {u | A a u ∧ u i = w}.ncard = {v | B a v ∧ v j = w}.ncard) :
    ∃ R : (Fin n → K) → (Fin m → RV0 O) → (Fin l → RV0 O) → Prop,
      MixedPred S (fun a t => R a (t ∘ Sum.inl) (t ∘ Sum.inr)) ∧
      (∀ a u v, R a u v → A a u ∧ B a v ∧ u i = v j) ∧
      (∀ a u, A a u → ∃! v, R a u v) ∧ (∀ a v, B a v → ∃! u, R a u v) ∧
      ∀ a b, (∀ u, A a u ↔ A b u) → (∀ v, B a v ↔ B b v) → ∀ u v, R a u v ↔ R b u v := by
  let U a w := {u | A a u ∧ u i = w}
  let V a w := {v | B a v ∧ v j = w}
  let rank {r : ℕ} (T : Set (Fin r → RV0 O)) (t : Fin r → RV0 O) :=
    {z ∈ T | toLex z < toLex t}.ncard
  let R a u v := A a u ∧ B a v ∧ u i = v j ∧ rank (U a (u i)) u = rank (V a (v j)) v
  have hU a w : (U a w).Finite := (finA a).subset fun _ h => h.1
  have hV a w : (V a w).Finite := (finB a).subset fun _ h => h.1
  have hlt {r : ℕ} := canonical_lex_definable (J := L) O hO.out P S (n := r)
  have lef (b : ℕ) : MixedPred S (fun a u => rank (U a (u i)) u ≤ b) := by
    let Q (a : Fin n → K) (t : Fin m ⊕ Fin m → RV0 O) :=
      (A a (t ∘ Sum.inr) ∧ t (.inr i) = t (.inl i)) ∧
        toLex (t ∘ Sum.inr) < toLex (t ∘ Sum.inl)
    have hd : MixedPred S Q := ((hA.comap id Sum.inr).and
      (MixedPred.eq_rv (I := Fin n) (R := Fin m ⊕ Fin m) (.inr i) (.inl i))).and
        (mixedPred_of_isRVSet (I := Fin n) (hlt (r := m)) id)
    exact mixedPred_fiber_ncard_le hd (fun a _ => (finA a).subset fun _ h => h.1.1) b
  have rig (b : ℕ) : MixedPred S (fun a v => rank (V a (v j)) v ≤ b) := by
    let Q (a : Fin n → K) (t : Fin l ⊕ Fin l → RV0 O) :=
      (B a (t ∘ Sum.inr) ∧ t (.inr j) = t (.inl j)) ∧
        toLex (t ∘ Sum.inr) < toLex (t ∘ Sum.inl)
    have hd : MixedPred S Q := ((hB.comap id Sum.inr).and
      (MixedPred.eq_rv (I := Fin n) (R := Fin l ⊕ Fin l) (.inr j) (.inl j))).and
        (mixedPred_of_isRVSet (I := Fin n) (hlt (r := l)) id)
    exact mixedPred_fiber_ncard_le hd (fun a _ => (finB a).subset fun _ h => h.1.1) b
  obtain ⟨b, hb⟩ := finiteFiber_ncard_bound sat hA finA
  have hRank a u : rank (U a (u i)) u ≤ b :=
    (Set.ncard_le_ncard (fun _ h => h.1.1) (finA a)).trans (hb a)
  have hr : MixedPred S (fun a (t : Fin m ⊕ Fin l → RV0 O) =>
      rank (U a ((t ∘ Sum.inl) i)) (t ∘ Sum.inl) =
        rank (V a ((t ∘ Sum.inr) j)) (t ∘ Sum.inr)) := by
    refine (MixedPred.iInter fun d : Fin (b + 1) =>
      (((lef d).comap id Sum.inl).imp ((rig d).comap id Sum.inr)).and
        (((rig d).comap id Sum.inr).imp ((lef d).comap id Sum.inl))).congr fun a t => ?_
    let r := rank (U a ((t ∘ Sum.inl) i)) (t ∘ Sum.inl)
    let s := rank (V a ((t ∘ Sum.inr) j)) (t ∘ Sum.inr)
    change (∀ d : Fin (b + 1), (r ≤ d.val → s ≤ d.val) ∧ (s ≤ d.val → r ≤ d.val)) ↔ r = s
    constructor
    · intro h
      have hleft : r ≤ b := hRank a (t ∘ Sum.inl)
      have hright : s ≤ r := (h ⟨r, by omega⟩).1 le_rfl
      exact le_antisymm ((h ⟨s, by omega⟩).2 le_rfl) hright
    · intro h d
      rw [h]
      exact ⟨id, id⟩
  have heq : MixedPred S (fun (_ : Fin n → K) (t : Fin m ⊕ Fin l → RV0 O) =>
      (t ∘ Sum.inl) i = (t ∘ Sum.inr) j) :=
    MixedPred.eq_rv (I := Fin n) (R := Fin m ⊕ Fin l) (.inl i) (.inr j)
  refine ⟨R, (hA.comap id Sum.inl).and ((hB.comap id Sum.inr).and
    (heq.and hr)), fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_, ?_, ?_⟩
  · intro a u hu
    obtain ⟨v, hv, uniq⟩ := existsUnique_eq_lex_rank (hU a (u i)) (hV a (u i))
      (hcard a (u i)) (x := u) ⟨hu, rfl⟩
    refine ⟨v, ⟨hu, hv.1.1, hv.1.2.symm, ?_⟩, fun w hw => ?_⟩
    · rw [hv.1.2]
      exact hv.2
    · apply uniq w
      refine ⟨⟨hw.2.1, hw.2.2.1.symm⟩, ?_⟩
      exact hw.2.2.1 ▸ hw.2.2.2
  · intro a v hv
    obtain ⟨u, hu, uniq⟩ := existsUnique_eq_lex_rank (hV a (v j)) (hU a (v j))
      (hcard a (v j)).symm (x := v) ⟨hv, rfl⟩
    refine ⟨u, ⟨hu.1.1, hv, hu.1.2, ?_⟩, fun w hw => ?_⟩
    · rw [hu.1.2]
      exact hu.2.symm
    · apply uniq w
      refine ⟨⟨hw.1, hw.2.2.1⟩, ?_⟩
      exact hw.2.2.1.symm ▸ hw.2.2.2.symm
  · intro a b ha hb u v
    have eU (w) : U a w = U b w := Set.ext fun x => and_congr_left' (ha x)
    have eV (w) : V a w = V b w := Set.ext fun x => and_congr_left' (hb x)
    exact and_congr (ha u) (and_congr (hb v) (and_congr Iff.rfl (by rw [eU, eV])))

end

/-! ### Proper degree-zero fibers and the application of Lemma 5.15 -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
attribute [local instance] Preorder.topology

namespace ContractionPair

variable {m l : ℕ} (A : ContractionPair S 1 m 0) (B : ContractionPair S 1 l 0)

private theorem fromSorted_sharp_zero (A : ContractionPair S 1 m 0) :
    fromSorted A.sharp.carrier = A.graphFamily.carrier := by
  ext x
  exact A.sharp_zero_mem (mixedPoint x.1 x.2)

/-- A matching depending only on the two formed fibers is proper over a proper invariant base. -/
theorem compareUnaryProper_of_matching (I : ContractionComparisonInputs S)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    {σ : Equiv.Perm (Fin 1)}
    (C : StandardContraction .proper A.graphFamily σ) (D : StandardContraction .proper B.graphFamily σ)
    (R : (Fin 1 → K) → (Fin (m + 1) → RV0 O) → (Fin (l + 1) → RV0 O) → Prop)
    (hR : MixedPred S (fun a t => R a (t ∘ Sum.inl) (t ∘ Sum.inr)))
    (hmem : ∀ a u v, R a u v → (a, u) ∈ A.graphFamily.carrier ∧ (a, v) ∈ B.graphFamily.carrier)
    (hSource : ∀ a u, (a, u) ∈ A.graphFamily.carrier → ∃! v, R a u v)
    (hTarget : ∀ a v, (a, v) ∈ B.graphFamily.carrier → ∃! u, R a u v)
    (hWeight : ∀ a u v, R a u v → u (Fin.last m) = v (Fin.last l))
    (hExt : ∀ a b, (∀ u, (a, u) ∈ A.graphFamily.carrier ↔ (b, u) ∈ A.graphFamily.carrier) →
      (∀ v, (a, v) ∈ B.graphFamily.carrier ↔ (b, v) ∈ B.graphFamily.carrier) →
      ∀ u v, R a u v ↔ R b u v) : IspDb (A.measuredDb C) (B.measuredDb D) := by
  classical
  let g (x : (Fin 1 → K) × (Fin (m + 1) → RV0 O)) : Fin (l + 1) → RV0 O :=
    if h : x ∈ A.graphFamily.carrier then (hSource x.1 x.2 h).choose else 0
  have hg x (hx : x ∈ A.graphFamily.carrier) : R x.1 x.2 (g x) := by
    rcases x with ⟨a, u⟩
    have eq : g (a, u) = (hSource a u hx).choose := dite_eq_left hx
    exact Eq.mpr (congrArg (R a u) eq) (hSource a u hx).choose_spec.1
  have hg' a u v : R a u v ↔ (a, u) ∈ A.graphFamily.carrier ∧ g (a, u) = v := by
    constructor
    · intro h
      have hu := (hmem a u v h).1
      exact ⟨hu, by simpa only [g, dite_eq_left hu] using ((hSource a u hu).choose_spec.2 v h).symm⟩
    · rintro ⟨hu, rfl⟩
      exact hg _ hu
  obtain ⟨α, hα, hAi⟩ := (C.properDomain rfl).radius
  obtain ⟨β, hβ, hBi⟩ := (D.properDomain rfl).radius
  have hγ := (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne'
  refine A.compareUnaryProper_of_fieldFixed B I hA hB C D g ?_ ?_ ?_ hγ ?_
  · rw [A.fromSorted_sharp_zero]
    let r : Fin 1 → Fin 1 ⊕ Fin 1 := Sum.inl
    have hv := MixedPred.iInter (fun i : Fin 1 => MixedPred.eq_vf
      (S := S) (R := Fin (m + 1) ⊕ Fin (l + 1)) (Sum.inl i) (Sum.inr i))
    refine (hv.and (hR.comap r id)).congr fun a t => ?_
    change ((∀ i, a (Sum.inl i) = a (Sum.inr i)) ∧
      R (a ∘ Sum.inl) (t ∘ Sum.inl) (t ∘ Sum.inr)) ↔ _
    rw [hg']
    simp only [GraphOn, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, hs, hr⟩
      exact ⟨hs, funext hv, hr⟩
    · rintro ⟨hs, hv, hr⟩
      exact ⟨congrFun hv, hs, hr⟩
  · apply Eq.mpr (congrArg₂ (fun X Y => BijOn (fun x => (x.1, g x)) X Y)
      A.fromSorted_sharp_zero B.fromSorted_sharp_zero)
    refine ⟨fun x hx => (hmem _ _ _ (hg x hx)).2, ?_, ?_⟩
    · rintro ⟨a, u⟩ hu ⟨b, v⟩ hv eq
      obtain ⟨rfl, h⟩ := Prod.mk.inj eq
      have hr : R a u (g (a, v)) := Eq.mp (congrArg (R a u) h) (hg (a, u) hu)
      obtain ⟨w, _, hw⟩ := hTarget a (g (a, v)) (hmem _ _ _ (hg (a, v) hv)).2
      exact Prod.ext rfl ((hw _ hr).trans (hw _ (hg (a, v) hv)).symm)
    · rintro ⟨a, v⟩ hv
      obtain ⟨u, hu, _⟩ := hTarget a v hv
      exact ⟨(a, u), (hmem _ _ _ hu).1, Prod.ext rfl ((hg' a u v).mp hu).2⟩
  · intro x hx
    have hx' : x ∈ A.graphFamily.carrier := A.fromSorted_sharp_zero ▸ hx
    have hy : (x.1, g x) ∈ fromSorted B.sharp.carrier := by
      rw [B.fromSorted_sharp_zero]
      exact (hmem _ _ _ (hg x hx')).2
    exact (MuVFObject.formExt_of_mem A.sharp (v := x.1) (t := x.2) hx).trans
      ((hWeight _ _ _ (hg x hx')).trans
        (MuVFObject.formExt_of_mem B.sharp (v := x.1) (t := g x) hy).symm)
  · intro u v
    rw [A.fromSorted_sharp_zero]
    refine isInvariant_iff.mpr fun a b hab => (hg' a u v).symm.trans ((hExt a b ?_ ?_ u v).trans (hg' b u v))
    · intro s
      exact isInvariant_iff.mp (hAi s) a b fun i => (hab i).mono (min_le_left _ _)
    · intro t
      exact isInvariant_iff.mp (hBi t) a b fun i => (hab i).mono (min_le_right _ _)

private theorem db_zero_blowup_eq {U V : {X : MuRVObject M₀ S 0 // X.IsDoublyBounded}} {d : ℕ}
    (h : IsDbBlowupOfLength d U V) : U = V := by
  cases d with
  | zero => exact h
  | succ d => obtain ⟨_, h, _⟩ := h; exact h.elim

private theorem ispDb_zero_isomorphic {U V : {X : MuRVObject M₀ S 0 // X.IsDoublyBounded}}
    (h : IspDb U V) : U.1.Isomorphic V.1 := by
  obtain ⟨U', V', _, _, hU, hV, hi⟩ := h
  rwa [← db_zero_blowup_eq hU, ← db_zero_blowup_eq hV] at hi

private theorem fiberGraph_weight_card
    (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier,
      IspDb ⟨A.fiberComponent a 0, A.proper_fiberComponent_doublyBounded a hA 0⟩
        ⟨B.fiberComponent a 0, B.proper_fiberComponent_doublyBounded a hB 0⟩)
    (a : Fin 1 → K) (w : RV0 O) :
    {u | (a, u) ∈ A.graphFamily.carrier ∧ u (Fin.last m) = w}.ncard =
      {v | (a, v) ∈ B.graphFamily.carrier ∧ v (Fin.last l) = w}.ncard := by
  by_cases ha : a ∈ Prod.fst '' A.carrier
  · obtain ⟨e, _, hWeight⟩ := MuRVObject.isomorphic_zero_iff.mp (ispDb_zero_isomorphic (fibers a ha))
    apply Set.ncard_congr'
    let makeU (u : {u | (a, u) ∈ A.graphFamily.carrier ∧ u (Fin.last m) = w}) :
        (A.fiberComponent a 0).carrier := ⟨u.val, (A.mem_fiberComponent_zero_iff a _).mpr u.property.1⟩
    let makeV (v : {v | (a, v) ∈ B.graphFamily.carrier ∧ v (Fin.last l) = w}) :
        (B.fiberComponent a 0).carrier := ⟨v.val, (B.mem_fiberComponent_zero_iff a _).mpr v.property.1⟩
    refine ⟨fun u => ⟨(e (makeU u)).val, ?_, ?_⟩,
      fun v => ⟨(e.symm (makeV v)).val, ?_, ?_⟩, ?_, ?_⟩
    · exact (B.mem_fiberComponent_zero_iff a _).mp (e (makeU _)).property
    · exact (hWeight (makeU u)).symm.trans u.property.2
    · exact (A.mem_fiberComponent_zero_iff a _).mp (e.symm (makeV _)).property
    · change (A.fiberComponent a 0).form (e.symm (makeV v)) = w
      rw [hWeight, e.apply_symm_apply]
      exact v.property.2
    · intro u
      apply Subtype.ext
      change (e.symm (e (makeU u))).val = u.val
      rw [e.symm_apply_apply]
    · intro v
      apply Subtype.ext
      change (e (e.symm (makeV v))).val = v.val
      rw [e.apply_symm_apply]
  · have emptyA : {u | (a, u) ∈ A.graphFamily.carrier ∧ u (Fin.last m) = w} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun u hu => ha ?_
      rw [← A.graphFamily_fst_image]
      exact ⟨(a, u), hu.1, rfl⟩
    have emptyB : {v | (a, v) ∈ B.graphFamily.carrier ∧ v (Fin.last l) = w} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun v hv => ha ?_
      rw [projection, ← B.graphFamily_fst_image]
      exact ⟨(a, v), hv.1, rfl⟩
    rw [emptyA, emptyB, ncard_empty, ncard_empty]

private theorem finite_graphFiber (A : ContractionPair S 1 m 0) (a : Fin 1 → K) :
    {t | (a, t) ∈ A.graphFamily.carrier}.Finite := by
  refine (A.graphFamily.finiteFibers a (fun i => i.elim0)).subset fun t ht => ⟨ht, ?_⟩
  exact funext fun i => i.elim0

/-- The proper unary comparison when the head start is empty. -/
theorem lemma_5_16_db_unary_zero (I : ContractionComparisonInputs S)
    (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier,
      IspDb ⟨A.fiberComponent a 0, A.proper_fiberComponent_doublyBounded a hA 0⟩
        ⟨B.fiberComponent a 0, B.proper_fiberComponent_doublyBounded a hB 0⟩)
    {σ : Equiv.Perm (Fin 1)}
    (C : StandardContraction .proper A.graphFamily σ) (D : StandardContraction .proper B.graphFamily σ) :
    IspDb (A.measuredDb C) (B.measuredDb D) := by
  obtain ⟨R, hR, hmem, hsurj, hinj, hext⟩ := exists_orderedFiniteFiberMatching (I.lift.satVF 1)
    (MixedPred.of_set A.graph) (MixedPred.of_set B.graph) (Fin.last m) (Fin.last l)
    (finite_graphFiber A) (finite_graphFiber B) (A.fiberGraph_weight_card B projection hA hB fibers)
  exact A.compareUnaryProper_of_matching B I hA hB C D R hR
    (fun a u v h => ⟨(hmem a u v h).1, (hmem a u v h).2.1⟩)
    hsurj hinj (fun a u v h => (hmem a u v h).2.2) hext

end ContractionPair

end

/-! ### Descent of measured blowup witnesses along bases with the same RV sort -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- RV definitions descend if the larger base has the same RV parameters and the ambient model
admits quantifier elimination for formulas on RV tuples. -/
theorem rvDefinable_of_sameRV {S T : SortedSubstructure M₀} (hRV : T.carrier .rv = S.carrier .rv)
    {I : Type} (qe : ∀ φ : SortedFormula L E (FullRVVariables T I),
      ∃ ψ : SortedFormula L E (FullRVVariables T I), ψ.IsQF ∧
        ∀ v, ψ.realize M₀ v ↔ φ.realize M₀ v)
    {D : Set (∀ s, RVVariables I s → CanonicalSort O s)}
    (hD : SortedDefinableOver M₀ T.carrier D) : SortedDefinableOver M₀ S.carrier D :=
  (definableOver_rv_parameters T hD qe).mono (by
    intro s
    cases s
    · exact empty_subset _
    · exact hRV.le)

private abbrev RVDefinitionDescent {X : TCsort → Type u} {M : SortedStructure L E X}
    (S T : SortedSubstructure M) : Prop :=
  ∀ {I : Type} {D : Set (∀ s, RVVariables I s → X s)},
    SortedDefinableOver M T.carrier D → SortedDefinableOver M S.carrier D

private def descendObj {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T) {k : ℕ}
    (U : MuRVObject M₀ T k) : MuRVObject M₀ S k where
  arity := U.arity
  carrier := U.carrier
  definable := down U.definable
  label := U.label
  graph := down U.graph
  nonzero := U.nonzero
  finiteFibers := U.finiteFibers
  form := U.form
  form_ne_zero := U.form_ne_zero
  form_graph := down U.form_graph

private def descendHom {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T) {k : ℕ} {U V : FormedSet (O := O) k (RV0 O)}
    (f : FormedSet.RVHom M₀ T U V) : FormedSet.RVHom M₀ S U V where
  toEquiv := f.toEquiv
  definable := down f.definable
  generic := by
    obtain ⟨B, hB, hdim, hf⟩ := f.generic
    exact ⟨B, down hB, hdim, hf⟩
  everywhere := f.everywhere

private def descendAperture {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T) {k : ℕ} {U : MuRVObject M₀ T k} (t : Aperture U) :
    Aperture (S := S) (descendObj (S := S) (T := T) down U) where
  point := t.point
  graph := down t.graph
  nonneg := t.nonneg

private def descendBlowupData {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T) {d : ℕ} {U : MuRVObject M₀ T (d + 1)}
    (D : BlowupData U) : BlowupData (S := S) (descendObj (S := S) (T := T) down U) where
  n := D.n
  locus := D.locus
  definable i := down (D.definable i)
  subset := D.subset
  disjoint := D.disjoint
  source i := descendObj (S := S) (T := T) down (D.source i)
  hom i := descendHom (S := S) (T := T) down (D.hom i)
  coord := D.coord
  finiteDelete := D.finiteDelete
  aperture i := descendAperture (S := S) (T := T) down (D.aperture i)

private theorem descendBlowupData_result {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T)
    {d : ℕ} {U : MuRVObject M₀ T (d + 1)} (D : BlowupData U) :
    (descendBlowupData (S := S) (T := T) down D).result =
      descendObj (S := S) (T := T) down D.result := by
  let pieces : Fin (D.n + 1) → MuRVObject M₀ T (d + 1) :=
    Fin.cons (U.restrict (U.carrier \ D.locusUnion) D.isRVSet_compl sdiff_subset)
      fun i => elementaryBlowup (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i)
  let V := descendObj (S := S) (T := T) down U
  let D' := descendBlowupData (S := S) (T := T) down D
  change tagSum (Fin.cons (V.restrict (V.carrier \ D'.locusUnion) D'.isRVSet_compl sdiff_subset)
    fun i => elementaryBlowup (D'.source i) (D'.coord i) (D'.finiteDelete i) (D'.aperture i)) =
      tagSum (fun i => descendObj (S := S) (T := T) down (pieces i))
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [pieces, Fin.cons_zero]
    rfl
  · simp only [pieces, Fin.cons_succ]
    rfl

private theorem descendBlowupStep {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T) {k : ℕ}
    {U V : MuRVObject M₀ T k} (h : BlowupStep U V) :
    BlowupStep (S := S) (descendObj (S := S) (T := T) down U) (descendObj (S := S) (T := T) down V) := by
  cases k with
  | zero => exact h
  | succ d =>
    obtain ⟨D, hD, rfl⟩ := h
    exact ⟨descendBlowupData down D, hD, (descendBlowupData_result down D).symm⟩

private def descendDbObj {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T) {k : ℕ}
    (U : {V : MuRVObject M₀ T k // V.IsDoublyBounded}) :
    {V : MuRVObject M₀ S k // V.IsDoublyBounded} :=
  ⟨descendObj (S := S) (T := T) down U.1, U.2⟩

private theorem descendDbBlowupStep {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T)
    {k : ℕ} {U V : {W : MuRVObject M₀ T k // W.IsDoublyBounded}}
    (h : DbBlowupStep U V) :
    DbBlowupStep (S := S) (descendDbObj (S := S) (T := T) down U) (descendDbObj (S := S) (T := T) down V) := by
  cases k with
  | zero => exact h
  | succ d =>
    obtain ⟨D, hD, hV⟩ := h
    exact ⟨descendBlowupData down D, hD,
      (congrArg (descendObj down) hV).trans (descendBlowupData_result down D).symm⟩

private theorem descendSteps {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop}
    (f : X → Y) (mapStep : ∀ {x y}, r x y → s (f x) (f y)) {m : ℕ} {x y : X}
    (h : BlowupSteps r m x y) : BlowupSteps s m (f x) (f y) := by
  induction m generalizing x with
  | zero => exact congrArg f (show x = y from h)
  | succ m ih =>
    obtain ⟨z, hxz, hzy⟩ := h
    exact ⟨f z, mapStep hxz, ih hzy⟩

private theorem descendObj_baseChange {S T : SortedSubstructure M₀}
    (down : RVDefinitionDescent S T)
    {k : ℕ} (hST : ∀ s, S.carrier s ⊆ T.carrier s)
    (U : MuRVObject M₀ S k) : descendObj down (baseChangeObj hST U) = U := by
  cases U
  rfl

/-- An ordinary measured blowup comparison over a larger base descends when its RV sort is
unchanged. Its loci, maps, forms and exceptional sets keep the same realizations. -/
theorem isp_of_sameRV {S T : SortedSubstructure M₀} {k : ℕ} (hST : ∀ s, S.carrier s ⊆ T.carrier s)
    (hRV : T.carrier .rv = S.carrier .rv)
    (qe : ∀ (I : Type) (φ : SortedFormula L E (FullRVVariables T I)),
      ∃ ψ : SortedFormula L E (FullRVVariables T I), ψ.IsQF ∧
        ∀ v, ψ.realize M₀ v ↔ φ.realize M₀ v)
    {U V : MuRVObject M₀ S k} (h : Isp (baseChangeObj hST U) (baseChangeObj hST V)) : Isp U V := by
  let descend : RVDefinitionDescent S T := fun {I} {_} hD => rvDefinable_of_sameRV hRV (qe I) hD
  obtain ⟨U', V', m, n, hU, hV, ⟨f⟩⟩ := h
  have hU' := descendSteps (descendObj descend) (descendBlowupStep descend) hU
  have hV' := descendSteps (descendObj descend) (descendBlowupStep descend) hV
  rw [descendObj_baseChange descend] at hU' hV'
  exact ⟨_, _, m, n, hU', hV', ⟨descendHom descend f⟩⟩

/-- Annular measured blowup comparisons descend with their aperture functions. -/
theorem ispDb_of_sameRV {S T : SortedSubstructure M₀} {k : ℕ} (hST : ∀ s, S.carrier s ⊆ T.carrier s)
    (hRV : T.carrier .rv = S.carrier .rv)
    (qe : ∀ (I : Type) (φ : SortedFormula L E (FullRVVariables T I)),
      ∃ ψ : SortedFormula L E (FullRVVariables T I), ψ.IsQF ∧
        ∀ v, ψ.realize M₀ v ↔ φ.realize M₀ v)
    {U V : {W : MuRVObject M₀ S k // W.IsDoublyBounded}}
    (h : IspDb ⟨baseChangeObj hST U.1, U.2⟩ ⟨baseChangeObj hST V.1, V.2⟩) : IspDb U V := by
  let descend : RVDefinitionDescent S T := fun {I} {_} hD => rvDefinable_of_sameRV hRV (qe I) hD
  obtain ⟨U', V', m, n, hU, hV, ⟨f⟩⟩ := h
  have hU' := descendSteps (descendDbObj descend) (descendDbBlowupStep descend) hU
  have hV' := descendSteps (descendDbObj descend) (descendDbBlowupStep descend) hV
  have base (W : {W : MuRVObject M₀ S k // W.IsDoublyBounded}) :
      descendDbObj descend ⟨baseChangeObj hST W.1, W.2⟩ = W :=
    Subtype.ext (descendObj_baseChange descend hST W.1)
  rw [base U] at hU'
  rw [base V] at hV'
  exact ⟨_, _, m, n, hU', hV', ⟨descendHom descend f⟩⟩

/-- A comparison in `μRV^db` persists after naming more parameters. -/
theorem ispDb_baseChange {S T : SortedSubstructure M₀} {k : ℕ}
    (hST : ∀ s, S.carrier s ⊆ T.carrier s)
    {U V : {W : MuRVObject M₀ S k // W.IsDoublyBounded}} (h : IspDb U V) :
    IspDb ⟨baseChangeObj hST U.1, U.2⟩ ⟨baseChangeObj hST V.1, V.2⟩ := by
  let transfer : RVDefinitionDescent T S := fun {_} {_} hD => hD.mono hST
  obtain ⟨U', V', m, n, hU, hV, ⟨f⟩⟩ := h
  exact ⟨_, _, m, n,
    descendSteps (descendDbObj transfer) (descendDbBlowupStep transfer) hU,
    descendSteps (descendDbObj transfer) (descendDbBlowupStep transfer) hV,
    ⟨descendHom transfer f⟩⟩

/-- A base with a nontrivial value has an elementary VF-generated enlargement with the
same RV sort under the canonical representative adjunction hypotheses. -/
theorem canonical_exists_elementary_sameRV [Field E] {F : Type u}
    {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
    {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)}
    (d : CanonicalQEModel T Tv terms graph F)
    (hQE : EliminatesQuantifiers T) (hOM : IsOMinimalFieldTheory.{u, u, u} T)
    (hInput : d.hasAdjunctionInputs d) (Tc : SortedTheory L E)
    (hQEs : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ, ψ.IsQF ∧
      ∀ A : Tc.PointedModel W, A.realizes φ ↔ A.realizes ψ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    (∀ φ ∈ Tc, φ.realize d.structureOn) →
    d.ring.valuation.IsNontrivial →
    (∀ A : SortedSubstructure d.structureOn, A.structureOn.IsVFGenerated →
      (∃ t : A.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ φ ∈ Tc, φ.realize A.structureOn) →
    ∀ S : SortedSubstructure d.structureOn,
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ B : SortedSubstructure d.structureOn,
        (∀ s, S.carrier s ⊆ B.carrier s) ∧ B.carrier .rv = S.carrier .rv ∧
        B.structureOn.IsVFGenerated ∧
        ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
          φ.realize B.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val) := by
  let := d.field
  let := d.order
  let := d.orderedRing
  let := d.languageStructure
  let := d.residueStructure
  intro hM hVal proper S nontrivial
  obtain ⟨B, hSB, hRV, gen⟩ := d.exists_vfGenerated_extension hQE hOM hInput S
  obtain ⟨t, ht, hv⟩ := nontrivial
  let t' : B.carrier .rv := ⟨t.val, hSB .rv t.property⟩
  have nonempty (s : TCsort) : Nonempty (B.carrier s) := by
    cases s
    · exact ⟨(gen t').choose⟩
    · exact ⟨t'⟩
  refine ⟨B, hSB, hRV, gen, ?_⟩
  exact (elementary_iff_nontrivial_of_vfGenerated d.ring d.convex d.rvPowers.pow
    Tc hQEs hM hVal B nonempty gen (proper B)).mpr ⟨t', ht, hv⟩

end

/-! ### A contraction with no field coordinates enumerates the single original fiber -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "a₀" => (Fin.elim0 : Fin 0 → K)
attribute [local instance] Preorder.topology

variable {m l k : ℕ}

private theorem isp_of_eqBase {T : SortedSubstructure M₀} (h : T = S)
    (le : ∀ s, S.carrier s ⊆ T.carrier s) {d : ℕ} {U V : MuRVObject M₀ S d}
    (e : Isp (baseChangeObj le U) (baseChangeObj le V)) : Isp U V := by
  subst T
  exact e

private theorem ispDb_of_eqBase {T : SortedSubstructure M₀} (h : T = S)
    (le : ∀ s, S.carrier s ⊆ T.carrier s) {d : ℕ} {U V : (muRVdb M₀ S).Obj d}
    (e : IspDb ⟨baseChangeObj le U.1, U.2⟩ ⟨baseChangeObj le V.1, V.2⟩) : IspDb U V := by
  subst T
  exact e

private theorem component_label_of_fullSupport {T : SortedSubstructure M₀} {r d : ℕ}
    (U : RVLeObject M₀ T r) (h : ∀ x i, U.label x i ≠ 0) (e : d = r)
    (x : (U.component d).carrier) (i : Fin d) :
    (U.component d).label x i = U.label ⟨x.val, x.property.1⟩ (Fin.cast e i) := by
  have hi := Finset.orderEmbOfFin_unique x.property.2 (f := Fin.cast e)
    (fun j => RVLeObject.mem_support.mpr (h ⟨x.val, x.property.1⟩ (Fin.cast e j)))
    (Fin.cast_strictMono e)
  exact congrArg (U.label ⟨x.val, x.property.1⟩) (congrFun hi i).symm

namespace ContractionPair

variable (A : ContractionPair S 0 m k) {kind : SpecialKind} {σ : Equiv.Perm (Fin 0)}
  (C : StandardContraction kind A.graphFamily σ)

private theorem zeroTerminal_data :
    ∃ τ : Fin C.arity ≃ Fin (m + 1),
      (∀ t, t ∈ C.terminalObject.carrier ↔ (a₀, t ∘ τ.symm) ∈ A.graphFamily.carrier) ∧
      (∀ i, τ (C.labelIndex i) = A.graphFamily.select (Fin.cast (Nat.zero_add k) i)) ∧
      (∀ t, C.contract (a₀, t) = t ∘ τ) := by
  rcases C with ⟨hs, hp, terminal, f, run, r, τ⟩
  cases run
  refine ⟨τ, fun t => ?_, fun i => ?_, fun _ => rfl⟩
  · change (a₀ ∘ σ.symm, t ∘ τ.symm) ∈ A.graphFamily.carrier ↔ _
    rw [show a₀ ∘ σ.symm = a₀ from Subsingleton.elim _ _]
    rfl
  · let q : Fin (0 + k) → Fin (k + 0) :=
      Fin.addCases (fun i => Fin.natAdd k (σ.symm i)) (Fin.castAdd 0)
    let j := Fin.cast (Nat.zero_add k) i
    have e : i = Fin.natAdd 0 j := Fin.ext (by simp [j])
    have h : q i = j := (congrArg q e).trans ((Fin.addCases_right j).trans (Fin.ext rfl))
    exact (τ.apply_symm_apply ((A.graphFamily.permuteVF σ).select (q i))).trans
      (congrArg (A.graphFamily.permuteVF σ).select h)

private theorem zeroFiber_isomorphic (I : ContractionComparisonInputs (baseAt S a₀)) :
    (baseChangeObj (le_baseAt a₀) (A.measured C)).Isomorphic (A.fiberComponent a₀ (0 + k)) := by
  obtain ⟨τ, hm, hindex, hc⟩ := A.zeroTerminal_data C
  have hSource (x : C.terminalObject.carrier) (i : Fin (0 + k)) :
      C.terminalObject.label x i ≠ 0 := by
    have hx := (hm x.val).mp x.property
    have hh := A.graphFamily_headStart.2 (a₀, x.val ∘ τ.symm) hx (Fin.cast (Nat.zero_add k) i)
    intro hz
    exact hh (((congrArg (fun j => x.val (τ.symm j)) (hindex i)).symm.trans
      (congrArg x.val (τ.symm_apply_apply (C.labelIndex i)))).trans hz)
  have hTarget (x : (A.fiberLe a₀).carrier) (i : Fin k) : (A.fiberLe a₀).label x i ≠ 0 :=
    A.graphFamily_headStart.2 (a₀, x.val) x.property i
  have hmem (t : Fin C.arity → RV0 O) :
      t ∈ (baseChangeObj (le_baseAt a₀) (A.measured C)).carrier ↔
        t ∘ τ.symm ∈ (A.fiberComponent a₀ (0 + k)).carrier := by
    change t ∈ C.terminalObject.degreeSet (0 + k) ↔ t ∘ τ.symm ∈ (A.fiberLe a₀).degreeSet (0 + k)
    have h := congrArg (A.fiberLe a₀).degreeSet (Nat.zero_add k)
    have h' := h.trans ((A.fiberLe a₀).degreeSet_self_of_ne_zero hTarget)
    exact Iff.of_eq ((congrArg (fun s => t ∈ s) (C.terminalObject.degreeSet_self_of_ne_zero hSource)).trans
      ((propext (hm t)).trans (congrArg (fun s => t ∘ τ.symm ∈ s) h').symm))
  refine MuRVObject.isomorphic_of_reindex I.algebra.laws I.algebra.sat _ _ τ.symm hmem 1
    (fun x => funext fun i => ?_) (fun x => ?_)
  · let y : ((A.fiberLe a₀).component (0 + k)).carrier := ⟨x.val ∘ τ.symm, (hmem _).mp x.property⟩
    change ((A.fiberLe a₀).component (0 + k)).label y i = (C.terminalObject.component (0 + k)).label x i
    exact (component_label_of_fullSupport _ hTarget (Nat.zero_add k) y i).trans
      (((congrArg (fun j => x.val (τ.symm j)) (hindex i)).symm.trans
        (congrArg x.val (τ.symm_apply_apply (C.labelIndex i)))).trans
        (component_label_of_fullSupport _ hSource rfl x i).symm)
  · rw [residueRV_sign_one]
    have hx := (hm x.val).mp x.property.1
    have he : C.contract (a₀, x.val ∘ τ.symm) = x.val :=
      (hc (x.val ∘ τ.symm)).trans (funext fun i => congrArg x.val (τ.symm_apply_apply i))
    exact (A.measured_form C (a₀, x.val ∘ τ.symm) hx x he).trans
      (mul_one (x.val (τ.symm (Fin.last m)) : RV0 O)).symm

theorem measured_carrier_eq_empty_of_carrier_eq_empty {n r : ℕ} {X : ContractionPair S n r k}
    {π : Equiv.Perm (Fin n)} (D : StandardContraction kind X.graphFamily π)
    (h : X.carrier = ∅) : (X.measured D).carrier = ∅ := by
  have he : X.graphFamily.carrier = ∅ := by
    change formGraph X.form '' X.carrier = ∅
    rw [h, image_empty]
  exact eq_empty_of_subset_empty fun x hx => by
    have h' := (D.terminalObject.degreeSet_subset _) hx
    rwa [← D.contract_image, he, image_empty] at h'

/-- In dimension zero the comparison is the one given on the unique fiber. -/
theorem compareContraction_zero (I : ContractionComparisonInputs (baseAt S a₀))
    (B : ContractionPair S 0 l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier, Isp (A.fiberComponent a k) (B.fiberComponent a k))
    (D : StandardContraction kind B.graphFamily σ) : Isp (A.measured C) (B.measured D) := by
  by_cases ha : a₀ ∈ Prod.fst '' A.carrier
  · have h : Isp (A.fiberComponent a₀ (0 + k)) (B.fiberComponent a₀ (0 + k)) :=
      Eq.mp (congrArg (fun d => Isp (A.fiberComponent a₀ d) (B.fiberComponent a₀ d))
        (Nat.zero_add k).symm) (fibers a₀ ha)
    refine isp_of_eqBase (generated_base_emptyField S _) (le_baseAt a₀) ?_
    exact corollary_5_7 I.algebra
      (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ (baseAt S a₀)) (A.zeroFiber_isomorphic C I)).symm
      (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ (baseAt S a₀)) (B.zeroFiber_isomorphic D I)).symm h
  · have empty {r : ℕ} (X : ContractionPair S 0 r k) (hx : a₀ ∉ Prod.fst '' X.carrier) :
        X.carrier = ∅ :=
      eq_empty_of_forall_notMem fun x h => hx ((Subsingleton.elim x.1 a₀) ▸ mem_image_of_mem Prod.fst h)
    exact ⟨_, _, 0, 0, rfl, rfl, isomorphic_of_empty
      (measured_carrier_eq_empty_of_carrier_eq_empty C (empty A ha))
      (measured_carrier_eq_empty_of_carrier_eq_empty D (empty B (projection ▸ ha)))⟩

/-- The dimension-zero comparison with bounded blowups. -/
theorem compareContraction_zero_db {C : StandardContraction .proper A.graphFamily σ}
    (I : ContractionComparisonInputs (baseAt S a₀))
    (B : ContractionPair S 0 l k) (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier,
      IspDb ⟨A.fiberComponent a k, A.proper_fiberComponent_doublyBounded a hA k⟩
        ⟨B.fiberComponent a k, B.proper_fiberComponent_doublyBounded a hB k⟩)
    (D : StandardContraction .proper B.graphFamily σ) : IspDb (A.measuredDb C) (B.measuredDb D) := by
  by_cases ha : a₀ ∈ Prod.fst '' A.carrier
  · let U (d : ℕ) : (muRVdb M₀ (baseAt S a₀)).Obj d :=
      ⟨A.fiberComponent a₀ d, A.proper_fiberComponent_doublyBounded a₀ hA d⟩
    let V (d : ℕ) : (muRVdb M₀ (baseAt S a₀)).Obj d :=
      ⟨B.fiberComponent a₀ d, B.proper_fiberComponent_doublyBounded a₀ hB d⟩
    have h : IspDb (U (0 + k)) (V (0 + k)) :=
      Eq.mp (congrArg (fun d => IspDb (U d) (V d)) (Nat.zero_add k).symm) (fibers a₀ ha)
    refine ispDb_of_eqBase (generated_base_emptyField S _) (le_baseAt a₀) ?_
    exact corollary_5_7_db I.algebra
      (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ (baseAt S a₀)) (U := ⟨_, (A.measuredDb C).2⟩)
        (V := U (0 + k)) (A.zeroFiber_isomorphic C I)).symm
      (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ (baseAt S a₀)) (U := ⟨_, (B.measuredDb D).2⟩)
        (V := V (0 + k)) (B.zeroFiber_isomorphic D I)).symm h
  · have empty {r : ℕ} (X : ContractionPair S 0 r k) (hx : a₀ ∉ Prod.fst '' X.carrier) :
        X.carrier = ∅ :=
      eq_empty_of_forall_notMem fun x h => hx ((Subsingleton.elim x.1 a₀) ▸ mem_image_of_mem Prod.fst h)
    exact ⟨_, _, 0, 0, rfl, rfl, isomorphic_of_empty
      (measured_carrier_eq_empty_of_carrier_eq_empty C (empty A ha))
      (measured_carrier_eq_empty_of_carrier_eq_empty D (empty B (projection ▸ ha)))⟩

end ContractionPair

end

end IntegrationTCVF.Section5
