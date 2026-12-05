module

public import TCVFSection4.DiamondCategories
public import TCVFSection4.Proposition413
public import Section5.PositioningChartHypotheses
public import Section5.DefinablePairedCenterChains
import Section5.UnaryNormalization
import Section5.UnaryDegreeContraction
import all Section5.FiniteTests
import all Section2.RVReduct
import all Section3.PolydiscImages
import TCVFSection2.DiscToDiscDerived
import TCVFSection3.VFProducts
import all TCVFSection4.CenterPreparation
import all TCVFSection4.FormGraph
import all TCVFSection4.ChainContinuity
import TCVFSection4.DiamondPreparation
import all Section5.ZeroDimensionalLabels
import Section5.TaggedCenterFiniteness
public import TCVFSection4.GammaDiamond
import all TCVFSection4.GammaDiamond
import Section2.SignedValue

/-!
# Lemma 4.31 · Simultaneous special bijections in one field coordinate

`lemma_4_31` (the first paper's Lemma 5.10): for a definable bijection `f : A → B` between sets
with one field coordinate there are special bijections `T_A`, `T_B` (special covariant
bijections of the pseudo kind) under which `A`, `B` become `RV`-pullbacks and `f` induces a
bijection of their `RV`-polydiscs: two points have images by `T_A` in one `RV`-polydisc exactly
when their images by `f` have images by `T_B` in one `RV`-polydisc.

`lemma_4_31_diamond`: if `f` is a diamond step between proper invariant objects of `μVF[1]`,
`T_A`, `T_B` can be taken proper with continuous foci (`IsContProperSpecialCovariant`) and the
prepared sets doubly bounded.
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
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

local notation:max "Pair₁" r:arg => (Fin 1 → K) × (Fin r → RV0 O)

private theorem unaryExt {X : Type*} {a b : Fin 1 → X} (h : a 0 = b 0) : a = b :=
  funext fun i => Fin.eq_zero i ▸ h

private theorem unaryUpdate {X : Type*} (a : Fin 1 → X) (i : Fin 1) (x : X) :
    Function.update a i x = fun _ => x :=
  unaryExt (by rw [Fin.eq_zero i, Function.update_self])

private theorem rv_mem_of_vf_mem {S : SortedSubstructure M₀} {a : K}
    (ha : a ∈ S.carrier .vf) : rv O a ∈ S.carrier .rv := by
  rw [← canonicalStructure_rvMap (L := L) O hO.out P]
  exact S.rvMap_mem ha

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unary_nonzero_of_bound {a : K} {ρ : O.ValueGroup}
    (hρ : ρ ≠ 0) (ha : ρ ≤ O.valuation a) : a ≠ 0 :=
  (map_ne_zero O.valuation).mp ((pos_iff_ne_zero.mpr hρ).trans_le ha).ne'

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unary_nonzero_of_doublyBounded {r : ℕ}
    {A : Set (Pair₁ r)}
    (h : IsDoublyBoundedVF O (Prod.fst '' A)) {x} (hx : x ∈ A) : x.1 0 ≠ 0 := by
  obtain ⟨ρ, hρ, hb⟩ := (isDoublyBoundedVF_iff _).mp h
  exact unary_nonzero_of_bound hρ (hb x.1 (mem_image_of_mem _ hx) 0).1

private theorem unaryProd_ext {X Y : Type*} {a b : (Fin 1 → X) × Y}
    (h : a.1 0 = b.1 0) (ht : a.2 = b.2) : a = b :=
  Prod.ext (unaryExt h) ht

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unary_label_ext {r : ℕ} {x y : Pair₁ r}
    (hv : rv O (x.1 0) = rv O (y.1 0)) (ht : x.2 = y.2) :
    polydiscRVMap O x = polydiscRVMap O y :=
  unaryProd_ext hv ht

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unary_label_vf {r : ℕ} {x y : Pair₁ r}
    (h : polydiscRVMap O x = polydiscRVMap O y) : rv O (x.1 0) = rv O (y.1 0) :=
  congrFun (congrArg Prod.fst h) 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unary_label_tags {r : ℕ} {x y : Pair₁ r}
    (h : polydiscRVMap O x = polydiscRVMap O y) : x.2 = y.2 :=
  congrArg (fun p => p.2) h

private theorem unary_regularize_base {S : SortedSubstructure M₀} {r : ℕ} {x : Pair₁ r}
    (hv : x.1 0 ∈ S.carrier .vf) (ht : ∀ i, x.2 i ∈ S.carrier .rv) :
    ∀ j, (regularize O x).2 j ∈ S.carrier .rv := by
  rw [Fin.forall_fin_add (m := 1) (n := r)]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simpa only [regularize, Fin.append_left, Function.comp_apply, Fin.eq_zero i] using
      rv_mem_of_vf_mem hv
  · simpa only [regularize, Fin.append_right] using ht i

/-- A proper invariant unary set admits a doubly bounded pullback preparation. -/
private theorem prepareProperUnary {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    (pts : BaseVFPoints S) {r : ℕ} {A : Set (Pair₁ r)}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (ha : IsProperInvariant O A) :
    ∃ (q : ℕ) (T : Pair₁ r → Pair₁ q),
      IsContProperSpecialCovariant S A T ∧ rvHull O (T '' A) = T '' A ∧
      IsDoublyBoundedVF O (Prod.fst '' (T '' A)) ∧ IsDoublyBoundedRV O (Prod.snd '' (T '' A)) := by
  obtain ⟨q, T, hT, himg⟩ := IntegrationTCVF.Section4.exists_partition_preparation I Pin pts
    (n := 0) (fun _ : Unit => A) (fun _ => hA) (fun _ => ha)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  exact ⟨q, T, hT (), himg ()⟩

section EncodedChainBridge

variable (F : FieldTerms (convexLanguage L)) (m : L.Term Empty)
  (hm : m.realize (Empty.elim : Empty → K) = -1)
  (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)

include hm hF in
private theorem simultaneous_constants {S : SortedSubstructure M₀} :
    (0 : K) ∈ S.carrier .vf ∧ (0 : RV0 O) ∈ S.carrier .rv ∧
      rv O 1 ∈ S.carrier .rv ∧ rv O 2 ∈ S.carrier .rv := by
  let V : TCsort → Type u := fun _ => PEmpty
  let a : ∀ s, V s → CanonicalSort O s := fun _ => PEmpty.elim
  let n : SortedTerm L E V .vf :=
    liftValuedTerm Empty.elim ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm m)
  have hn : n.realize M₀ a = -1 := by
    let := convexStructure O L
    let := convexStructure_expansion O (L := L)
    unfold n
    rw [realize_liftValuedTerm M₀ (recoveredRing M₀ m),
      recoveredValuedStructure_canonical_eq O hO.out P m hm, LHom.realize_onTerm]
    convert hm using 2
  let z := subVF F n n
  let o := subVF F z n
  let t := subVF F o n
  have hz : z.realize M₀ a = 0 := by simp [z, eval_subVF O hO.out P F m hm hF]
  have ho : o.realize M₀ a = 1 := by simp [o, eval_subVF O hO.out P F m hm hF, hz, hn]
  have ht : t.realize M₀ a = 2 := by
    norm_num [t, eval_subVF O hO.out P F m hm hF, ho, hn]
  have mem (b : SortedTerm L E V .vf) :=
    GeneralizedEuler.Section2.SortedTerm.realize_mem S a (fun _ i => i.elim) b
  exact ⟨hz ▸ mem z, map_zero (rv O) ▸ rv_mem_of_vf_mem (hz ▸ mem z),
    rv_mem_of_vf_mem (ho ▸ mem o), rv_mem_of_vf_mem (ht ▸ mem t)⟩

/-- Read a unary field point and project its retained RV coordinates. -/
private def simultaneousUnaryPoint {I : Type} {r : ℕ} (pick : I → Fin r)
    (x : Pair₁ r) : K × (I → RV0 O) := (x.1 0, x.2 ∘ pick)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem simultaneous_point_labels {I : Type} {r : ℕ} (pick : I → Fin r)
    {x y : Pair₁ r} (h : polydiscRVMap O x = polydiscRVMap O y) :
    unaryMixedLabel O (simultaneousUnaryPoint pick x) =
      unaryMixedLabel O (simultaneousUnaryPoint pick y) :=
  Prod.ext (unary_label_vf h) (congrArg (· ∘ pick) (unary_label_tags h))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem simultaneous_offset_rv {I : Type}
    (T : RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)))
    (hv : ∀ t s, (t,s) ∈ T.locus → rv O (T.focus t s) = s)
    {t : I → RV0 O} {s : RV0 O} (hne : T.offset t s ≠ 0) : rv O (T.offset t s) = s := by
  classical
  by_cases h : (t,s) ∈ T.locus
  · simpa [RelativeTranslation.offset, h] using hv t s h
  · exact (hne (by simp [RelativeTranslation.offset, h])).elim

private theorem simultaneous_focus_definable {S : SortedSubstructure M₀}
    {I : Type} [Finite I] {r : ℕ}
    (T : RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)))
    (certificate : UnaryOffsetDefinable O hO.out P S T) (pick : I → Fin r)
    (lead : Fin r) {J : Type} (j : J) :
    MixedPred (O := O) (J := L) (P := P) S (I := J) (R := Fin r)
      (fun v t => v j = T.offset (t ∘ pick) (t lead)) := by
  let ρ : ∀ s, SumVariables (RVVariables (Fin 1 ⊕ I))
      (MixedVariables 1 Empty) s → VRVars J (Fin r) s
    | .vf => Sum.elim PEmpty.elim (fun _ => j)
    | .rv => Sum.elim (Sum.elim (fun _ => lead) pick) Empty.elim
  exact (unary_offset_label_graph O hO.out P S T certificate).pullback_relabel ρ

private theorem simultaneous_locus_definable {S : SortedSubstructure M₀} {r : ℕ}
    {C : Set (Pair₁ r)} (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ C)) :
    MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := Fin 1 ⊕ Fin r)
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ polydiscRVMap O '' C) := by
  have h' := (hC.comap (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
    (fun i => (.inl (.inr i) : (Fin 1 ⊕ Fin r) ⊕ Empty))).and
      (MixedPred.iInter fun i : Fin 1 =>
        mixedPred_rv_eq (S := S) (I := Empty ⊕ Fin 1) (R := (Fin 1 ⊕ Fin r) ⊕ Empty)
          (.inr i) (.inl (.inl i)))
  refine h'.exists_mixed.congr fun _ t => ?_
  change (∃ a : Fin 1 → K, ∃ _ : Empty → RV0 O,
    (a,t ∘ Sum.inr) ∈ C ∧ (∀ i : Fin 1, t (.inl i) = rv O (a i))) ↔ _
  exact ⟨fun ⟨a, _, ha, ht⟩ => ⟨(a,t ∘ Sum.inr), ha, Prod.ext
    (funext fun i => (ht i).symm) rfl⟩, fun ⟨x,hx,he⟩ => by
      have hs : x.2 = t ∘ Sum.inr := congrArg Prod.snd he
      exact ⟨x.1, Empty.elim, hs ▸ hx, fun i => (congrFun (congrArg Prod.fst he) i).symm⟩⟩

private theorem simultaneous_zero_definable {S : SortedSubstructure M₀} {I R : Type}
    (hz : (0 : K) ∈ S.carrier .vf) (i : I) :
    MixedPred (O := O) (J := L) (P := P) S (I := I) (R := R) (fun v _ => v i = 0) :=
  SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
    (Var := VRVars I R) .vf i ⟨0, hz⟩

private def simultaneousPick {I : Type} {r : ℕ}
    (pick : I → Fin r) : I ⊕ Unit → Fin ((1 + r) + 1) :=
  Sum.elim (fun i => (Fin.natAdd 1 (pick i)).castSucc)
    (fun _ => (Fin.castAdd r (0 : Fin 1)).castSucc)

private def simultaneousStep {I : Type} {r : ℕ}
    (T : RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O))) (pick : I → Fin r)
    (x : Pair₁ r) : Pair₁ ((1 + r) + 1) := by
  classical
  let c := T.offset (x.2 ∘ pick) (rv O (x.1 0))
  let d := x.1 0 - c
  exact (fun _ => d, Fin.snoc (regularize O x).2 (if c ≠ 0 ∧ d = 0 then rv O 2 else rv O 1))

include hm hF in
private theorem simultaneousStep_special {S : SortedSubstructure M₀}
    {I : Type} [Finite I] {r : ℕ} (pick : I → Fin r)
    {C : Set (Pair₁ r)} (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ C))
    (T : RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)))
    (hv : ∀ t s, (t,s) ∈ T.locus → rv O (T.focus t s) = s)
    (hc : UnaryOffsetDefinable O hO.out P S T) :
    IsSpecialCovariant S .pseudo C (simultaneousStep T pick) := by
  classical
  obtain ⟨hz, hzr, -, -⟩ := simultaneous_constants F m hm hF (S := S)
  let C' := regularize O '' C
  let pick' (i : I) := Fin.natAdd 1 (pick i)
  let lead := Fin.castAdd r (0 : Fin 1)
  let offset (t : Fin (1 + r) → RV0 O) := T.offset (t ∘ pick') (t lead)
  let U : Centripetal O 0 (1 + r) :=
    ⟨0, lead, {p | p ∈ polydiscRVMap O '' C' ∧ offset p.2 ≠ 0},
      fun x => offset x.2, fun _ => 0, fun _ => 0, 0, 0, 0⟩
  have hlead (x : Pair₁ r) : (regularize O x).2 lead = rv O (x.1 0) := by
    simp [lead, regularize]
  have hoff (x : Pair₁ r) : offset (regularize O x).2 =
      T.offset (x.2 ∘ pick) (rv O (x.1 0)) := by
    simp [offset, pick', regularize, lead, Function.comp_def]
  have hloc (x : Pair₁ r) (hx : x ∈ C) :
      U.InLocus (regularize O x) ↔ offset (regularize O x).2 ≠ 0 :=
    ⟨And.right, fun h => ⟨⟨regularize O x, ⟨x,hx,rfl⟩, rfl⟩, h⟩⟩
  have hvalid : U.Valid .pseudo C' := by
    refine ⟨?_, fun _ h => h.1, fun _ _ => rfl, ?_, ?_, ?_, by simp [U], ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hlead x
    · rintro _ ⟨x, hx, rfl⟩ h
      refine (simultaneous_offset_rv T hv ((hloc x hx).mp h)).trans (hlead x)
    · intro p hp
      simpa [U] using isInvariant_infty (O := O)
        {a : Fin 1 → K | (a,p.2) ∈ C' ∧ rv O ∘ a = p.1}
    · intro p hp
      simpa [U] using isCovariant_infty (O := O) (fun _ : Unit => 0)
        {a : Fin 1 → K | (a,p.2) ∈ C' ∧ rv O ∘ a = p.1} (fun a (_ : Unit) => offset p.2)
    all_goals simp [U]
  have hC' : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ C') :=
    mixedPred_image ((hC.comap Sum.inl Sum.inl).and mixedPred_regularize_graph)
  have hfocus {J : Type} (j : J) := simultaneous_focus_definable T hc pick' lead j
  have hlocus0 := simultaneous_locus_definable hC'
  have hne0 := ((hfocus (Sum.inr () : Empty ⊕ Unit)).comap id
      (Sum.inr : Fin (1 + r) → Fin 1 ⊕ Fin (1 + r))).and
    (simultaneous_zero_definable hz (R := Fin 1 ⊕ Fin (1 + r)) (Sum.inr ())).not
  have hne := hne0.exists_vf.congr (Q' := fun (_ : Empty → K) t => offset (t ∘ Sum.inr) ≠ 0)
    fun v t => by
      change (∃ x : Unit → K, x () = offset (t ∘ Sum.inr) ∧ x () ≠ 0) ↔ _
      exact ⟨fun ⟨x,h₁,h₂⟩ => h₁ ▸ h₂, fun h => ⟨fun _ => _, rfl,h⟩⟩
  have hlocus : MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := Fin 1 ⊕ Fin (1 + r))
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ U.locus) :=
    hlocus0.and hne
  have hrad := mixedPred_centerStep_radius (n := 0) hlocus hz
  rw [map_zero] at hrad
  have hdef : CentripetalDefinable S U :=
    ⟨hlocus, hfocus (Sum.inr () : Fin 1 ⊕ Unit), hrad, hrad, hzr, hz⟩
  refine (IsSpecialCovariant.comp (kind := .pseudo) (.regularize C trivial)
    (.centripetal C' U hvalid hdef trivial)).congr ?_
  intro x hx
  have hcollapsed : U.Collapsed (regularize O x) ↔
      offset (regularize O x).2 ≠ 0 ∧ x.1 0 - offset (regularize O x).2 = 0 := by
    simp only [Centripetal.Collapsed, Centripetal.collapseRadius, U, mul_zero,
      sameClass_zero, sub_eq_zero]
    exact and_congr_left fun _ => hloc x hx
  have hc' : U.InLocus (regularize O x) ↔ T.offset (x.2 ∘ pick) (rv O (x.1 0)) ≠ 0 :=
    hloc x hx |>.trans (by rw [hoff])
  have ht' := hcollapsed.trans (by rw [hoff])
  refine unaryProd_ext ?_ (by
    simp only [Function.comp_apply, Centripetal.lift, simultaneousStep, ht'])
  change (U.lift (regularize O x)).1 U.coord = _
  simp only [Centripetal.lift, Function.update_self, simultaneousStep]
  change x.1 0 - (if U.Collapsed (regularize O x) then offset (regularize O x).2 * (1 - 0)
    else if U.InLocus (regularize O x) then offset (regularize O x).2 else 0) = _
  simp only [hoff, mul_one, sub_zero]
  split_ifs with hcol hloc'
  · rfl
  · rfl
  · rw [show T.offset (x.2 ∘ pick) (rv O (x.1 0)) = 0 from not_not.mp (mt hc'.mpr hloc')]

private theorem unarySnoc_eq {X : Type*} {r : ℕ}
    {a : Fin 1 → X} {b : Fin r → X} {z : X} {t : Fin ((1 + r) + 1) → X}
    (ha : a 0 = t (Fin.castAdd r (0 : Fin 1)).castSucc)
    (hb : ∀ i, b i = t (Fin.natAdd 1 i).castSucc) (hz : z = t (Fin.last _)) :
    Fin.snoc (Fin.append a b) z = t := by
  rw [← Fin.snoc_init_self t, Fin.snoc_inj]
  exact ⟨funext fun i => Fin.addCases (fun j => by simpa [Fin.eq_zero j, Fin.init] using ha)
    (fun j => by simpa [Fin.init] using hb j) i, hz⟩

include hm hF in
private theorem simultaneousStep_graph {S : SortedSubstructure M₀} {I : Type} [Finite I] {r : ℕ}
    (T : RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)))
    (hc : UnaryOffsetDefinable O hO.out P S T) (pick : I → Fin r)
    {C : Set (Pair₁ r)} (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ C)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn C (simultaneousStep T pick)) := by
  classical
  obtain ⟨hz, -, h₁, h₂⟩ := simultaneous_constants F m hm hF (S := S)
  let J := (Fin 1 ⊕ Fin 1) ⊕ Unit
  let R := Fin r ⊕ Fin ((1 + r) + 1)
  let j₀ : J := .inl (.inl 0)
  let j₁ : J := .inl (.inr 0)
  let j₂ : J := .inr ()
  let lead : R := .inr (Fin.castAdd r (0 : Fin 1)).castSucc
  let last : R := .inr (Fin.last (1 + r))
  let tags (i : Fin r) : R := .inr (Fin.natAdd 1 i).castSucc
  have hC' := hC.comap (fun i => (.inl (.inl i) : J)) (Sum.inl : Fin r → R)
  have hrv := mixedPred_rv_eq (S := S) j₀ lead
  have hfocus := (simultaneous_focus_definable T hc (fun i => Fin.natAdd 1 (pick i))
      (Fin.castAdd r (0 : Fin 1)) j₂).comap
    id (fun i => (Sum.inr i.castSucc : R))
  have htags : MixedPred (O := O) (J := L) (P := P) S (I := J) (R := R) (fun _ t =>
      ∀ i : Fin r, t (tags i) = t (.inl i)) :=
    MixedPred.iInter fun i => MixedPred.eq_rv (tags i) (.inl i)
  let V := WithBase S.carrier (VRVars J R)
  have hsub : MixedPred (O := O) (J := L) (P := P) S (I := J) (R := R) (fun v _ =>
      v j₁ = v j₀ - v j₂) := by
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars J R) .vf j₁
      (subVF F (.var (.inr j₀) : SortedTerm L E V .vf) (.var (.inr j₂)))
    unfold MixedPred
    convert h using 1
    ext w
    simp only [mem_ofPred_eq, eval_subVF O hO.out P F m hm hF, SortedTerm.realize]
    rfl
  have htest := (simultaneous_zero_definable hz (R := R) j₂).not.and
    (simultaneous_zero_definable hz (R := R) j₁)
  have hlast := (htest.and (mixedPred_rv_eq_param (S := S) last _ h₂)).or
    (htest.not.and (mixedPred_rv_eq_param (S := S) last _ h₁))
  refine (hC'.and (hrv.and (hfocus.and (htags.and (hsub.and hlast))))).exists_vf.congr ?_
  intro v t
  let x : Pair₁ r := (v ∘ Sum.inl,t ∘ Sum.inl)
  let y : Pair₁ ((1 + r) + 1) := (v ∘ Sum.inr,t ∘ Sum.inr)
  let c := T.offset (x.2 ∘ pick) (rv O (x.1 0))
  let d := x.1 0 - c
  have htag {b : K} :
      ((b ≠ 0 ∧ y.1 0 = 0) ∧ y.2 (Fin.last _) = rv O 2) ∨
        (¬ (b ≠ 0 ∧ y.1 0 = 0) ∧ y.2 (Fin.last _) = rv O 1) ↔
      y.2 (Fin.last _) = (if b ≠ 0 ∧ y.1 0 = 0 then rv O 2 else rv O 1) := by
    by_cases ht : b ≠ 0 ∧ y.1 0 = 0 <;> simp [ht]
  change (∃ a : Unit → K, x ∈ C ∧
      y.2 (Fin.castAdd r (0 : Fin 1)).castSucc = rv O (x.1 0) ∧
      a () = T.offset (fun i => y.2 (Fin.natAdd 1 (pick i)).castSucc)
        (y.2 (Fin.castAdd r (0 : Fin 1)).castSucc) ∧
      (∀ i, y.2 (Fin.natAdd 1 i).castSucc = x.2 i) ∧ y.1 0 = x.1 0 - a () ∧ _) ↔
    x ∈ C ∧ simultaneousStep T pick x = y
  constructor
  · rintro ⟨a,hx,hlead,hc',htags',hy,hcase⟩
    have hs : (fun i => y.2 (Fin.natAdd 1 (pick i)).castSucc) = x.2 ∘ pick :=
      funext fun i => htags' (pick i)
    rw [hs, hlead] at hc'
    have hd : y.1 0 = d := by rwa [hc'] at hy
    exact ⟨hx, unaryProd_ext hd.symm (unarySnoc_eq hlead.symm (fun i => (htags' i).symm)
      (by simpa only [j₂, Sum.elim_inr, hc', hd] using (htag.mp hcase).symm))⟩
  · rintro ⟨hx,he⟩
    have hl : y.2 (Fin.castAdd r (0 : Fin 1)).castSucc = rv O (x.1 0) := by
      rw [← he]
      simp [simultaneousStep, regularize]
    have htags' (i : Fin r) : y.2 (Fin.natAdd 1 i).castSucc = x.2 i := by
      rw [← he]
      simp only [simultaneousStep, Fin.snoc_castSucc, regularize, Fin.append_right]
    have hs : (fun i => y.2 (Fin.natAdd 1 (pick i)).castSucc) = x.2 ∘ pick :=
      funext fun i => htags' (pick i)
    refine ⟨fun _ => c, hx, hl, by rw [hs,hl], htags', ?_, htag.mpr ?_⟩
    · rw [← he]
      rfl
    · rw [← he]
      simp [simultaneousStep, c, j₂]

omit [IsStrictOrderedRing K] hO in
private theorem simultaneousStep_project {I : Type} {r : ℕ} (pick : I → Fin r)
    {A : Set (K × (I → RV0 O))}
    (T : RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)))
    (x : Pair₁ r) (hx : simultaneousUnaryPoint pick x ∈ A) :
    simultaneousUnaryPoint (simultaneousPick pick) (simultaneousStep T pick x) =
      (encodedUnaryStep O A T ⟨_,hx⟩).val := by
  refine Prod.ext rfl (funext fun i => ?_)
  rcases i with i | ⟨⟩
  · simp only [simultaneousUnaryPoint, simultaneousPick, Function.comp_apply, Sum.elim_inl,
      simultaneousStep, Fin.snoc_castSucc, regularize, Fin.append_right]
    rfl
  · simp only [simultaneousUnaryPoint, simultaneousPick, Function.comp_apply, Sum.elim_inr,
      simultaneousStep, Fin.snoc_castSucc, regularize, Fin.append_left]
    rfl

omit [IsStrictOrderedRing K] hO in
private theorem simultaneousStep_label {I : Type} {r : ℕ} (pick : I → Fin r)
    {A : Set (K × (I → RV0 O))}
    (T : RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)))
    (x y : Pair₁ r) (hx : simultaneousUnaryPoint pick x ∈ A)
    (hy : simultaneousUnaryPoint pick y ∈ A)
    (reflect : unaryMixedLabel O (simultaneousUnaryPoint pick x) =
      unaryMixedLabel O (simultaneousUnaryPoint pick y) →
      polydiscRVMap O x = polydiscRVMap O y)
    (h : unaryMixedLabel O (encodedUnaryStep O A T ⟨_,hx⟩).val =
      unaryMixedLabel O (encodedUnaryStep O A T ⟨_,hy⟩).val) :
    polydiscRVMap O (simultaneousStep T pick x) = polydiscRVMap O (simultaneousStep T pick y) := by
  classical
  have old := reflect (original_label_of_encoded_label O T h)
  have hv := congrArg Prod.fst h
  let a := T.offset (x.2 ∘ pick) (rv O (x.1 0))
  let b := T.offset (y.2 ∘ pick) (rv O (y.1 0))
  change rv O (x.1 0 - a) = rv O (y.1 0 - b) at hv
  have hr : (regularize O x).2 = (regularize O y).2 :=
    congrArg (fun p : (Fin 1 → RV0 O) × (Fin r → RV0 O) => Fin.append p.1 p.2) old
  have hc : a = b := by simp only [a, b, unary_label_vf old, unary_label_tags old]
  have hz : x.1 0 - a = 0 ↔ y.1 0 - b = 0 := by
    rw [← rv_eq_zero_iff O, hv, rv_eq_zero_iff O]
  refine unary_label_ext hv ?_
  change @Fin.snoc (1 + r) (fun _ => RV0 O) (regularize O x).2
      (if a ≠ 0 ∧ x.1 0 - a = 0 then rv O 2 else rv O 1) =
    @Fin.snoc (1 + r) (fun _ => RV0 O) (regularize O y).2
      (if b ≠ 0 ∧ y.1 0 - b = 0 then rv O 2 else rv O 1)
  have htest : a ≠ 0 ∧ x.1 0 - a = 0 ↔ b ≠ 0 ∧ y.1 0 - b = 0 :=
    and_congr (by rw [hc]) hz
  simp only [hr, htest]

include hm hF in
private theorem simultaneous_chain_projection {S : SortedSubstructure M₀} {I J : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} {e : A ≃ B}
    (chain : EncodedFocusChain O (fun _ T => UnaryOffsetDefinable O hO.out P S T) A B e)
    [Finite I] {r : ℕ} (pick : I → Fin r) {C : Set (Pair₁ r)}
    (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ C))
    (hp : MapsTo (simultaneousUnaryPoint pick) C A)
    (reflect : ∀ x ∈ C, ∀ y ∈ C,
      unaryMixedLabel O (simultaneousUnaryPoint pick x) =
        unaryMixedLabel O (simultaneousUnaryPoint pick y) →
      polydiscRVMap O x = polydiscRVMap O y) :
    ∃ (r' : ℕ) (g : Pair₁ r → Pair₁ r') (q : J → Fin r'),
      IsSpecialCovariant S .pseudo C g ∧
      (∀ x (hx : x ∈ C), simultaneousUnaryPoint q (g x) = (e ⟨_,hp hx⟩).val) ∧
      (∀ x ∈ g '' C, ∀ y ∈ g '' C,
        unaryMixedLabel O (simultaneousUnaryPoint q x) =
          unaryMixedLabel O (simultaneousUnaryPoint q y) →
        polydiscRVMap O x = polydiscRVMap O y) := by
  revert ‹Finite I›
  induction chain generalizing r with
  | nil A =>
    intro _
    exact ⟨r, id, pick, .id C trivial, fun _ _ => rfl, by simpa only [image_id] using reflect⟩
  | cons A T valid certificate tail next ih =>
    intro fi
    let _ := fi
    let g := simultaneousStep T pick
    let q := simultaneousPick pick
    have hs (x) (hx : x ∈ C) := simultaneousStep_project pick T x (hp hx)
    have hp' : MapsTo (simultaneousUnaryPoint q) (g '' C) (encodedUnaryImage O A T) := by
      rintro _ ⟨x,hx,rfl⟩
      exact hs x hx ▸ (encodedUnaryStep O A T ⟨_,hp hx⟩).property
    have reflect' : ∀ x ∈ g '' C, ∀ y ∈ g '' C,
        unaryMixedLabel O (simultaneousUnaryPoint q x) =
          unaryMixedLabel O (simultaneousUnaryPoint q y) →
        polydiscRVMap O x = polydiscRVMap O y := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
      rw [hs x hx, hs y hy] at h
      exact simultaneousStep_label pick T x y (hp hx) (hp hy) (reflect x hx y hy) h
    obtain ⟨r',g',q',hg',he,hrefl⟩ :=
      ih q (mixedPred_image (simultaneousStep_graph F m hm hF T certificate pick hC)) hp' reflect'
    refine ⟨r',g' ∘ g,q', .comp (simultaneousStep_special F m hm hF pick hC T valid certificate)
      hg', ?_, by simpa only [image_comp] using hrefl⟩
    intro x hx
    exact (he (g x) ⟨x,hx,rfl⟩).trans
      (congrArg (fun p => (tail p).val) (Subtype.ext (hs x hx)))

include hm hF in
/-- Encode a unary focus chain by pseudo special covariant bijections with the same fibers. -/
private theorem encodedFocusChain_special {S : SortedSubstructure M₀} {I J : Type} [Finite I]
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} {e : A ≃ B}
    (chain : EncodedFocusChain O (fun _ T => UnaryOffsetDefinable O hO.out P S T) A B e)
    (full : IsUnaryPullback O B) {r : ℕ} (pick : I → Fin r) {C : Set (Pair₁ r)}
    (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ C))
    (hp : MapsTo (simultaneousUnaryPoint pick) C A)
    (hs : SurjOn (simultaneousUnaryPoint pick) C A)
    (reflect : ∀ x ∈ C, ∀ y ∈ C,
      unaryMixedLabel O (simultaneousUnaryPoint pick x) =
        unaryMixedLabel O (simultaneousUnaryPoint pick y) →
      polydiscRVMap O x = polydiscRVMap O y) :
    ∃ (r' : ℕ) (g : Pair₁ r → Pair₁ r'),
      IsSpecialCovariant S .pseudo C g ∧ rvHull O (g '' C) = g '' C ∧
      ∀ x (hx : x ∈ C) y (hy : y ∈ C),
        polydiscRVMap O (g x) = polydiscRVMap O (g y) ↔
          unaryMixedLabel O (e ⟨_,hp hx⟩).val = unaryMixedLabel O (e ⟨_,hp hy⟩).val := by
  obtain ⟨r',g,q,hg,hproj,hreflect⟩ :=
    simultaneous_chain_projection F m hm hF chain pick hC hp reflect
  refine ⟨r',g,hg,subset_antisymm ?_ (subset_rvHull _ _),?_⟩
  · rintro y ⟨_,⟨x,hx,rfl⟩,he⟩
    have he' := simultaneous_point_labels q he
    have hy := full _ (hproj x hx ▸ (e ⟨_,hp hx⟩).property) _ he'
    obtain ⟨a,ha⟩ := e.surjective ⟨_,hy⟩
    obtain ⟨z,hz,hz'⟩ := hs a.property
    have hsub : (⟨simultaneousUnaryPoint pick z,hp hz⟩ : A) = a := Subtype.ext hz'
    have hz'' : simultaneousUnaryPoint q (g z) = simultaneousUnaryPoint q y := by
      rw [hproj z hz, hsub, ha]
    have htag : polydiscRVMap O (g z) = polydiscRVMap O (g x) :=
      hreflect _ ⟨z,hz,rfl⟩ _ ⟨x,hx,rfl⟩
        ((congrArg (unaryMixedLabel O) hz'').trans he'.symm)
    exact ⟨z, hz, unaryProd_ext (congrArg Prod.fst hz'') (unary_label_tags (htag.trans he))⟩
  · intro x hx y hy
    rw [← hproj x hx, ← hproj y hy]
    exact ⟨simultaneous_point_labels q,
      hreflect _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)⟩

end EncodedChainBridge

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The restriction of a unary focus chain to a subset has the same point map. -/
private theorem encodedFocusChain_subset {I J : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} {e : A ≃ B}
    {cert : ∀ I : Type, RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)) → Prop}
    (chain : EncodedFocusChain O cert A B e) {C : Set (K × (I → RV0 O))} (hC : C ⊆ A) :
    ∃ (D : Set (K × (J → RV0 O))) (g : C ≃ D), EncodedFocusChain O cert C D g ∧
      ∀ x : C, (g x).val = (e ⟨x.val, hC x.property⟩).val := by
  induction chain with
  | nil A => exact ⟨C, Equiv.refl C, .nil _, fun _ => rfl⟩
  | cons A T valid defT tail next ih =>
    have hsub : encodedUnaryImage O C T ⊆ encodedUnaryImage O A T :=
      image_mono (image_mono hC)
    obtain ⟨D, g, hg, hv⟩ := ih hsub
    exact ⟨D, (encodedUnaryStep O C T).trans g, .cons _ _ valid defT _ hg,
      fun x => hv (encodedUnaryStep O C T x)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Unary focus chains compose. -/
private theorem encodedFocusChain_trans {I J H : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))}
    {D : Set (K × (H → RV0 O))} {e : A ≃ B} {g : B ≃ D}
    {cert : ∀ I : Type, RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)) → Prop}
    (h : EncodedFocusChain O cert A B e) (hg : EncodedFocusChain O cert B D g) :
    EncodedFocusChain O cert A D (e.trans g) := by
  induction h with
  | nil A => simpa only [Equiv.refl_trans] using hg
  | cons A T valid defT tail next ih =>
    rw [Equiv.trans_assoc]
    exact .cons _ _ valid defT _ (ih hg)

/-- A definable unary set becomes a pullback after a unary focus chain. -/
private theorem exists_unary_pullback {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (charts : PositioningChartHypotheses S)
    {I : Type} [Finite I] (A : Set (K × (I → RV0 O)))
    (hA : UnaryPullbackDefinable O hO.out P S A) :
    ∃ (J : Type) (_ : Finite J) (B : Set (K × (J → RV0 O))) (g : A ≃ B),
      EncodedFocusChain O (fun _ T => UnaryOffsetDefinable O hO.out P S T) A B g ∧
      IsUnaryPullback O B ∧ UnaryMixedGraphDefinable O hO.out P S g := by
  classical
  obtain ⟨minusOne, hm⟩ := Pin.minusOne
  obtain ⟨F, hF⟩ := Pin.fieldTerms
  obtain ⟨C, hC⟩ := finite_centers_of_definable O hO.out P S minusOne hm F hF
    (charts.saturatedCenters I inferInstance) charts.immediate A hA
  let U : Set (K × (I → RV0 O)) := univ
  let center (c : S.carrier .vf) : CenterTest O I := fun _ => c.val
  obtain ⟨J, hJ, V, e, he, hgraph, hV, htests⟩ :=
    definable_center_preparation_on_pullback O hO.out P S F minusOne hm hF U
      ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => mem_univ _⟩⟩
      (fun _ _ _ _ => mem_univ _) (C.toList.map center) (by
        intro c hc
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
        exact SortedDefinableOver.coordinate_eq_parameter
          (Var := SumVariables (RVVariables I) (MixedVariables 1 Empty)) .vf (.inr 0) a)
  let := hJ
  have incl : A ⊆ U := subset_univ _
  obtain ⟨B, g, hg, hv⟩ := encodedFocusChain_subset he incl
  refine ⟨J, hJ, B, g, hg, ?_, ?_⟩
  · intro x hx y heq
    let a := g.symm ⟨x, hx⟩
    have ha : (e ⟨a.val, incl a.property⟩).val = x :=
      (hv a).symm.trans (congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩))
    have hy : y ∈ V := hV x (ha ▸ (e ⟨a.val, incl a.property⟩).property) y heq
    let b := e.symm ⟨y, hy⟩
    have hb : (e b).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have eq : unaryMixedLabel O (e ⟨a.val, incl a.property⟩).val =
        unaryMixedLabel O (e b).val := by rwa [ha, hb]
    have tag : a.val.2 = b.val.2 :=
      congrArg (fun p : RV0 O × (I → RV0 O) => p.2)
        (EncodedFocusChain.refines_labels O he _ b eq)
    have hmem : b.val ∈ A := by
      have iffAB := hC a.val.1 b.val.1 a.val.2 (fun c hc =>
        htests _ b eq (center c) (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩))
      change (b.val.1, b.val.2) ∈ A
      rw [← tag]
      exact iffAB.mp a.property
    exact (hv ⟨b.val, hmem⟩ |>.trans hb) ▸ (g ⟨b.val, hmem⟩).property
  · refine (hgraph.inter_left hA).congr fun a b => ?_
    constructor
    · rintro ⟨⟨hu, hb⟩, ha⟩
      exact ⟨ha, (hv ⟨unaryPair O a, ha⟩).trans hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨incl ha, (hv ⟨unaryPair O a, ha⟩).symm.trans hb⟩, ha⟩

/-- Renaming the free variables preserves fixed-base saturation. -/
private theorem saturation_rename {S : SortedSubstructure M₀} {U V : TCsort → Type}
    (e : ∀ s, U s ≃ V s)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier U)
      (BaseAssignments S.carrier U)) :
    RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier V) (BaseAssignments S.carrier V) := by
  classical
  let ρ (s : TCsort) := Equiv.sumCongr (Equiv.refl (S.carrier s)) (e s)
  intro Δ hΔ
  let R (φ : SortedFormula L E (WithBase S.carrier V)) := φ.relabel fun s => (ρ s).symm
  obtain ⟨x, hx, h⟩ := sat (R '' Δ) (by
    intro T hT
    obtain ⟨T', hT', he⟩ := Finset.subset_set_image_iff.mp hT
    obtain ⟨a, ha, hb⟩ := hΔ T' hT'
    refine ⟨fun s => a s ∘ ρ s, fun s c => ha s c, ?_⟩
    intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp (he ▸ hψ)
    change (φ.relabel fun s => (ρ s).symm).realize M₀ _
    rw [SortedFormula.realize_relabel]
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using hb φ hφ)
  exact ⟨fun s => x s ∘ (ρ s).symm, fun s c => hx s c, fun φ hφ => by
    simpa only [R, SortedFormula.realize_relabel] using h (R φ) (mem_image_of_mem _ hφ)⟩

/-- Saturation for the disc-center and radius variables comes from the chart hypotheses. -/
private theorem saturation_unary_discs {S : SortedSubstructure M₀}
    (charts : PositioningChartHypotheses S) (I : Type) [Finite I] :
    RealizesFinitelySatisfiableTypes M₀
      (WithBase S.carrier (SumVariables (RVVariables I) (MixedVariables 2 Empty)))
      (BaseAssignments S.carrier (SumVariables (RVVariables I) (MixedVariables 2 Empty))) := by
  refine saturation_rename (U := MixedVariables 2 I) ?_ (charts.saturatedCenters I inferInstance)
  exact fun
    | .vf => (Equiv.emptySum PEmpty (Fin 2)).symm
    | .rv => (Equiv.sumEmpty I Empty).symm

omit hO in
/-- A nonzero element of value less than one makes every positive-radius disc nontrivial. -/
private theorem unaryDisc_nontrivial {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1)
    (c : K) {r : O.ValueGroup} (hr : r ≠ 0) : (openDisc O c r).Nontrivial := by
  obtain ⟨u, hu⟩ := O.valuation_surjective r
  have hnu : u ≠ 0 := (map_ne_zero O.valuation).mp (hu.trans_ne hr)
  refine ⟨u * eps + c, ?_, c, mem_openDisc_center O hr _, by simpa using mul_ne_zero hnu he⟩
  change O.valuation (u * eps + c - c) < r
  rw [add_sub_cancel_right, map_mul, hu]
  exact mul_lt_of_lt_one_right ((pos_iff_ne_zero).mpr hr) hs

/-- A unary family has finitely many base centers meeting all discs with bad images. -/
private theorem unaryDisc_bad_centers {S : SortedSubstructure M₀}
    (charts : PositioningChartHypotheses S) {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {I : Type} [Finite I]
    (D : SortedAssignment (CanonicalSort O) (RVVariables I) → Set K)
    (f : SortedAssignment (CanonicalSort O) (RVVariables I) → K → K)
    (graph : SortedDefinableOver M₀ S.carrier {v : SortedAssignment (CanonicalSort O)
      (SumVariables (SumVariables (RVVariables I) (MixedVariables 1 Empty))
        (MixedVariables 1 Empty)) |
        let p : SortedAssignment (CanonicalSort O) (RVVariables I) := fun s i => v s (.inl (.inl i))
        v .vf (.inl (.inr 0)) ∈ D p ∧ f p (v .vf (.inl (.inr 0))) = v .vf (.inr 0)}) :
    ∃ C : Finset (S.carrier .vf), ∀ p c r, r ≠ 0 → openDisc O c r ⊆ D p →
      ¬ IsPointOrOpen O (f p '' openDisc O c r) → ∃ a ∈ C, a.val ∈ openDisc O c r := by
  let R := RVVariables I
  let U := MixedVariables 1 Empty
  have hBad := bad_unary_image_discs_definable O hO.out P S F minusOne hm hF D f graph
  have hit (p : SortedAssignment (CanonicalSort O) R) (c : K) (r : O.ValueGroup) (hr : r ≠ 0)
      (sub : openDisc O c r ⊆ D p) (bad : ¬ IsPointOrOpen O (f p '' openDisc O c r)) :
      ∃ a : S.carrier .vf, a.val ∈ openDisc O c r := by
    by_contra! h
    let T := (M₀).termGenerated (namedTuple S p)
    let swap : ∀ s, SumVariables (SumVariables R U) U s → SumVariables R (SumVariables U U) s :=
      fun _ => Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
    have defG : DefinableRelation M₀ T.carrier (fun a b : fieldAssignment 1 (CanonicalSort O) =>
        a .vf 0 ∈ D p ∧ f p (a .vf 0) = b .vf 0) :=
      definable_scheme_at_fiber p _ (graph.pullback_relabel swap)
    obtain ⟨d, code, data, mvt, branches⟩ := charts.branches I inferInstance p (D p) (f p) defG
    have disj : Disjoint (T.carrier .vf) (openDisc O c r) := by
      rw [vf_carrier_named_rv S p]
      exact Set.disjoint_left.mpr (fun x hx => h ⟨x, hx⟩)
    have hc := mem_openDisc_center O hr c
    have tag := affineData_eq_on_disjoint_disc O hO.out P T
      (charts.localImmediate I inferInstance p) (D p) d code data hr sub disj
    have branch (y : K) (hy : y ∈ openDisc O c r) : y ∈ {x ∈ D p | code x = code c} :=
      ⟨sub hy, congrFun (tag y hy) false⟩
    apply bad
    rcases branches (code c) with hconst | ⟨hinj, ivt⟩
    · refine Or.inl ⟨f p c, Set.ext fun y => ?_⟩
      exact ⟨fun ⟨x, hx, eq⟩ => eq ▸ hconst x (branch x hx) c (branch c hc),
        fun hy => ⟨c, hc, (Set.mem_singleton_iff.mp hy).symm⟩⟩
    · have conv := valuativeDisc_ordConnected O hO.out c (Set.Iio r)
        (fun _ _ hab hb => hab.trans_lt hb)
      obtain ⟨u, _, affine⟩ := unary_affine_of_constant_data O (D p) _ (f p) d code sub conv
        (unaryDisc_nontrivial he hs c hr) (hinj.mono (fun _ hy => branch _ hy)) c tag mvt
      exact Or.inr ⟨f p c, _, mul_ne_zero ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero hr,
        affine.image_openDisc O hO.out hr (fun x hx y hy => ivt x (branch x hx) y (branch y hy))⟩
  obtain ⟨C, hC⟩ := finite_base_centers_for_disc_family O hO.out P S F minusOne hm hF
    (saturation_unary_discs charts I) _ hBad (by
      intro w ⟨hn, sub, bad⟩
      exact hit _ _ _ ((map_ne_zero O.valuation).2 hn) sub bad)
  refine ⟨C, fun p c r hr sub bad => ?_⟩
  obtain ⟨b, hb⟩ := O.valuation_surjective r
  obtain ⟨a, ha, hin⟩ := hC (appendAssignments p (fieldTupleAssignment ![c, b])) (by
    change b ≠ 0 ∧ openDisc O c (O.valuation b) ⊆ D p ∧
      ¬ IsPointOrOpen O (f p '' openDisc O c (O.valuation b))
    rw [hb]
    exact ⟨(map_ne_zero O.valuation).mp (hb.trans_ne hr), sub, bad⟩)
  exact ⟨a, ha, hb ▸ (show a.val ∈ openDisc O c (O.valuation b) from hin)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Extend a unary equivalence to a function on the ambient coordinates. -/
private noncomputable def unaryTotalMap {I J : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} (e : A ≃ B)
    (x : K × (I → RV0 O)) : K × (J → RV0 O) := by
  classical
  exact if h : x ∈ A then (e ⟨x, h⟩).val else (0, fun _ => 0)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The ambient function agrees with its defining equivalence. -/
private theorem unaryTotalMap_apply {I J : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} (e : A ≃ B) (x : A) :
    unaryTotalMap e x.val = (e x).val := by
  classical
  simp only [unaryTotalMap, dite_eq_left x.property]

/-- The field map at a fixed pair of source and target tags has finitely many bad centers. -/
private theorem unaryGraph_bad_centers {S : SortedSubstructure M₀}
    (charts : PositioningChartHypotheses S) {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {I J : Type} [Finite I] [Finite J] {A : Set (K × (I → RV0 O))}
    {B : Set (K × (J → RV0 O))} (e : A ≃ B) (graph : UnaryMixedGraphDefinable O hO.out P S e) :
    ∃ C : Finset (S.carrier .vf), ∀ t u c r, r ≠ 0 →
      openDisc O c r ⊆ {x | (x,t) ∈ A ∧ (unaryTotalMap e (x,t)).2 = u} →
      ¬ IsPointOrOpen O ((fun x => (unaryTotalMap e (x,t)).1) '' openDisc O c r) →
      ∃ a ∈ C, a.val ∈ openDisc O c r := by
  let Q := RVVariables (I ⊕ J)
  let U := MixedVariables 1 Empty
  let Z := CanonicalSort O
  let left (p : SortedAssignment Z Q) := p .rv ∘ Sum.inl
  let right (p : SortedAssignment Z Q) := p .rv ∘ Sum.inr
  let D (p : SortedAssignment Z Q) := {x | (x,left p) ∈ A ∧
    (unaryTotalMap e (x,left p)).2 = right p}
  let f (p : SortedAssignment Z Q) (x : K) := (unaryTotalMap e (x,left p)).1
  let ren (s : TCsort) : SumVariables (MixedVariables 1 I) (MixedVariables 1 J) s →
      SumVariables (SumVariables Q U) U s :=
    match s with
    | .vf => Sum.elim (fun _ => .inl (.inr 0)) (fun _ => .inr 0)
    | .rv => fun i => .inl (.inl i)
  have defG : SortedDefinableOver M₀ S.carrier
      {v : SortedAssignment Z (SumVariables (SumVariables Q U) U) |
        let p : SortedAssignment Z Q := fun s i => v s (.inl (.inl i))
        v .vf (.inl (.inr 0)) ∈ D p ∧ f p (v .vf (.inl (.inr 0))) = v .vf (.inr 0)} := by
    have raw := graph.pullback_relabel ren
    convert raw using 1
    ext v
    let p : SortedAssignment Z Q := fun s i => v s (.inl (.inl i))
    let x := (v .vf (.inl (.inr 0)), left p)
    let y := (v .vf (.inr 0), right p)
    change (x ∈ A ∧ (unaryTotalMap e x).2 = y.2) ∧ (unaryTotalMap e x).1 = y.1 ↔
      ∃ hx : x ∈ A, (e ⟨x,hx⟩).val = y
    constructor
    · rintro ⟨⟨hx, ht⟩, hf⟩
      exact ⟨hx, (unaryTotalMap_apply e ⟨x,hx⟩).symm.trans (Prod.ext hf ht)⟩
    · rintro ⟨hx, eq⟩
      have := (unaryTotalMap_apply e ⟨x,hx⟩).trans eq
      exact ⟨⟨hx, congrArg Prod.snd this⟩, congrArg Prod.fst this⟩
  obtain ⟨C, hC⟩ := unaryDisc_bad_centers charts he hs F minusOne hm hF D f defG
  refine ⟨C, fun t u => ?_⟩
  let labels : SortedAssignment Z Q
    | .vf => PEmpty.elim
    | .rv => Sum.elim t u
  exact hC labels

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Record whether the field point equals each of the given base points. -/
private noncomputable def unaryCenterCode {S : SortedSubstructure M₀}
    (C : Finset (S.carrier .vf)) (x : K) : Fin (Fintype.card C) → Bool := by
  classical
  exact fun c => decide (x = ((Fintype.equivFin C).symm c).val.val)

/-- Recording equality to finitely many base points is definable. -/
private theorem unary_center_code_definable {S : SortedSubstructure M₀} {I : Type}
    (C : Finset (S.carrier .vf)) (i : Fin (Fintype.card C) → Bool) :
    SortedDefinableOver M₀ S.carrier
      {v : SortedAssignment (CanonicalSort O) (MixedVariables 1 I) |
        unaryCenterCode C (v .vf 0) = i} := by
  classical
  have h (k : Fin (Fintype.card C)) : SortedDefinableOver M₀ S.carrier
      {v : SortedAssignment (CanonicalSort O) (MixedVariables 1 I) |
        unaryCenterCode C (v .vf 0) k = i k} := by
    let c := (Fintype.equivFin C).symm k
    have eq : SortedDefinableOver M₀ S.carrier
        {v : SortedAssignment (CanonicalSort O) (MixedVariables 1 I) | v .vf 0 = c.val.val} :=
      SortedDefinableOver.coordinate_eq_parameter .vf 0 c.val
    cases hc : i k
    · convert eq.compl using 1
      ext v
      exact decide_eq_false_iff_not
    · convert eq using 1
      ext v
      exact decide_eq_true_iff
  convert SortedDefinableOver.iInter h using 1
  ext v
  simp only [mem_ofPred_eq, mem_iInter, funext_iff]

/-- A positive-radius disc on which the center code is fixed misses all recorded centers. -/
private theorem unaryDisc_misses_center_code {S : SortedSubstructure M₀} {eps : K}
    (he : eps ≠ 0) (hs : O.valuation eps < 1) {C : Finset (S.carrier .vf)}
    {i : Fin (Fintype.card C) → Bool} {c : K} {r : O.ValueGroup} (hr : r ≠ 0)
    (code : ∀ y ∈ openDisc O c r, unaryCenterCode C y = i) :
    ∀ a ∈ C, a.val ∉ openDisc O c r := by
  classical
  intro a ha hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := unaryDisc_nontrivial he hs c hr
  have eq (z : K) (hz : z ∈ openDisc O c r) : z = a.val := by
    have h := congrFun ((code z hz).trans (code a.val hmem).symm)
      (Fintype.equivFin C ⟨a, ha⟩)
    exact of_decide_eq_true (by
      simpa only [unaryCenterCode, Equiv.symm_apply_apply, decide_true] using h)
  exact hxy ((eq x hx).trans (eq y hy).symm)

omit hO in
/-- An injective unary map with point-or-disc images sends discs to discs. -/
private theorem unary_concentric {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1)
    {A : Set K} {f : K → K} (hinj : InjOn f A)
    (him : ∀ c r, r ≠ 0 → openDisc O c r ⊆ A → IsPointOrOpen O (f '' openDisc O c r)) :
    ConcentricOn O A f := by
  intro c r hr hsub
  rcases him c r hr hsub with ⟨z, hz⟩ | h
  · obtain ⟨x, hx, y, hy, hxy⟩ := unaryDisc_nontrivial he hs c hr
    have equal (w : K) (hw : w ∈ openDisc O c r) : f w = z :=
      Set.mem_singleton_iff.mp (hz ▸ mem_image_of_mem f hw)
    exact (hxy (hinj (hsub hx) (hsub hy) ((equal x hx).trans (equal y hy).symm))).elim
  · exact h

/-- The branch hypotheses produce unary disc charts over any nontrivial valuation. -/
private theorem unary_chart_partition {S : SortedSubstructure M₀}
    (charts : PositioningChartHypotheses S) {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {I J : Type} [Finite I] [Finite J] {A : Set (K × (I → RV0 O))}
    {B : Set (K × (J → RV0 O))} (e : A ≃ B) (graph : UnaryMixedGraphDefinable O hO.out P S e) :
    ∃ (H : Type) (_ : Finite H), Nonempty (UnaryChartPartition O hO.out P S e H) := by
  classical
  obtain ⟨C, hC⟩ := unaryGraph_bad_centers charts he hs F minusOne hm hF e graph
  obtain ⟨E, hE⟩ := unaryGraph_bad_centers charts he hs F minusOne hm hF e.symm
    (unaryMixedGraph_symm O hO.out P S e graph)
  let lc := unaryCenterCode C
  let rc := unaryCenterCode E
  let f := unaryTotalMap e
  let g := unaryTotalMap e.symm
  let H := (Fin (Fintype.card C) → Bool) × (Fin (Fintype.card E) → Bool)
  let piece (i : H) : Set (K × (I → RV0 O)) :=
    {x ∈ A | lc x.1 = i.1 ∧ rc (f x).1 = i.2}
  refine ⟨H, inferInstance, ⟨piece, ?_, ?_, ?_⟩⟩
  · exact fun x => ⟨(lc x.val.1, rc (f x.val).1), ⟨x.property, rfl, rfl⟩,
      fun _ h => Prod.ext h.2.1.symm h.2.2.symm⟩
  · intro i
    have hL := unary_center_code_definable (I := I) C i.1
    have hR := graph.preimage (unary_center_code_definable (I := J) E i.2)
    convert hL.inter hR using 1
    ext a
    change (unaryPair O a ∈ A ∧ lc (a .vf 0) = i.1 ∧ rc (f (unaryPair O a)).1 = i.2) ↔
      lc (a .vf 0) = i.1 ∧ ∃ b : SortedAssignment (CanonicalSort O) (MixedVariables 1 J),
        rc (b .vf 0) = i.2 ∧ ∃ ha : unaryPair O a ∈ A,
          (e ⟨unaryPair O a, ha⟩).val = unaryPair O b
    constructor
    · rintro ⟨ha, hl, hr⟩
      let x : A := ⟨unaryPair O a, ha⟩
      let b : SortedAssignment (CanonicalSort O) (MixedVariables 1 J)
        | .vf => fun _ => (e x).val.1
        | .rv => (e x).val.2
      exact ⟨hl, b, by
        change rc (e x).val.1 = i.2
        rwa [show f (unaryPair O a) = (e x).val from unaryTotalMap_apply e x] at hr, ha, rfl⟩
    · rintro ⟨hl, b, hr, ha, hb⟩
      exact ⟨ha, hl, by simpa only [f, unaryTotalMap_apply e ⟨_, ha⟩, hb] using hr⟩
  · intro i t u
    let D := unaryChartSourceFiber O e (piece i) t u
    let p (x : K) := (f (x,t)).1
    let q (y : K) := (g (y,u)).1
    have data (x) (hx : x ∈ D) :
        (x,t) ∈ A ∧ (p x,u) ∈ B ∧ (f (x,t)).2 = u ∧ g (p x,u) = (x,t) ∧
        lc x = i.1 ∧ rc (p x) = i.2 := by
      obtain ⟨a, ha, ⟨_, hc, hd⟩, htag⟩ := hx
      have heq : f (x,t) = (e a).val := ha ▸ unaryTotalMap_apply e a
      have hy : (e a).val = (p x,u) := Prod.ext (congrArg (fun z => z.1) heq.symm) htag
      have hinv : g (p x,u) = (x,t) := by
        rw [← hy, show g (e a).val = (e.symm (e a)).val from unaryTotalMap_apply e.symm _,
          e.symm_apply_apply, ha]
      exact ⟨ha ▸ a.property, hy ▸ (e a).property, (congrArg Prod.snd heq).trans htag, hinv,
        (congrArg (fun z => lc z.1) ha).symm.trans hc,
        (congrArg (fun z => rc (f z).1) ha).symm.trans hd⟩
    have inv (x) (hx : x ∈ D) : q (p x) = x :=
      congrArg Prod.fst (data x hx).2.2.2.1
    have inv' : LeftInvOn p q (p '' D) := (show LeftInvOn q p D from inv).rightInvOn_image
    have hinj := (show LeftInvOn q p D from inv).injOn
    refine ⟨p, q, ⟨⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩, ⟨inv, inv'⟩, ?_, ?_⟩, ?_⟩
    · apply unary_concentric he hs hinj
      intro c r hr sub
      by_contra bad
      obtain ⟨a, ha, ha'⟩ := hC t u c r hr
        (fun x hx => ⟨(data x (sub hx)).1, (data x (sub hx)).2.2.1⟩) bad
      exact unaryDisc_misses_center_code he hs hr
        (fun x hx => (data x (sub hx)).2.2.2.2.1) a ha ha'
    · apply unary_concentric he hs (show LeftInvOn p q (p '' D) from inv').injOn
      intro c r hr sub
      have hsub : openDisc O c r ⊆ {y | (y,u) ∈ B ∧ (g (y,u)).2 = t} := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := sub hy
        exact ⟨(data x hx).2.1, congrArg Prod.snd (data x hx).2.2.2.1⟩
      by_contra bad
      obtain ⟨a, ha, ha'⟩ := hE u t c r hr hsub bad
      exact unaryDisc_misses_center_code he hs hr (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := sub hy
        exact (data x hx).2.2.2.2.2) a ha ha'
    · intro x _ ht _
      change (f (x.val.1,t)).1 = (e x).val.1
      rw [show (x.val.1,t) = x.val from Prod.ext rfl ht.symm]
      exact congrArg Prod.fst (unaryTotalMap_apply e x)

/-- **Lemma 4.31, first part** (the first paper's Lemma 5.10). -/
theorem lemma_4_31 {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) {r r' : ℕ}
    {A : Set ((Fin 1 → K) × (Fin r → RV0 O))} {B : Set ((Fin 1 → K) × (Fin r' → RV0 O))}
    {f : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin r' → RV0 O)} (hinj : InjOn f A)
    (himg : f '' A = B) (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    ∃ (ra rb : ℕ) (TA : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin ra → RV0 O))
      (TB : (Fin 1 → K) × (Fin r' → RV0 O) → (Fin 1 → K) × (Fin rb → RV0 O)),
      IsSpecialCovariant S .pseudo A TA ∧ IsSpecialCovariant S .pseudo B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      ∀ x ∈ A, ∀ y ∈ A, (polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
        polydiscRVMap O (TB (f x)) = polydiscRVMap O (TB (f y))) := by
  classical
  have hA := IntegrationTCVF.Section4.mixedPred_graph_domain hf
  have hB := himg ▸ IntegrationTCVF.Section4.mixedPred_image hf
  by_cases small : ∃ eps : K, eps ≠ 0 ∧ O.valuation eps < 1
  swap
  · have rvInj : Function.Injective (rv O) := by
      intro x y h
      by_cases hy : y = 0
      · subst y
        exact (rv_eq_zero_iff O).mp (h.trans (map_zero _))
      by_contra hxy
      have hl := (rv_eq_rv_iff_valuation O hy).mp h
      refine small ⟨(x - y) / y, div_ne_zero (sub_ne_zero.mpr hxy) hy, ?_⟩
      rw [map_div₀]
      exact (div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy))).2 hl
    have inj {n : ℕ} : Function.Injective
        (polydiscRVMap O : Pair₁ n → _) := fun x y h =>
      Prod.ext (funext fun i => rvInj (congrFun (congrArg Prod.fst h) i))
        (congrArg (fun z : (Fin 1 → RV0 O) × (Fin n → RV0 O) => z.2) h)
    have fixed {n : ℕ} (D : Set (Pair₁ n)) : rvHull O D = D := by
      refine subset_antisymm ?_ (subset_rvHull O _)
      rintro x ⟨y, hy, he⟩
      exact (inj he).symm ▸ hy
    refine ⟨r, r', id, id, .id A trivial, .id B trivial, ?_, ?_, fun x hx y hy => ?_⟩
    · simpa only [image_id] using fixed A
    · simpa only [image_id] using fixed B
    · exact ⟨fun eq => congrArg (polydiscRVMap O ∘ f) (inj eq),
        fun eq => congrArg (polydiscRVMap O) (hinj hx hy (inj eq))⟩
  obtain ⟨eps, heps, hsmall⟩ := small
  obtain ⟨minusOne, hm⟩ := Pin.minusOne
  obtain ⟨F, hF⟩ := Pin.fieldTerms
  let u (n : ℕ) := simultaneousUnaryPoint (O := O) (id : Fin n → Fin n)
  let lift {n : ℕ} (a : K × (Fin n → RV0 O)) : Pair₁ n := (fun _ => a.1, a.2)
  have hl {n : ℕ} (x : Pair₁ n) : lift (u n x) = x :=
    Prod.ext (funext fun i => by rw [Fin.eq_zero i]; rfl) rfl
  have hu {n : ℕ} (a : K × (Fin n → RV0 O)) : u n (lift a) = a := rfl
  have inj {n : ℕ} : Function.Injective (u n) :=
    (show Function.LeftInverse lift (u n) from hl).injective
  let A₁ := lift ⁻¹' A
  let B₁ := lift ⁻¹' B
  have defLift {n : ℕ} {D : Set (Pair₁ n)}
      (hD : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ D)) :
      UnaryPullbackDefinable O hO.out P S (lift ⁻¹' D) := by
    convert hD.to_set using 1
    exact Set.ext fun a => by change lift (u n (a .vf, a .rv)) ∈ D ↔ _; rw [hl]; rfl
  have hmap : MapsTo f A B := fun x hx => himg ▸ mem_image_of_mem f hx
  let ef (x : A₁) : B₁ := ⟨u r' (f (lift x.val)), by
    change lift (u r' (f (lift x.val))) ∈ B
    rw [hl]
    exact hmap x.property⟩
  let e : A₁ ≃ B₁ := Equiv.ofBijective ef (by
    constructor
    · intro x y eq
      exact Subtype.ext (congrArg (u r) (hinj x.property y.property
        (inj (congrArg Subtype.val eq))) |> fun h => by simpa only [hu] using h)
    · intro y
      obtain ⟨x, hx, hxy⟩ := (show lift y.val ∈ f '' A from himg.symm ▸ y.property)
      refine ⟨⟨u r x, by change lift (u r x) ∈ A; rwa [hl]⟩, Subtype.ext ?_⟩
      change u r' (f (lift (u r x))) = y.val
      rw [hl, hxy, hu])
  have graph : UnaryMixedGraphDefinable O hO.out P S e := by
    apply MixedPred.to_relation (hf.congr fun v t => ?_)
    let x := (v ∘ Sum.inl, t ∘ Sum.inl)
    let y := (v ∘ Sum.inr, t ∘ Sum.inr)
    change x ∈ A ∧ f x = y ↔
      ∃ hx : lift (u r x) ∈ A, u r' (f (lift (u r x))) = u r' y
    rw [hl]
    exact ⟨fun ⟨hx, hxy⟩ => ⟨hx, congrArg (u r') hxy⟩,
      fun ⟨hx, he⟩ => ⟨hx, inj he⟩⟩
  obtain ⟨I, hI, A₂, a, sa, fullA, ga⟩ := exists_unary_pullback Pin charts A₁ (defLift hA)
  obtain ⟨J, hJ, B₂, b, sb, fullB, gb⟩ := exists_unary_pullback Pin charts B₁ (defLift hB)
  let := hI
  let := hJ
  let e₂ := a.symm.trans (e.trans b)
  have ge₂ : UnaryMixedGraphDefinable O hO.out P S e₂ :=
    unaryMixedGraph_trans O hO.out P S a.symm (e.trans b)
      (unaryMixedGraph_symm O hO.out P S a ga)
      (unaryMixedGraph_trans O hO.out P S e b graph gb)
  have da := unary_mixed_image_definable O hO.out P S a ga
  have db := unary_mixed_image_definable O hO.out P S b gb
  obtain ⟨H, hH, ⟨partition⟩⟩ :=
    unary_chart_partition charts heps hsmall F minusOne hm hF e₂ ge₂
  let := hH
  obtain ⟨I', hI', A₃, n, sn, gn, fullA₃, chart, forward⟩ :=
    normalize_unary_source O hO.out P S e₂ partition F minusOne hm hF
      charts.saturatedCenters charts.immediate da fullA ge₂
  let := hI'
  let e₃ := n.symm.trans e₂
  have ge₃ : UnaryMixedGraphDefinable O hO.out P S e₃ :=
    unaryMixedGraph_trans O hO.out P S n.symm e₂
      (unaryMixedGraph_symm O hO.out P S n gn) ge₂
  obtain ⟨_, _, _, _, _, _, s, t, ss, st, _, _, fa, fb, fw, bw, _⟩ :=
    definable_simultaneous_preparation_on_pullbacks O hO.out P S F minusOne hm hF e₃
      (unary_mixed_image_definable O hO.out P S n gn) db ge₃ fullA₃ fullB chart forward
      (charts.saturatedCenters _ inferInstance) charts.immediate
  let a' := a.trans (n.trans s)
  let b' := b.trans t
  have aMap : MapsTo (u r) A A₁ := fun x hx => (hl x).symm ▸ hx
  have bMap : MapsTo (u r') B B₁ := fun x hx => (hl x).symm ▸ hx
  have reflect {n : ℕ} {x y : Pair₁ n} (he : unaryMixedLabel O (u n x) =
      unaryMixedLabel O (u n y)) : polydiscRVMap O x = polydiscRVMap O y :=
    unary_label_ext (congrArg Prod.fst he) (congrArg (fun p => p.2) he)
  obtain ⟨ra, TA, hTA, hfullA, labA⟩ :=
    encodedFocusChain_special F minusOne hm hF
      (encodedFocusChain_trans sa (encodedFocusChain_trans sn ss)) fa id hA aMap
      (fun x hx => ⟨lift x, hx, hu x⟩) (fun _ _ _ _ => reflect)
  obtain ⟨rb, TB, hTB, hfullB, labB⟩ :=
    encodedFocusChain_special F minusOne hm hF (encodedFocusChain_trans sb st) fb id hB bMap
      (fun x hx => ⟨lift x, hx, hu x⟩) (fun _ _ _ _ => reflect)
  refine ⟨ra, rb, TA, TB, hTA, hTB, hfullA, hfullB, fun x hx y hy => ?_⟩
  rw [labA x hx y hy, labB (f x) (hmap hx) (f y) (hmap hy)]
  let g := s.symm.trans (e₃.trans t)
  have gval (x : A₁) : g (a' x) = b' (e x) := by
    simp only [g, a', b', e₃, e₂, Equiv.trans_apply, Equiv.symm_apply_apply]
  have ginv (x : A₁) : g.symm (b' (e x)) = a' x := by rw [← gval, g.symm_apply_apply]
  have ex (x : Pair₁ r) (hx : x ∈ A) :
      e ⟨u r x, aMap hx⟩ = ⟨u r' (f x), bMap (hmap hx)⟩ := by
    apply Subtype.ext
    change u r' (f (lift (u r x))) = u r' (f x)
    rw [hl]
  rw [← ex x hx, ← ex y hy]
  let x' : A₁ := ⟨u r x, aMap hx⟩
  let y' : A₁ := ⟨u r y, aMap hy⟩
  have fwd (h : unaryMixedLabel O (a' x').val = unaryMixedLabel O (a' y').val) :
      unaryMixedLabel O (g (a' x')).val = unaryMixedLabel O (g (a' y')).val :=
    fw (a' x') (a' y') h
  have bwd (h : unaryMixedLabel O (b' (e x')).val = unaryMixedLabel O (b' (e y')).val) :
      unaryMixedLabel O (g.symm (b' (e x'))).val = unaryMixedLabel O (g.symm (b' (e y'))).val :=
    bw (b' (e x')) (b' (e y')) h
  exact ⟨fun h => by simpa only [gval] using fwd h,
    fun h => by simpa only [ginv] using bwd h⟩

variable {r q : ℕ}

local notation "Point" r => (Fin 1 → K) × (Fin r → RV0 O)

/-- The step centred at a point on a single regularized unary polydisc. -/
private def unaryProperStep (lead : Fin r) (p : Pair₁ r) (e : K) : Centripetal O 0 r where
  coord := 0
  lead := lead
  locus := {polydiscRVMap O p}
  focus := fun _ => p.1 0
  radiusOther := fun _ => O.valuation (p.1 0)
  radiusFocus := fun _ => O.valuation (p.1 0)
  aperture := O.valuation e
  center := rv O e
  liftPoint := e

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A centred unary lift is valid on a regularized proper pullback. -/
private theorem unaryProperStep_valid {lead : Fin r} {p : Pair₁ r} {e : K}
    {A : Set (Pair₁ r)} (hp : p ∈ A) (hp0 : p.1 0 ≠ 0)
    (he0 : e ≠ 0) (he : O.valuation e ≤ 1) (hA : IsProperInvariant O A)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A)) (hpb : rvHull O A = A)
    (hreg : ∀ x ∈ A, x.2 lead = rv O (x.1 0)) :
    (unaryProperStep lead p e).Valid .proper A := by
  classical
  have hpn : O.valuation (p.1 0) ≠ 0 := (Valuation.ne_zero_iff _).2 hp0
  refine
    { regular := hreg
      locus_subset := by simpa [unaryProperStep] using mem_image_of_mem (polydiscRVMap O) hp
      focus_update := fun _ _ => rfl
      focus_rv := ?_
      invariant := ?_
      covariant := fun _ _ _ _ _ _ _ _ => sameClass_refl _ _
      aperture_le := he
      aperture_radius := ?_
      center_value := unsignedValue_rv O e
      liftPoint_rv := rfl
      kind_spec := ⟨(Valuation.ne_zero_iff _).2 he0, fun _ _ => ⟨hpn, hpn⟩, hA, hdb⟩ }
  · exact fun _ _ hl => (unary_label_vf hl).symm
  · rintro u hu
    obtain rfl : u = polydiscRVMap O p := hu
    have hpart : {a | (a, p.2) ∈ A ∧ rv O ∘ a = rv O ∘ p.1} =
        {a | rv O (a 0) = rv O (p.1 0)} := Set.ext fun a =>
      ⟨fun h => congrFun h.2 0, fun h =>
        ⟨hpb ▸ ⟨p, hp, unary_label_ext h.symm rfl⟩, unaryExt h⟩⟩
    change IsInvariant O (fun i : Fin 1 => if i = 0 then _ else _)
      {a | (a, p.2) ∈ A ∧ rv O ∘ a = rv O ∘ p.1}
    rw [hpart]
    simp only [unaryProperStep, ite_self]
    refine (isInvariant_const_iff hpn).2 fun a ha b hb => ?_
    have ha' : rv O (a 0) = rv O (p.1 0) := ha
    have hval : O.valuation (a 0) = O.valuation (p.1 0) := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) ha'
    have ha0 : a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (hval ▸ hpn)
    exact ((rv_eq_rv_iff_valuation O ha0).2 (hval ▸ hb 0)).trans ha'
  · rintro u (rfl : u = polydiscRVMap O p)
    simpa only [unaryProperStep, polydiscRVMap, Function.comp_apply, unsignedValue_rv, mul_one]
      using mul_le_mul_of_nonneg_left he (zero_le : 0 ≤ O.valuation (p.1 0))

/-- The step data are definable when the centre and aperture belong to the base. -/
private theorem unaryProperStep_definable {S : SortedSubstructure M₀}
    {lead : Fin r} {p : Pair₁ r} {e : K} (hp : p.1 0 ∈ S.carrier .vf)
    (ht : ∀ i, p.2 i ∈ S.carrier .rv) (he : e ∈ S.carrier .vf) :
    CentripetalDefinable S (unaryProperStep lead p e) := by
  have hloc : MixedPred (O := O) (J := L) (P := P) S (I := Empty)
      (R := Fin 1 ⊕ Fin r) (fun _ t =>
        (t ∘ Sum.inl, t ∘ Sum.inr) ∈ (unaryProperStep lead p e).locus) := by
    refine (MixedPred.iInter (fun i : Fin 1 ⊕ Fin r =>
      mixedPred_rv_eq_param i (Sum.elim (rv O ∘ p.1) p.2 i) ?_)).congr ?_
    · exact Sum.rec (fun i => Fin.eq_zero i ▸ rv_mem_of_vf_mem hp) ht i
    · intro v t
      change (∀ i, t i = Sum.elim (rv O ∘ p.1) p.2 i) ↔
        (t ∘ Sum.inl, t ∘ Sum.inr) = (rv O ∘ p.1, p.2)
      simp only [Prod.ext_iff, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply]
  have hrad := mixedPred_centerStep_radius hloc hp
  refine ⟨hloc, ?_, hrad, hrad, rv_mem_of_vf_mem he, he⟩
  exact SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
    (Var := VRVars (Fin 1 ⊕ Unit) (Fin r)) .vf (.inr ()) ⟨p.1 0, hp⟩

omit hO in
/-- The collapse condition is membership in the open disc selected by the aperture. -/
private theorem unaryProperStep_collapsed_iff {lead : Fin r} {p x : Pair₁ r} {e : K}
    (hp0 : p.1 0 ≠ 0) (he0 : e ≠ 0) :
    (unaryProperStep lead p e).Collapsed x ↔
      polydiscRVMap O x = polydiscRVMap O p ∧
        O.valuation (x.1 0 - p.1 0) < O.valuation (p.1 0 * e) := by
  change (polydiscRVMap O x = polydiscRVMap O p ∧
    SameClass O (O.valuation (x.1 0) * O.valuation e) (x.1 0) (p.1 0)) ↔ _
  refine and_congr_right fun h => ?_
  have heq := congrArg (unsignedValue O) (unary_label_vf h)
  rw [unsignedValue_rv, unsignedValue_rv] at heq
  rw [heq, ← map_mul, sameClass_iff ((map_ne_zero _).2 (mul_ne_zero hp0 he0))]

omit hO in
open Classical in
/-- The moved leading term is constant on the collapsed disc and records the offset outside it. -/
private theorem unaryProperStep_lift_rv {lead : Fin r} {p x : Pair₁ r} {e : K}
    (hp0 : p.1 0 ≠ 0) (he0 : e ≠ 0) :
    let T := unaryProperStep lead p e
    rv O ((T.lift x).1 0) = (if T.Collapsed x then rv O (p.1 0 * e) else
      if T.InLocus x then rv O (x.1 0 - p.1 0) else rv O (x.1 0)) := by
  classical
  intro T
  change (rv O (x.1 0 - (if T.Collapsed x then p.1 0 * (1 - e)
    else if T.InLocus x then p.1 0 else 0))) = _
  by_cases hc : T.Collapsed x
  · simp only [ite_eq_left hc]
    apply (rv_eq_rv_iff_valuation O (mul_ne_zero hp0 he0)).2
    rw [show x.1 0 - p.1 0 * (1 - e) - p.1 0 * e = x.1 0 - p.1 0 by ring]
    exact ((unaryProperStep_collapsed_iff hp0 he0).1 hc).2
  · by_cases hl : T.InLocus x <;> simp [hc, hl]

omit hO in
open Classical in
private theorem unary_clause_eq {p q : Prop} :
    (if p then rv O 2 else rv O 1) = (if q then rv O 2 else rv O 1) ↔ (p ↔ q) := by
  have h : rv O 2 ≠ 1 := by simpa using rv_two_ne_rv_one O
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, h, h.symm]

omit hO in
/-- A lifted label records the original polydisc, the collapse branch, and the new leading term. -/
private theorem unaryProperStep_label_iff {lead : Fin r} {p x y : Pair₁ r} {e : K}
    (hp0 : p.1 0 ≠ 0) (he0 : e ≠ 0)
    (hx : x.2 lead = rv O (x.1 0)) (hy : y.2 lead = rv O (y.1 0)) :
    let T := unaryProperStep lead p e
    polydiscRVMap O (T.lift x) = polydiscRVMap O (T.lift y) ↔
      polydiscRVMap O x = polydiscRVMap O y ∧ (T.Collapsed x ↔ T.Collapsed y) ∧
      (T.InLocus x → ¬ T.Collapsed x →
        rv O (x.1 0 - p.1 0) = rv O (y.1 0 - p.1 0)) := by
  classical
  intro T
  have ht : ∀ z, (T.lift z).2 =
      Fin.snoc z.2 (if T.Collapsed z then rv O 2 else rv O 1) := fun _ => rfl
  have hin (h : polydiscRVMap O x = polydiscRVMap O y) :
      T.InLocus x ↔ T.InLocus y := by simp only [Centripetal.InLocus, h]
  have hrv (z : Pair₁ r) : rv O ((T.lift z).1 0) =
      (if T.Collapsed z then rv O (p.1 0 * e) else
        if T.InLocus z then rv O (z.1 0 - p.1 0) else rv O (z.1 0)) :=
    unaryProperStep_lift_rv hp0 he0
  constructor
  · intro h
    have hrs := unary_label_tags h
    rw [ht, ht, Fin.snoc_inj] at hrs
    obtain ⟨hs, hlast⟩ := hrs
    have hold := unary_label_ext (hx.symm.trans ((congrFun hs lead).trans hy)) hs
    have hcollapse := unary_clause_eq.mp hlast
    refine ⟨hold, hcollapse, fun hl hc => ?_⟩
    have hfield := unary_label_vf h
    rw [hrv, hrv] at hfield
    have hcy : ¬T.Collapsed y := fun h => hc (hcollapse.2 h)
    simpa [hl, hc, (hin hold).1 hl, hcy] using hfield
  · rintro ⟨hold, hcollapse, hoff⟩
    refine unary_label_ext ?_ ?_
    · rw [hrv, hrv, ← hcollapse, ← hin hold]
      split_ifs with hc hl
      · rfl
      · exact hoff hl hc
      · exact unary_label_vf hold
    · rw [ht, ht, unary_label_tags hold, unary_clause_eq.2 hcollapse]

/-- A unary point with named coordinates is a definable singleton. -/
private theorem unarySingleton_definable {S : SortedSubstructure M₀} {x : Pair₁ r}
    (hv : x.1 0 ∈ S.carrier .vf) (ht : ∀ i, x.2 i ∈ S.carrier .rv) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ ({x} : Set _)) := by
  have h : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Fin r)
      (fun v _ => v 0 = x.1 0) :=
    SortedDefinableOver.coordinate_eq_parameter (Var := VRVars (Fin 1) (Fin r)) .vf 0 ⟨_,hv⟩
  exact (MixedPred.and h (MixedPred.iInter fun i => mixedPred_rv_eq_param i _ (ht i))).congr
    fun v t => ⟨fun ⟨hv', ht'⟩ => Prod.ext (unaryExt hv') (funext ht'),
      fun he => ⟨congrFun (congrArg Prod.fst he) 0, congrFun (congrArg Prod.snd he)⟩⟩

/-- A point of a finite definable unary set has its field and tag coordinates in the base. -/
private theorem finiteUnaryPoints_mem_base {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {r : ℕ} {X : Set (Pair₁ r)} (hfin : X.Finite)
    (hX : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ X)) :
    ∀ x ∈ X, x.1 0 ∈ S.carrier .vf ∧ ∀ i, x.2 i ∈ S.carrier .rv := by
  let G := {x ∈ X | x.1 0 ∈ S.carrier .vf ∧ ∀ i, x.2 i ∈ S.carrier .rv}
  let : Finite G := (hfin.subset inter_subset_left).to_subtype
  have hG : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∉ G) :=
    (MixedPred.iInter fun g : G =>
      (unarySingleton_definable g.property.2.1 g.property.2.2).not).congr fun v t =>
        ⟨fun h hg => h ⟨_, hg⟩ rfl, fun h g hg => h (hg.symm ▸ g.property)⟩
  let point (v : Fin (1 + r) → K) : Pair₁ r := (v ∘ Fin.castAdd r, rv O ∘ v ∘ Fin.natAdd 1)
  have hpoint : MixedPred (O := O) (J := L) (P := P) S (R := Empty)
      (fun v _ => point v ∈ X ∧ point v ∉ G) := by
    have h := ((hX.and hG).comap (I' := Fin (1 + r) ⊕ Empty) (R' := Empty ⊕ Fin r)
      (Sum.inl ∘ Fin.castAdd r) Sum.inr).and (MixedPred.iInter fun i : Fin r =>
        mixedPred_rv_eq (S := S) (.inl (Fin.natAdd 1 i)) (.inr i))
    refine h.exists_mixed.congr fun v _ => ?_
    change (∃ _ : Empty → K, ∃ t : Fin r → RV0 O,
      ((v ∘ Fin.castAdd r,t) ∈ X ∧ (v ∘ Fin.castAdd r,t) ∉ G) ∧
        (∀ i, t i = (point v).2 i)) ↔ _
    exact ⟨fun ⟨_, t, ht, he⟩ => (show (v ∘ Fin.castAdd r,t) = point v from
      Prod.ext rfl (funext he)) ▸ ht, fun h => ⟨Empty.elim, _, h, fun _ => rfl⟩⟩
  intro x hx
  by_contra hn
  choose v hv using fun i => rv_surjective O (x.2 i)
  have he : point (Fin.append x.1 v) = x :=
    Prod.ext (funext fun i => Fin.append_left _ _ i)
      (funext fun i => (congrArg (rv O) (Fin.append_right x.1 v i)).trans (hv i))
  obtain ⟨w, hw, hmem⟩ := exists_base_point pts hpoint
    ⟨Fin.append x.1 v, he.symm ▸ hx, fun h => hn (he ▸ h).2⟩
  exact hmem.2 ⟨hmem.1, hw (Fin.castAdd r 0), fun i => rv_mem_of_vf_mem (hw (Fin.natAdd 1 i))⟩

/-- The proper label classes are the frozen caps and the current pseudo classes off those caps. -/
private def FreezesCaps {X D E C : Type*} (p : X → D) (q : X → E) (key : X → C)
    (frozen : Set C) : Prop :=
  ∀ x y, q x = q y ↔
    (key x ∈ frozen ∧ key x = key y) ∨
      (key x ∉ frozen ∧ key y ∉ frozen ∧ p x = p y)

/-- Processing one active polydisc adds its cap to the frozen classes. -/
private theorem freezesCaps_insert {X D D' E E' C U : Type*} {p : X → D} {p' : X → D'}
    {q : X → E} {q' : X → E'} {key : X → C} {frozen : Set C}
    {c : C} {a : D} {b : E} {u : X → U} (_hc : c ∉ frozen)
    (h : FreezesCaps p q key frozen)
    (hcap : ∀ x, key x = c → p x = a)
    (hactive : ∀ x, q x = b ↔ key x ∉ frozen ∧ p x = a)
    (hp : ∀ x y, key x ∉ frozen → key y ∉ frozen →
      (p' x = p' y ↔ p x = p y ∧ (p x = a → u x = u y)))
    (hq : ∀ x y, q' x = q' y ↔ q x = q y ∧ (key x = c ↔ key y = c) ∧
      (q x = b → key x ≠ c → u x = u y)) :
    FreezesCaps p' q' key (insert c frozen) := by
  intro x y
  simp only [mem_insert_iff]
  rw [hq, h]
  grind only

/-- Matching frozen caps and matching pseudo labels give matching proper labels. -/
private theorem freezesCaps_pair {X Y D D' E E' C : Type*}
    {p : X → D} {p' : Y → D'} {q : X → E} {q' : Y → E'} {key : X → C} {key' : Y → C}
    {frozen : Set C} {f : X → Y} (h : FreezesCaps p q key frozen)
    (h' : FreezesCaps p' q' key' frozen) (hk : ∀ x, key' (f x) = key x)
    (hp : ∀ x y, p x = p y ↔ p' (f x) = p' (f y)) :
    ∀ x y, q x = q y ↔ q' (f x) = q' (f y) := by
  intro x y
  rw [h, h', hk, hk, hp]

/-- A tagged aperture disc is defined by the tag and the valuation of the offset. -/
private def unaryCap (p : Pair₁ r) (e : K) (x : Pair₁ r) : Prop :=
  x.2 = p.2 ∧ O.valuation (x.1 0 - p.1 0) < O.valuation (p.1 0 * e)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unaryCap_label {p x : Pair₁ r} {e : K}
    (hp : p.1 0 ≠ 0) (he : O.valuation e ≤ 1) (h : unaryCap p e x) :
    polydiscRVMap O x = polydiscRVMap O p := by
  refine Prod.ext (unaryExt ((rv_eq_rv_iff_valuation O hp).2 (h.2.trans_le ?_))) h.1
  simpa only [map_mul, mul_one] using
    mul_le_mul_of_nonneg_left he (zero_le : 0 ≤ O.valuation (p.1 0))

/-- Membership in a cap has a definable test in the point and aperture coordinates. -/
private theorem mixedPred_unaryCap {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    {p : Pair₁ r} (hp : p.1 0 ∈ S.carrier .vf) (ht : ∀ i, p.2 i ∈ S.carrier .rv)
    {I R : Type} (vmap : Fin 1 → I) (tmap : Fin r → R) (j : I) :
    MixedPred (O := O) (J := L) (P := P) S
      (fun v t => unaryCap p (v j) (v ∘ vmap, t ∘ tmap)) := by
  let Q : Set K := {p.1 0}
  let c : (convexLanguage L).Term (Q ⊕ Fin 2) := .var (.inl ⟨p.1 0, rfl⟩)
  have htag : MixedPred (O := O) (J := L) (P := P) S (I := I)
      (fun _ t => t ∘ tmap = p.2) :=
    (MixedPred.iInter fun i => mixedPred_rv_eq_param (tmap i) (p.2 i) (ht i)).congr
      (fun _ _ => ⟨fun h => funext h, congrFun⟩)
  refine htag.and ((mixedPredS_val_le hF (singleton_subset_iff.mpr hp)
    (cMul F.toFieldTerms c (.var (.inr 1))) (cSub F.toFieldTerms (.var (.inr 0)) c)
    ![vmap 0, j]).not.congr fun _ _ => ?_)
  simp [c, realize_cMul hF.toInterpretsFieldTerms, realize_cSub hF.toInterpretsFieldTerms]

/-- The matched-aperture condition on a definable graph has a witness in the base. -/
private theorem exists_matched_base_apertures {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    {p : Pair₁ r} {p' : Pair₁ q} (hp : p.1 0 ∈ S.carrier .vf) (hp0 : p.1 0 ≠ 0)
    (ht : ∀ i, p.2 i ∈ S.carrier .rv)
    (hp' : p'.1 0 ∈ S.carrier .vf) (ht' : ∀ i, p'.2 i ∈ S.carrier .rv)
    {Extra : (Fin 2 → K) → Prop}
    (hextra : MixedPred (O := O) (J := L) (P := P) S (R := Empty) (fun v _ => Extra v))
    (hex : ∃ e : Fin 2 → K, (∀ i, e i ≠ 0 ∧ O.valuation (e i) ≤ 1) ∧ Extra e ∧
      ∀ x ∈ A, unaryCap p (e 0) x ↔ unaryCap p' (e 1) (f x)) :
    ∃ e : Fin 2 → K, (∀ i, e i ∈ S.carrier .vf) ∧
      (∀ i, e i ≠ 0 ∧ O.valuation (e i) ≤ 1) ∧ Extra e ∧
      ∀ x ∈ A, unaryCap p (e 0) x ↔ unaryCap p' (e 1) (f x) := by
  refine exists_base_point pts ?_ hex
  have hb (i : Fin 2) : MixedPred (O := O) (J := L) (P := P) S (R := Empty)
      (fun v : Fin 2 → K => fun _ => O.valuation (v i) ≤ 1) := by
    let Q : Set K := {p.1 0}
    let c : (convexLanguage L).Term (Q ⊕ Fin 1) := .var (.inl ⟨p.1 0, rfl⟩)
    refine (mixedPredS_val_le hF (singleton_subset_iff.mpr hp)
      (cMul F.toFieldTerms (.var (.inr 0)) c) c ![i]).congr fun v _ => ?_
    simp only [c, realize_cMul hF.toInterpretsFieldTerms, Term.realize_var]
    change O.valuation (v i * p.1 0) ≤ O.valuation (p.1 0) ↔ O.valuation (v i) ≤ 1
    rw [map_mul]
    conv_lhs => rhs; rw [← one_mul (O.valuation (p.1 0))]
    exact mul_le_mul_iff_left₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hp0))
  refine (MixedPred.iInter fun i => (MixedPred.eq_zero hF i).not.and (hb i)).and
    (hextra.and ?_)
  let V := Fin 2 ⊕ (Fin 1 ⊕ Fin 1)
  let R := Empty ⊕ (Fin r ⊕ Fin q)
  have hA := mixedPred_unaryCap hF hp ht (I := V) (R := R)
    (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (.inl 0)
  have hB := mixedPred_unaryCap hF hp' ht' (I := V) (R := R)
    (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) (.inl 1)
  have h := (hf.comap (Sum.inr : Fin 1 ⊕ Fin 1 → V)
    (Sum.inr : Fin r ⊕ Fin q → R)).and ((hA.imp hB).and (hB.imp hA)).not
  refine (h.exists_mixed (Y := Fin 1 ⊕ Fin 1) (Z := Fin r ⊕ Fin q)).not.congr fun v _ => ?_
  constructor
  · intro hn x hx
    by_contra hno
    exact hn ⟨Sum.elim x.1 (f x).1, Sum.elim x.2 (f x).2,
      ⟨hx, rfl⟩, fun hyes => hno ⟨hyes.1, hyes.2⟩⟩
  · rintro h ⟨w, s, ⟨hx, he⟩, hn⟩
    apply hn
    change (unaryCap p (v 0) (w ∘ Sum.inl, s ∘ Sum.inl) →
      unaryCap p' (v 1) (w ∘ Sum.inr, s ∘ Sum.inr)) ∧
      (unaryCap p' (v 1) (w ∘ Sum.inr, s ∘ Sum.inr) →
        unaryCap p (v 0) (w ∘ Sum.inl, s ∘ Sum.inl))
    change f (w ∘ Sum.inl, s ∘ Sum.inl) = (w ∘ Sum.inr, s ∘ Sum.inr) at he
    rw [← he]
    exact ⟨(h _ hx).mp, (h _ hx).mpr⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Regularization preserves equality of polydisc labels. -/
private theorem unaryRegularize_label_iff {x y : Pair₁ r} :
    polydiscRVMap O (regularize O x) = polydiscRVMap O (regularize O y) ↔
      polydiscRVMap O x = polydiscRVMap O y := by
  constructor
  · intro h
    have hv : rv O ∘ x.1 = rv O ∘ y.1 := congrArg Prod.fst h
    exact Prod.ext hv (funext fun i => by
      simpa only [polydiscRVMap, regularize, Fin.append_right] using
        congrFun (congrArg Prod.snd h) (Fin.natAdd 1 i))
  · intro h
    have hv : rv O ∘ x.1 = rv O ∘ y.1 := congrArg Prod.fst h
    exact Prod.ext hv (congrArg
      (fun p : (Fin 1 → RV0 O) × (Fin r → RV0 O) => Fin.append p.1 p.2) h)

/-- Regularization followed by the lift at the selected unary polydisc. -/
private def unaryProperLift (p : Pair₁ r) (e : K) : Pair₁ r → Point ((1 + r) + 1) :=
  (unaryProperStep (Fin.castAdd r 0) (regularize O p) e).lift ∘ regularize O

/-- This lift is a continuous proper step whose image is a doubly bounded pullback. -/
private theorem unaryProperLift_properties {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    {p : Pair₁ r} {e : K} {A : Set (Pair₁ r)} (hp : p ∈ A)
    (hpS : p.1 0 ∈ S.carrier .vf) (htS : ∀ i, p.2 i ∈ S.carrier .rv)
    (heS : e ∈ S.carrier .vf) (he0 : e ≠ 0) (he : O.valuation e ≤ 1)
    (hA : IsProperInvariant O A) (hdb : IsDoublyBoundedVF O (Prod.fst '' A))
    (hpb : rvHull O A = A) :
    IsContSpecialCovariant S .proper A (unaryProperLift p e) ∧
      rvHull O (unaryProperLift p e '' A) = unaryProperLift p e '' A ∧
      IsProperInvariant O (unaryProperLift p e '' A) ∧
      IsDoublyBoundedVF O (Prod.fst '' (unaryProperLift p e '' A)) := by
  have hreg : ∀ x ∈ regularize O '' A, x.2 (Fin.castAdd r 0) = rv O (x.1 0) := by
    rintro _ ⟨x, _, rfl⟩
    exact Fin.append_left (rv O ∘ x.1) x.2 0
  have hnz (x : Pair₁ r) (hx : x ∈ A) := unary_nonzero_of_doublyBounded hdb hx
  have hT := unaryProperStep_valid (mem_image_of_mem _ hp) (hnz p hp) he0 he
    (IsProperInvariant.regularize hA hdb)
    (show IsDoublyBoundedVF O (Prod.fst '' (regularize O '' A)) by rwa [image_image])
    (rvHull_regularize hpb) hreg
  have hdef := unaryProperStep_definable (lead := Fin.castAdd r 0) (p := regularize O p)
    hpS (unary_regularize_base hpS htS) heS
  refine ⟨.comp (.regularize A ⟨hA, hdb, hA.doublyBounded⟩)
    (.centripetal _ _ hT hdef (fun _ => continuousOn_const) hT.domain), ?_⟩
  unfold unaryProperLift
  rw [image_comp]
  exact ⟨Centripetal.isRVPullback_lift hT (rvHull_regularize hpb).le
    (by rintro _ ⟨x, hx, rfl⟩; exact hnz x hx),
    Centripetal.isProperInvariant_lift_image I hT hdef⟩

omit hO in
private theorem unaryProperLift_collapsed_iff {p x : Pair₁ r} {e : K}
    (hp0 : p.1 0 ≠ 0) (he0 : e ≠ 0) (he : O.valuation e ≤ 1) :
    (unaryProperStep (Fin.castAdd r 0) (regularize O p) e).Collapsed (regularize O x) ↔
      unaryCap p e x := by
  rw [unaryProperStep_collapsed_iff (p := regularize O p) hp0 he0, unaryRegularize_label_iff]
  exact ⟨fun ⟨h, hv⟩ => ⟨by simpa only [polydiscRVMap] using congrArg Prod.snd h, hv⟩,
    fun h => ⟨unaryCap_label hp0 he h, h.2⟩⟩

omit hO in
/-- The paired label test for a proper lift reads the old label, cap, and outside shift. -/
private theorem unaryProperLift_label_iff {p x y : Pair₁ r} {e : K}
    (hp0 : p.1 0 ≠ 0) (he0 : e ≠ 0) (he : O.valuation e ≤ 1) :
    polydiscRVMap O (unaryProperLift p e x) = polydiscRVMap O (unaryProperLift p e y) ↔
      polydiscRVMap O x = polydiscRVMap O y ∧ (unaryCap p e x ↔ unaryCap p e y) ∧
      (polydiscRVMap O x = polydiscRVMap O p → ¬ unaryCap p e x →
        rv O (x.1 0 - p.1 0) = rv O (y.1 0 - p.1 0)) := by
  have hlead (x : Pair₁ r) : (regularize O x).2 (Fin.castAdd r 0) =
      rv O ((regularize O x).1 0) := Fin.append_left (rv O ∘ x.1) x.2 0
  have h := unaryProperStep_label_iff (p := regularize O p) (e := e) hp0 he0 (hlead x) (hlead y)
  dsimp only at h
  unfold unaryProperLift
  simp only [Function.comp_apply]
  rw [h, unaryRegularize_label_iff]
  have hloc : (unaryProperStep (Fin.castAdd r 0) (regularize O p) e).InLocus (regularize O x) ↔
      polydiscRVMap O x = polydiscRVMap O p := unaryRegularize_label_iff
  rw [unaryProperLift_collapsed_iff hp0 he0 he, unaryProperLift_collapsed_iff hp0 he0 he, hloc]
  rfl

omit hO in
/-- Outside the cap, this lift subtracts the centre on the selected polydisc. -/
private theorem unaryProperLift_outside {p x : Pair₁ r} {e : K}
    (hp0 : p.1 0 ≠ 0) (he0 : e ≠ 0) (he : O.valuation e ≤ 1) (hc : ¬unaryCap p e x) :
    open Classical in
    (unaryProperLift p e x).1 0 = x.1 0 -
      (if polydiscRVMap O x = polydiscRVMap O p then p.1 0 else 0) := by
  classical
  let T := unaryProperStep (Fin.castAdd r 0) (regularize O p) e
  have hnc : ¬T.Collapsed (regularize O x) :=
    fun h => hc ((unaryProperLift_collapsed_iff hp0 he0 he).mp h)
  have hloc : T.InLocus (regularize O x) ↔ polydiscRVMap O x = polydiscRVMap O p :=
    unaryRegularize_label_iff
  change x.1 0 - (if T.Collapsed (regularize O x) then p.1 0 * (1 - e)
    else if T.InLocus (regularize O x) then p.1 0 else 0) = _
  simp only [hnc, hloc, ite_false]

omit hO in
/-- The proper lift at a single unfrozen key implements the update of the frozen classes. -/
private theorem freezesCaps_properLift {X D D' C : Type*} {w : X → Pair₁ r}
    {p : X → D} {p' : X → D'} {key : X → C} {frozen : Set C}
    {c : C} {a : D} {z : Pair₁ r} {e : K}
    (hz : z.1 0 ≠ 0) (he0 : e ≠ 0) (he : O.valuation e ≤ 1) (hc : c ∉ frozen)
    (h : FreezesCaps p (polydiscRVMap O ∘ w) key frozen)
    (hcap : ∀ x, key x = c ↔ unaryCap z e (w x))
    (hactive : ∀ x, polydiscRVMap O (w x) = polydiscRVMap O z ↔
      key x ∉ frozen ∧ p x = a)
    (hp : ∀ x y, key x ∉ frozen → key y ∉ frozen →
      (p' x = p' y ↔ p x = p y ∧ (p x = a →
        rv O ((w x).1 0 - z.1 0) = rv O ((w y).1 0 - z.1 0)))) :
    FreezesCaps p' (polydiscRVMap O ∘ unaryProperLift z e ∘ w) key (insert c frozen) := by
  refine freezesCaps_insert hc h (fun x hx => ?_) hactive hp (fun x y => ?_)
  · exact ((hactive x).1 (unaryCap_label hz he ((hcap x).1 hx))).2
  · simp only [Function.comp_apply, unaryProperLift_label_iff hz he0 he, ← hcap]

/-- The field coordinate and all tags of a base point remain in the base after a proper lift. -/
private theorem unaryProperLift_base_mem {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    {z x : Pair₁ r} {e : K} (hz : z.1 0 ∈ S.carrier .vf)
    (he : e ∈ S.carrier .vf) (hx : x.1 0 ∈ S.carrier .vf)
    (ht : ∀ i, x.2 i ∈ S.carrier .rv) :
    (unaryProperLift z e x).1 0 ∈ S.carrier .vf ∧
      ∀ i, (unaryProperLift z e x).2 i ∈ S.carrier .rv := by
  classical
  let B := vfReductOfSortedSubstructure O hO.out P S
  let W := subfieldOfFieldSubstructure F hF B
  have hW (a : K) : a ∈ W ↔ a ∈ S.carrier .vf :=
    mem_subfieldOfFieldSubstructure F hF B a
  let T := unaryProperStep (Fin.castAdd r 0) (regularize O z) e
  let y := regularize O x
  constructor
  · apply (hW _).1
    change x.1 0 - (if T.Collapsed y then z.1 0 * (1 - e)
      else if T.InLocus y then z.1 0 else 0) ∈ W
    refine W.sub_mem ((hW _).2 hx) ?_
    split_ifs
    · exact W.mul_mem ((hW _).2 hz) (W.sub_mem W.one_mem ((hW _).2 he))
    · exact (hW _).2 hz
    · exact W.zero_mem
  · change ∀ i, (@Fin.snoc (1 + r) (fun _ => RV0 O) y.2
      (if T.Collapsed y then rv O 2 else rv O 1)) i ∈ S.carrier .rv
    rw [Fin.forall_iff_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨?_, unary_regularize_base hx ht⟩
    split_ifs
    · exact rv_mem_of_vf_mem ((hW _).1 (natCast_mem W 2))
    · exact rv_mem_of_vf_mem ((hW _).1 W.one_mem)

open Classical in
/-- A finite family of active polydiscs can be processed with a separate aperture at each one. -/
private theorem freezesCaps_run {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {A : Set (Pair₁ r)} {g₀ : Pair₁ r → Pair₁ q}
    (hg₀ : IsContSpecialCovariant S .proper A g₀) (hAi : IsProperInvariant O (g₀ '' A))
    (hAdb : IsDoublyBoundedVF O (Prod.fst '' (g₀ '' A))) (hApb : rvHull O (g₀ '' A) = g₀ '' A)
    {D C : Type*} (p : A → D) (v : A → K) (key : A → C) (frozen : Set C)
    (h : FreezesCaps p (fun x : A => polydiscRVMap O (g₀ x.val)) key frozen)
    (hv : ∀ x : A, key x ∉ frozen → (g₀ x.val).1 0 = v x)
    (U : Finset D) (seed : D → A) (aperture : D → K) (focus : D → K)
    (hseed : ∀ a ∈ U, p (seed a) = a ∧ v (seed a) = focus a ∧
      key (seed a) ∉ frozen ∧ focus a ≠ 0)
    (hinj : Set.InjOn (key ∘ seed) (↑U : Set D))
    (ha : ∀ a ∈ U, aperture a ∈ S.carrier .vf ∧ aperture a ≠ 0 ∧ O.valuation (aperture a) ≤ 1)
    (hcap : ∀ a ∈ U, ∀ x : A, key x ∉ frozen →
      (key x = key (seed a) ↔ p x = a ∧
        O.valuation (v x - focus a) < O.valuation (focus a * aperture a)))
    (Base : Set A) (hBase : ∀ a ∈ U, seed a ∈ Base)
    (hb : ∀ x ∈ Base, (g₀ x.val).1 0 ∈ S.carrier .vf ∧
      ∀ i, (g₀ x.val).2 i ∈ S.carrier .rv) :
    ∃ (t : ℕ) (g : Pair₁ r → Pair₁ t),
      IsContSpecialCovariant S .proper A g ∧ IsProperInvariant O (g '' A) ∧
      IsDoublyBoundedVF O (Prod.fst '' (g '' A)) ∧ rvHull O (g '' A) = g '' A ∧
      FreezesCaps (fun x => (p x, if p x ∈ U then rv O (v x - focus (p x)) else 0))
        (fun x : A => polydiscRVMap O (g x.val)) key (frozen ∪ (key ∘ seed) '' (↑U : Set D)) ∧
      (∀ x : A, key x ∉ frozen ∪ (key ∘ seed) '' (↑U : Set D) →
        (g x.val).1 0 = v x - (if p x ∈ U then focus (p x) else 0)) ∧
      ∀ x ∈ Base, (g x.val).1 0 ∈ S.carrier .vf ∧ ∀ i, (g x.val).2 i ∈ S.carrier .rv := by
  have hF := I.section2.terms
  let fz (L : Finset D) : Set C := frozen ∪ (key ∘ seed) '' (↑L : Set D)
  let tag (L : Finset D) (x : A) : D × RV0 O :=
    (p x, if p x ∈ L then rv O (v x - focus (p x)) else 0)
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨q, g₀, hg₀, hAi, hAdb, hApb, ?_, ?_, hb⟩
    · intro x y
      simpa using h x y
    · intro x hx
      simpa using hv x (fun h => hx (Or.inl h))
  | @insert a L haL ih =>
    have haU := Finset.mem_insert_self a L
    have hLU : L ⊆ insert a L := Finset.subset_insert _ _
    obtain ⟨t, g, hg, hgi, hgd, hgp, hfreeze, hfield, hgbase⟩ := ih
      (fun b hb => hseed b (hLU hb)) (hinj.mono (Finset.coe_subset.mpr hLU))
      (fun b hb => ha b (hLU hb)) (fun b hb => hcap b (hLU hb)) (fun b hb => hBase b (hLU hb))
    change FreezesCaps (tag L) _ key (fz L) at hfreeze
    change ∀ x, key x ∉ fz L → (g x.val).1 0 = _ at hfield
    obtain ⟨hseedp, hseedv, hseedf, hfocus⟩ := hseed a haU
    let c := key (seed a)
    have hc : c ∉ fz L := by
      rintro (h | ⟨b, hbL, hb⟩)
      · exact hseedf h
      · have hba := hinj (hLU hbL) haU hb
        exact haL (hba ▸ hbL)
    let z := g (seed a).val
    have hz : z.1 0 = focus a := by
      simp only [z, hfield (seed a) hc, hseedp, hseedv, ite_eq_right haL, sub_zero]
    have hz0 : z.1 0 ≠ 0 := hz.symm ▸ hfocus
    have hzf : fz (insert a L) = insert c (fz L) := by
      simp [fz, c, union_insert]
    obtain ⟨heS, he0, he⟩ := ha a haU
    obtain ⟨hzS, hzt⟩ := hgbase (seed a) (hBase a haU)
    let T := unaryProperLift z (aperture a)
    have hactive (x : A) : polydiscRVMap O (g x.val) = polydiscRVMap O z ↔
        key x ∉ fz L ∧ tag L x = tag L (seed a) := by
      change polydiscRVMap O (g x.val) = polydiscRVMap O (g (seed a).val) ↔ _
      rw [hfreeze]
      grind only
    have htag (x : A) : tag L x = tag L (seed a) ↔ p x = a := by
      rw [Prod.ext_iff]
      change (p x = p (seed a) ∧ _) ↔ _
      rw [hseedp]
      exact ⟨And.left, fun hp => ⟨hp, by simp [tag, hp, hseedp, haL]⟩⟩
    have same (x : A) (hx : key x ∉ fz L) (hp : p x = a) :
        (g x.val).1 0 = v x := by rw [hfield x hx, hp, ite_eq_right haL, sub_zero]
    have hcapa (x : A) : key x = c ↔ unaryCap z (aperture a) (g x.val) := by
      constructor
      · intro hkc
        have hx : key x ∉ fz L := fun hf => hc (hkc ▸ hf)
        obtain ⟨hp, hv⟩ := (hcap a haU x (fun hf => hx (Or.inl hf))).1 hkc
        exact ⟨unary_label_tags ((hactive x).2 ⟨hx, (htag x).2 hp⟩),
          by rwa [same x hx hp, hz]⟩
      · intro hmem
        obtain ⟨hx, htagx⟩ := (hactive x).1 (unaryCap_label hz0 he hmem)
        have hp := (htag x).1 htagx
        exact (hcap a haU x (fun hf => hx (Or.inl hf))).2
          ⟨hp, by simpa only [same x hx hp, hz] using hmem.2⟩
    have hnew := freezesCaps_properLift (w := fun x : A => g x.val)
      (p' := tag (insert a L)) hz0 he0 he hc hfreeze hcapa hactive (fun x y hx hy => by
        rw [Prod.ext_iff, Prod.ext_iff, htag x]
        change (p x = p y ∧ _) ↔ (p x = p y ∧ _) ∧ _
        constructor
        · rintro ⟨hp, hrv⟩
          by_cases hpx : p x = a
          · have hpy := hp.symm.trans hpx
            refine ⟨⟨hp, by simp [tag, hpx, hpy, haL]⟩, fun _ => ?_⟩
            rw [same x hx hpx, same y hy hpy, hz]
            simpa [tag, hpx, hpy] using hrv
          · have hpy : p y ≠ a := fun h => hpx (hp.trans h)
            exact ⟨⟨hp, by simpa [tag, hpx, hpy] using hrv⟩, fun h => (hpx h).elim⟩
        · rintro ⟨⟨hp, ht⟩, hrv⟩
          refine ⟨hp, ?_⟩
          by_cases hpx : p x = a
          · have hpy := hp.symm.trans hpx
            simpa [tag, hpx, hpy, same x hx hpx, same y hy hpy, hz] using hrv hpx
          · have hpy : p y ≠ a := fun h => hpx (hp.trans h)
            simpa [tag, hpx, hpy] using ht)
    obtain ⟨hT, hTpb, hTi, hTdb⟩ := unaryProperLift_properties I
      (mem_image_of_mem g (seed a).property) hzS hzt heS he0 he hgi hgd hgp
    have hTimg : (T ∘ g) '' A = T '' (g '' A) := image_comp _ _ _
    refine ⟨_, T ∘ g, .comp hg hT, hTimg ▸ hTi, hTimg ▸ hTdb, hTimg ▸ hTpb,
      (show FreezesCaps (tag (insert a L)) _ key (fz (insert a L)) from hzf ▸ hnew), ?_, ?_⟩
    · intro x hx
      change key x ∉ fz (insert a L) at hx
      have hx' : key x ∉ fz L := fun h => hx (hzf.symm ▸ Or.inr h)
      have hxc : key x ≠ c := fun h => hx (hzf.symm ▸ Or.inl h)
      have hnc := fun h => hxc ((hcapa x).2 h)
      have houtside := unaryProperLift_outside hz0 he0 he hnc
      change (T (g x.val)).1 0 = _
      rw [houtside, hfield x hx', hz]
      have hs : polydiscRVMap O (g x.val) = polydiscRVMap O z ↔ p x = a :=
        (hactive x).trans (and_iff_right hx' |>.trans (htag x))
      by_cases hp : p x = a
      · simp [hp, haL, hs.2 hp]
      · have hn : polydiscRVMap O (g x.val) ≠ polydiscRVMap O z := fun h => hp (hs.1 h)
        simp [hp, hn]
    · exact fun x hx => unaryProperLift_base_mem hF hzS heS (hgbase x hx).1 (hgbase x hx).2

/-- A fixed RV fiber of a definable unary exceptional set of dimension below one is finite. -/
private theorem finiteUnaryException {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {r : ℕ}
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin r)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hDim : VFDimLT N 1) (s : Fin r → RV0 O) :
    {a : K | mixedPoint (fun _ => a) s ∈ N}.Finite := by
  have : OrderTopology K := ⟨rfl⟩
  let U : Set K := {a | mixedPoint (fun _ => a) s ∈ N}
  let V := sortedFiber (mixedTuple '' N) s
  let e := Homeomorph.funUnique (Fin 1) K
  have hU : e '' V = U := by
    rw [e.image_eq_preimage_symm]
    exact Set.ext fun a => IntegrationTCVF.Section4.mem_mixedTuple_image_iff (fun _ => a) s
  have hDef := mixedPred_fix_rv (MixedPred.toTop (mixedPred_of_sorted mem_fromSorted_iff hN)) s
  obtain ⟨φ, hφ⟩ := hDef
  have hUdef : SortedDefinableOver M₀ (fun _ => univ)
      {x : fieldAssignment 1 (CanonicalSort O) | x .vf 0 ∈ U} := ⟨φ, fun x => by
    have he : (fun _ : Fin 1 => x .vf 0) = x .vf := funext fun i => by rw [Fin.eq_zero i]
    change mixedPoint (fun _ => x .vf 0) s ∈ N ↔ _
    rw [he]
    exact hφ x⟩
  apply finite_of_emptyInterior_of_finiteConvexUnion
    ((I.holly U hUdef).finiteConvexUnion O hO.out)
  rw [← hU, ← e.image_interior, interior_fiber_eq_empty_of_vfDimLT hDim, image_empty]

/-- A partition into discs on which the scalar field map and its inverse send discs to discs. -/
private def UnaryFiberDiscPartition {r q : ℕ} (A : Set (Point r))
    (f : Pair₁ r → Pair₁ q) (s : Fin r → RV0 O) (t : Fin q → RV0 O) : Prop :=
  let D := {a : K | (fun _ : Fin 1 => a) ∈ fiberDom A f s t}
  let g := fun a : K => (f (fun _ => a, s)).1 0
  ∃ p : K → O.ValueGroup, IsOPartition₁ O D p ∧ ∀ a ∈ D, openDisc O a (p a) ⊆ D ∧
    DiscToDiscOn O (openDisc O a (p a)) (g '' openDisc O a (p a)) g
      (Function.invFunOn g (openDisc O a (p a)))

/-- The unsigned derivative-value law and locally constant forms give disc-to-disc fibers. -/
private theorem unaryFiberDiscPartition {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set (Point r)} {B : Set (Point q)} {f : Pair₁ r → Pair₁ q}
    (hinj : InjOn f A) (hmaps : MapsTo f A B)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hcov : IsProperCovariant (L := L) O P A f)
    (hcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t))
    (ω : Pair₁ r → O.ValueGroup) (σ : Pair₁ q → O.ValueGroup)
    (hω : ∀ x ∈ A, ∀ᶠ b in 𝓝 x.1, (b, x.2) ∈ A → ω (b, x.2) = ω x)
    (hσ : ∀ y ∈ B, ∀ᶠ b in 𝓝 y.1, (b, y.2) ∈ B → σ (b, y.2) = σ y)
    (hσ0 : ∀ y ∈ B, σ y ≠ 0)
    (hvalue : ∃ N, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N 1 ∧
      ∀ x ∈ A, mixedPoint x.1 x.2 ∉ N → ∀ j : K,
        HasVFJacobianAt (fiberMap f x.2) x.1 j → ω x = σ (f x) * O.valuation j)
    (s : Fin r → RV0 O) (t : Fin q → RV0 O) : UnaryFiberDiscPartition A f s t := by
  classical
  have : OrderTopology K := ⟨rfl⟩
  let e := Homeomorph.funUnique (Fin 1) K
  let D := {a : K | (fun _ : Fin 1 => a) ∈ fiberDom A f s t}
  let g := fun a : K => (f (fun _ => a, s)).1 0
  let pA (a : K) := ((fun _ : Fin 1 => a), s)
  have hD : IsOpen D :=
    (IntegrationTCVF.Section4.diamond_fibers_clopen I hcov s t).1.isOpen.preimage e.symm.continuous
  have hfield : ContinuousOn (fun a => (f (pA a)).1) D :=
    (hcont s t).comp e.symm.continuous.continuousOn (fun _ h => h)
  have hi : InjOn g D := by
    intro a ha b hb he
    exact congrArg (fun x => x.1 0) (hinj ha.1 hb.1 (unaryProd_ext he (ha.2.trans hb.2.symm)))
  have hf := IntegrationTCVF.Section4.def_graphOn_fiberMap_of_graphOn I
    (MixedPred.toTop hgraph) s t
  change ∃ p : K → O.ValueGroup, IsOPartition₁ O D p ∧ _
  refine exists_isOPartition₁_discToDisc_of_derivative I.section2 hD ?_
    (e.continuous.comp_continuousOn hfield) hi ?_
  · let := convexStructure O L
    obtain ⟨φ, hφ⟩ := hf
    refine ⟨φ, ?_⟩
    rw [← hφ]
    ext w
    have h₁ : (fun _ : Fin 1 => w (Sum.inl 0)) = w ∘ Sum.inl :=
      unaryExt rfl
    change (w (Sum.inl 0) ∈ D ∧ g (w (Sum.inl 0)) = w (Sum.inr 0)) ↔
      (w ∘ Sum.inl ∈ fiberDom A f s t ∧ fiberMap f s (w ∘ Sum.inl) = w ∘ Sum.inr)
    refine and_congr (by rw [← h₁]; rfl) ⟨fun h => ?_, fun h => ?_⟩
    · funext i
      rw [Fin.eq_zero i]
      simpa only [← h₁, g, fiberMap, Function.comp_apply] using h
    · simpa only [← h₁, g, fiberMap, Function.comp_apply] using congrFun h 0
  · obtain ⟨N, hN, hDim, hJ⟩ := hvalue
    let N' : Set K := {x | mixedPoint (fun _ => x) s ∈ N}
    have hN' : N'.Finite := finiteUnaryException I hN hDim s
    intro a ha
    let y := f (pA a)
    have hy : y ∈ B := hmaps ha.1
    have hDa := hD.mem_nhds ha
    have hωa := e.symm.continuous.continuousAt (hω (pA a) ha.1)
    have hσa := ((hfield a ha).continuousAt hDa) (hσ y hy)
    have havoid := ((hN'.subset (sdiff_subset : N' \ {a} ⊆ N')).isClosed.isOpen_compl).mem_nhds
      (show a ∉ N' \ {a} from fun h => h.2 rfl)
    obtain ⟨l, u, hlu, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hDa (inter_mem hωa (inter_mem hσa havoid)))
    refine ⟨l, u, hlu, fun x hx => (hsub hx).1, ω (pA a) / σ y, fun x hx hxa j hj => ?_⟩
    obtain ⟨hxD, hxω, hxσ, hxN⟩ := hsub hx
    have hja : HasVFJacobianAt (fiberMap f s) (e.symm x) j := by
      refine ⟨Matrix.of (fun _ _ => j), fun i k => ?_, Matrix.det_fin_one _⟩
      rw [Fin.eq_zero i, Fin.eq_zero k]
      change HasOrderDerivativeAt (fun z => fiberMap f s (Function.update (e.symm x) 0 z) 0) x j
      simpa only [unaryUpdate, g, fiberMap] using hj
    have ht : (f (pA x)).2 = y.2 := hxD.2.trans ha.2.symm
    have he : ((f (pA x)).1, y.2) = f (pA x) := Prod.ext rfl ht.symm
    have hσeq : σ (f (pA x)) = σ y := he ▸ hxσ (he ▸ hmaps hxD.1)
    have hv := hJ (pA x) hxD.1 (fun h => hxN ⟨h, hxa⟩) j hja
    have hωeq : ω (pA x) = ω (pA a) := hxω hxD.1
    rw [← hωeq, ← hσeq, hv, mul_comm, mul_div_cancel_right₀ _ (hσ0 _ (hmaps hxD.1))]

/-- The unsigned value of the RV form is locally constant at fixed tags. -/
private theorem diamondUnaryForm_locallyConstant {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    {A : MuVFObject M₀ S 1} (hA : MuVFObject.IsProperInvariantObject A)
    (x : Pair₁ A.rvArity) (hx : x ∈ fromSorted A.carrier) :
    ∀ᶠ b in 𝓝 x.1, (b, x.2) ∈ fromSorted A.carrier →
      unsignedValue O (MuVFObject.formExt A (b, x.2)) =
        unsignedValue O (MuVFObject.formExt A x) := by
  have hopen := (IntegrationTCVF.Section4.diamond_fibers_clopen I hA.2 x.2
    (fun _ => MuVFObject.formExt A x)).1.isOpen
  filter_upwards [hopen.mem_nhds (show x.1 ∈ fiberDom (fromSorted A.carrier)
    (formValue (MuVFObject.formExt A)) x.2 (fun _ => MuVFObject.formExt A x) from ⟨hx, rfl⟩)]
    with b hb _
  exact congrArg (unsignedValue O) (congrFun hb.2 0)

/-- The RV Jacobian identity gives a disc-to-disc partition of each unary field fiber. -/
private theorem diamondUnaryDiscToDisc {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    {𝒜 ℬ : MuVFObject M₀ S 1} (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuVFObject.IsProperInvariantObject ℬ) (f : DiamondStep 𝒜 ℬ)
    (s : Fin 𝒜.rvArity → RV0 O) (t : Fin ℬ.rvArity → RV0 O) :
    UnaryFiberDiscPartition (fromSorted 𝒜.carrier) f.map s t := by
  refine unaryFiberDiscPartition I f.injOn (f.image ▸ mapsTo_image _ _) f.graph f.covariant f.cont
    (unsignedValue O ∘ MuVFObject.formExt 𝒜) (unsignedValue O ∘ MuVFObject.formExt ℬ)
    (diamondUnaryForm_locallyConstant I h𝒜) (diamondUnaryForm_locallyConstant I hℬ) ?_ ?_ s t
  · intro y hy
    change unsignedValue O (MuVFObject.formExt ℬ y) ≠ 0
    rw [MuVFObject.formExt_of_mem ℬ hy]
    exact (map_ne_zero _).mpr (ℬ.form_ne_zero _)
  · obtain ⟨N, hN, hDim, hJ⟩ := f.jacobian
    refine ⟨N, hN, hDim, fun x hx hn j hj => ?_⟩
    have hform := hJ (mixedPoint x.1 x.2) hx hn j hj
    change MuVFObject.formExt 𝒜 x = MuVFObject.formExt ℬ (f.map x) * rv O j at hform
    simpa only [Function.comp_apply, map_mul, unsignedValue_rv] using
      congrArg (unsignedValue O) hform

/-- A unary definable focus takes finitely many values at a fixed field input. -/
private theorem unaryFocus_finite_range {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S)
    {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1) {r : ℕ}
    {T : Centripetal O 0 r} (hdef : CentripetalDefinable S T) :
    (range fun t : Fin r → RV0 O => T.focus (fun _ => 0,t)).Finite := by
  obtain ⟨m, hm⟩ := Pin.minusOne
  obtain ⟨F, hF⟩ := Pin.fieldTerms
  let H : HeadPreparationHypotheses O hO.out P S :=
    ⟨m,hm,F,hF,Pin.sat,Pin.immediate⟩
  let ρ : ∀ s, VRVars (Fin 1 ⊕ Unit) (Fin r) s →
      SumVariables (MixedVariables 1 (Fin r)) (MixedVariables 1 Empty) s
    | .vf => Sum.map id (fun _ => 0)
    | .rv => Sum.inl
  have h : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin r)))
      (b : fieldAssignment 1 (CanonicalSort O)) => b .vf 0 = T.focus (a .vf, a .rv)) :=
    SortedDefinableOver.pullback_relabel hdef.focus ρ
  exact finite_tagged_center_range O hO.out P S H he hs
    (fun v t => T.focus (v,t)) (h.congr fun _ _ => eq_comm) (fun _ => 0)

/-- A unary pseudo step on a pullback with finite tag fibers has finitely many active polydiscs. -/
private theorem unaryPseudo_active_keys {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S)
    {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1) {r : ℕ}
    {A : Set (Pair₁ r)} (hfull : rvHull O A = A)
    (hfinite : ∀ a, {t | (a,t) ∈ A}.Finite)
    {T : Centripetal O 0 r} (hT : T.Valid .pseudo A) (hdef : CentripetalDefinable S T) :
    T.locus.Finite := by
  let c (t : Fin r → RV0 O) := T.focus (fun _ => 0,t)
  let : Finite (range c) := (unaryFocus_finite_range Pin he hs hdef).to_subtype
  apply (Set.finite_iUnion fun a : range c =>
    (hfinite (fun _ => a.val)).image (fun t => ((fun _ : Fin 1 => rv O a.val), t))).subset
  intro u hu
  obtain ⟨x, hx, rfl⟩ := hT.locus_subset hu
  have hc : T.focus x = c x.2 := by rw [← hT.focus_update x 0, unaryUpdate]
  have hrv := hT.focus_rv x hx hu
  rw [hc, Fin.eq_zero T.coord] at hrv
  have he : polydiscRVMap O ((fun _ => c x.2), x.2) = polydiscRVMap O x :=
    Prod.ext (unaryExt hrv) rfl
  exact mem_iUnion.mpr ⟨⟨c x.2, mem_range_self _⟩, x.2, hfull ▸ ⟨x, hx, he.symm⟩, he⟩

omit [IsStrictOrderedRing K] hO in
/-- A pseudo centripetal lift translates on its locus and records equality to its focus. -/
private theorem unaryPseudoLift_coordinates {r : ℕ}
    {A : Set (Pair₁ r)} {T : Centripetal O 0 r}
    (hT : T.Valid .pseudo A) (x : Pair₁ r) :
    letI := Classical.propDecidable
    T.lift x =
      ((fun _ => x.1 T.coord - if T.InLocus x then T.focus x else 0),
        Fin.snoc x.2
          (if T.InLocus x ∧ x.1 T.coord = T.focus x then rv O 2 else rv O 1)) := by
  classical
  have hc : T.Collapsed x ↔ T.InLocus x ∧ x.1 T.coord = T.focus x := by
    simp only [Centripetal.Collapsed, Centripetal.collapseRadius, hT.kind_spec.1,
      mul_zero, sameClass_zero]
  have hzero : T.liftPoint = 0 := (Valuation.zero_iff _).1 (by
    rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value, hT.kind_spec.1])
  refine Prod.ext (unaryExt ?_) ?_
  · rw [← Fin.eq_zero T.coord]
    simp only [Centripetal.lift, Function.update_self, hc, hzero, sub_zero, mul_one]
    split_ifs <;> tauto
  · by_cases h : T.Collapsed x
    · simp [Centripetal.lift, h, hc.mp h]
    · simp [Centripetal.lift, h, mt hc.mpr h]

omit [IsStrictOrderedRing K] hO in
private theorem unaryPseudoLift_center_iff {r : ℕ} {A : Set (Pair₁ r)} {T : Centripetal O 0 r}
    (hT : T.Valid .pseudo A) {x : Pair₁ r} (h : T.InLocus x) :
    (T.lift x).1 0 = 0 ↔ x.1 T.coord = T.focus x := by
  rw [unaryPseudoLift_coordinates hT x]
  simp only [ite_eq_left h, sub_eq_zero]

omit [IsStrictOrderedRing K] hO in
/-- A pseudo centripetal lift preserves a zero field coordinate. -/
private theorem unaryPseudoLift_zero {r : ℕ}
    {A : Set (Pair₁ r)} {T : Centripetal O 0 r}
    (hT : T.Valid .pseudo A) {x : Pair₁ r} (hx : x ∈ A)
    (hz : x.1 0 = 0) : (T.lift x).1 0 = 0 := by
  classical
  rw [unaryPseudoLift_coordinates hT x]
  by_cases hl : T.InLocus x
  · have hf := hT.focus_rv x hx hl
    rw [Fin.eq_zero T.coord, hz, map_zero] at hf
    simp [hl, Fin.eq_zero T.coord, hz, (rv_eq_zero_iff O).mp hf]
  · simp [hl, Fin.eq_zero T.coord, hz]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The recorded regularization makes a lifted polydisc determine the original polydisc. -/
private theorem unaryPseudoLift_rv_refines {r : ℕ}
    {A : Set (Pair₁ r)} {T : Centripetal O 0 r}
    (hT : T.Valid .pseudo A) {x y : Pair₁ r}
    (hx : x ∈ A) (hy : y ∈ A)
    (h : polydiscRVMap O (T.lift x) = polydiscRVMap O (T.lift y)) :
    polydiscRVMap O x = polydiscRVMap O y := by
  have he : x.2 = y.2 := by
    funext i
    have hi := congrFun (congrArg (fun p => p.2) h) i.castSucc
    simpa only [polydiscRVMap, Centripetal.lift, Fin.snoc_castSucc] using hi
  apply unary_label_ext _ he
  rw [← Fin.eq_zero T.coord, ← hT.regular x hx, ← hT.regular y hy, he]

omit [IsStrictOrderedRing K] hO in
/-- On a pseudo lift, the original label and the translated leading term determine the label. -/
private theorem unaryPseudoLift_label_iff {r : ℕ} {A : Set (Pair₁ r)} {T : Centripetal O 0 r}
    (hT : T.Valid .pseudo A) {x y : Pair₁ r} (hx : x ∈ A) (hy : y ∈ A) :
    polydiscRVMap O (T.lift x) = polydiscRVMap O (T.lift y) ↔
      polydiscRVMap O x = polydiscRVMap O y ∧
        rv O ((T.lift x).1 0) = rv O ((T.lift y).1 0) := by
  classical
  constructor
  · intro h
    exact ⟨unaryPseudoLift_rv_refines hT hx hy h, congrFun (congrArg Prod.fst h) 0⟩
  · rintro ⟨hold, hv⟩
    have hloc : T.InLocus x ↔ T.InLocus y := by
      unfold Centripetal.InLocus
      rw [hold]
    have hc (z : Pair₁ r) : (T.InLocus z ∧ z.1 T.coord = T.focus z) ↔
        T.InLocus z ∧ rv O ((T.lift z).1 0) = 0 := and_congr_right fun h =>
      (unaryPseudoLift_center_iff hT h).symm.trans (rv_eq_zero_iff O).symm
    have hclause : (T.InLocus x ∧ x.1 T.coord = T.focus x) ↔
        (T.InLocus y ∧ y.1 T.coord = T.focus y) :=
      (hc x).trans ((and_congr hloc (by rw [hv])).trans (hc y).symm)
    refine unary_label_ext hv ?_
    change (T.lift x).2 = (T.lift y).2
    by_cases h : T.InLocus y ∧ y.1 T.coord = T.focus y <;>
      simp [unaryPseudoLift_coordinates hT, unary_label_tags hold, hclause, h]

/-- Dividing base field elements stays in the base. -/
private theorem unaryBase_div_mem {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    {a b : K} (ha : a ∈ S.carrier .vf) (hb : b ∈ S.carrier .vf) :
    a / b ∈ S.carrier .vf := by
  let W := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
  have hW (t : K) : t ∈ W ↔ t ∈ S.carrier .vf := mem_subfieldOfFieldSubstructure F hF _ t
  exact (hW _).mp (W.div_mem ((hW _).mpr ha) ((hW _).mpr hb))

omit [IsStrictOrderedRing K] hO in
/-- A pseudo centripetal lift preserves a unary RV-pullback. -/
private theorem unaryPseudoLift_preserves {r : ℕ}
    {A : Set (Pair₁ r)} (hfull : rvHull O A = A)
    {T : Centripetal O 0 r} (hT : T.Valid .pseudo A) :
    rvHull O (T.lift '' A) = T.lift '' A := by
  classical
  refine subset_antisymm ?_ (subset_rvHull _ _)
  rintro y ⟨_,⟨x,hx,rfl⟩,he⟩
  let d := if T.InLocus x then T.focus x else 0
  let z : Pair₁ r := ((fun _ => y.1 T.coord + d),x.2)
  have hxy : rv O (x.1 T.coord - d) = rv O (y.1 T.coord) := by
    have h := congrFun (congrArg (fun p => p.1) he) T.coord
    rw [unaryPseudoLift_coordinates hT x] at h
    exact h
  have hval : O.valuation (x.1 T.coord - d) ≤ O.valuation (x.1 T.coord) := by
    by_cases h : T.InLocus x
    · have hr := congrArg (unsignedValue O) (hT.focus_rv x hx h)
      simp only [unsignedValue_rv] at hr
      simpa only [d, ite_eq_left h, hr, max_self] using
        O.valuation.map_sub (x.1 T.coord) (T.focus x)
    · simp [d,h]
  have hzrv : rv O (z.1 T.coord) = rv O (x.1 T.coord) := by
    by_cases hs : x.1 T.coord - d = 0
    · have hy0 := (rv_eq_zero_iff O).mp (hxy.symm.trans (by rw [hs,map_zero]))
      change rv O (y.1 T.coord + d) = _
      rw [hy0, zero_add, sub_eq_zero.mp hs]
    · have hv := (rv_eq_rv_iff_valuation O hs).mp hxy.symm
      have hx0 : x.1 T.coord ≠ 0 := by
        intro hz
        have hzero : O.valuation (x.1 T.coord) = 0 := by rw [hz, map_zero]
        exact ((map_ne_zero O.valuation).mpr hs) (le_antisymm (hzero ▸ hval) zero_le)
      apply (rv_eq_rv_iff_valuation O hx0).mpr
      have hdiff : z.1 T.coord - x.1 T.coord = y.1 T.coord - (x.1 T.coord - d) := by
        change y.1 T.coord + d - x.1 T.coord = _
        ring
      rw [hdiff]
      exact hv.trans_le hval
  have hpoly : polydiscRVMap O z = polydiscRVMap O x :=
    unary_label_ext (Fin.eq_zero T.coord ▸ hzrv) rfl
  have hz : z ∈ A := by
    rw [← hfull]
    exact ⟨x,hx,hpoly.symm⟩
  have hl : T.InLocus z ↔ T.InLocus x := by simp only [Centripetal.InLocus, hpoly]
  have hf : T.focus z = T.focus x := by
    rw [← hT.focus_update x (z.1 T.coord), unaryUpdate]
  have hd : (if T.InLocus z then T.focus z else 0) = d := by
    simp only [hl,hf,d]
  have hm : (T.lift z).1 T.coord = y.1 T.coord := by
    rw [unaryPseudoLift_coordinates hT z]
    change y.1 T.coord + d - (if T.InLocus z then T.focus z else 0) = _
    rw [hd, add_sub_cancel_right]
  have htag : (T.lift z).2 = (T.lift x).2 := by
    rw [unaryPseudoLift_coordinates hT z, unaryPseudoLift_coordinates hT x]
    have hsame : T.InLocus z ∧ z.1 T.coord = T.focus z ↔
        T.InLocus x ∧ x.1 T.coord = T.focus x := by
      rw [hl,hf]
      apply and_congr_right
      intro h
      have hd' : d = T.focus x := ite_eq_left h
      change y.1 T.coord + d = T.focus x ↔ x.1 T.coord = T.focus x
      rw [← hd', ← sub_eq_zero, add_sub_cancel_right, ← (rv_eq_zero_iff O), ← hxy,
        rv_eq_zero_iff O, sub_eq_zero]
    by_cases h : T.InLocus x ∧ x.1 T.coord = T.focus x <;> simp [z, hsame, h]
  exact ⟨z, hz, unaryProd_ext (Fin.eq_zero T.coord ▸ hm)
    (htag.trans (unary_label_tags he))⟩

/-- A unary pseudo chain with its stages in order and with a specified intermediate image. -/
private inductive UnaryPseudoSequence (S : SortedSubstructure M₀) :
    {r q : ℕ} → (A : Set (Pair₁ r)) → (Pair₁ r → Pair₁ q) → Type u
  | nil {r : ℕ} (A : Set (Pair₁ r)) : UnaryPseudoSequence S A id
  | reg {r q : ℕ} {A : Set (Pair₁ r)} {g : Pair₁ (1 + r) → Pair₁ q}
      (tail : UnaryPseudoSequence S (regularize O '' A) g) :
      UnaryPseudoSequence S A (g ∘ regularize O)
  | step {r q : ℕ} {A : Set (Pair₁ r)} (T : Centripetal O 0 r)
      (hT : T.Valid .pseudo A) (hdef : CentripetalDefinable S T)
      {g : Pair₁ (r + 1) → Pair₁ q} (tail : UnaryPseudoSequence S (T.lift '' A) g) :
      UnaryPseudoSequence S A (g ∘ T.lift)

/-- Concatenation of two unary pseudo chains. -/
private def UnaryPseudoSequence.append {S : SortedSubstructure M₀} {r q p : ℕ}
    {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    {g : Pair₁ q → Pair₁ p} (head : UnaryPseudoSequence S A f)
    (tail : UnaryPseudoSequence S (f '' A) g) : UnaryPseudoSequence S A (g ∘ f) := by
  induction head with
  | nil => simpa only [image_id, Function.comp_id] using tail
  | reg _ ih => exact .reg (ih (by simpa only [image_comp] using tail))
  | step T hT hdef _ ih => exact .step T hT hdef (ih (by simpa only [image_comp] using tail))

/-- A pseudo special covariant map has an ordered chain agreeing with it on its domain. -/
private theorem existsUnaryPseudoSequence {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    (hf : IsSpecialCovariant S .pseudo A f) :
    ∃ g, Nonempty (UnaryPseudoSequence S A g) ∧ EqOn g f A := by
  induction hf using IsSpecialCovariant.inductionOn with
  | id A _ => exact ⟨id, ⟨.nil A⟩, fun _ _ => rfl⟩
  | regularize A _ => exact ⟨_, ⟨.reg (.nil _)⟩, fun _ _ => rfl⟩
  | centripetal A T hT hdef _ => exact ⟨_, ⟨.step T hT hdef (.nil _)⟩, fun _ _ => rfl⟩
  | comp _ _ ihf ihg =>
    obtain ⟨f', ⟨hf'⟩, he⟩ := ihf
    obtain ⟨g', ⟨hg'⟩, he'⟩ := ihg
    refine ⟨g' ∘ f', ⟨hf'.append (he.image_eq.symm ▸ hg')⟩, fun x hx => ?_⟩
    exact (congrArg g' (he hx)).trans (he' ⟨x, hx, rfl⟩)
  | congr _ he ih =>
    obtain ⟨f', hf', he'⟩ := ih
    exact ⟨f', hf', he'.trans he⟩

/-- The field coordinates of a point along the prefixes of a pseudo chain. -/
private def UnaryPseudoSequence.prefixFields {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    (C : UnaryPseudoSequence S A f) (x : Pair₁ r) : Finset K := by
  classical
  induction C with
  | nil _ => exact {x.1 0}
  | reg _ ih => exact insert (x.1 0) (ih (regularize O x))
  | step T _ _ _ ih => exact insert (x.1 0) (ih (T.lift x))

/-- Evaluating a definable unary graph at a base point gives another base point. -/
private theorem unaryBasePoint_image_mem {S : SortedSubstructure M₀} (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    (hF : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) {x : Pair₁ r} (hx : x ∈ A)
    (hv : x.1 0 ∈ S.carrier .vf) (ht : ∀ i, x.2 i ∈ S.carrier .rv) :
    (f x).1 0 ∈ S.carrier .vf ∧ ∀ i, (f x).2 i ∈ S.carrier .rv := by
  have hsingleton := unarySingleton_definable hv ht
  have hG : MixedPred (O := O) (J := L) (P := P) S (GraphOn {x} f) :=
    ((hsingleton.comap Sum.inl Sum.inl).and hF).congr fun _ _ =>
      ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_singleton_iff.mp h.1 ▸ hx, h.2⟩⟩
  exact finiteUnaryPoints_mem_base pts (finite_singleton _)
    (by simpa only [image_singleton] using mixedPred_image hG) _ (mem_singleton _)

/-- The field coordinates at every prefix of a base point are in the base. -/
private theorem UnaryPseudoSequence.prefixFields_mem_base {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀} (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    (C : UnaryPseudoSequence S A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ A))
    {x : Pair₁ r} (hx : x ∈ A) (hv : x.1 0 ∈ S.carrier .vf)
    (ht : ∀ i, x.2 i ∈ S.carrier .rv) : ∀ a ∈ C.prefixFields x, a ∈ S.carrier .vf := by
  classical
  induction C with
  | nil => simpa [UnaryPseudoSequence.prefixFields] using hv
  | reg tail ih =>
    have hG := (hA.comap Sum.inl Sum.inl).and mixedPred_regularize_graph
    obtain ⟨hv', ht'⟩ := unaryBasePoint_image_mem pts hG hx hv ht
    exact fun a ha => (Finset.mem_insert.mp ha).elim (fun h => h.symm ▸ hv)
      (ih (mixedPred_image hG) (mem_image_of_mem _ hx) hv' ht' a)
  | step T hT hdef tail ih =>
    have hG := (hA.comap Sum.inl Sum.inl).and (T.mixedPred_lift_graph hF hT hdef)
    obtain ⟨hv', ht'⟩ := unaryBasePoint_image_mem pts hG hx hv ht
    exact fun a ha => (Finset.mem_insert.mp ha).elim (fun h => h.symm ▸ hv)
      (ih (mixedPred_image hG) (mem_image_of_mem _ hx) hv' ht' a)

/-- A nonzero base point bounds the nonzero field values along every prefix at a base point. -/
private theorem UnaryPseudoSequence.existsBaseGuardRadius {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀} (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    (C : UnaryPseudoSequence S A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ A))
    {x : Pair₁ r} (hx : x ∈ A) (hv : x.1 0 ∈ S.carrier .vf)
    (ht : ∀ i, x.2 i ∈ S.carrier .rv) {b : K} (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0) :
    ∃ e ∈ S.carrier .vf, e ≠ 0 ∧
      ∀ a ∈ C.prefixFields x, a ≠ 0 → O.valuation e ≤ O.valuation a := by
  classical
  let D := insert b ((C.prefixFields x).filter (· ≠ 0))
  obtain ⟨e,he,hmin⟩ := D.exists_min_image (fun a => O.valuation a)
    ⟨b,Finset.mem_insert_self ..⟩
  refine ⟨e, ?_, ?_,
    fun a ha hne => hmin a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,hne⟩))⟩
  all_goals rcases Finset.mem_insert.mp he with h | h
  · exact h.symm ▸ hb
  · exact C.prefixFields_mem_base hF pts hA hx hv ht e (Finset.mem_filter.mp h).1
  · exact h.symm ▸ hb0
  · exact (Finset.mem_filter.mp h).2

/-- Each stage after a pseudo point acquires field coordinate zero preserves that coordinate. -/
private theorem UnaryPseudoSequence.preservesZero {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    (C : UnaryPseudoSequence S A f) {x : Pair₁ r} (hx : x ∈ A) (h0 : x.1 0 = 0) :
    (f x).1 0 = 0 := by
  induction C with
  | nil _ => exact h0
  | reg _ ih => exact ih ⟨x, hx, rfl⟩ h0
  | step T hT _ _ ih => exact ih ⟨x, hx, rfl⟩ (unaryPseudoLift_zero hT hx h0)

/-- A unary preparation acts on a neighborhood of each point by a translation with fixed tags. -/
private def UnaryLocalTranslation {r q : ℕ} (A : Set (Pair₁ r))
    (T : Pair₁ r → Pair₁ q) : Prop :=
  ∀ x ∈ A, ∀ᶠ a in 𝓝 (x.1 0), ((fun _ => a), x.2) ∈ A ∧
    T ((fun _ => a), x.2) = ((fun _ => (T x).1 0 + (a - x.1 0)), (T x).2)

omit hO in
/-- Local translations with fixed tags compose on the image of the first translation. -/
private theorem UnaryLocalTranslation.comp {r q p : ℕ}
    {A : Set (Pair₁ r)} {T : Pair₁ r → Pair₁ q}
    {U : Pair₁ q → Pair₁ p}
    (hT : UnaryLocalTranslation A T) (hU : UnaryLocalTranslation (T '' A) U) :
    UnaryLocalTranslation A (U ∘ T) := by
  have : OrderTopology K := ⟨rfl⟩
  intro x hx
  have ht : Tendsto (fun a : K => (T x).1 0 + (a - x.1 0)) (𝓝 (x.1 0)) (𝓝 ((T x).1 0)) := by
    have hc : Continuous (fun a : K => (T x).1 0 + (a - x.1 0)) := by fun_prop
    simpa using (hc.continuousAt (x := x.1 0)).tendsto
  filter_upwards [hT x hx, ht.eventually (hU (T x) ⟨x, hx, rfl⟩)] with a ha hb
  refine ⟨ha.1, ?_⟩
  change U (T _) = _
  rw [ha.2, hb.2, add_sub_cancel_left]
  rfl

/-- A unary proper special chain is locally a translation on a doubly bounded source. -/
private theorem unarySpecialLocalTranslation {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set (Pair₁ r)} {T : Pair₁ r → Pair₁ q}
    (hT : IsContSpecialCovariant S .proper A T) (hA : IsProperInvariant O A)
    (hd : IsDoublyBoundedVF O (Prod.fst '' A)) : UnaryLocalTranslation A T := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  let e := Homeomorph.funUnique (Fin 1) K
  have he (v : Fin 1 → K) : e.symm (v 0) = v := funext fun i => by rw [Fin.eq_zero i]; rfl
  have hp (v : Fin 1 → K) : Tendsto e.symm (𝓝 (v 0)) (𝓝 v) := by
    simpa only [he] using (e.symm.continuous.continuousAt (x := v 0)).tendsto
  have memLocal {r : ℕ} {A : Set (Pair₁ r)}
      (hA : IsProperInvariant O A) {x : Pair₁ r} (hx : x ∈ A) :
      ∀ᶠ a : K in 𝓝 (x.1 0), (e.symm a, x.2) ∈ A := by
    obtain ⟨ρ, hρ, h⟩ := hA.radius
    exact (hp x.1) ((h x.2).isOpen hO.out hc0 hc hρ |>.mem_nhds hx)
  induction hT using IsContSpecialCovariant.inductionOn with
  | id A _ =>
    intro x hx
    filter_upwards [memLocal hA hx] with a ha
    exact ⟨ha, by simp only [id, add_sub_cancel]⟩
  | regularize A _ =>
    intro x hx
    have hrv := (hp x.1).eventually
      (eventually_rv_tuple_eq hc0 hc hd (show x.1 ∈ Prod.fst '' A from ⟨x, hx, rfl⟩))
    filter_upwards [memLocal hA hx, hrv] with a ha hrv
    exact ⟨ha, unaryProd_ext (add_sub_cancel _ _).symm
      (congrArg (Fin.append · x.2) hrv)⟩
  | centripetal A T hT _ hcont _ =>
    intro x hx
    have hrv := eventually_rv_tuple_eq hc0 hc hd (show x.1 ∈ Prod.fst '' A from ⟨x, hx, rfl⟩)
    obtain ⟨ρ, hρ, hrad⟩ := hA.radius
    have hop := (hrad x.2).isOpen hO.out hc0 hc hρ
    have hlab := (T.continuousOn_lift_fiber hc0 hc hT hcont x.2).2 x.1 hx
    rw [nhdsWithin_eq_nhds.mpr (hop.mem_nhds hx)] at hlab
    have heq (a : K) : T.focus (e.symm a, x.2) = T.focus x := by
      change T.focus ((fun _ => a), x.2) = _
      rw [← hT.focus_update x a, unaryUpdate]
    filter_upwards [memLocal hA hx, (hp x.1).eventually hrv, (hp x.1).eventually hlab]
      with a ha hr ht
    have hloc : T.InLocus (e.symm a, x.2) ↔ T.InLocus x := by
      simp only [Centripetal.InLocus, polydiscRVMap, hr]
    have htag := congrFun ht (Fin.last _)
    simp only [Centripetal.lift, Fin.snoc_last] at htag
    have hcol := unary_clause_eq.mp htag
    refine ⟨ha, Prod.ext (funext fun i => ?_) ht⟩
    change (T.lift (e.symm a, x.2)).1 i = _
    rw [Fin.eq_zero i, ← Fin.eq_zero T.coord]
    simp only [Centripetal.lift, Function.update_self, heq]
    rw [Fin.eq_zero T.coord]
    change a - _ = x.1 0 - _ + (a - x.1 0)
    rw [hcol, hloc]
    ring
  | comp hf _ ihf ihg =>
    obtain ⟨hB, hBdb⟩ := IsSpecialCovariant.isProperInvariant_image I hf.toSpecial hA hd
    exact (ihf hA hd).comp (ihg hB hBdb)
  | congr hf he ih =>
    intro x hx
    filter_upwards [ih hA hd x hx] with a ha
    exact ⟨ha.1, by rw [← he ha.1, ha.2, ← he hx]⟩

/-- A proper special preparation with doubly bounded image is locally a translation. -/
private theorem properUnaryLocalTranslation {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set (Pair₁ r)} {T : Pair₁ r → Pair₁ q}
    (hT : IsContProperSpecialCovariant S A T) : UnaryLocalTranslation A T := by
  have : OrderTopology K := ⟨rfl⟩
  cases hT with
  | special h => exact unarySpecialLocalTranslation I h h.toSpecial.domain.1 h.toSpecial.domain.2.1
  | prepared b hb hb0 hA hinv h =>
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    have hprep : UnaryLocalTranslation A (boundedPreparation O b) := by
      intro x hx
      let e := Homeomorph.funUnique (Fin 1) K
      have he : e.symm (x.1 0) = x.1 := funext fun i => by rw [Fin.eq_zero i]; rfl
      obtain ⟨ρ, hρ, hrad⟩ := hA.radius
      have hopen := ((hrad x.2).isOpen hO.out hc0 hc hρ).preimage e.symm.continuous
      have hmem := hopen.mem_nhds (show e.symm (x.1 0) ∈ vfFiber A x.2 from he.symm ▸ hx)
      filter_upwards [hmem, eventually_mem_disc_iff hc0 hc ((map_ne_zero O.valuation).mpr hb0)
        (x.1 0)]
        with a ha hap
      have hval (i : Fin 1) : O.valuation a < O.valuation b ↔ O.valuation (x.1 i) < O.valuation b :=
        Fin.eq_zero i ▸ hap
      refine ⟨ha, Prod.ext (funext fun i => ?_) ?_⟩
      · simp only [boundedPreparation, Fin.eq_zero i, hap]
        split_ifs <;> ring
      · simp only [boundedPreparation]
        congr 1
        funext i
        simp only [hval i]
    exact hprep.comp (unarySpecialLocalTranslation I h
      (isProperInvariant_boundedPreparation_image hb0 hA hinv)
      (isDoublyBoundedVF_boundedPreparation_image hb0 hA.bounded))

/-- Definability of a graph is preserved under inversion on its image. -/
private theorem mixedPredInverseGraph {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set (Pair₁ r)} {T : Pair₁ r → Pair₁ q}
    (hT : MixedPred (O := O) (J := L) (P := P) S (GraphOn A T)) (hi : InjOn T A) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (T '' A) (Function.invFunOn T A)) := by
  classical
  refine (hT.comap Sum.swap Sum.swap).congr fun v t => ?_
  let x : Pair₁ q := (v ∘ Sum.inl, t ∘ Sum.inl)
  let y : Pair₁ r := (v ∘ Sum.inr, t ∘ Sum.inr)
  change (y ∈ A ∧ T y = x) ↔ (x ∈ T '' A ∧ Function.invFunOn T A x = y)
  exact ⟨fun ⟨hy, he⟩ => he ▸ ⟨mem_image_of_mem T hy, hi.leftInvOn_invFunOn hy⟩,
    fun ⟨⟨z, hz, he⟩, hy⟩ => by
      rw [← he, hi.leftInvOn_invFunOn hz] at hy
      exact hy ▸ ⟨hz, he⟩⟩

/-- A unary disc with fixed RV coordinates. -/
private def unaryDiscAt {r : ℕ} (x : Pair₁ r) (ρ : O.ValueGroup) :
    Set (Pair₁ r) :=
  (fun a => ((fun _ => a), x.2)) '' openDisc O (x.1 0) ρ

/-- A map has matched discs inside every pair of neighborhoods of a point and its image. -/
private def SmallMatchedUnaryDiscs {r q : ℕ} (A : Set (Pair₁ r))
    (f : Pair₁ r → Pair₁ q) : Prop :=
  ∀ x ∈ A, ∀ U ∈ 𝓝 (x.1 0), ∀ V ∈ 𝓝 ((f x).1 0),
    ∃ ρ σ : O.ValueGroup, ρ ≠ 0 ∧ σ ≠ 0 ∧
      openDisc O (x.1 0) ρ ⊆ U ∧ openDisc O ((f x).1 0) σ ⊆ V ∧
      unaryDiscAt x ρ ⊆ A ∧ f '' unaryDiscAt x ρ = unaryDiscAt (f x) σ

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Containment of concentric open discs implies the inequality of their radii. -/
private theorem unaryDisc_radius_le {a : K} {ρ σ : O.ValueGroup}
    (h : openDisc O a ρ ⊆ openDisc O a σ) : ρ ≤ σ := by
  by_contra! hlt
  obtain ⟨b, hb⟩ := O.valuation_surjective σ
  have hmem : a + b ∈ openDisc O a ρ := by
    change O.valuation (a + b - a) < ρ
    simpa only [add_sub_cancel_left, hb] using hlt
  have h' : O.valuation (a + b - a) < σ := h hmem
  exact (lt_irrefl σ) (by simpa only [add_sub_cancel_left, hb] using h')

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unaryDiscAt_mem {p x : Pair₁ r} {ρ : O.ValueGroup} :
    x ∈ unaryDiscAt p ρ ↔ x.2 = p.2 ∧ O.valuation (x.1 0 - p.1 0) < ρ :=
  ⟨fun ⟨a, ha, h⟩ => ⟨(congrArg Prod.snd h).symm, h ▸
      (show O.valuation ((fun _ : Fin 1 => a) 0 - p.1 0) < ρ from ha)⟩,
    fun ⟨ht, hv⟩ => ⟨x.1 0, hv, unaryProd_ext rfl ht.symm⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unaryDiscAt_label {p x : Pair₁ r} {ρ : O.ValueGroup}
    (hp : p.1 0 ≠ 0) (hb : ρ ≤ O.valuation (p.1 0)) :
    x ∈ unaryDiscAt p ρ ↔ polydiscRVMap O x = polydiscRVMap O p ∧
      O.valuation (x.1 0 - p.1 0) < ρ := by
  rw [unaryDiscAt_mem]
  exact ⟨fun ⟨ht, hv⟩ => ⟨unary_label_ext ((rv_eq_rv_iff_valuation O hp).2
    (hv.trans_le hb)) ht, hv⟩, fun ⟨h, hv⟩ => ⟨unary_label_tags h, hv⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Cap membership is membership in the tagged open disc at the aperture radius. -/
private theorem unaryCap_mem_disc {p x : Pair₁ r} {e : K} :
    unaryCap p e x ↔ x ∈ unaryDiscAt p (O.valuation (p.1 0 * e)) :=
  unaryDiscAt_mem.symm

/-- Matched small discs give base apertures below any prescribed nonzero base bounds. -/
private theorem exists_bounded_matched_apertures {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (pts : BaseVFPoints S) {A : Set (Pair₁ r)}
    {f : Pair₁ r → Pair₁ q} (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hi : InjOn f A) (hpb : rvHull O A = A) (hpb' : rvHull O (f '' A) = f '' A)
    (hsmall : SmallMatchedUnaryDiscs A f) {p : Pair₁ r}
    (hp : p ∈ A) (hp0 : p.1 0 ≠ 0) (hp'0 : (f p).1 0 ≠ 0)
    (hpS : p.1 0 ∈ S.carrier .vf) (htS : ∀ i, p.2 i ∈ S.carrier .rv)
    (hp'S : (f p).1 0 ∈ S.carrier .vf) (ht'S : ∀ i, (f p).2 i ∈ S.carrier .rv)
    {b b' : K} (hb : b ∈ S.carrier .vf) (hb' : b' ∈ S.carrier .vf) (hb0 : b ≠ 0)
    (hb'0 : b' ≠ 0) :
    ∃ e : Fin 2 → K, (∀ i, e i ∈ S.carrier .vf ∧ e i ≠ 0 ∧ O.valuation (e i) ≤ 1) ∧
      O.valuation (p.1 0 * e 0) ≤ O.valuation b ∧
      O.valuation ((f p).1 0 * e 1) ≤ O.valuation b' ∧
      unaryDiscAt p (O.valuation (p.1 0 * e 0)) ⊆ A ∧
      f '' unaryDiscAt p (O.valuation (p.1 0 * e 0)) =
        unaryDiscAt (f p) (O.valuation ((f p).1 0 * e 1)) := by
  have hF := I.section2.terms
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hmin (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
      min (O.valuation x) (O.valuation y) ≠ 0 :=
    (lt_min (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hx))
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hy))).ne'
  let u := min (O.valuation (p.1 0)) (O.valuation b)
  let w := min (O.valuation ((f p).1 0)) (O.valuation b')
  have hu := hmin _ _ hp0 hb0
  have hw := hmin _ _ hp'0 hb'0
  obtain ⟨ρ, σ, hρ, hσ, hdu, hdw, hsub, himg⟩ := hsmall p hp
    (openDisc O (p.1 0) u) ((isOpen_openDisc hO.out hc0 hc _ hu).mem_nhds
      (mem_openDisc_center O hu _))
    (openDisc O ((f p).1 0) w) ((isOpen_openDisc hO.out hc0 hc _ hw).mem_nhds
      (mem_openDisc_center O hw _))
  have hρu := unaryDisc_radius_le hdu
  have hσw := unaryDisc_radius_le hdw
  have point (k : K) (hk : k ≠ 0) (γ : O.ValueGroup) (hγ : γ ≠ 0) (hle : γ ≤ O.valuation k) :
      ∃ e : K, e ≠ 0 ∧ O.valuation e ≤ 1 ∧ O.valuation (k * e) = γ := by
    have hk' := (Valuation.ne_zero_iff O.valuation).2 hk
    obtain ⟨e, he⟩ := O.valuation_surjective (γ / O.valuation k)
    have hem : O.valuation (k * e) = γ := by
      rw [map_mul, he, mul_comm, div_mul_cancel₀ _ hk']
    refine ⟨e, fun he₀ => hγ (by rw [← hem, he₀, mul_zero, map_zero]), ?_, hem⟩
    exact he.symm ▸ (div_le_one₀ (pos_iff_ne_zero.mpr hk')).2 hle
  obtain ⟨e₀, he₀, hle₀, hv₀⟩ := point _ hp0 ρ hρ (hρu.trans (min_le_left _ _))
  obtain ⟨e₁, he₁, hle₁, hv₁⟩ := point _ hp'0 σ hσ (hσw.trans (min_le_left _ _))
  let Extra (e : Fin 2 → K) := O.valuation (p.1 0 * e 0) ≤ O.valuation b ∧
    O.valuation ((f p).1 0 * e 1) ≤ O.valuation b'
  have valDef {x y : K} (hx : x ∈ S.carrier .vf) (hy : y ∈ S.carrier .vf) (k : Fin 2) :
      MixedPred (O := O) (J := L) (P := P) S (R := Empty)
        (fun v : Fin 2 → K => fun _ => O.valuation (x * v k) ≤ O.valuation y) := by
    let Q : Set K := {x, y}
    have hQ : Q ⊆ S.carrier .vf := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    let a : Q := ⟨x, by simp [Q]⟩
    let b : Q := ⟨y, by simp [Q]⟩
    refine (mixedPredS_val_le hF hQ (cMul F.toFieldTerms (.var (.inl a)) (.var (.inr 0)))
      (.var (.inl b)) ![k]).congr fun v _ => ?_
    simp [a, b, realize_cMul hF.toInterpretsFieldTerms]
  obtain ⟨e, heS, he, heb, hef⟩ := exists_matched_base_apertures hF pts hf
    hpS hp0 htS hp'S ht'S (Extra := Extra) ((valDef hpS hb 0).and (valDef hp'S hb' 1))
    (by
      refine ⟨![e₀, e₁], ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact ⟨he₀, hle₀⟩
        · exact ⟨he₁, hle₁⟩
      · change O.valuation (p.1 0 * e₀) ≤ _ ∧ O.valuation ((f p).1 0 * e₁) ≤ _
        rw [hv₀, hv₁]
        exact ⟨hρu.trans (min_le_right _ _), hσw.trans (min_le_right _ _)⟩
      · intro x hx
        rw [unaryCap_mem_disc, unaryCap_mem_disc]
        change x ∈ unaryDiscAt p (O.valuation (p.1 0 * e₀)) ↔
          f x ∈ unaryDiscAt (f p) (O.valuation ((f p).1 0 * e₁))
        rw [hv₀, hv₁, ← himg]
        exact ⟨mem_image_of_mem f, fun ⟨y, hy, heq⟩ => hi (hsub hy) hx heq ▸ hy⟩)
  have capSubset {n : ℕ} {D : Set (Pair₁ n)} {x : Pair₁ n} {d : K}
      (hD : rvHull O D = D) (hx : x ∈ D) (hx0 : x.1 0 ≠ 0) (hd : O.valuation d ≤ 1) :
      unaryDiscAt x (O.valuation (x.1 0 * d)) ⊆ D :=
    fun y hy => hD ▸ ⟨x, hx, (unaryCap_label hx0 hd (unaryCap_mem_disc.2 hy)).symm⟩
  have hcap := capSubset hpb hp hp0 (he 0).2
  refine ⟨e, fun i => ⟨heS i, he i⟩, heb.1, heb.2, hcap, Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact unaryCap_mem_disc.1 ((hef x (hcap hx)).1 (unaryCap_mem_disc.2 hx))
  · intro hy
    obtain ⟨x, hx, rfl⟩ := capSubset hpb' (mem_image_of_mem f hp) hp'0 (he 1).2 hy
    exact ⟨x, unaryCap_mem_disc.1 ((hef x hx).2 (unaryCap_mem_disc.2 hy)), rfl⟩

/-- Disc-to-disc partitions give arbitrarily small matched discs at each source point. -/
private theorem smallMatchedUnaryDiscs {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {r q : ℕ} {A : Set (Point r)}
    {f : Pair₁ r → Pair₁ q}
    (hcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t))
    (hpartition : ∀ s t, UnaryFiberDiscPartition A f s t) :
    SmallMatchedUnaryDiscs A f := by
  have : OrderTopology K := ⟨rfl⟩
  intro x hx U hU V hV
  let a := x.1 0
  let b := (f x).1 0
  let s := x.2
  let t := (f x).2
  let D := {y : K | (fun _ : Fin 1 => y) ∈ fiberDom A f s t}
  let g := fun y : K => (f (fun _ => y, s)).1 0
  let e := Homeomorph.funUnique (Fin 1) K
  have he : (fun _ : Fin 1 => a) = x.1 := unaryExt rfl
  have ha : a ∈ D := show (fun _ => a) ∈ fiberDom A f s t from he.symm ▸ ⟨hx, rfl⟩
  have hga : g a = b := congrArg (fun v => (f (v,s)).1 0) he
  have hgCont : ContinuousOn g D :=
    (e.continuous.comp_continuousOn (hcont s t)).comp e.symm.continuous.continuousOn (fun _ h => h)
  obtain ⟨p, hp, hlocals⟩ := hpartition s t
  obtain ⟨hsub, hdd⟩ := hlocals a ha
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hd := (isOpen_openDisc hO.out hc0 hc a (hp.1 a ha)).mem_nhds
    (mem_openDisc_center O (hp.1 a ha) a)
  have hgc := (hgCont a ha).continuousAt (mem_of_superset hd hsub)
  have hGV : g ⁻¹' V ∈ 𝓝 a := hgc (hga.symm ▸ hV)
  obtain ⟨ρ, hρ, hρall⟩ := (nhds_hasBasis_openDisc hO.out hc0 hc a).mem_iff.mp
    (inter_mem hU (inter_mem hd hGV))
  have hρD : openDisc O a ρ ⊆ D := fun _ hy => hsub (hρall hy).2.1
  obtain ⟨b', σ, hσ, himg⟩ := hdd.2.2.1 a ρ hρ (fun _ hy => (hρall hy).2.1)
  have hbb : b ∈ openDisc O b' σ :=
    hga ▸ himg ▸ mem_image_of_mem g (mem_openDisc_center O hρ a)
  have hσc := himg.trans (openDisc_change_center O hbb).symm
  refine ⟨ρ, σ, hρ, hσ, fun _ hy => (hρall hy).1, ?_, ?_, ?_⟩
  · rw [← hσc]
    rintro _ ⟨y, hy, rfl⟩
    exact (hρall hy).2.2
  · rintro _ ⟨y, hy, rfl⟩
    exact (hρD hy).1
  · have hpoint (y : K) (hy : y ∈ openDisc O a ρ) :
        f ((fun _ => y), s) = ((fun _ => g y), t) :=
      Prod.ext (funext fun i => by rw [Fin.eq_zero i]) (hρD hy).2
    rw [unaryDiscAt, unaryDiscAt, image_image, ← hσc, image_image]
    exact (show EqOn (f ∘ fun y => ((fun _ => y), s))
      ((fun y => ((fun _ => y), t)) ∘ g) (openDisc O a ρ) from hpoint).image_eq

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Translation with fixed tags sends a disc onto the disc of the same radius at the image. -/
private theorem imageUnaryDiscOfTranslation {r q : ℕ}
    {T : Pair₁ r → Pair₁ q}
    {x : Pair₁ r} {ρ : O.ValueGroup}
    (hT : ∀ a ∈ openDisc O (x.1 0) ρ,
      T ((fun _ => a), x.2) = ((fun _ => (T x).1 0 + (a - x.1 0)), (T x).2)) :
    T '' unaryDiscAt x ρ = unaryDiscAt (T x) ρ := by
  have h := IntegrationTCVF.Section2.image_openDisc_affine (O := O)
    (a := x.1 0) (b := (T x).1 0) (d := 1) one_ne_zero ρ
  simp only [one_mul, map_one, mul_one] at h
  rw [unaryDiscAt, unaryDiscAt, ← h, image_image, image_image]
  exact EqOn.image_eq hT

omit [IsStrictOrderedRing K] hO in
/-- On a disc bounded by the initial leading term, the pseudo lift uses one translation. -/
private theorem unaryPseudoLift_guard {r : ℕ}
    {A : Set (Pair₁ r)} {T : Centripetal O 0 r}
    (hT : T.Valid .pseudo A) {p : Pair₁ r} {ρ : O.ValueGroup}
    (hρ : ρ ≠ 0) (hb : ρ ≤ O.valuation (p.1 0)) :
    ∀ y ∈ unaryDiscAt p ρ, polydiscRVMap O y = polydiscRVMap O p ∧
      (T.lift y).1 0 = (T.lift p).1 0 + (y.1 0 - p.1 0) := by
  classical
  intro y hy
  have he := ((unaryDiscAt_label (unary_nonzero_of_bound hρ hb) hb).mp hy).1
  have hl : T.InLocus y ↔ T.InLocus p := by simp only [Centripetal.InLocus, he]
  have hf : T.focus y = T.focus p := by
    rw [← hT.focus_update y 0, ← hT.focus_update p 0, unaryUpdate, unaryUpdate,
      unary_label_tags he]
  refine ⟨he,?_⟩
  rw [unaryPseudoLift_coordinates hT y, unaryPseudoLift_coordinates hT p]
  simp only [hl, hf, Fin.eq_zero T.coord]
  ring

omit [IsStrictOrderedRing K] hO in
/-- A radius bounded by both leading terms keeps the clause tag and the disc radius. -/
private theorem unaryPseudoLift_disc {r : ℕ}
    {A : Set (Pair₁ r)} {T : Centripetal O 0 r}
    (hT : T.Valid .pseudo A) {p : Pair₁ r} {ρ : O.ValueGroup}
    (hρ : ρ ≠ 0) (hb : ρ ≤ O.valuation (p.1 0)) (hb' : ρ ≤ O.valuation ((T.lift p).1 0)) :
    T.lift '' unaryDiscAt p ρ = unaryDiscAt (T.lift p) ρ := by
  classical
  apply imageUnaryDiscOfTranslation
  intro a ha
  let y : Pair₁ r := (fun _ => a,p.2)
  have hy : y ∈ unaryDiscAt p ρ := ⟨a,ha,rfl⟩
  have h := (unaryPseudoLift_guard hT hρ hb y hy).2
  have hp := unary_nonzero_of_bound hρ hb'
  have he := O.valuation.map_eq_of_sub_lt (show
      O.valuation ((T.lift y).1 0 - (T.lift p).1 0) < O.valuation ((T.lift p).1 0) by
    rw [h, add_sub_cancel_left]
    exact ha.trans_le hb')
  have hy0 := unary_nonzero_of_bound hρ (he.symm ▸ hb')
  have hnotzero (w : Pair₁ r) (hw : (T.lift w).1 0 ≠ 0) :
      ¬ (T.InLocus w ∧ w.1 T.coord = T.focus w) :=
    fun ⟨h₁,h₂⟩ => hw ((unaryPseudoLift_center_iff hT h₁).mpr h₂)
  refine unaryProd_ext h ?_
  rw [unaryPseudoLift_coordinates hT y, unaryPseudoLift_coordinates hT p]
  simp only [ite_eq_right (hnotzero y hy0), ite_eq_right (hnotzero p hp), y]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Regularization preserves discs whose radius is bounded by the initial leading term. -/
private theorem unaryRegularize_disc {r : ℕ} {p : Pair₁ r}
    {ρ : O.ValueGroup} (hρ : ρ ≠ 0) (hb : ρ ≤ O.valuation (p.1 0)) :
    regularize O '' unaryDiscAt p ρ = unaryDiscAt (regularize O p) ρ := by
  have hp : p.1 0 ≠ 0 := unary_nonzero_of_bound hρ hb
  apply imageUnaryDiscOfTranslation
  intro a ha
  have harv : rv O a = rv O (p.1 0) := (rv_eq_rv_iff_valuation O hp).mpr (ha.trans_le hb)
  exact unaryProd_ext (add_sub_cancel _ _).symm
    (congrArg (Fin.append · p.2) (unaryExt harv))

omit hO in
/-- Matched small discs are preserved by unary preparations that are locally translations. -/
private theorem SmallMatchedUnaryDiscs.conjugate {r q r' q' : ℕ}
    {A : Set (Pair₁ r)} {B : Set (Pair₁ q)}
    {f : Pair₁ r → Pair₁ q}
    {T : Pair₁ r → Pair₁ r'} {U : Pair₁ q → Pair₁ q'}
    {g : Pair₁ r' → Pair₁ q'}
    (hf : SmallMatchedUnaryDiscs A f) (hAB : MapsTo f A B)
    (hT : UnaryLocalTranslation A T) (hU : UnaryLocalTranslation B U)
    (hg : ∀ x ∈ A, g (T x) = U (f x)) : SmallMatchedUnaryDiscs (T '' A) g := by
  have : OrderTopology K := ⟨rfl⟩
  rintro _ ⟨x, hx, rfl⟩ V hV W hW
  rw [hg x hx] at hW
  let l (a : K) := (T x).1 0 + (a - x.1 0)
  let r (b : K) := (U (f x)).1 0 + (b - (f x).1 0)
  have shift (a b : K) : Continuous (fun z => b + (z - a)) := by fun_prop
  have hl : l ⁻¹' V ∈ 𝓝 (x.1 0) := (shift _ _).continuousAt (by simpa [l] using hV)
  have hr : r ⁻¹' W ∈ 𝓝 ((f x).1 0) := (shift _ _).continuousAt (by simpa [r] using hW)
  obtain ⟨ρ, σ, hρ, hσ, hρV, hσW, hsub, himg⟩ := hf x hx _
    (inter_mem (hT x hx) hl) _ (inter_mem (hU (f x) (hAB hx)) hr)
  have h₁ := imageUnaryDiscOfTranslation (fun a ha => (hρV ha).1.2)
  have h₂ := imageUnaryDiscOfTranslation (fun a ha => (hσW ha).1.2)
  have disc_mono {a b : K} {ρ : O.ValueGroup} {V : Set K}
      (h : openDisc O a ρ ⊆ (fun z => b + (z - a)) ⁻¹' V) : openDisc O b ρ ⊆ V := by
    have he := IntegrationTCVF.Section2.image_openDisc_affine (O := O)
      (a := a) (b := b) (d := 1) one_ne_zero ρ
    simp only [one_mul, map_one, mul_one] at he
    exact he ▸ image_subset_iff.mpr h
  refine ⟨ρ, σ, hρ, hσ, disc_mono (fun _ hy => (hρV hy).2), ?_, h₁ ▸ image_mono hsub, ?_⟩
  · rw [hg x hx]
    exact disc_mono (fun _ hy => (hσW hy).2)
  · rw [hg x hx, ← h₁, ← h₂, ← himg, image_image, image_image]
    exact (show EqOn (g ∘ T) (U ∘ f) (unaryDiscAt x ρ) from fun y hy => hg y (hsub hy)).image_eq

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A bounded pullback is proper invariant at a common lower bound for the field values. -/
private theorem properInvariant_of_boundedUnaryPullback {r : ℕ} {A : Set (Pair₁ r)}
    (hp : rvHull O A = A) (hv : IsDoublyBoundedVF O (Prod.fst '' A))
    (ht : IsDoublyBoundedRV O (Prod.snd '' A)) : IsProperInvariant O A := by
  obtain ⟨ρ, hρ, hval⟩ := (isDoublyBoundedVF_iff _).mp hv
  refine ⟨(isBoundedVF_iff _).mpr ⟨ρ⁻¹, inv_ne_zero hρ, fun a ha i => (hval a ha i).2⟩,
    ht, ρ, hρ, fun t => (isInvariant_const_iff hρ).mpr fun a ha b hba => ?_⟩
  have h := (hval a (mem_image_of_mem Prod.fst ha) 0).1
  exact hp ▸ ⟨(a,t), ha, unary_label_ext
    ((rv_eq_rv_iff_valuation O (unary_nonzero_of_bound hρ h)).2 ((hba 0).trans_le h)).symm rfl⟩

/-- A continuous proper special chain can follow a proper preparation. -/
private theorem contProper_comp {S : SortedSubstructure M₀} {n r q p : ℕ}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {T : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin q → RV0 O)}
    {U : (Fin (n + 1) → K) × (Fin q → RV0 O) → (Fin (n + 1) → K) × (Fin p → RV0 O)}
    (hT : IsContProperSpecialCovariant S A T) (hU : IsContSpecialCovariant S .proper (T '' A) U) :
    IsContProperSpecialCovariant S A (U ∘ T) := by
  cases hT with
  | special h => exact .special (.comp h hU)
  | prepared b hb hb0 hA hinv h =>
    rw [image_comp] at hU
    exact .prepared b hb hb0 hA hinv (.comp h hU)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Finite tag fibers persist when each output field point has finitely many source field points. -/
private theorem unaryFiniteTagFibers_image {r q : ℕ} {A : Set (Pair₁ r)}
    {T : Pair₁ r → Pair₁ q} (hfin : ∀ a : Fin 1 → K, {t | (a,t) ∈ A}.Finite)
    (hinput : ∀ a : Fin 1 → K, ∃ C : Set K, C.Finite ∧
      ∀ x ∈ A, (T x).1 = a → x.1 0 ∈ C) :
    ∀ a : Fin 1 → K, {t | (a,t) ∈ T '' A}.Finite := by
  intro a
  obtain ⟨C,hC,hinput⟩ := hinput a
  let tags (c : K) := {t | ((fun _ : Fin 1 => c),t) ∈ A}
  let output (c : K) := (fun t => (T ((fun _ => c),t)).2) '' tags c
  have h := hC.biUnion (t := output) (fun c _ => (hfin (fun _ => c)).image _)
  apply h.subset
  rintro t ⟨x,hx,hxt⟩
  have he : ((fun _ : Fin 1 => x.1 0), x.2) = x := unaryProd_ext rfl rfl
  exact mem_iUnion.mpr ⟨x.1 0, mem_iUnion.mpr
    ⟨hinput x hx (congrArg Prod.fst hxt), x.2, he.symm ▸ hx, he.symm ▸ congrArg Prod.snd hxt⟩⟩

/-- A unary special covariant chain preserves finite tag fibers. -/
private theorem unarySpecial_finiteTags {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S)
    {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1) {r q : ℕ}
    {A : Set (Pair₁ r)} {T : Pair₁ r → Pair₁ q}
    {kind : SpecialKind} (hT : IsSpecialCovariant S kind A T)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ A))
    (hfin : ∀ a : Fin 1 → K, {t | (a,t) ∈ A}.Finite) :
    ∀ a : Fin 1 → K, {t | (a,t) ∈ T '' A}.Finite := by
  classical
  induction hT using IsSpecialCovariant.inductionOn with
  | id A _ => simpa only [image_id] using hfin
  | regularize A _ =>
    exact unaryFiniteTagFibers_image hfin fun a =>
      ⟨{a 0}, finite_singleton _, fun _ _ hx => mem_singleton_iff.mpr (congrFun hx 0)⟩
  | centripetal A T hT hdef _ =>
    let c (t : Fin _ → RV0 O) := T.focus (fun _ => 0,t)
    have hC : (range c).Finite := unaryFocus_finite_range Pin he hs hdef
    have hc (x : Pair₁ _) : T.focus x = c x.2 := by
      rw [← hT.focus_update x 0, unaryUpdate]
    let C := insert 0 (range c ∪ (fun z : K => z * (1 - T.liftPoint)) '' range c)
    have hCf : C.Finite := (hC.union (hC.image _)).insert _
    apply unaryFiniteTagFibers_image hfin
    intro a
    refine ⟨(fun z => a 0 + z) '' C, hCf.image _, fun x _ hx => ?_⟩
    let d := if T.Collapsed x then T.focus x * (1 - T.liftPoint)
      else if T.InLocus x then T.focus x else 0
    have hv := congrFun hx T.coord
    change Function.update x.1 T.coord (x.1 T.coord - d) T.coord = a T.coord at hv
    rw [Function.update_self, Fin.eq_zero T.coord] at hv
    refine ⟨d, ?_, (eq_add_of_sub_eq hv).symm⟩
    dsimp only [d]
    rw [hc]
    split_ifs with h₁ h₂
    · exact mem_insert_of_mem _ (Or.inr (mem_image_of_mem _ (mem_range_self x.2)))
    · exact mem_insert_of_mem _ (Or.inl (mem_range_self x.2))
    · exact mem_insert _ _
  | comp hf _ ihf ihg =>
    simpa only [image_comp] using
      ihg (mixedPred_image (IsSpecialCovariant.mixedPred_graph hF hf hA)) (ihf hA hfin)
  | congr _ he ih =>
    rw [← he.image_eq]
    exact ih hA hfin

/-- A proper unary preparation preserves finite tag fibers. -/
private theorem unaryProper_finiteTags {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S)
    {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1) {r q : ℕ}
    {A : Set (Pair₁ r)} {T : Pair₁ r → Pair₁ q}
    (hT : IsContProperSpecialCovariant S A T)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ A))
    (hfin : ∀ a : Fin 1 → K, {t | (a,t) ∈ A}.Finite) :
    ∀ a : Fin 1 → K, {t | (a,t) ∈ T '' A}.Finite := by
  cases hT with
  | special h => exact unarySpecial_finiteTags hF Pin he hs h.toSpecial hA hfin
  | prepared b hb _ _ _ h =>
    have hbound : ∀ a : Fin 1 → K, {t | (a,t) ∈ boundedPreparation O b '' A}.Finite := by
      apply unaryFiniteTagFibers_image hfin
      intro a
      refine ⟨{a 0, a 0 - b}, (finite_singleton _).insert _, fun x hx heq => ?_⟩
      have hr := congrFun heq 0
      change (if O.valuation (x.1 0) < O.valuation b then x.1 0 + b else x.1 0) = a 0 at hr
      split_ifs at hr
      · exact Or.inr (mem_singleton_iff.mpr (eq_sub_of_add_eq hr))
      · exact Or.inl hr
    have hg := (hA.comap Sum.inl Sum.inl).and (mixedPred_boundedPreparation_graph hF hb)
    simpa only [image_comp] using
      unarySpecial_finiteTags hF Pin he hs h.toSpecial (mixedPred_image hg) hbound

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The points sent to field zero by the pseudo preparation. -/
private def UnaryPseudoSeeds {r q : ℕ} (A : Set (Pair₁ r)) (T : Pair₁ r → Pair₁ q) :
    Set (Pair₁ r) := {x ∈ A | (T x).1 0 = 0}

/-- Zero seeds are finite, definable, and named over the base. -/
private theorem unaryPseudoSeeds_properties {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {r q : ℕ} {A : Set (Pair₁ r)} {T : Pair₁ r → Pair₁ q}
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn A T))
    (hinj : InjOn T A) (hfin : {t | ((fun _ : Fin 1 => 0), t) ∈ T '' A}.Finite) :
    (UnaryPseudoSeeds A T).Finite ∧
      ∀ x ∈ UnaryPseudoSeeds A T, x.1 0 ∈ S.carrier .vf ∧ ∀ i, x.2 i ∈ S.carrier .rv := by
  have hZ : (UnaryPseudoSeeds A T).Finite := by
    refine Set.Finite.of_finite_image (f := T) ?_ (hinj.mono fun _ hx => hx.1)
    apply (hfin.image (fun t => ((fun _ : Fin 1 => 0),t))).subset
    rintro _ ⟨x,hx,rfl⟩
    have heq : ((fun _ : Fin 1 => 0), (T x).2) = T x := unaryProd_ext hx.2.symm rfl
    exact ⟨(T x).2, heq.symm ▸ mem_image_of_mem T hx.1, heq⟩
  have hd : MixedPred (O := O) (J := L) (P := P) S
      (fun v t => (v,t) ∈ UnaryPseudoSeeds A T) := by
    refine (hgraph.and (MixedPred.eq_zero hF (Sum.inr 0))).exists_mixed.congr fun v t => ?_
    change (∃ a : Fin 1 → K, ∃ s : Fin q → RV0 O,
      ((v,t) ∈ A ∧ T (v,t) = (a,s)) ∧ a 0 = 0) ↔ (v,t) ∈ UnaryPseudoSeeds A T
    exact ⟨fun ⟨a,s,⟨hx,he⟩,hz⟩ => ⟨hx, he.symm ▸ hz⟩,
      fun hx => ⟨(T (v,t)).1,(T (v,t)).2,⟨hx.1,rfl⟩,hx.2⟩⟩
  exact ⟨hZ, finiteUnaryPoints_mem_base pts hZ hd⟩

/-- Conjugate a unary bijection by proper preparations of its source and target. -/
private theorem prepareConjugatedUnary {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    (pts : BaseVFPoints S) {r q : ℕ} {A : Set (Pair₁ r)} {B : Set (Pair₁ q)}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ A))
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ B))
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O B)
    {f : Pair₁ r → Pair₁ q} (hi : InjOn f A) (himg : f '' A = B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    ∃ (r' q' : ℕ) (U : Pair₁ r → Pair₁ r') (V : Pair₁ q → Pair₁ q'),
      IsContProperSpecialCovariant S A U ∧ IsContProperSpecialCovariant S B V ∧
      rvHull O (U '' A) = U '' A ∧ rvHull O (V '' B) = V '' B ∧
      IsProperInvariant O (U '' A) ∧ IsProperInvariant O (V '' B) ∧
      IsDoublyBoundedVF O (Prod.fst '' (U '' A)) ∧ IsDoublyBoundedVF O (Prod.fst '' (V '' B)) ∧
      (let g := V ∘ f ∘ Function.invFunOn U A
       MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ U '' A) ∧
       MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ V '' B) ∧
       InjOn g (U '' A) ∧ g '' (U '' A) = V '' B ∧
       MixedPred (O := O) (J := L) (P := P) S (GraphOn (U '' A) g) ∧
       ∀ x ∈ A, g (U x) = V (f x)) := by
  have hF := I.section2.terms
  obtain ⟨r', U, hU, pU, uVF, uRV⟩ := prepareProperUnary I Pin pts hA hAi
  obtain ⟨q', V, hV, pV, vVF, vRV⟩ := prepareProperUnary I Pin pts hB hBi
  have iu := IsProperSpecialCovariant.injOn hU.toProper
  have iv := IsProperSpecialCovariant.injOn hV.toProper
  have du := IsProperSpecialCovariant.mixedPred_graph hF hU.toProper hA
  have dv := IsProperSpecialCovariant.mixedPred_graph hF hV.toProper hB
  let u := Function.invFunOn U A
  let h := f ∘ u
  have hu : u '' (U '' A) = A := iu.invFunOn_image subset_rfl
  have hh : h '' (U '' A) = B := by rw [image_comp, hu, himg]
  have hGraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (U '' A) h) :=
    mixedPred_graph_comp (mixedPredInverseGraph du iu) (hu.symm ▸ hf)
  have hInj := hi.comp (Function.invFunOn_injOn_image U A) (surjOn_image U A).mapsTo_invFunOn
  refine ⟨r', q', U, V, hU, hV, pU, pV, properInvariant_of_boundedUnaryPullback pU uVF uRV,
    properInvariant_of_boundedUnaryPullback pV vVF vRV, uVF, vVF,
    mixedPred_image du, mixedPred_image dv, iv.comp hInj (fun _ hx => hh ▸ mem_image_of_mem h hx),
    ?_, mixedPred_graph_comp hGraph (hh.symm ▸ dv), ?_⟩
  · exact (image_comp V h _).trans (congrArg (V '' ·) hh)
  · exact fun x hx => congrArg (V ∘ f) (iu.leftInvOn_invFunOn hx)

/-- The caps of a unary pseudo chain, indexed by its terminal zero points. -/
private structure UnaryCapFamily {S : SortedSubstructure M₀} {r : ℕ}
    (A : Set (Pair₁ r)) (ι : Type u) where
  seed : ι → A
  radiusPoint : ι → K
  radius_mem : ∀ i, radiusPoint i ∈ S.carrier .vf
  radius_ne : ∀ i, radiusPoint i ≠ 0
  key : A → Option ι
  seed_key : ∀ i, key (seed i) = some i

/-- Finite base seeds and their images have disjoint, matched caps within prescribed bounds. -/
private theorem existsMatchedCapFamilies {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (pts : BaseVFPoints S) {A : Set (Pair₁ r)} {B : Set (Pair₁ q)}
    {f : Pair₁ r → Pair₁ q} (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hi : InjOn f A) (himg : f '' A = B) (hpb : rvHull O A = A) (hpb' : rvHull O B = B)
    (hsmall : SmallMatchedUnaryDiscs A f) {ι : Type u} [Finite ι]
    (seed : ι → A) (hinj : Function.Injective seed)
    (hv : ∀ i, (seed i).val.1 0 ∈ S.carrier .vf ∧ (seed i).val.1 0 ≠ 0 ∧
      ∀ j, (seed i).val.2 j ∈ S.carrier .rv)
    (hv' : ∀ i, (f (seed i).val).1 0 ∈ S.carrier .vf ∧ (f (seed i).val).1 0 ≠ 0 ∧
      ∀ j, (f (seed i).val).2 j ∈ S.carrier .rv)
    (b b' : ι → K)
    (hb : ∀ i, b i ∈ S.carrier .vf ∧ b i ≠ 0) (hb' : ∀ i, b' i ∈ S.carrier .vf ∧ b' i ≠ 0) :
    ∃ (C : UnaryCapFamily (S := S) A ι) (C' : UnaryCapFamily (S := S) B ι),
      C.seed = seed ∧ (∀ i, (C'.seed i).val = f (seed i).val) ∧
      (∀ i, O.valuation (C.radiusPoint i) ≤ O.valuation (b i) ∧
        O.valuation (C'.radiusPoint i) ≤ O.valuation (b' i)) ∧
      (∀ i, Subtype.val '' {x : A | C.key x = some i} =
        unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i))) ∧
      (∀ i, Subtype.val '' {x : B | C'.key x = some i} =
        unaryDiscAt (C'.seed i).val (O.valuation (C'.radiusPoint i))) ∧
      ∀ x : A, C'.key ⟨f x, himg ▸ mem_image_of_mem f x.property⟩ = C.key x := by
  have hF := I.section2.terms
  classical
  let W := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
  have hW (x : K) : x ∈ W ↔ x ∈ S.carrier .vf :=
    mem_subfieldOfFieldSubstructure F hF _ x
  let : Fintype ι := Fintype.ofFinite ι
  let v (i : ι) := (seed i).val.1 0
  let cand (i : ι) (j : Option ι) := j.elim (b i) (fun j =>
    if v i = v j then b i else v i - v j)
  have hc (i : ι) (j : Option ι) : cand i j ∈ S.carrier .vf ∧ cand i j ≠ 0 := by
    cases j with
    | none => exact hb i
    | some j =>
      by_cases h : v i = v j
      · simpa [cand, h] using hb i
      · simpa [cand, h] using And.intro
          ((hW _).1 (W.sub_mem ((hW _).2 (hv i).1) ((hW _).2 (hv j).1))) (sub_ne_zero.mpr h)
  have bound (i : ι) : ∃ d : K, d ∈ S.carrier .vf ∧ d ≠ 0 ∧
      ∀ j, O.valuation d ≤ O.valuation (cand i j) := by
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Option ι))
      (fun j => O.valuation (cand i j)) ⟨none, Finset.mem_univ _⟩
    exact ⟨cand i j, (hc i j).1, (hc i j).2, fun k => hj k (Finset.mem_univ _)⟩
  choose d hd hd0 hdle using bound
  have apert (i : ι) := exists_bounded_matched_apertures I pts hf hi hpb (himg ▸ hpb') hsmall
    (seed i).property (hv i).2.1 (hv' i).2.1 (hv i).1 (hv i).2.2 (hv' i).1 (hv' i).2.2
    (hd i) (hb' i).1 (hd0 i) (hb' i).2
  choose e he hr hr' hsub heq using apert
  let ρ (i : ι) := v i * e i 0
  let σ (i : ι) := (f (seed i).val).1 0 * e i 1
  have hr0 (i : ι) : ρ i ≠ 0 := mul_ne_zero (hv i).2.1 (he i 0).2.1
  have hs0 (i : ι) : σ i ≠ 0 := mul_ne_zero (hv' i).2.1 (he i 1).2.1
  have hρS (i : ι) : ρ i ∈ S.carrier .vf :=
    (hW _).1 (W.mul_mem ((hW _).2 (hv i).1) ((hW _).2 (he i 0).1))
  have hσS (i : ι) : σ i ∈ S.carrier .vf :=
    (hW _).1 (W.mul_mem ((hW _).2 (hv' i).1) ((hW _).2 (he i 1).1))
  let C (i : ι) := unaryDiscAt (seed i).val (O.valuation (ρ i))
  let C' (i : ι) := unaryDiscAt (f (seed i).val) (O.valuation (σ i))
  have himages (i : ι) : f '' C i = C' i := heq i
  have hsub' (i : ι) : C' i ⊆ B := himages i ▸ himg ▸ image_mono (hsub i)
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hti, ha⟩ := unaryDiscAt_mem.mp hxi
    obtain ⟨htj, ha'⟩ := unaryDiscAt_mem.mp hxj
    have hn : v i ≠ v j := fun h =>
      hij (hinj (Subtype.ext (unaryProd_ext h (hti.symm.trans htj))))
    have hdij : O.valuation (ρ i) ≤ O.valuation (v i - v j) := (hr i).trans (by
      simpa [cand, hn] using hdle i (some j))
    have hdji : O.valuation (ρ j) ≤ O.valuation (v j - v i) := (hr j).trans (by
      simpa [cand, hn.symm] using hdle j (some i))
    have h1 : SameClass O (O.valuation (v i - v j)) (v i) (x.1 0) :=
      IntegrationTCVF.Section4.SameClass.symm (Or.inl (ha.trans_le hdij))
    have h2 : SameClass O (O.valuation (v i - v j)) (x.1 0) (v j) := by
      rw [← Valuation.map_neg, neg_sub]
      exact Or.inl (ha'.trans_le hdji)
    exact (h1.trans h2).elim (fun h => lt_irrefl _ h) hn
  have hdisj' : Pairwise (Function.onFun Disjoint C') := fun i j hij => by
    change Disjoint (C' i) (C' j)
    rw [← himages i, ← himages j]
    exact disjoint_image_image (fun x hx y hy he =>
      disjoint_left.mp (hdisj hij) hx (hi (hsub i hx) (hsub j hy) he ▸ hy))
  let k (x : A) : Option ι := if h : ∃ i, x.val ∈ C i then some h.choose else none
  let k' (x : B) : Option ι := if h : ∃ i, x.val ∈ C' i then some h.choose else none
  have key_iff {n : ℕ} {s : Set (Pair₁ n)} {P : ι → Set (Pair₁ n)}
      (hP : Pairwise (Function.onFun Disjoint P)) (x : s) (i : ι) :
      (if h : ∃ i, x.val ∈ P i then some h.choose else none) = some i ↔ x.val ∈ P i := by
    split_ifs with h
    · exact ⟨fun he => Option.some.inj he ▸ h.choose_spec, fun hm => congrArg some
        (by_contra fun hne => disjoint_left.mp (hP hne) h.choose_spec hm)⟩
    · simp [show x.val ∉ P i from fun hi => h ⟨i, hi⟩]
  let seed' (i : ι) : B := ⟨f (seed i).val, himg ▸ mem_image_of_mem f (seed i).property⟩
  have self {r : ℕ} (x : Pair₁ r) {γ : O.ValueGroup} (hγ : γ ≠ 0) :
      x ∈ unaryDiscAt x γ :=
    unaryDiscAt_mem.mpr ⟨rfl, mem_openDisc_center O hγ _⟩
  let F₁ : UnaryCapFamily (S := S) A ι := ⟨seed, ρ, hρS, hr0, k, fun i =>
    (key_iff hdisj (seed i) i).2 (self _ ((Valuation.ne_zero_iff _).2 (hr0 i)))⟩
  let F₂ : UnaryCapFamily (S := S) B ι := ⟨seed', σ, hσS, hs0, k', fun i =>
    (key_iff hdisj' (seed' i) i).2 (self _ ((Valuation.ne_zero_iff _).2 (hs0 i)))⟩
  have key_image {n : ℕ} {s : Set (Pair₁ n)} {P : Set (Pair₁ n)} {k : s → Option ι}
      {i : ι} (hP : P ⊆ s) (hk : ∀ x, k x = some i ↔ x.val ∈ P) :
      Subtype.val '' {x | k x = some i} = P :=
    Set.ext fun y => ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hk x).mp hx,
      fun hy => ⟨⟨y, hP hy⟩, (hk _).mpr hy, rfl⟩⟩
  refine ⟨F₁, F₂, rfl, fun _ => rfl, fun i => ⟨(hr i).trans (hdle i none), hr' i⟩,
    fun i => key_image (hsub i) (fun x => key_iff hdisj x i),
    fun i => key_image (hsub' i) (fun x => key_iff hdisj' x i), fun x => ?_⟩
  have hmatch (i : ι) : k' ⟨f x, himg ▸ mem_image_of_mem f x.property⟩ =
      some i ↔ k x = some i := by
    rw [key_iff hdisj', key_iff hdisj]
    change f x.val ∈ C' i ↔ x.val ∈ C i
    rw [← himages i]
    exact ⟨fun ⟨y, hy, h⟩ => hi (hsub i hy) x.property h ▸ hy, mem_image_of_mem f⟩
  change k' ⟨f x, himg ▸ mem_image_of_mem f x.property⟩ = k x
  apply Option.ext
  exact hmatch

/-- The proper image simulates the live part of the pseudo image and records frozen caps. -/
private structure UnaryCapStage {S : SortedSubstructure M₀} {r q p : ℕ}
    {A : Set (Pair₁ r)} {ι : Type u} (C : UnaryCapFamily (S := S) A ι)
    (D : Set (Pair₁ q)) (v : A → Pair₁ q) (w : Pair₁ r → Pair₁ p) where
  pseudo_inj : Function.Injective v
  pseudo_range : range v = D
  proper_chain : IsContSpecialCovariant S .proper A w
  proper_inv : IsProperInvariant O (w '' A)
  proper_bound : IsDoublyBoundedVF O (Prod.fst '' (w '' A))
  proper_pullback : rvHull O (w '' A) = w '' A
  base_seed : ∀ i, (w (C.seed i).val).1 0 ∈ S.carrier .vf ∧
    ∀ j, (w (C.seed i).val).2 j ∈ S.carrier .rv
  live_caps : ∀ i, (v (C.seed i)).1 0 ≠ 0 →
    v '' {x | C.key x = some i} = unaryDiscAt (v (C.seed i)) (O.valuation (C.radiusPoint i))
  frozen_caps : ∀ i, (v (C.seed i)).1 0 = 0 → ∀ x y,
    C.key x = some i → polydiscRVMap O (v x) = polydiscRVMap O (v y) → C.key y = some i
  labels : FreezesCaps (polydiscRVMap O ∘ v) (fun x => polydiscRVMap O (w x.val)) C.key
    {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0}
  field : ∀ x, C.key x ∉ {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0} →
    (w x.val).1 0 = (v x).1 0

/-- The initial proper pullback simulates the identity pseudo chain. -/
private theorem UnaryCapStage.initial {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pair₁ r)} {ι : Type u} (C : UnaryCapFamily (S := S) A ι)
    (hA : IsProperInvariant O A) (hd : IsDoublyBoundedVF O (Prod.fst '' A))
    (hfull : rvHull O A = A)
    (hbase : ∀ i, (C.seed i).val.1 0 ∈ S.carrier .vf ∧
      ∀ j, (C.seed i).val.2 j ∈ S.carrier .rv)
    (hcaps : ∀ i, Subtype.val '' {x | C.key x = some i} =
      unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i))) :
    UnaryCapStage C A Subtype.val id := by
  have hn (i : ι) := unary_nonzero_of_doublyBounded hd (C.seed i).property
  refine ⟨Subtype.val_injective, Subtype.range_val, .id A ⟨hA, hd, hA.doublyBounded⟩,
    (image_id (s := A)).symm ▸ hA,
    (image_id (s := A)).symm ▸ hd, (image_id (s := A)).symm ▸ hfull, hbase, fun i _ => hcaps i,
    fun i hz => (hn i hz).elim, ?_, fun _ _ => rfl⟩
  simp [FreezesCaps, hn]

/-- Matched caps and terminal pseudo labels give matched proper labels. -/
private theorem UnaryCapStage.match_terminal {S : SortedSubstructure M₀} {r s q q' p p' : ℕ}
    {A : Set (Pair₁ r)} {B : Set (Pair₁ s)} {ι : Type u}
    {C : UnaryCapFamily (S := S) A ι} {C' : UnaryCapFamily (S := S) B ι}
    {D : Set (Pair₁ q)} {D' : Set (Pair₁ q')} {v : A → Pair₁ q} {v' : B → Pair₁ q'}
    {w : Pair₁ r → Pair₁ p} {w' : Pair₁ s → Pair₁ p'}
    (H : UnaryCapStage C D v w) (H' : UnaryCapStage C' D' v' w') {f : A → B}
    (hz : ∀ i, (v (C.seed i)).1 0 = 0 ↔ (v' (C'.seed i)).1 0 = 0)
    (hk : ∀ x, C'.key (f x) = C.key x)
    (hp : ∀ x y, polydiscRVMap O (v x) = polydiscRVMap O (v y) ↔
      polydiscRVMap O (v' (f x)) = polydiscRVMap O (v' (f y))) :
    ∀ x y : A, polydiscRVMap O (w x.val) = polydiscRVMap O (w y.val) ↔
      polydiscRVMap O (w' (f x).val) = polydiscRVMap O (w' (f y).val) := by
  have he : {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0} =
      {k | ∃ i, k = some i ∧ (v' (C'.seed i)).1 0 = 0} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, hz]
  exact freezesCaps_pair (q' := fun y : B => polydiscRVMap O (w' y.val))
    (p' := polydiscRVMap O ∘ v') (f := f) H.labels (he.symm ▸ H'.labels) hk hp

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Each nonzero field point of a unary pullback shares its label with a distinct point. -/
private theorem unaryPullback_label_nontrivial {eps : K} (he : eps ≠ 0)
    (hs : O.valuation eps < 1) {r : ℕ} {A : Set (Pair₁ r)} (hfull : rvHull O A = A)
    {x : Pair₁ r} (hx : x ∈ A) (hx0 : x.1 0 ≠ 0) :
    ∃ y ∈ A, y ≠ x ∧ polydiscRVMap O y = polydiscRVMap O x := by
  obtain ⟨y, hlabel, hne⟩ :=
    GeneralizedEuler.Section5.nonpoint_unary_label O (x := (x.1 0, x.2)) hx0 he hs
  have hp : polydiscRVMap O ((fun _ => y.1), y.2) = polydiscRVMap O x :=
    unary_label_ext (congrArg Prod.fst hlabel).symm (congrArg Prod.snd hlabel).symm
  refine ⟨((fun _ => y.1), y.2), hfull.le ⟨x, hx, hp.symm⟩, ?_, hp⟩
  exact fun h => hne (congrArg (fun p : Pair₁ r => (p.1 0, p.2)) h)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- In a unary polydisc at field zero, the field coordinate and tags determine one point. -/
private theorem unary_zero_label_eq {r : ℕ} {x y : Pair₁ r}
    (hx : x.1 0 = 0) (h : polydiscRVMap O y = polydiscRVMap O x) : y = x := by
  have he := GeneralizedEuler.Section5.unary_label_eq_of_zero O hx
    (simultaneous_point_labels (I := Fin r) id h.symm)
  exact unaryProd_ext (congrArg Prod.fst he).symm (congrArg (fun p => p.2) he).symm

omit [IsStrictOrderedRing K] hO in
/-- Mutual contraction of a bijection between unary pullbacks matches their points at field zero. -/
private theorem unaryMatchedZero {eps : K} (he : eps ≠ 0) (hs : O.valuation eps < 1)
    {r s q q' : ℕ} {A : Set (Pair₁ r)} {B : Set (Pair₁ s)}
    {P : Pair₁ r → Pair₁ q} {Q : Pair₁ s → Pair₁ q'}
    {g : Pair₁ r → Pair₁ s} (hg : BijOn g A B)
    (hP : InjOn P A) (hQ : InjOn Q B) (hPA : rvHull O (P '' A) = P '' A)
    (hQB : rvHull O (Q '' B) = Q '' B)
    (hcon : ∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O (P x) = polydiscRVMap O (P y) ↔
      polydiscRVMap O (Q (g x)) = polydiscRVMap O (Q (g y))) :
    ∀ x ∈ A, (P x).1 0 = 0 ↔ (Q (g x)).1 0 = 0 := by
  intro x hx
  constructor
  · intro hx0
    by_contra hne
    obtain ⟨_,⟨b,hb,rfl⟩,hn,hlabel⟩ :=
      unaryPullback_label_nontrivial he hs hQB ⟨g x,hg.mapsTo hx,rfl⟩ hne
    obtain ⟨y,hy,rfl⟩ := hg.surjOn hb
    have hyx := hP hy hx (unary_zero_label_eq hx0 ((hcon y hy x hx).mpr hlabel))
    exact hn (hyx ▸ rfl)
  · intro hx0
    by_contra hne
    obtain ⟨_,⟨y,hy,rfl⟩,hn,hlabel⟩ :=
      unaryPullback_label_nontrivial he hs hPA ⟨x,hx,rfl⟩ hne
    have hgEq := hQ (hg.mapsTo hy) (hg.mapsTo hx)
      (unary_zero_label_eq hx0 ((hcon y hy x hx).mp hlabel))
    exact hn (hg.injOn hy hx hgEq ▸ rfl)

/-- Regularization of the pseudo image preserves the cap simulation. -/
private theorem UnaryCapStage.regularize {S : SortedSubstructure M₀} {r q p : ℕ}
    {A : Set (Pair₁ r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    {D : Set (Pair₁ q)} {v : A → Pair₁ q} {w : Pair₁ r → Pair₁ p}
    (H : UnaryCapStage C D v w) (hguard : ∀ i, (v (C.seed i)).1 0 ≠ 0 →
      O.valuation (C.radiusPoint i) ≤ O.valuation ((v (C.seed i)).1 0)) :
    UnaryCapStage C (regularize O '' D) (regularize O ∘ v) w := by
  refine ⟨regularize_injective.comp H.pseudo_inj, ?_, H.proper_chain, H.proper_inv,
    H.proper_bound, H.proper_pullback, H.base_seed, ?_, ?_, ?_, H.field⟩
  · rw [range_comp, H.pseudo_range]
  · intro i hi
    rw [image_comp, H.live_caps i hi]
    exact unaryRegularize_disc ((Valuation.ne_zero_iff _).2 (C.radius_ne i)) (hguard i hi)
  · intro i hi x y hx he
    exact H.frozen_caps i hi x y hx (unaryRegularize_label_iff.mp he)
  · intro x y
    have hr (z : Pair₁ q) : (IntegrationTCVF.Section4.regularize O z).1 0 = z.1 0 := rfl
    simpa only [Function.comp_apply, unaryRegularize_label_iff, hr] using H.labels x y

/-- A live cap consists exactly of the points in its current tagged disc. -/
private theorem UnaryCapStage.live_iff {S : SortedSubstructure M₀} {r q p : ℕ}
    {A : Set (Pair₁ r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    {D : Set (Pair₁ q)} {v : A → Pair₁ q} {w : Pair₁ r → Pair₁ p}
    (H : UnaryCapStage C D v w) {i : ι} (hi : (v (C.seed i)).1 0 ≠ 0)
    (hb : O.valuation (C.radiusPoint i) ≤ O.valuation ((v (C.seed i)).1 0)) (x : A) :
    C.key x = some i ↔ polydiscRVMap O (v x) = polydiscRVMap O (v (C.seed i)) ∧
      O.valuation ((v x).1 0 - (v (C.seed i)).1 0) < O.valuation (C.radiusPoint i) := by
  let y := v (C.seed i)
  let ρ := O.valuation (C.radiusPoint i)
  have he : C.key x = some i ↔ v x ∈ unaryDiscAt y ρ := by
    rw [← H.live_caps i hi]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, he⟩ => H.pseudo_inj he ▸ hz⟩
  exact he.trans (unaryDiscAt_label hi hb)

/-- A pseudo centripetal stage is simulated by proper lifts at its live polydiscs. -/
private theorem UnaryCapStage.step {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {r q p : ℕ} {A : Set (Pair₁ r)} [Nonempty A]
    {ι : Type u} {C : UnaryCapFamily (S := S) A ι} {D : Set (Pair₁ q)}
    {v : A → Pair₁ q} {w : Pair₁ r → Pair₁ p} (H : UnaryCapStage C D v w)
    (hD : rvHull O D = D) {T : Centripetal O 0 q}
    (hT : T.Valid .pseudo D) (hfinite : T.locus.Finite)
    (hseed : ∀ x, (T.lift (v x)).1 0 = 0 → ∃ i, C.seed i = x)
    (hb : ∀ i, (v (C.seed i)).1 0 ≠ 0 →
      O.valuation (C.radiusPoint i) ≤ O.valuation ((v (C.seed i)).1 0))
    (hb' : ∀ i, (T.lift (v (C.seed i))).1 0 ≠ 0 →
      O.valuation (C.radiusPoint i) ≤ O.valuation ((T.lift (v (C.seed i))).1 0)) :
    ∃ (p' : ℕ) (w' : Pair₁ r → Pair₁ p'),
      UnaryCapStage C (T.lift '' D) (T.lift ∘ v) w' := by
  have hF := I.section2.terms
  classical
  let pol := polydiscRVMap O ∘ v
  let frozen := {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0}
  let frozen' := {k | ∃ i, k = some i ∧ (T.lift (v (C.seed i))).1 0 = 0}
  let focus (a : (Fin 1 → RV0 O) × (Fin q → RV0 O)) := T.focus ((fun _ => 0), a.2)
  let U := hfinite.toFinset.filter (fun a => ∃ x, C.key x ∉ frozen ∧ pol x = a)
  have hDmem (x : A) : v x ∈ D := H.pseudo_range ▸ mem_range_self x
  have hfoc (z : Pair₁ q) : T.focus z = focus (polydiscRVMap O z) := by
    rw [← hT.focus_update z 0, unaryUpdate]
    rfl
  have coords (x : A) : (T.lift (v x)).1 0 =
      (v x).1 0 - (if T.InLocus (v x) then focus (pol x) else 0) := by
    simpa only [Fin.eq_zero T.coord, hfoc, pol, Function.comp_apply] using
      congrFun (congrArg Prod.fst (unaryPseudoLift_coordinates hT (v x))) 0
  have loc (x : A) : T.InLocus (v x) ↔ pol x ∈ T.locus := Iff.rfl
  have huz (a) : a ∈ U ↔ a ∈ T.locus ∧ ∃ x, C.key x ∉ frozen ∧ pol x = a := by
    simp only [U, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hlive (x : A) (hx : C.key x ∉ frozen) : (v x).1 0 ≠ 0 := by
    intro hz
    obtain ⟨i, rfl⟩ := hseed x (unaryPseudoLift_zero hT (hDmem x) hz)
    exact hx ⟨i, C.seed_key i, hz⟩
  have hU (x : A) (hx : C.key x ∉ frozen) : pol x ∈ U ↔ T.InLocus (v x) :=
    (huz _).trans (and_iff_left ⟨x, hx, rfl⟩)
  have centered (z : Pair₁ q) (hl : T.InLocus z) (he : z.1 0 = T.focus z) :
      (T.lift z).1 0 = 0 :=
    (unaryPseudoLift_center_iff hT hl).2 (Fin.eq_zero T.coord ▸ he)
  have hex (a) (ha : a ∈ U) : ∃ i, pol (C.seed i) = a ∧
      (v (C.seed i)).1 0 = focus a ∧ C.key (C.seed i) ∉ frozen := by
    obtain ⟨haT, x, hx, hxa⟩ := (huz a).mp ha
    let z : Pair₁ q := ((fun _ => focus a), a.2)
    have hzx : polydiscRVMap O z = pol x := by
      have hl : T.InLocus (v x) := (loc x).2 (hxa.symm ▸ haT)
      have hrv := hT.focus_rv _ (hDmem x) hl
      rw [hfoc, show polydiscRVMap O (v x) = a from hxa, Fin.eq_zero T.coord] at hrv
      exact Prod.ext (unaryExt hrv) (congrArg Prod.snd hxa).symm
    have hz : z ∈ D := hD ▸ ⟨v x, hDmem x, hzx.symm⟩
    obtain ⟨y, hy⟩ : z ∈ range v := H.pseudo_range.symm ▸ hz
    have hya : pol y = a := (congrArg (polydiscRVMap O) hy).trans (hzx.trans hxa)
    have hyf : C.key y ∉ frozen := by
      rintro ⟨i, hi, hzi⟩
      exact hx ⟨i, H.frozen_caps i hzi y x hi (hya.trans hxa.symm), hzi⟩
    have hy0 := centered (v y) ((loc y).2 (hya.symm ▸ haT)) (by
      rw [hfoc, show polydiscRVMap O (v y) = a from hya, hy])
    obtain ⟨i, rfl⟩ := hseed y hy0
    exact ⟨i, hya, congrFun (congrArg Prod.fst hy) 0, hyf⟩
  let k (a : (Fin 1 → RV0 O) × (Fin q → RV0 O)) : A :=
    if h : a ∈ U then C.seed ((hex a h).choose) else Classical.choice inferInstance
  let rad (a) := if ha : a ∈ U then C.radiusPoint ((hex a ha).choose) else 0
  let ap (a) := rad a / focus a
  have hk (a) (ha : a ∈ U) : ∃ i, k a = C.seed i ∧ rad a = C.radiusPoint i ∧
      pol (k a) = a ∧ (v (k a)).1 0 = focus a ∧ C.key (k a) ∉ frozen := by
    rw [show k a = C.seed ((hex a ha).choose) by simp [k, ha] ]
    exact ⟨_, rfl, by simp [rad, ha], (hex a ha).choose_spec⟩
  have hap (a) (ha : a ∈ U) : focus a ≠ 0 ∧ focus a * ap a = rad a := by
    obtain ⟨_, _, _, _, he, hf⟩ := hk a ha
    have hne := he ▸ hlive (k a) hf
    exact ⟨hne, mul_div_cancel₀ _ hne⟩
  have hk0 (a) (ha : a ∈ U) : (T.lift (v (k a))).1 0 = 0 := by
    obtain ⟨_, _, _, hl, he, _⟩ := hk a ha
    exact centered _ ((loc _).2 (hl.symm ▸ ((huz a).mp ha).1)) (by
      rw [hfoc, show polydiscRVMap O (v (k a)) = a from hl]
      exact he)
  have hseedKey : InjOn (C.key ∘ k) (↑U : Set _) := by
    intro a ha b hb eq
    obtain ⟨i, hi, _, hia, _, _⟩ := hk a ha
    obtain ⟨j, hj, _, hjb, _, _⟩ := hk b hb
    have hij : i = j := Option.some.inj (by simpa only [Function.comp_apply, hi, hj, C.seed_key]
      using eq)
    rw [← hia, ← hjb, hi, hj, hij]
  have frozen_mono : frozen ⊆ frozen' := fun _ ⟨i, hi, h0⟩ =>
    ⟨i, hi, unaryPseudoLift_zero hT (hDmem (C.seed i)) h0⟩
  have hfrozen : frozen ∪ (C.key ∘ k) '' (↑U : Set _) = frozen' := by
    refine subset_antisymm (union_subset frozen_mono ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨i, hi, _, _, _, _⟩ := hk a ha
      exact ⟨i, by rw [Function.comp_apply, hi, C.seed_key], hi ▸ hk0 a ha⟩
    · rintro _ ⟨i, rfl, hi⟩
      by_cases hz : (v (C.seed i)).1 0 = 0
      · exact Or.inl ⟨i, rfl, hz⟩
      · have hkey : C.key (C.seed i) ∉ frozen := by
          rintro ⟨j, hj, hj0⟩
          exact hz (Option.some.inj ((C.seed_key i).symm.trans hj) ▸ hj0)
        have hloc : T.InLocus (v (C.seed i)) := by
          by_contra hn
          exact hz (by simpa only [ite_eq_right hn, sub_zero, hi] using (coords (C.seed i)).symm)
        have hu := (hU (C.seed i) hkey).2 hloc
        obtain ⟨_, _, _, hpol, hf, _⟩ := hk _ hu
        have he : k (pol (C.seed i)) = C.seed i := H.pseudo_inj
          (unaryProd_ext (hf.trans (sub_eq_zero.mp (by
            simpa only [ite_eq_left hloc, hi] using (coords (C.seed i)).symm)).symm)
            (unary_label_tags hpol))
        exact Or.inr ⟨_, hu, by rw [Function.comp_apply, he, C.seed_key]⟩
  have hAp (a) (ha : a ∈ U) : ap a ∈ S.carrier .vf ∧ ap a ≠ 0 ∧ O.valuation (ap a) ≤ 1 := by
    obtain ⟨i, hi, hr, _, hv, hl⟩ := hk a ha
    have hne := (hap a ha).1
    have hle := hb i (hi ▸ hlive _ hl)
    rw [← hr, ← hi, hv] at hle
    have hmem : focus a ∈ S.carrier .vf := by
      rw [← hv, ← H.field (k a) hl, hi]
      exact (H.base_seed i).1
    refine ⟨unaryBase_div_mem hF (hr.symm ▸ C.radius_mem i) hmem,
      div_ne_zero (hr.symm ▸ C.radius_ne i) hne, ?_⟩
    change O.valuation (rad a / focus a) ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hne))).2 hle
  have hCap (a) (ha : a ∈ U) (x : A) (_ : C.key x ∉ frozen) :
      C.key x = C.key (k a) ↔ pol x = a ∧ O.valuation ((v x).1 0 - focus a) <
        O.valuation (focus a * ap a) := by
    obtain ⟨i, hi, hr, hp, hv, hf⟩ := hk a ha
    have h0 := hi ▸ hlive _ hf
    have hpi : pol (C.seed i) = a := hi ▸ hp
    rw [(hap a ha).2, hr, ← hv, hi, C.seed_key, ← hpi]
    exact H.live_iff h0 (hb i h0) x
  obtain ⟨p', w', hw', hInv, hBound, hPull, hFreeze, hVF, hBase⟩ :=
    freezesCaps_run I H.proper_chain H.proper_inv H.proper_bound H.proper_pullback
      pol (fun x => (v x).1 0) C.key frozen H.labels H.field U k ap focus
      (fun a ha => by obtain ⟨_, _, _, hx, hy, hz⟩ := hk a ha; exact ⟨hx, hy, hz, (hap a ha).1⟩)
      hseedKey hAp hCap
      (range C.seed) (fun a ha => by obtain ⟨i, hi, _, _, _, _⟩ := hk a ha; exact ⟨i, hi.symm⟩)
      (fun x ⟨i, hi⟩ => hi ▸ H.base_seed i)
  · rw [hfrozen] at hFreeze hVF
    refine ⟨p', w', (fun x y h => H.pseudo_inj (T.lift_injOn hT (hDmem x) (hDmem y) h)), ?_,
      hw', hInv, hBound, hPull, fun i => hBase _ ⟨i, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [range_comp, H.pseudo_range]
    · intro i hi
      have hp0 : (v (C.seed i)).1 0 ≠ 0 := fun h => hi (unaryPseudoLift_zero hT (hDmem _) h)
      rw [image_comp, H.live_caps i hp0]
      exact unaryPseudoLift_disc hT ((Valuation.ne_zero_iff _).2 (C.radius_ne i))
        (hb i hp0) (hb' i hi)
    · intro i hi x y hx hxy
      have hxy' := unaryPseudoLift_rv_refines hT (hDmem x) (hDmem y) hxy
      by_cases h0 : (v (C.seed i)).1 0 = 0
      · exact H.frozen_caps i h0 x y hx hxy'
      · have hc := H.live_iff h0 (hb i h0)
        obtain ⟨hxs, hxd⟩ := (hc x).1 hx
        have hys := hxy'.symm.trans hxs
        have he (z : A) (hz : pol z = pol (C.seed i)) :
            (T.lift (v z)).1 0 = (v z).1 0 - (v (C.seed i)).1 0 := by
          have hcv := (coords (C.seed i)).symm.trans hi
          rw [coords z, loc, hz, ← loc, ← sub_eq_zero.mp hcv]
        have hr := congrArg (unsignedValue O) (unary_label_vf hxy)
        simp only [Function.comp_apply, he x hxs, he y hys, unsignedValue_rv] at hr
        exact (hc y).2 ⟨hys, hr ▸ hxd⟩
    · intro x y
      refine (hFreeze x y).trans (or_congr Iff.rfl (and_congr_right fun hx => ?_))
      refine and_congr_right fun hy => ?_
      have hx0 := mt (frozen_mono (a := C.key x)) hx
      have hy0 := mt (frozen_mono (a := C.key y)) hy
      change _ ↔ polydiscRVMap O (T.lift (v x)) = polydiscRVMap O (T.lift (v y))
      rw [unaryPseudoLift_label_iff hT (hDmem x) (hDmem y), coords x, coords y,
        ← hU x hx0, ← hU y hy0]
      rw [Prod.ext_iff]
      refine and_congr_right fun he => ?_
      change pol x = pol y at he
      have ho : rv O ((v x).1 0) = rv O ((v y).1 0) := congrFun (congrArg Prod.fst he) 0
      by_cases hu : pol x ∈ U
      · simp only [ite_eq_left hu, ite_eq_left (he ▸ hu)]
      · simp only [ite_eq_right hu, ite_eq_right (he ▸ hu), sub_zero, ho]
    · intro x hx
      rw [hVF x hx]
      change _ = (T.lift (v x)).1 0
      simp only [coords x, hU x (mt (frozen_mono (a := C.key x)) hx)]

private theorem UnaryPseudoSequence.mem_prefixFields {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set (Pair₁ r)} {f : Pair₁ r → Pair₁ q}
    (C : UnaryPseudoSequence S A f) (x : Pair₁ r) : x.1 0 ∈ C.prefixFields x := by
  classical
  cases C <;> simp [UnaryPseudoSequence.prefixFields]

/-- A proper chain simulates the pseudo chain after capping its terminal zero points. -/
private theorem UnaryCapStage.run {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    {r q s : ℕ} {A : Set (Pair₁ r)} [Nonempty A]
    {ι : Type u} {C : UnaryCapFamily (S := S) A ι} {D : Set (Pair₁ q)}
    {f : Pair₁ q → Pair₁ s} (seq : UnaryPseudoSequence S D f) :
    ∀ {p : ℕ} {v : A → Pair₁ q} {w : Pair₁ r → Pair₁ p},
      UnaryCapStage C D v w →
      MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ D) → rvHull O D = D →
      (∀ a, {t | (a, t) ∈ D}.Finite) →
      (∀ x, (f (v x)).1 0 = 0 → ∃ i, C.seed i = x) →
      (∀ i, ∀ a ∈ seq.prefixFields (v (C.seed i)), a ≠ 0 →
        O.valuation (C.radiusPoint i) ≤ O.valuation a) →
      ∃ (p' : ℕ) (w' : Pair₁ r → Pair₁ p'), UnaryCapStage C (f '' D) (f ∘ v) w' := by
  classical
  have hF := I.section2.terms
  obtain ⟨e, he, hs⟩ := I.section2.nontrivial
  induction seq with
  | nil D =>
    intro p v w H _ _ _ _ _
    exact ⟨p, w, by simpa only [image_id, Function.id_comp] using H⟩
  | reg tail ih =>
    intro p v w H hD hfull hfin hseed hb
    have bound i := hb i _ (UnaryPseudoSequence.mem_prefixFields (.reg tail) _)
    have H' := H.regularize bound
    have hdef := mixedPred_image ((hD.comap Sum.inl Sum.inl).and mixedPred_regularize_graph)
    have hfin' := unarySpecial_finiteTags hF Pin he hs (kind := .pseudo)
      (.regularize _ trivial) hD hfin
    simpa only [Function.comp_assoc, image_comp] using
      ih H' hdef (rvHull_regularize hfull) hfin' hseed (fun i a ha => hb i a (by
        simpa only [UnaryPseudoSequence.prefixFields, Finset.mem_insert, Function.comp_apply]
          using Or.inr ha))
  | step T hT hdef tail ih =>
    intro p v w H hD hfull hfin hseed hb
    have bound i := hb i _ (UnaryPseudoSequence.mem_prefixFields (.step T hT hdef tail) _)
    have guard i a (ha : a ∈ tail.prefixFields (T.lift (v (C.seed i)))) :
        a ∈ (UnaryPseudoSequence.step T hT hdef tail).prefixFields (v (C.seed i)) := by
      simpa only [UnaryPseudoSequence.prefixFields, Finset.mem_insert] using Or.inr ha
    have hx (x : A) : T.lift (v x) ∈ T.lift '' _ :=
      mem_image_of_mem _ (H.pseudo_range ▸ mem_range_self x)
    have hseed' x (hx0 : (T.lift (v x)).1 0 = 0) := hseed x (tail.preservesZero (hx x) hx0)
    have hfinT := unaryPseudo_active_keys Pin he hs hfull hfin hT hdef
    have bound' i := hb i _ (guard i _ (tail.mem_prefixFields _))
    obtain ⟨p', w', H'⟩ := H.step I hfull hT hfinT hseed' bound bound'
    have hdef' := mixedPred_image (IsSpecialCovariant.mixedPred_graph hF
      (.centripetal _ T hT hdef trivial) hD)
    have hfin' := unarySpecial_finiteTags hF Pin he hs (.centripetal _ _ hT hdef trivial) hD hfin
    simpa only [Function.comp_assoc, image_comp] using
      ih H' hdef' (unaryPseudoLift_preserves hfull hT) hfin' hseed
        (fun i a ha => hb i a (guard i a ha))

/-- Proper unary preparation with matched discs gives matching RV pullbacks. -/
private theorem prepareMatchedUnary {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) (pts : BaseVFPoints S)
    {rA rB : ℕ} {A : Set (Point rA)} {B : Set (Point rB)} {f : Pair₁ rA → Pair₁ rB}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ A))
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ B))
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O B)
    (hfinA : ∀ a : Fin 1 → K, {t | (a, t) ∈ A}.Finite)
    (hfinB : ∀ a : Fin 1 → K, {t | (a, t) ∈ B}.Finite)
    (hinj : InjOn f A) (himg : f '' A = B)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hdiscs : SmallMatchedUnaryDiscs A f) :
    ∃ (ra rb : ℕ)
      (TA : Pair₁ rA → Pair₁ ra)
      (TB : Pair₁ rB → Pair₁ rb),
      IsContProperSpecialCovariant S A TA ∧
      IsContProperSpecialCovariant S B TB ∧
      rvHull O (TA '' A) = TA '' A ∧
      rvHull O (TB '' B) = TB '' B ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' A)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' B)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' A)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' B)) ∧
      ∀ x ∈ A, ∀ y ∈ A,
        (polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
          polydiscRVMap O (TB (f x)) = polydiscRVMap O (TB (f y))) := by
  have hF := I.section2.terms
  classical
  obtain ⟨r, q, U, V, hU, hV, pU, pV, iU, iV, dbU, dbV, dU, dV, ig, img, dg, eval⟩ :=
    prepareConjugatedUnary I Pin pts hA hB hAi hBi hinj himg hgraph
  let A' := U '' A
  let B' := V '' B
  let g := V ∘ f ∘ Function.invFunOn U A
  change g '' A' = B' at img
  change ∀ x ∈ A, g (U x) = V (f x) at eval
  have gm : MapsTo g A' B' := fun _ hx => img ▸ mem_image_of_mem g hx
  have hd := SmallMatchedUnaryDiscs.conjugate (g := g) hdiscs
    (fun _ hx => himg ▸ mem_image_of_mem f hx)
    (properUnaryLocalTranslation I hU) (properUnaryLocalTranslation I hV) eval
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have finU := unaryProper_finiteTags hF Pin hc0 hc hU hA hfinA
  have finV := unaryProper_finiteTags hF Pin hc0 hc hV hB hfinB
  obtain ⟨r', q', P, Q, hP, hQ, pP, pQ, hpq⟩ :=
    IntegrationTCVF.Section4.lemma_4_31 Pin charts ig img dg
  change ∀ x ∈ A', ∀ y ∈ A', polydiscRVMap O (P x) = polydiscRVMap O (P y) ↔
    polydiscRVMap O (Q (g x)) = polydiscRVMap O (Q (g y)) at hpq
  obtain ⟨P', ⟨sP⟩, ep⟩ := existsUnaryPseudoSequence hP
  obtain ⟨Q', ⟨sQ⟩, eq⟩ := existsUnaryPseudoSequence hQ
  suffices ∃ (ra rb : ℕ) (TA : Pair₁ r → Pair₁ ra)
      (TB : Pair₁ q → Pair₁ rb),
      IsContSpecialCovariant S .proper A' TA ∧ IsContSpecialCovariant S .proper B' TB ∧
      rvHull O (TA '' A') = TA '' A' ∧ rvHull O (TB '' B') = TB '' B' ∧
      ∀ x ∈ A', ∀ y ∈ A', polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
        polydiscRVMap O (TB (g x)) = polydiscRVMap O (TB (g y)) by
    obtain ⟨ra, rb, TA, TB, hTA, hTB, hpa, hpb, heq⟩ := this
    obtain ⟨iTA, dbTA⟩ := IsSpecialCovariant.isProperInvariant_image I hTA.toSpecial iU dbU
    obtain ⟨iTB, dbTB⟩ := IsSpecialCovariant.isProperInvariant_image I hTB.toSpecial iV dbV
    refine ⟨ra, rb, TA ∘ U, TB ∘ V, contProper_comp hU hTA, contProper_comp hV hTB,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [image_comp] using hpa
    · simpa only [image_comp] using hpb
    · simpa only [image_comp] using dbTA
    · simpa only [image_comp] using dbTB
    · simpa only [image_comp] using iTA.doublyBounded
    · simpa only [image_comp] using iTB.doublyBounded
    · intro x hx y hy
      simpa only [Function.comp_apply, eval x hx, eval y hy] using
        heq (U x) ⟨x, hx, rfl⟩ (U y) ⟨y, hy, rfl⟩
  rcases A'.eq_empty_or_nonempty with hEmpty | hne
  · exact ⟨r, q, id, id, .id A' ⟨iU, dbU, iU.doublyBounded⟩,
      .id B' ⟨iV, dbV, iV.doublyBounded⟩, by simpa only [image_id] using pU,
      by simpa only [image_id] using pV, fun _ hx => (hEmpty ▸ hx).elim⟩
  let : Nonempty A' := hne.to_subtype
  let : Nonempty B' := (show B'.Nonempty from img ▸ hne.image g).to_subtype
  have gBij : BijOn g A' B' := ⟨gm, ig, img ▸ surjOn_image g A'⟩
  have hzero := unaryMatchedZero hc0 hc gBij (IsSpecialCovariant.injOn hP)
    (IsSpecialCovariant.injOn hQ) pP pQ hpq
  have hfinP := unarySpecial_finiteTags hF Pin hc0 hc hP dU finU
  obtain ⟨hSeedFin, hSeedBase⟩ := unaryPseudoSeeds_properties hF pts
    (IsSpecialCovariant.mixedPred_graph hF hP dU) (IsSpecialCovariant.injOn hP) (hfinP (fun _ => 0))
  let seeds := UnaryPseudoSeeds A' P
  let : Finite seeds := hSeedFin.to_subtype
  let seed (i : seeds) : A' := ⟨i.val, i.property.1⟩
  let gs (x : A') : B' := ⟨g x.val, gm x.property⟩
  have hbase (i : seeds) := hSeedBase i.val i.property
  have hbase' (i : seeds) := unaryBasePoint_image_mem pts dg (seed i).property
    (hbase i).1 (hbase i).2
  have hn (i : seeds) := unary_nonzero_of_doublyBounded dbU (seed i).property
  have hn' (i : seeds) := unary_nonzero_of_doublyBounded dbV (gs (seed i)).property
  choose b hb hb0 hbg using fun i : seeds => sP.existsBaseGuardRadius hF pts dU
    (seed i).property (hbase i).1 (hbase i).2 (hbase i).1 (hn i)
  choose b' hb' hb0' hbg' using fun i : seeds => sQ.existsBaseGuardRadius hF pts dV
    (gs (seed i)).property (hbase' i).1 (hbase' i).2 (hbase' i).1 (hn' i)
  obtain ⟨C, C', hC, hC', hρ, hCaps, hCaps', hKeys⟩ :=
    existsMatchedCapFamilies I pts dg ig img pU pV hd seed
      (fun i j e => Subtype.ext (congrArg (fun x : A' => x.val) e))
      (fun i => ⟨(hbase i).1, hn i, (hbase i).2⟩)
      (fun i => ⟨(hbase' i).1, hn' i, (hbase' i).2⟩)
      b b' (fun i => ⟨hb i, hb0 i⟩) (fun i => ⟨hb' i, hb0' i⟩)
  have hCsub (i : seeds) : C'.seed i = gs (seed i) := Subtype.ext (hC' i)
  have H := UnaryCapStage.initial C iU dbU pU (fun i => hC ▸ hbase i) hCaps
  have H' := UnaryCapStage.initial C' iV dbV pV (fun i => (hCsub i).symm ▸ hbase' i) hCaps'
  have hseedP (x : A') (hx : (P' x.val).1 0 = 0) : ∃ i, C.seed i = x :=
    ⟨⟨x.val, x.property, ep x.property ▸ hx⟩, by rw [hC]⟩
  have hseedQ (y : B') (hy : (Q' y.val).1 0 = 0) : ∃ i, C'.seed i = y := by
    obtain ⟨x, hx, he⟩ := gBij.surjOn y.property
    have hx' : x ∈ seeds := ⟨hx, (hzero x hx).2 (he ▸ eq y.property ▸ hy)⟩
    exact ⟨⟨x, hx'⟩, Subtype.ext ((hC' ⟨x, hx'⟩).trans he)⟩
  obtain ⟨ra, TA, HA⟩ := H.run I Pin sP dU pU finU hseedP (fun i a ha hn =>
    (hρ i).1.trans (hbg i a (hC ▸ ha) hn))
  obtain ⟨rb, TB, HB⟩ := H'.run I Pin sQ dV pV finV hseedQ (fun i a ha hn =>
    (hρ i).2.trans (hbg' i a ((hCsub i) ▸ ha) hn))
  have hz (i : seeds) : (P' (C.seed i).val).1 0 = 0 ↔ (Q' (C'.seed i).val).1 0 = 0 := by
    rw [hC, hC' i, ep (seed i).property, eq (gs (seed i)).property]
    exact hzero _ (seed i).property
  refine ⟨ra, rb, TA, TB, HA.proper_chain, HB.proper_chain,
    HA.proper_pullback, HB.proper_pullback, fun x hx y hy => ?_⟩
  exact HA.match_terminal HB (f := gs) hz hKeys (fun a b => by
    simpa only [Function.comp_apply, gs, ep a.property, ep b.property,
      eq (gm a.property), eq (gm b.property)] using hpq a.val a.property b.val b.property)
    ⟨x, hx⟩ ⟨y, hy⟩

/-- **Lemma 4.31, second part**, for diamond steps of `μVF[1]`. -/
theorem lemma_4_31_diamond {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (charts : PositioningChartHypotheses S)
    (pts : BaseVFPoints S) {𝒜 ℬ : MuVFObject M₀ S 1} (h𝒜 : MuVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuVFObject.IsProperInvariantObject ℬ) (f : DiamondStep 𝒜 ℬ) :
    ∃ (ra rb : ℕ)
      (TA : (Fin 1 → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin 1 → K) × (Fin ra → RV0 O))
      (TB : (Fin 1 → K) × (Fin ℬ.rvArity → RV0 O) → (Fin 1 → K) × (Fin rb → RV0 O)),
      IsContProperSpecialCovariant S (fromSorted 𝒜.carrier) TA ∧
      IsContProperSpecialCovariant S (fromSorted ℬ.carrier) TB ∧
      rvHull O (TA '' fromSorted 𝒜.carrier) = TA '' fromSorted 𝒜.carrier ∧
      rvHull O (TB '' fromSorted ℬ.carrier) = TB '' fromSorted ℬ.carrier ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' fromSorted 𝒜.carrier)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' fromSorted ℬ.carrier)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' fromSorted 𝒜.carrier)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' fromSorted ℬ.carrier)) ∧
      ∀ x ∈ fromSorted 𝒜.carrier, ∀ y ∈ fromSorted 𝒜.carrier,
        (polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
          polydiscRVMap O (TB (f.map x)) = polydiscRVMap O (TB (f.map y))) :=
  prepareMatchedUnary I Pin charts pts
    (mixedPred_of_sorted mem_fromSorted_iff 𝒜.definable)
    (mixedPred_of_sorted mem_fromSorted_iff ℬ.definable) h𝒜.1 hℬ.1
    (IntegrationTCVF.Section4.finiteTagFibers_fromSorted 𝒜.finiteFibers)
    (IntegrationTCVF.Section4.finiteTagFibers_fromSorted ℬ.finiteFibers) f.injOn f.image f.graph
    (smallMatchedUnaryDiscs I f.cont (diamondUnaryDiscToDisc I h𝒜 hℬ f))

end IntegrationTCVF.Section4

/-!
## Lemma 4.31, second part, for `μΓVF^◇[1]`

`lemma_4_31_gammaDiamond`: if `f` is a diamond step between proper invariant objects of `μΓVF[1]`,
the special bijections `T_A`, `T_B` of Lemma 4.31 can be taken proper with continuous foci and the
prepared sets doubly bounded (as `lemma_4_31_diamond` for `μVF[1]`).
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- The unsigned value of the signed form is locally constant at fixed tags. -/
private theorem gammaUnaryForm_locallyConstant {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    {A : MuGammaVFObject M₀ S 1} (hA : MuGammaVFObject.IsProperInvariantObject A)
    (x : (Fin 1 → K) × (Fin A.rvArity → RV0 O)) (hx : x ∈ fromSorted A.carrier) :
    ∀ᶠ b in 𝓝 x.1, (b, x.2) ∈ fromSorted A.carrier →
      signedToUnsignedWithZero O (MuGammaVFObject.formExt A (b, x.2)) =
        signedToUnsignedWithZero O (MuGammaVFObject.formExt A x) := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨α, hα, hω⟩ := hA.2.1
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  filter_upwards [(isOpen_openPolydisc hc0 hc _ hα).mem_nhds (mem_openPolydisc_self hα x.1)]
    with b hb hbA
  exact congrArg (signedToUnsignedWithZero O) (hω x hx b hb hbA)

/-- The signed Jacobian identity gives a disc-to-disc partition of each unary field fiber. -/
private theorem gammaDiamondUnaryDiscToDisc {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    {𝒜 ℬ : MuGammaVFObject M₀ S 1} (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) (f : GammaDiamondStep 𝒜 ℬ)
    (s : Fin 𝒜.rvArity → RV0 O) (t : Fin ℬ.rvArity → RV0 O) :
    IntegrationTCVF.Section4.UnaryFiberDiscPartition (fromSorted 𝒜.carrier) f.map s t := by
  let val := signedToUnsignedWithZero O
  refine IntegrationTCVF.Section4.unaryFiberDiscPartition I f.injOn
    (f.image ▸ mapsTo_image _ _) f.graph f.covariant f.cont
    (val ∘ MuGammaVFObject.formExt 𝒜) (val ∘ MuGammaVFObject.formExt ℬ)
    (gammaUnaryForm_locallyConstant I h𝒜) (gammaUnaryForm_locallyConstant I hℬ) ?_ ?_ s t
  · intro y hy
    change val (MuGammaVFObject.formExt ℬ y) ≠ 0
    have he : MuGammaVFObject.formExt ℬ y = (ℬ.form ⟨mixedPoint y.1 y.2, hy⟩ : WithZero _) :=
      gammaFormExt_eq ℬ _ hy
    exact (map_ne_zero val).mpr (he.trans_ne WithZero.coe_ne_zero)
  · obtain ⟨N, hN, hDim, hJ⟩ := f.jacobian
    refine ⟨N, hN, hDim, fun x hx hn j hj => ?_⟩
    have hjval : val (signedValuation O hO.out j) = O.valuation j :=
      (signedToUnsigned_signedValue O hO.out (rv O j)).trans (unsignedValue_rv O j)
    have hform := hJ (mixedPoint x.1 x.2) hx hn j hj
    change MuGammaVFObject.formExt 𝒜 x =
      MuGammaVFObject.formExt ℬ (f.map x) * signedValuation O hO.out j at hform
    simpa only [Function.comp_apply, map_mul, hjval] using congrArg val hform

/-- **Lemma 4.31, second part**, for diamond steps of `μΓVF[1]`. -/
theorem lemma_4_31_gammaDiamond {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (charts : PositioningChartHypotheses S)
    (pts : BaseVFPoints S) {𝒜 ℬ : MuGammaVFObject M₀ S 1}
    (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) (f : GammaDiamondStep 𝒜 ℬ) :
    ∃ (ra rb : ℕ)
      (TA : (Fin 1 → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin 1 → K) × (Fin ra → RV0 O))
      (TB : (Fin 1 → K) × (Fin ℬ.rvArity → RV0 O) → (Fin 1 → K) × (Fin rb → RV0 O)),
      IsContProperSpecialCovariant S (fromSorted 𝒜.carrier) TA ∧
      IsContProperSpecialCovariant S (fromSorted ℬ.carrier) TB ∧
      rvHull O (TA '' fromSorted 𝒜.carrier) = TA '' fromSorted 𝒜.carrier ∧
      rvHull O (TB '' fromSorted ℬ.carrier) = TB '' fromSorted ℬ.carrier ∧
      IsDoublyBoundedVF O (Prod.fst '' (TA '' fromSorted 𝒜.carrier)) ∧
      IsDoublyBoundedVF O (Prod.fst '' (TB '' fromSorted ℬ.carrier)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TA '' fromSorted 𝒜.carrier)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (TB '' fromSorted ℬ.carrier)) ∧
      ∀ x ∈ fromSorted 𝒜.carrier, ∀ y ∈ fromSorted 𝒜.carrier,
        (polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
          polydiscRVMap O (TB (f.map x)) = polydiscRVMap O (TB (f.map y))) :=
  IntegrationTCVF.Section4.prepareMatchedUnary I Pin charts pts
    (mixedPred_of_sorted mem_fromSorted_iff 𝒜.definable)
    (mixedPred_of_sorted mem_fromSorted_iff ℬ.definable) h𝒜.1 hℬ.1
    (IntegrationTCVF.Section4.finiteTagFibers_fromSorted 𝒜.finiteFibers)
    (IntegrationTCVF.Section4.finiteTagFibers_fromSorted ℬ.finiteFibers) f.injOn f.image f.graph
    (IntegrationTCVF.Section4.smallMatchedUnaryDiscs I f.cont
      (gammaDiamondUnaryDiscToDisc I h𝒜 hℬ f))

end IntegrationTCVF.Section4
