module

public import TCVFSection5.TwoCellComparison
public import TCVFSection5.StandardContractions
public import Section3.FieldCalculusDefinability
public import TCVFSection5.Lemma521Pseudo
public import TCVFSection5.Lemma514
public import TCVFSection5.Lemma521Proper
public import TCVFSection5.Lemma521Charts
import all TCVFSection4.FormGraph
import all TCVFSection5.Lemma514

/-!
# Lemma 5.21: decomposition into two-cells

Pseudo and proper standard contractions with two-cell terminal fibers,
including truncation to the first two heads and the two-cell obstruction.
-/

public section

namespace IntegrationTCVF.Section5

/-! ## The obstruction from a zero field coordinate -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L} {n k d : ℕ}

local notation "Fam" => RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

private theorem ProperContractionHead.exists_ne_same_contractHead
    (Icov : CovarianceInputs (L := L) O P F) {A : Fam (n + 1) k} {B : Fam n (k + 1)}
    {f : Pt (n + 1) A.tags → Pt (n + 1) B.tags} (H : ProperContractionHead A B f)
    (p : Pt (n + 1) A.tags) (hp : p ∈ A.carrier) :
    ∃ q ∈ A.carrier, q.1 0 ≠ p.1 0 ∧ contractHead f q = contractHead f p := by
  let : OrderTopology K := ⟨rfl⟩
  let χ (x : K) : Fin (n + 1) → K := Fin.cons x (p.1 ∘ Fin.succ)
  let U := fiberDom (numberedFamily A H.src) (numberedMap H.src H.dst f)
    (p.2 ∘ H.src) ((f p).2 ∘ H.dst)
  have hχ : Continuous χ := continuous_pi fun i =>
    Fin.cases (motive := fun i => Continuous (fun x => χ x i)) continuous_id
      (fun _ => continuous_const) i
  have hU : IsOpen (χ ⁻¹' U) := (diamond_fibers_clopen Icov H.covariant _ _).1.isOpen.preimage hχ
  have ht : (p.2 ∘ H.src) ∘ H.src.symm = p.2 := funext fun i =>
    congrArg p.2 (H.src.apply_symm_apply i)
  have hχp : p.1 0 ∈ χ ⁻¹' U := by
    change (χ (p.1 0), (p.2 ∘ H.src) ∘ H.src.symm) ∈ A.carrier ∧
      (f (χ (p.1 0), (p.2 ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst = (f p).2 ∘ H.dst
    rw [ht, show χ (p.1 0) = p.1 from Fin.cons_self_tail p.1]
    exact ⟨hp, rfl⟩
  obtain ⟨x, hx, hxp⟩ : ∃ x ∈ χ ⁻¹' U, x ≠ p.1 0 := by
    by_contra! h
    exact not_isOpen_singleton (p.1 0) ((Set.Subset.antisymm
      (fun _ hx => Set.mem_singleton_iff.mpr (h _ hx)) (singleton_subset_iff.mpr hχp)) ▸ hU)
  let q : Pt (n + 1) A.tags := (χ x, p.2)
  change (χ x, (p.2 ∘ H.src) ∘ H.src.symm) ∈ A.carrier ∧
    (f (χ x, (p.2 ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst = (f p).2 ∘ H.dst at hx
  rw [ht] at hx
  refine ⟨q, hx.1, hxp, Prod.ext ?_ ?_⟩
  · exact (H.keep q hx.1).1.trans (H.keep p hp).1.symm
  · funext i
    obtain ⟨j, rfl⟩ := H.dst.surjective i
    exact congrFun hx.2 j

private theorem ContractionRun.exists_ne_same_tags
    (Icov : CovarianceInputs (L := L) O P F) {A : Fam (n + 1) k} {T : Fam 0 d}
    {f : Pt (n + 1) A.tags → Pt (n + 1) T.tags} (run : ContractionRun .proper A T f)
    (p : Pt (n + 1) A.tags) (hp : p ∈ A.carrier) :
    ∃ q ∈ A.carrier, q.1 0 ≠ p.1 0 ∧ (f q).2 = (f p).2 := by
  cases run with
  | @next _ _ _ _ _ _ f₀ g₀ head _ =>
    cases head with
    | proper H =>
      obtain ⟨q, hq, hne, he⟩ := H.exists_ne_same_contractHead Icov p hp
      exact ⟨q, hq, hne, congrArg (fun z => (g₀ z).2) he⟩

/-- A proper contraction cannot have only 2-cell source fibers if its source contains
the origin. The first contracted coordinate can vary with the terminal tags fixed. -/
theorem StandardContraction.not_all_planeFibers_twoCell_of_zero
    (Icov : CovarianceInputs (L := L) O P F) {A : Fam 2 k} {σ : Equiv.Perm (Fin 2)}
    (C : StandardContraction .proper A σ) {t : A.tags → RV0 O}
    (hzero : ((0 : Fin 2 → K), t) ∈ A.carrier) :
    ¬ ∀ s ∈ C.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.planeFiber s) := by
  let p : Pt 2 A.tags := (0, t)
  let s := C.contract p
  have hp : p ∈ (A.permuteVF σ).carrier := hzero
  obtain ⟨q, hq, hne, he⟩ := C.run.exists_ne_same_tags Icov p hp
  let a := q.1 ∘ σ.symm
  have ha : (a, q.2) ∈ A.carrier := hq
  have hc : a ∘ σ = q.1 := funext fun i => congrArg q.1 (σ.symm_apply_apply i)
  have hqa : C.contract (a, q.2) = s := by
    change (C.lift (a ∘ σ, q.2)).2 ∘ C.tags = (C.lift p).2 ∘ C.tags
    exact (congrArg (fun b : Fin 2 → K => (C.lift (b, q.2)).2 ∘ C.tags) hc).trans
      (congrArg (fun v => v ∘ C.tags) he)
  have hs : s ∈ C.terminalObject.carrier := C.contract_image ▸ mem_image_of_mem C.contract hzero
  have hpa : ![(0 : K), 0] = 0 := by
    funext i
    fin_cases i <;> rfl
  have haa : ![a 0, a 1] = a := by
    funext i
    fin_cases i <;> rfl
  intro h
  obtain ⟨ε, u, hcell⟩ := h s hs
  obtain ⟨v, hv⟩ := hcell.polydiscRVMap_eq
  have h₀ : ((0 : K), 0) ∈ C.planeFiber s := by
    refine ⟨t, ?_⟩
    rw [hpa]
    exact ⟨hzero, rfl⟩
  have h₁ : (a 0, a 1) ∈ C.planeFiber s := by
    refine ⟨q.2, ?_⟩
    rw [haa]
    exact ⟨ha, hqa⟩
  have hr := congrArg Prod.fst ((hv (0,0) h₀ (fun _ : Fin 0 => 0)).trans
    (hv (a 0,a 1) h₁ (fun _ : Fin 0 => 0)).symm)
  change (rv O ∘ ![0, 0]) = rv O ∘ ![a 0, a 1] at hr
  rw [hpa, haa] at hr
  have hz : rv O 0 = rv O (q.1 0) := by
    simpa only [Function.comp_apply, Pi.zero_apply, a, Equiv.symm_apply_apply] using
      congrFun hr (σ 0)
  exact hne ((rv_eq_zero_iff O).mp (hz.symm.trans (map_zero (rv O))))

/-- A proper first head whose input contains a zero in the contracted coordinate
cannot produce 2-cell source fibers with any choice of second head. -/
theorem ProperContractionHead.not_twoHeadCellFibers_of_zero
    (Icov : CovarianceInputs (L := L) O P F) {A : Fam (n + 2) k} {B : Fam (n + 1) (k + 1)}
    {D : Fam n (k + 2)} {f : Pt (n + 2) A.tags → Pt (n + 2) B.tags}
    {g : Pt (n + 1) B.tags → Pt (n + 1) D.tags} (H : ProperContractionHead A B f)
    (J : ContractionHead .proper B D g) {p : Pt (n + 2) A.tags}
    (hp : p ∈ A.carrier) (hzero : p.1 0 = 0) : ¬ TwoHeadCellFibers f g := by
  intro h
  have hf : contractHead f p ∈ B.carrier :=
    (ContractionHead.proper H).image_contractHead.2 ▸ mem_image_of_mem _ hp
  let r := contractHead g (contractHead f p)
  have hr : r ∈ D.carrier := J.image_contractHead.2 ▸ mem_image_of_mem _ hf
  obtain ⟨q, hq, hne, he⟩ := H.exists_ne_same_contractHead Icov p hp
  obtain ⟨cell, old, ⟨ε, u, hcell⟩, hpre⟩ := h r hr
  have hp' : p ∈ A.carrier ∩ (contractHead g ∘ contractHead f) ⁻¹' {r} := ⟨hp, rfl⟩
  have hq' : q ∈ A.carrier ∩ (contractHead g ∘ contractHead f) ⁻¹' {r} :=
    ⟨hq, congrArg (contractHead g) he⟩
  obtain ⟨z, hz, hzp⟩ := hpre ▸ hp'
  obtain ⟨w, hw, hwq⟩ := hpre ▸ hq'
  obtain ⟨s, _, hs⟩ := hcell.polydisc
  have hzp₀ : z.1 = p.1 0 := congrArg (fun o : Pt (n + 2) A.tags => o.1 0) hzp
  have hwq₀ : w.1 = q.1 0 := congrArg (fun o : Pt (n + 2) A.tags => o.1 0) hwq
  have hz' : rv O z.1 = s := (hs hz).1
  have hw' : rv O w.1 = s := (hs hw).1
  rw [hzp₀, hzero, map_zero] at hz'
  rw [hwq₀, ← hz'] at hw'
  exact hne (((rv_eq_zero_iff O).mp hw').trans hzero.symm)

/-- The obstruction applies to the remark when the distinguished pair starts the run. -/
theorem not_twoCellFiberRun_of_zero
    (Icov : CovarianceInputs (L := L) O P F) {A : Fam (n + 2) k} {T : Fam 0 d}
    {f : Pt (n + 2) A.tags → Pt (n + 2) T.tags} {p : Pt (n + 2) A.tags}
    (hp : p ∈ A.carrier) (hzero : p.1 0 = 0) : ¬ TwoCellFiberRun .proper 0 A T f := by
  intro run
  cases run with
  | here first second cells _ =>
    cases first with
    | proper H => exact H.not_twoHeadCellFibers_of_zero Icov second hp hzero cells

end

/-! ## A proper two-cell example -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt" => fun (n m : ℕ) => PreparationPoint O (Fin n) (Fin m)

attribute [local instance] Preorder.topology

/-- The open unit polydisc with volume form `1` is proper invariant and contains the origin. -/
theorem exists_properInvariantPair_origin {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (n : ℕ) :
    ∃ A : ContractionPair S n 0 0,
      IsProperInvariantPair (L := L) (P := P) A.carrier A.form ∧
        ((fun _ => 0), fun _ => 1) ∈ A.graphFamily.carrier := by
  let D : Set (Pt n 0) := {p | ∀ i, O.valuation (p.1 i) < 1}
  let ω : Pt n 0 → RV0 O := fun _ => 1
  have hF := Icov.section2.terms
  have hD (R : Type) : MixedPred S (I := Fin n) (R := R)
      (fun v _ => ∀ i, O.valuation (v i) < 1) := by
    let := convexStructure O L
    apply MixedPred.iInter
    intro i
    have hd := definable_valuation_lt_one O (P := ∅) F hF (g := fun a : Fin n → K => a i)
      (Set.DefinableFun.proj (convexLanguage L))
    exact mixedPredS_of_convex hF (empty_subset _) hd id
  have hgraph : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ formGraph ω '' D} := by
    have h := (hD (Fin 1)).and (mixedPred_rv_eq_param (S := S) (I := Fin n) (0 : Fin 1) 1
      one_mem_base)
    change MixedPred S (fun (v : Fin n → K) (t : Fin 1 → RV0 O) => (v, t) ∈ formGraph ω '' D)
    apply MixedPred.congr h
    intro v t
    constructor
    · rintro ⟨hv, ht⟩
      exact ⟨(v, Fin.elim0), hv, Prod.ext rfl (funext fun i => by
        rw [Fin.eq_zero i]
        exact ht.symm)⟩
    · rintro ⟨p, hp, he⟩
      have hv : ∀ i, O.valuation (p.1 i) < 1 := hp
      have e : p.1 = v := congrArg Prod.fst he
      rw [e] at hv
      exact ⟨hv, (congrFun (congrArg Prod.snd he) 0).symm⟩
  let A : ContractionPair S n 0 0 :=
    ⟨D, hD (Fin 0), ⟨le_rfl, fun _ _ i => i.elim0, fun _ _ => Set.toFinite _⟩,
      ω, fun _ _ => rv_one_ne_zero, hgraph⟩
  have hinv (t : Fin 0 → RV0 O) : IsInvariant O (fun _ : Fin n => 1) (vfFiber D t) := by
    apply (isInvariant_const_iff one_ne_zero).mpr
    intro a ha b hb i
    have hdist : O.valuation (b i - a i) < 1 := hb i
    change O.valuation (b i) < 1
    rw [← sub_add_cancel (b i) (a i)]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hdist (ha i))
  have hproper : IsProperInvariant O D := by
    refine ⟨(isBoundedVF_iff _).mpr ⟨1, one_ne_zero, ?_⟩,
      (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩,
      1, one_ne_zero, hinv⟩
    rintro a ⟨⟨_, _⟩, hp, rfl⟩ i
    exact (hp i).le
  have hω : MapDefinable (L := L) (P := P) (formValue ω) := by
    unfold MapDefinable
    refine MixedPred.toTop
      ((mixedPred_rv_eq_param (S := S) (I := Fin n ⊕ Fin 0)
        (Sum.inr (0 : Fin 1) : Fin 0 ⊕ Fin 1) 1 one_mem_base).congr ?_)
    intro v t
    exact ⟨fun h => Prod.ext (Subsingleton.elim _ _) (funext fun i => (Fin.eq_zero i).symm ▸ h.symm),
      fun h => (congrFun (congrArg Prod.snd h) 0).symm⟩
  have hDt : MixedPred (topSubstructure (L := L) (O := O) (hO := hO.out) (power := P))
      (fun v t => (v, t) ∈ D) := MixedPred.toTop (hD (Fin 0))
  have hrad := valueGraphDefinable_const hDt hω 1
  refine ⟨A, ⟨hproper, ?_⟩, ?_⟩
  · refine ⟨hproper.bounded, (isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩,
      hproper.doublyBounded, (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, ?_⟩,
      _, _, hrad, hrad, ?_⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
      have h : unsignedValue O (1 : RV0 O) = 1 := by
        rw [← map_one (rv O), unsignedValue_rv, map_one]
      change 1 ≤ unsignedValue O 1 ∧ unsignedValue O 1 ≤ (1 : O.ValueGroup)⁻¹
      rw [h, inv_one]
      exact ⟨le_rfl, le_rfl⟩
    · intro u hu
      obtain ⟨a, ha, he⟩ := hu
      have hdom : fiberDom D (formValue ω) (leftPart u) (rightPart u) = vfFiber D (leftPart u) := by
        ext b
        change ((b, leftPart u) ∈ D ∧ (fun _ : Fin 1 => (1 : RV0 O)) = rightPart u) ↔ _
        exact and_iff_left he
      exact ⟨one_ne_zero, one_ne_zero, (fun _ _ _ _ _ j => j.elim0),
        hdom.symm ▸ hinv _, isInvariant_iff.mpr fun a b _ => by rw [Subsingleton.elim a b]⟩
  · exact ⟨(fun _ => 0, Fin.elim0), fun _ => by simp, rfl⟩

end

/-! ## Extending proper runs -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

variable {n m k : ℕ}

theorem ContractionPair.graphFamily_doublyBoundedVF (A : ContractionPair S n m k)
    (hA : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    IsDoublyBoundedVF O (Prod.fst '' A.graphFamily.carrier) := by
  apply isDoublyBoundedVF_mono hA
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact mem_image_of_mem Prod.fst hp

theorem RetainedFieldFamily.doublyBoundedVF_permuteVF (A : Fam n k)
    (hA : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) (σ : Equiv.Perm (Fin n)) :
    IsDoublyBoundedVF O (Prod.fst '' (A.permuteVF σ).carrier) := by
  obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hA
  refine (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨⟨a, t⟩, hp, rfl⟩ i
  have hp' : (a ∘ σ.symm, t) ∈ A.carrier := hp
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    hbound _ (mem_image_of_mem Prod.fst hp') (σ i)

private theorem ProperContractionHead.target_doublyBoundedVF {A : Fam (n + 1) k}
    {B : Fam n (k + 1)} {f : Pt (n + 1) A.tags → Pt (n + 1) B.tags}
    (H : ProperContractionHead A B f) (hA : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    IsDoublyBoundedVF O (Prod.fst '' B.carrier) := by
  obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hA
  refine (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ i
  rw [← (ContractionHead.proper H).image_contractHead.2] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  change δ ≤ O.valuation (((f p).1 ∘ Fin.succ) i) ∧
    O.valuation (((f p).1 ∘ Fin.succ) i) ≤ δ⁻¹
  rw [(H.keep p hp).1]
  exact hbound _ (mem_image_of_mem Prod.fst hp) i.succ

/-- Assemble ordinary proper heads around the two heads with the prescribed cell fibers. -/
theorem exists_properTwoCellFiberRun {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    (pair : ∀ {j : ℕ} (X : Fam (n + 2) j), IsProperInvariant O X.carrier →
      IsDoublyBoundedVF O (Prod.fst '' X.carrier) →
      ∃ (B : Fam (n + 1) (j + 1)) (D : Fam n (j + 2))
        (f : Pt (n + 2) X.tags → Pt (n + 2) B.tags) (g : Pt (n + 1) B.tags → Pt (n + 1) D.tags),
        Nonempty (ProperContractionHead X B f) ∧ Nonempty (ProperContractionHead B D g) ∧
        TwoHeadCellFibers (A := X) (B := B) (D := D) f g)
    (before : ℕ) (A : Fam (n + 2 + before) k) (hstart : IsRVHeadStart A)
    (hA : IsProperInvariant O A.carrier) (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier))
    (σ : Equiv.Perm (Fin (n + 2 + before))) :
    ∃ C : StandardContraction .proper A σ,
      TwoCellFiberRun .proper before (A.permuteVF σ) C.terminal C.lift := by
  have build (j : ℕ) {k' : ℕ} (X : Fam (n + 2 + j) k') (hp : IsProperInvariant O X.carrier)
      (hb : IsDoublyBoundedVF O (Prod.fst '' X.carrier)) :
      ∃ (d : ℕ) (T : Fam 0 d) (f : Pt (n + 2 + j) X.tags → Pt (n + 2 + j) T.tags),
        TwoCellFiberRun .proper j X T f := by
    induction j generalizing k' with
    | zero =>
      obtain ⟨B, D, f, g, ⟨H⟩, ⟨J⟩, fibers⟩ := pair X hp hb
      obtain ⟨T, h, tail⟩ := exists_properContractionRun
        (fun X hp => exists_properContractionHead I Pin pts X hp) D J.targetProper
      exact ⟨_, T, _, .here (.proper H) (.proper J) fibers tail⟩
    | succ j ih =>
      obtain ⟨B, f, ⟨H⟩⟩ := exists_properContractionHead I Pin pts X hp
      obtain ⟨d, T, g, run⟩ := ih B H.targetProper (H.target_doublyBoundedVF hb)
      exact ⟨d, T, _, .next (.proper H) run⟩
  obtain ⟨d, T, f, h⟩ := build before (A.permuteVF σ) (properInvariant_permuteVF A hA σ)
    (RetainedFieldFamily.doublyBoundedVF_permuteVF A hdb σ)
  have run := h.toContractionRun
  obtain rfl : k + (n + 2 + before) = d := run.selected_count
  let _ := T.finiteTags
  exact ⟨⟨hstart, fun _ => hA, T, f, run, Nat.card T.tags, (Finite.equivFin T.tags).symm⟩, h⟩

end

/-! ## Two-cell terminal fibers -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

variable {m n k : ℕ} {kind : SpecialKind}

namespace ContractionPair

/-- Lemma 5.21. A pseudo standard contraction with 2-cells as terminal fibers. -/
theorem lemma_5_21 {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (chart : ChartsAtMixedBases S 0)
    (A : ContractionPair S 2 m 0) :
    ∃ (σ : Equiv.Perm (Fin 2)) (C : StandardContraction .pseudo A.graphFamily σ),
      ∀ s ∈ C.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.planeFiber s) := by
  obtain ⟨eps, he, small⟩ := Icov.section2.nontrivial
  have base : head.minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S :=
    FirstOrder.Language.Term.realize_mem _ _ (fun i => i.elim)
  obtain ⟨H, J, cells⟩ :=
    exists_twoCellHeads head chart ⟨_, base⟩ he small (A.graphFamily.permuteVF order12)
  let noProper : SpecialKind.pseudo = .proper → IsProperInvariant O A.graphFamily.carrier :=
    fun e => by cases e
  let C := StandardContraction.ofTwoPseudoHeads A.graphFamily_headStart H J
  exact ⟨order12,C,StandardContraction.isTwoCell_planeFiber_ofTwoHeadCellFibers
    A.graphFamily_headStart noProper (.pseudo H) (.pseudo J) cells⟩

/-- **Lemma 5.21**, proper version. A proper invariant pair with doubly bounded field coordinates
admits a proper standard contraction whose terminal plane fibers are 2-cells. For a general
proper pair, the conclusion applies to the pair obtained by the preparation of Section 4
(Remark 4.9), which changes the source by a diamond morphism. On the original coordinates,
`StandardContraction.not_all_planeFibers_twoCell_of_zero` shows that a plane fiber can extend
beyond a single `RV`-polydisc. For the open unit polydisc, a single prepared fiber can come from
points whose original leading terms in one coordinate include both `0` and a nonzero term. -/
theorem lemma_5_21_proper (Pin : PreparationInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ∃ (σ : Equiv.Perm (Fin 2)) (C : StandardContraction .proper A.graphFamily σ),
      ∀ s ∈ C.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.planeFiber s) := by
  have hA := hp.isProperInvariant_formGraph Icov
  have hb := A.graphFamily_doublyBoundedVF hdb
  obtain ⟨B,D,f,g,⟨H⟩,⟨J⟩,cells⟩ := exists_properTwoCellHeads_of_labels Icov Pin pts
    (A.graphFamily.permuteVF order12) hA
    (RetainedFieldFamily.doublyBoundedVF_permuteVF A.graphFamily hb order12)
    (fun H => hasPositioningLabels_zero Icov head charts H)
  let C := StandardContraction.ofTwoHeads A.graphFamily_headStart (fun _ => hA) (.proper H) (.proper J)
  exact ⟨order12,C,StandardContraction.isTwoCell_planeFiber_ofTwoHeadCellFibers
    A.graphFamily_headStart (fun _ => hA) (.proper H) (.proper J) cells⟩

/-- Remark after Lemma 5.21. The distinguished pair has `before` heads before it and
`n` after it. Set `before = 0` for the fiber over the complementary VF tuple in the
source, or `n = 0` for the final two heads of the intermediate family. -/
theorem remark_5_21 {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (chart : ChartsAtMixedBases S n)
    (before : ℕ) (A : ContractionPair S (n + 2 + before) m 0) :
    ∃ (σ : Equiv.Perm (Fin (n + 2 + before))) (C : StandardContraction .pseudo A.graphFamily σ),
      TwoCellFiberRun .pseudo before (A.graphFamily.permuteVF σ) C.terminal C.lift := by
  obtain ⟨eps, he, small⟩ := Icov.section2.nontrivial
  have base : head.minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S :=
    FirstOrder.Language.Term.realize_mem _ _ (fun i => i.elim)
  obtain ⟨C, hC⟩ := exists_pseudoTwoCellFiberRun head
    (fun X => exists_twoCellHeads head chart ⟨_, base⟩ he small X)
    before A.graphFamily A.graphFamily_headStart (Equiv.refl _)
  exact ⟨Equiv.refl _,C,hC⟩

/-- The remark after Lemma 5.21, proper version, for doubly bounded field coordinates (see
`lemma_5_21_proper`; without it, `not_twoCellFiberRun_of_zero`). -/
theorem remark_5_21_proper (Pin : PreparationInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (before : ℕ) (A : ContractionPair S (n + 2 + before) m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier)) :
    ∃ (σ : Equiv.Perm (Fin (n + 2 + before))) (C : StandardContraction .proper A.graphFamily σ),
      TwoCellFiberRun .proper before (A.graphFamily.permuteVF σ) C.terminal C.lift := by
  have schemes : HasMixedPositioningSchemes S n := by
    intro R hR D G hD hG f hf p
    let _ := hR
    exact exists_positioningLeafScheme_proper Icov head p hD hG (f p) (hf p)
  obtain ⟨C,hC⟩ := exists_properTwoCellFiberRun Icov Pin pts
    (fun X hX hb => exists_properTwoCellHeads_of_labels Icov Pin pts X hX hb
      (fun H => hasPositioningLabels_of_schemes Icov head schemes H))
    before A.graphFamily A.graphFamily_headStart (hp.isProperInvariant_formGraph Icov)
    (A.graphFamily_doublyBoundedVF hdb) (Equiv.refl _)
  exact ⟨Equiv.refl _,C,hC⟩

end ContractionPair

end

end IntegrationTCVF.Section5
