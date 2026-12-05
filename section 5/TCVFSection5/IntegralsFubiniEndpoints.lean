module

public import TCVFSection5.IntegralsFubiniRuns
public import TCVFSection5.DefinableFunctions
public import TCVFSection5.StandardContractions
public import TCVFSection5.MainTheorems
public import TCVFSection5.Lemma514Heads
public import Section5.NestedGeneratedBases
public import TCVFSection5.IntegralsRepresentatives
public import TCVFSection5.IntegralsChangeVariables
public import TCVFSection5.GammaIsp
public import TCVFSection5.ContractionComparison
public import TCVFSection4.ContinuousSpecial
import all TCVFSection5.IntegralsFubiniRuns
import all TCVFSection5.StandardContractions
import all TCVFSection4.FormGraph
import all TCVFSection5.IntegralsRepresentatives
import all TCVFSection5.DefinableFunctions

/-!
# Terminal classes and integration over named bases

Terminal representatives realize the degreewise endpoints of ordinary and
proper contractions. The proper case uses invariance of the sliced form graphs.
-/

public section
noncomputable section

/-! ## Proper slices and endpoint classes -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ}

attribute [local instance] Preorder.topology

private theorem joinCoords_sameClass (D : Finset (Fin n)) (a : Fin D.card → K)
    {x y : Fin Dᶜ.card → K} {γ : O.ValueGroup}
    (h : ∀ i, SameClass O γ (x i) (y i)) :
    ∀ i, SameClass O γ (joinCoords D a x i) (joinCoords D a y i) := by
  intro i
  by_cases hi : i ∈ D
  · simp only [joinCoords, dite_eq_left hi]
    exact sameClass_refl _ _
  · simpa only [joinCoords, dite_eq_right hi] using h ((Dᶜ.orderIsoOfFin rfl).symm
      ⟨i, Finset.mem_compl.mpr hi⟩)

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

include S in
theorem properInvariantPair_joinCoords {m : ℕ}
    {C : Set ((Fin n → K) × (Fin m → RV0 O))}
    {w : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (hg : MixedPred (O := O) (J := L) (P := P) S
      (fun v t => (v, t) ∈ IntegrationTCVF.Section4.formGraph w '' C))
    (hp : IsProperInvariantPair (L := L) (P := P) C w)
    (D : Finset (Fin n)) (a : Fin D.card → K) :
    IsProperInvariantPair (L := L) (P := P)
      {p | (joinCoords D a p.1, p.2) ∈ C} (fun p => w (joinCoords D a p.1, p.2)) := by
  unfold IsProperInvariantPair at hp ⊢
  let C' : Set ((Fin Dᶜ.card → K) × (Fin m → RV0 O)) :=
    {p | (joinCoords D a p.1, p.2) ∈ C}
  let w' (p : (Fin Dᶜ.card → K) × (Fin m → RV0 O)) := w (joinCoords D a p.1, p.2)
  let f := formValue w
  let f' := formValue w'
  have hb : IsBoundedVF O (Prod.fst '' C') := by
    obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp hp.1.bounded
    refine (isBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro _ ⟨⟨x, t⟩, hx, rfl⟩ i
    have h := hb _ ⟨(joinCoords D a x, t), hx, rfl⟩ (Dᶜ.orderEmbOfFin rfl i)
    change O.valuation (coordProjection Dᶜ (joinCoords D a x) i) ≤ γ at h
    simpa only [coordProjection_compl_joinCoords] using h
  have hdb : IsDoublyBoundedRV O (Prod.snd '' C') := by
    refine isDoublyBoundedRV_mono hp.1.doublyBounded ?_
    rintro _ ⟨⟨x, t⟩, hx, rfl⟩
    exact ⟨(joinCoords D a x, t), hx, rfl⟩
  have hr := hp.1.radius
  obtain ⟨γ, hγ, hr⟩ := hr
  have hC' : IsProperInvariant O C' :=
    ⟨hb, hdb, γ, hγ, fun t => isInvariant_iff.mpr fun x y hxy =>
      (isInvariant_iff.mp (hr t)) _ _ (joinCoords_sameClass D a hxy)⟩
  have hRan : f' '' C' ⊆ f '' C := by
    rintro _ ⟨⟨x, t⟩, hx, rfl⟩
    exact ⟨(joinCoords D a x, t), hx, rfl⟩
  have hIdx : fiberIndex C' f' ⊆ fiberIndex C f := by
    rintro u ⟨x, hx⟩
    exact ⟨joinCoords D a x, hx⟩
  have hG : MixedPred ⊤ₛ (fun x t => (joinCoords D a x, t) ∈
      IntegrationTCVF.Section4.formGraph w '' C) :=
    (mixedPred_joinCoords hg D a).mono (fun _ _ _ => mem_univ _)
  have hDom : MixedPred ⊤ₛ (fun x (t : Fin (m + 1) → RV0 O) =>
      x ∈ fiberDom C' f' (leftPart t) (rightPart t)) := by
    refine hG.congr fun x t => ?_
    have hl : leftPart (m := m) (m' := 1) t = Fin.init t := by
      funext i
      rfl
    have hr : rightPart (m := m) (m' := 1) t 0 = t (Fin.last m) := by
      congr 1
    rw [hl]
    change (joinCoords D a x, t) ∈ IntegrationTCVF.Section4.formGraph w '' C ↔
      (joinCoords D a x, Fin.init t) ∈ C ∧ (fun _ : Fin 1 => w (joinCoords D a x, Fin.init t)) = rightPart t
    rw [← show (joinCoords D a x ∈ vfFiber (IntegrationTCVF.Section4.formGraph w '' C) t) ↔
      (joinCoords D a x, t) ∈ IntegrationTCVF.Section4.formGraph w '' C from Iff.rfl, vfFiber_formGraph_image]
    change ((joinCoords D a x, Fin.init t) ∈ C ∧
      (fun _ : Fin 1 => w (joinCoords D a x, Fin.init t)) = fun _ => t (Fin.last m)) ↔ _
    rw [show rightPart (m := m) (m' := 1) t = fun _ => t (Fin.last m) from
      funext fun i => (Fin.fin_one_eq_zero i).symm ▸ hr]
  have hDefIndex : MixedPred ⊤ₛ (I := Empty) (fun _ t => t ∈ fiberIndex C' f') := by
    refine ((hDom.comap (Sum.inr : Fin Dᶜ.card → Empty ⊕ Fin Dᶜ.card) id).exists_vf).congr ?_
    exact fun _ _ => Iff.rfl
  have restrictGraph {α : (Fin (m + 1) → RV0 O) → O.ValueGroup}
      (hα : ValueGraphDefinable (L := L) O P (fiberIndex C f) α) :
      ValueGraphDefinable (L := L) O P (fiberIndex C' f') α := by
    have defD : isRVSet M₀ ⊤ₛ {t : Fin (m + 2) → RV0 O | Fin.init t ∈ fiberIndex C' f'} :=
      isRVSet_precomp Fin.castSucc (isRVSet_of_mixedPred hDefIndex)
    unfold ValueGraphDefinable at hα ⊢
    convert hα.inter defD using 1
    ext t
    exact ⟨fun h => ⟨⟨hIdx h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  obtain ⟨α, β, hα, hβ, hr⟩ := hp.2.radii
  refine ⟨hC', hb, (isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩, hdb,
    isDoublyBoundedRV_mono hp.2.doublyBounded_ran (image_mono hRan),
    α, β, restrictGraph hα, restrictGraph hβ, ?_⟩
  intro u hu
  obtain ⟨hα, hβ, -, hDom, -⟩ := hr u (hIdx hu)
  exact ⟨hα, hβ, fun _ _ _ _ _ i => i.elim0,
    isInvariant_iff.mpr fun x y hxy => (isInvariant_iff.mp hDom) _ _ (joinCoords_sameClass D a hxy),
    isInvariant_iff.mpr fun x y _ => Subsingleton.elim x y ▸ Iff.rfl⟩

namespace ContractionPair

theorem measured_label_top {m k : ℕ} (A : ContractionPair S n m k) {kind : SpecialKind}
    {σ : Equiv.Perm (Fin n)} (C : StandardContraction kind A.graphFamily σ) (t : (A.measured C).carrier) :
    (A.measured C).label t = t.val ∘ C.labelIndex := A.measured_label C t

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms) {m k : ℕ}
  (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}

/-- Integrating the sharp lift of a chart yields the quotient class of its measured endpoint. -/
theorem integral_sharp (C : StandardContraction .pseudo A.graphFamily σ) :
    (theorem_5_28_graded H fibers cov).choose ((muVF S).cls A.sharp) =
      (ispRingCon S).mk' ((muRV M₀ S).cls (A.measured C)) := by
  have h : (muVF S).lpcls A.sharp = (muVF S).lpcls (MuRVObject.lift (A.measured C)) :=
    A.lift_class C H.dim
  have eq := ((muVF S).levelPlusToSemiring_lpcls A.sharp).symm.trans
    ((congrArg ((muVF S).levelPlusToSemiring (n + k)) h).trans
      ((muVF S).levelPlusToSemiring_lpcls (MuRVObject.lift (A.measured C))))
  rw [eq]
  exact (theorem_5_28_graded H fibers cov).choose_spec (A.measured C)

/-- A proper contraction gives the same integration formula in the bounded quotient. -/
theorem integral_sharp_db (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (D : StandardContraction .proper A.graphFamily σ)
    (hs : MuVFObject.IsProperInvariantObject A.sharp) :
    (theorem_5_28_db_graded H fibers cov).choose ((muVFDiamond S).cls ⟨A.sharp, hs⟩) =
      (ispDbRingCon S).mk' ((muRVdb M₀ S).cls (A.measuredDb D)) := by
  have he' : (muVFDiamond S).lpcls ⟨A.sharp, hs⟩ =
      diamondLiftClass H.rv cov (A.measuredDb D) :=
    (A.diamondLiftClass_measuredDb D (H.toComparisonInputs cov) hp hs).symm
  have he := ((muVFDiamond S).levelPlusToSemiring_lpcls ⟨A.sharp, hs⟩).symm.trans
    (congrArg ((muVFDiamond S).levelPlusToSemiring (n + k)) he')
  exact (congrArg (theorem_5_28_db_graded H fibers cov).choose he).trans
    ((theorem_5_28_db_graded H fibers cov).choose_spec (A.measuredDb D))

end ContractionPair

end IntegrationTCVF.Section5

end

/-! ## Total classes of ordinary terminals -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {r k l : ℕ} {A : Set (Fin r → K)}

attribute [local instance] Preorder.topology

private theorem DefFnRep.degreeLabel_top_iff (R : DefFnRep S A) (t : Fin (R.m + R.l) → RV0 O)
    (z : Fin R.m → RV0 O) (hn : ∀ i, R.Struct t i ≠ 0) :
    R.DegreeLabel R.m t z ↔ R.Struct t = z := by
  let V := RVLeObject.support (R.Struct t)
  have hV : V = Finset.univ := RVLeObject.support_eq_univ hn
  have hcard : V.card = R.m := by rw [hV, Finset.card_univ, Fintype.card_fin]
  have hi (h : (RVLeObject.support (R.Struct t)).card = R.m) :
      ((RVLeObject.support (R.Struct t)).orderEmbOfFin h : Fin R.m → Fin R.m) = id :=
    (Finset.orderEmbOfFin_unique (f := id) hcard
      (fun i => hV.symm ▸ Finset.mem_univ i) strictMono_id).symm
  exact ⟨fun ⟨h, he⟩ => by simpa only [hi h, Function.comp_id] using he,
    fun he => ⟨hcard, by simpa only [hi hcard, Function.comp_id] using he⟩⟩

private theorem terminalOuter_recoding
    (F : RetainedFieldFamily M₀ S r k) (e : Fin l ≃ F.tags) (j : F.tags)
    (hA : ∀ p ∈ F.carrier, p.1 ∈ A) (hw : ∀ p ∈ F.carrier, p.2 j ≠ 0)
    (U : MuVFObject M₀ S (r + k)) (f : Fin U.rvArity ≃ F.tags)
    (hc : ∀ p, p ∈ fromSorted U.carrier ↔
      (p.1 ∘ Fin.castAdd k, p.2 ∘ f.symm) ∈ F.carrier ∧
        (∀ i, p.2 (f.symm (F.select i)) ≠ 0) ∧
        rv O ∘ p.1 ∘ Fin.natAdd r = p.2 ∘ f.symm ∘ F.select)
    (hf : ∀ p ∈ fromSorted U.carrier, MuVFObject.formExt U p = p.2 (f.symm j)) :
    let R := DefFnRep.ofTerminal F e j hA hw
    let V := R.degreeSharp k
    let ψ (t : Fin U.rvArity → RV0 O) := encodeTerminal e F.select (t ∘ f.symm)
    BijOn (fun p => (p.1, ψ p.2)) (fromSorted U.carrier) (fromSorted V.carrier) ∧
    MixedPred S (fun (_ : Fin (r + k) → K) (t : Fin U.rvArity ⊕ Fin V.rvArity → RV0 O) =>
      t ∘ Sum.inr = ψ (t ∘ Sum.inl)) ∧
    ∀ p ∈ fromSorted U.carrier, MuVFObject.formExt U p = MuVFObject.formExt V (p.1, ψ p.2) := by
  classical
  let R := DefFnRep.ofTerminal F e j hA hw
  let V := R.degreeSharp k
  let ψ (t : Fin U.rvArity → RV0 O) := encodeTerminal e F.select (t ∘ f.symm)
  have hlabel (t : F.tags → RV0 O) : R.Struct (encodeTerminal e F.select t) = t ∘ F.select :=
    funext (Fin.append_left _ _)
  have hV (a : Fin (r + k) → K) (t : Fin (k + (l + l)) → RV0 O) :
      (a, t) ∈ fromSorted V.carrier ↔
        ∃ z, (a ∘ Fin.castAdd k, z) ∈ F.carrier ∧ (∀ i, z (F.select i) ≠ 0) ∧
          encodeTerminal e F.select z = t ∧ rv O ∘ a ∘ Fin.natAdd r = z ∘ F.select := by
    change ((a ∘ Fin.castAdd k, t) ∈ R.carrier ∧
      R.DegreeLabel k t (rv O ∘ a ∘ Fin.natAdd r)) ↔ _
    constructor
    · rintro ⟨⟨z, hz, hn, rfl⟩, hd⟩
      have hn' : ∀ i, R.Struct (encodeTerminal e F.select z) i ≠ 0 :=
        fun i => (congrFun (hlabel z) i).symm ▸ hn i
      exact ⟨z, hz, hn, rfl, ((R.degreeLabel_top_iff _ _ hn').mp hd).symm.trans (hlabel z)⟩
    · rintro ⟨z, hz, hn, rfl, he⟩
      have hn' : ∀ i, R.Struct (encodeTerminal e F.select z) i ≠ 0 :=
        fun i => (congrFun (hlabel z) i).symm ▸ hn i
      exact ⟨⟨z, hz, hn, rfl⟩, (R.degreeLabel_top_iff _ _ hn').mpr ((hlabel z).trans he.symm)⟩
  have hb : BijOn (fun p => (p.1, ψ p.2)) (fromSorted U.carrier) (fromSorted V.carrier) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨h₁, h₂, h₃⟩ := (hc p).mp hp
      exact (hV _ _).mpr ⟨_, h₁, h₂, rfl, h₃⟩
    · intro p _ q _ he
      have ht := encodeTerminal_injective e F.select (congrArg Prod.snd he)
      have hpq := congrArg (fun y : (Fin (r + k) → K) × (Fin (k + (l + l)) → RV0 O) => y.1) he
      exact Prod.ext hpq (funext fun i => by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun ht (f i))
    · rintro ⟨a, t⟩ hp
      obtain ⟨z, h₁, h₂, h₃, h₄⟩ := (hV _ _).mp hp
      have he : (z ∘ f) ∘ f.symm = z := funext fun i => congrArg z (f.apply_symm_apply i)
      refine ⟨(a, z ∘ f), (hc _).mpr ?_, Prod.ext rfl ((congrArg (encodeTerminal e F.select) he).trans h₃)⟩
      change (a ∘ Fin.castAdd k, (z ∘ f) ∘ f.symm) ∈ F.carrier ∧
        (∀ i, ((z ∘ f) ∘ f.symm) (F.select i) ≠ 0) ∧
        rv O ∘ a ∘ Fin.natAdd r = ((z ∘ f) ∘ f.symm) ∘ F.select
      rw [he]
      exact ⟨h₁, h₂, h₄⟩
  refine ⟨hb, ?_, ?_⟩
  · exact (encodeTerminal_definable (S := S) (V := Fin (r + k)) e F.select
      (Sum.inl ∘ f.symm) Sum.inr).congr fun _ _ => eq_comm
  · intro p hp
    obtain ⟨h₁, h₂, _⟩ := (hc p).mp hp
    exact (hf p hp).trans (((MuVFObject.formExt_of_mem V (hb.mapsTo hp)).trans
      (DefFnRep.ofTerminal_form F e j hA hw h₁ h₂)).symm)

/-- A numbered and formed terminal family lifts to the same outer class as its
definable-function encoding. The assumption on the carrier removes vanishing selected labels. -/
theorem DefFnRep.ofTerminal_outer_class (I : MuVFInputs S)
    (F : RetainedFieldFamily M₀ S r k) (e : Fin l ≃ F.tags) (j : F.tags)
    (hA : ∀ p ∈ F.carrier, p.1 ∈ A) (hw : ∀ p ∈ F.carrier, p.2 j ≠ 0)
    (U : MuVFObject M₀ S (r + k)) (f : Fin U.rvArity ≃ F.tags)
    (hc : ∀ p, p ∈ fromSorted U.carrier ↔
      (p.1 ∘ Fin.castAdd k, p.2 ∘ f.symm) ∈ F.carrier ∧
        (∀ i, p.2 (f.symm (F.select i)) ≠ 0) ∧
        rv O ∘ p.1 ∘ Fin.natAdd r = p.2 ∘ f.symm ∘ F.select)
    (hf : ∀ p ∈ fromSorted U.carrier, MuVFObject.formExt U p = p.2 (f.symm j)) :
    (∑ J : Finset (Fin k), (muVF S).cls ((DefFnRep.ofTerminal F e j hA hw).patternPair J).sharp) =
      (muVF S).cls U := by
  classical
  let R := DefFnRep.ofTerminal F e j hA hw
  let V := R.degreeSharp k
  let C := muVF S
  change (∑ J : Finset (Fin R.m), C.cls (R.patternPair J).sharp) = C.cls U
  rw [R.sum_patternSharp_eq_sum_degreeSharp I k (show R.m ≤ k from le_rfl)]
  change (∑ i : Fin (k + 1), C.cls (R.degreeSharp i)) = C.cls U
  rw [Finset.sum_eq_single (Fin.last k)]
  · symm
    apply GradedScissors.cls_eq_of_iso (C := C)
    obtain ⟨hb, hd, hform⟩ := terminalOuter_recoding F e j hA hw U f hc hf
    exact isomorphic_of_tag_recode I U V (fun t => encodeTerminal e F.select (t ∘ f.symm)) hb hd hform
  · intro i _ hi
    apply GradedScissors.cls_eq_zero (C := C)
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨⟨z, _, hn, he⟩, hc, _⟩ := hx
    have hz : R.Struct (x .rv) = z ∘ F.select :=
      (congrArg R.Struct he).symm.trans (funext (Fin.append_left _ _))
    have hnz : ∀ j, R.Struct (x .rv) j ≠ 0 := fun j => (congrFun hz j).symm ▸ hn j
    have hc' := (congrArg Finset.card (RVLeObject.support_eq_univ hnz)).symm.trans hc
    exact hi (Fin.ext (show i.val = k by
      change (Finset.univ : Finset (Fin k)).card = i.val at hc'
      simpa only [Finset.card_univ, Fintype.card_fin] using hc'.symm))
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem DefFnRep.ofTerminal_outer_class_cast (I : MuVFInputs S)
    (F : RetainedFieldFamily M₀ S r k) (e : Fin l ≃ F.tags) (j : F.tags)
    (hA : ∀ p ∈ F.carrier, p.1 ∈ A) (hw : ∀ p ∈ F.carrier, p.2 j ≠ 0)
    {N : ℕ} (hN : r + k = N)
    (U : MuVFObject M₀ S N) (f : Fin U.rvArity ≃ F.tags)
    (hc : ∀ p, p ∈ fromSorted U.carrier ↔
      (p.1 ∘ Fin.cast hN ∘ Fin.castAdd k, p.2 ∘ f.symm) ∈ F.carrier ∧
        (∀ i, p.2 (f.symm (F.select i)) ≠ 0) ∧
        rv O ∘ p.1 ∘ Fin.cast hN ∘ Fin.natAdd r = p.2 ∘ f.symm ∘ F.select)
    (hf : ∀ p ∈ fromSorted U.carrier, MuVFObject.formExt U p = p.2 (f.symm j)) :
    (∑ J : Finset (Fin k), (muVF S).cls ((DefFnRep.ofTerminal F e j hA hw).patternPair J).sharp) =
      (muVF S).cls U := by
  subst N
  exact DefFnRep.ofTerminal_outer_class I F e j hA hw U f hc hf

/-- A definable restriction omitting only tuples with a zero field coordinate has
the same class in the full degree. -/
theorem MuVFObject.cls_restrict_of_zero (I : MuVFInputs S) {N : ℕ}
    (U : MuVFObject M₀ S N) {D : MixedSet O N U.rvArity}
    (hd : SortedDefinableOver M₀ S.carrier D) (hs : D ⊆ U.carrier)
    (hz : ∀ p ∈ U.carrier \ D, ∃ i, p .vf i = 0) :
    (muVF S).cls (U.restrict D hd hs) = (muVF S).cls U := by
  symm
  apply GradedScissors.cls_eq_of_iso (C := muVF S)
  let E := restrictionEssentialBijection hd hs (vfDimLT_zero_locus.mono hz)
  exact ⟨MuVFObject.Hom.of_fieldFixed I E (fun _ => rfl) (fun _ => rfl)⟩

end IntegrationTCVF.Section5

end

/-! ## Total classes of proper terminals -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {r k l : ℕ} {A : Set (Fin r → K)}

attribute [local instance] Preorder.topology

/-- Changing the numbering of the tags while retaining the field tuple and form
preserves the proper lift class. -/
theorem diamond_class_eq_of_tag_recode {F : OrderedFieldTerms L} {N : ℕ}
    (cov : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
    (U V : MuVFObject M₀ S N)
    (hU : Section4.MuVFObject.IsProperInvariantObject U)
    (hV : Section4.MuVFObject.IsProperInvariantObject V)
    (ψ : (Fin U.rvArity → RV0 O) → Fin V.rvArity → RV0 O)
    (hb : BijOn (fun p => (p.1, ψ p.2)) (fromSorted U.carrier) (fromSorted V.carrier))
    (hd : MixedPred S (fun (_ : Fin N → K) (t : Fin U.rvArity ⊕ Fin V.rvArity → RV0 O) =>
      t ∘ Sum.inr = ψ (t ∘ Sum.inl)))
    (hf : ∀ p ∈ fromSorted U.carrier, MuVFObject.formExt U p = MuVFObject.formExt V (p.1, ψ p.2)) :
    (muVFDiamond S).cls ⟨U, hU⟩ = (muVFDiamond S).cls ⟨V, hV⟩ := by
  have hg : MixedPred S (GraphOn (fromSorted U.carrier)
      (fun p => (p.1, ψ p.2))) := by
    have hv : MixedPred S (fun (v : Fin N ⊕ Fin N → K)
        (_ : Fin U.rvArity ⊕ Fin V.rvArity → RV0 O) => v ∘ Sum.inl = v ∘ Sum.inr) :=
      (MixedPred.iInter fun j : Fin N => MixedPred.eq_vf (.inl j) (.inr j)).congr
        fun _ _ => funext_iff.symm
    have hu := (MixedPred.of_set U.definable).comap (I' := Fin N ⊕ Fin N)
      (R' := Fin U.rvArity ⊕ Fin V.rvArity) Sum.inl Sum.inl
    exact (hu.and (hv.and (hd.comap Sum.inl id))).congr fun _ _ =>
      and_congr_right fun _ => ⟨fun ⟨he, ht⟩ => Prod.ext he ht.symm,
        fun he => ⟨congrArg Prod.fst he, (congrArg Prod.snd he).symm⟩⟩
  refine permutation_liftClass_eq_diamond U V (1 : Equiv.Perm (Fin N)) ψ cov Pin hU hV hb hg ?_
  intro p hp
  rw [map_one, Units.val_one, Int.cast_one, map_one]
  exact (hf p hp).trans (mul_one (M := RV0 O) _).symm

private theorem sharp_diamond_eq_degreeSharp {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (R : DefFnRep S A)
    (J : Finset (Fin R.m)) {i : ℕ} (hi : J.card = i)
    (hQ : Section4.MuVFObject.IsProperInvariantObject (R.patternPair J).sharp)
    (hV : Section4.MuVFObject.IsProperInvariantObject (R.degreeSharp i))
    (hSupport : ∀ p ∈ fromSorted (R.degreeSharp i).carrier,
      RVLeObject.support (R.Struct p.2) = J) :
    (muVFDiamond S).cls ⟨(R.patternPair J).sharp, hQ⟩ =
      (muVFDiamond S).cls ⟨R.degreeSharp i, hV⟩ := by
  subst i
  let Q := R.patternPair J
  let i := J.card
  let V := R.degreeSharp i
  let f (t : Fin (i + R.l + 1) → RV0 O) := R.unpackPattern J (Fin.init t)
  let a (v : Fin (r + i) → K) := v ∘ Fin.castAdd i
  have tag_eq (t : Fin (i + R.l + 1) → RV0 O) :
      R.Struct (f t) ∘ J.orderEmbOfFin rfl = t ∘ Q.graphFamily.select := by
    funext j
    let j' := J.orderIsoOfFin rfl j
    change R.unpackPattern J (Fin.init t) (Fin.castAdd R.l j'.val) =
      t (Fin.castSucc (Fin.castLE Q.head.le j))
    rw [DefFnRep.unpackPattern, Fin.addCases_left, dite_eq_left j'.property,
      show (J.orderIsoOfFin rfl).symm ⟨j'.val, j'.property⟩ = j from
        (J.orderIsoOfFin rfl).symm_apply_apply j]
    rfl
  have src (p : (Fin (r + i) → K) × (Fin (i + R.l + 1) → RV0 O))
      (hp : p ∈ fromSorted Q.sharp.carrier) : (a p.1, Fin.init p.2) ∈ Q.carrier ∧
        p.2 (Fin.last (i + R.l)) = Q.form (a p.1, Fin.init p.2) := by
    obtain ⟨q, hq, he⟩ := hp.1
    have ha : q.1 = a p.1 := congrArg Prod.fst he
    have ht : Fin.snoc (α := fun _ => RV0 O) q.2 (Q.form q) = p.2 := congrArg Prod.snd he
    rw [← ht, Fin.init_snoc, Fin.snoc_last, ← ha]
    exact ⟨hq, rfl⟩
  let g (p : (Fin (r + i) → K) × (Fin (i + R.l + 1) → RV0 O)) := (p.1, f p.2)
  have hmap : MapsTo g (fromSorted Q.sharp.carrier) (fromSorted V.carrier) := by
    intro p hp
    have hq := (src p hp).1
    have hsup := R.support_unpackPattern J _ hq.2
    exact ⟨hq.1, (R.degreeLabel_iff i _ _).mpr ⟨⟨J, rfl⟩, hsup,
      (tag_eq p.2).trans hp.2.symm⟩⟩
  refine diamond_class_eq_of_tag_recode cov Pin Q.sharp V hQ hV f ⟨hmap, ?_, ?_⟩
    (R.unpackPattern_pred J Fin.castSucc) ?_
  · intro p hp q hq he
    change g p = g q at he
    have hv : (g p).1 = (g q).1 := congrArg Prod.fst he
    have he' : (g p).2 = (g q).2 := congrArg Prod.snd he
    have ht : Fin.init p.2 = Fin.init q.2 := R.unpackPattern_injective J he'
    refine Prod.ext hv ?_
    rw [← Fin.snoc_init_self p.2, ← Fin.snoc_init_self q.2, (src p hp).2, (src q hq).2, hv, ht]
  · intro p hp
    have hp' : ((a p.1, p.2) ∈ R.carrier ∧
        R.DegreeLabel i p.2 (rv O ∘ p.1 ∘ Fin.natAdd r)) ∧
        RVLeObject.support (R.Struct p.2) = J := ⟨hp, hSupport p hp⟩
    obtain ⟨J', hsup, hl⟩ := (R.degreeLabel_iff i _ _).mp hp'.1.2
    have he : J' = ⟨J, rfl⟩ := Subtype.ext (hsup.symm.trans hp'.2)
    rw [he] at hl
    let t := R.packPattern J p.2
    have hft : R.unpackPattern J t = p.2 := R.unpack_packPattern J _ hp'.2
    have ht : (a p.1, t) ∈ Q.carrier := by
      refine ⟨hft.symm ▸ hp'.1.1, fun j => ?_⟩
      have hj : J.orderEmbOfFin rfl j ∈ RVLeObject.support (R.Struct p.2) :=
        hp'.2.symm ▸ (J.orderEmbOfFin_mem rfl j : J.orderEmbOfFin rfl j ∈ J)
      change t (Fin.castAdd R.l j) ≠ 0
      rw [show t (Fin.castAdd R.l j) = R.Struct p.2 (J.orderEmbOfFin rfl j) from Fin.append_left _ _ j]
      exact (RVLeObject.mem_support (y := R.Struct p.2)).mp hj
    let w := Fin.snoc (α := fun _ => RV0 O) t (Q.form (a p.1, t))
    have hfw : f w = p.2 := by simpa only [f, w, Fin.init_snoc] using hft
    have hlabel := tag_eq w
    rw [hfw] at hlabel
    have hpr : (p.1, w) ∈ fromSorted Q.sharp.carrier :=
      ⟨⟨(a p.1, t), ht, rfl⟩, hl.symm.trans hlabel⟩
    exact ⟨(p.1, w), hpr, Prod.ext rfl hfw⟩
  · intro p hp
    rw [MuVFObject.formExt_of_mem Q.sharp hp, MuVFObject.formExt_of_mem V (hmap hp)]
    exact (src p hp).2.trans (R.patternPair_form_of_mem J _ (src p hp).1.1)

/-- The full-degree sharp chart of a proper terminal representative is obtained by
recoding the terminal tags and retaining its volume form. -/
theorem DefFnRep.ofTerminal_outer_diamond_class {F₀ : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F₀) (Pin : PreparationInputs S)
    (F : RetainedFieldFamily M₀ S r k) (e : Fin l ≃ F.tags) (j : F.tags)
    (hA : ∀ p ∈ F.carrier, p.1 ∈ A) (hw : ∀ p ∈ F.carrier, p.2 j ≠ 0)
    (hF : IsProperInvariant O F.carrier)
    {N : ℕ} (hN : r + k = N)
    (U : MuVFObject M₀ S N) (f : Fin U.rvArity ≃ F.tags)
    (hU : Section4.MuVFObject.IsProperInvariantObject U)
    (hc : ∀ p, p ∈ fromSorted U.carrier ↔
      (p.1 ∘ Fin.cast hN ∘ Fin.castAdd k, p.2 ∘ f.symm) ∈ F.carrier ∧
        (∀ i, p.2 (f.symm (F.select i)) ≠ 0) ∧
        rv O ∘ p.1 ∘ Fin.cast hN ∘ Fin.natAdd r = p.2 ∘ f.symm ∘ F.select)
    (hf : ∀ p ∈ fromSorted U.carrier, MuVFObject.formExt U p = p.2 (f.symm j))
    (hQ : Section4.MuVFObject.IsProperInvariantObject
      ((DefFnRep.ofTerminal F e j hA hw).patternPair Finset.univ).sharp) :
    (muVFDiamond S).cls ⟨((DefFnRep.ofTerminal F e j hA hw).patternPair Finset.univ).sharp, hQ⟩ =
      (muVFDiamond S).cls ⟨U, hU⟩ := by
  classical
  subst N
  let R := DefFnRep.ofTerminal F e j hA hw
  let V := R.degreeSharp k
  obtain ⟨hform, hR⟩ := DefFnRep.ofTerminal_proper F e j cov hA hw hF
  have hn (p) (hp : p ∈ R.carrier) : ∀ i, R.Struct p.2 i ≠ 0 := by
    obtain ⟨z, _, hn, he⟩ := hp
    have hz : R.Struct p.2 = z ∘ F.select :=
      (congrArg R.Struct he).symm.trans (funext (Fin.append_left _ _))
    exact fun i => (congrFun hz i).symm ▸ hn i
  have hVl : IsProperInvariant O (fromSorted V.carrier) := by
    let D : Set ((Fin (r + k) → K) × (Fin (k + (l + l)) → RV0 O)) :=
      {p | (p.1 ∘ Fin.castAdd k, p.2) ∈ R.carrier ∧ rv O ∘ p.1 ∘ Fin.natAdd r = R.Struct p.2}
    have hpad : IsProperInvariant O D :=
      isProperInvariant_pad hR.1 (Fin.castAdd (l + l) : Fin k → Fin (k + (l + l)))
    have he : fromSorted V.carrier = D := Set.ext fun p =>
      and_congr_right fun hp => (R.degreeLabel_top_iff _ _ (hn _ hp)).trans eq_comm
    exact he.symm ▸ hpad
  have hformV (p) (hp : p ∈ fromSorted V.carrier) :
      MuVFObject.formExt V p = p.2 (Fin.natAdd k (Fin.natAdd l (e.symm j))) :=
    (MuVFObject.formExt_of_mem V hp).trans (hform ⟨_, hp.1⟩).symm
  have hV := isProperInvariantObject_of_const cov V hVl ⟨1, one_ne_zero, by
    rintro ⟨a, t⟩ ha b - hb
    rw [hformV _ ha, hformV _ hb]⟩
  refine (sharp_diamond_eq_degreeSharp cov Pin R Finset.univ
    (Finset.card_univ.trans (Fintype.card_fin k)) hQ hV (fun p hp =>
      RVLeObject.support_eq_univ (hn _ hp.1))).trans ?_
  symm
  obtain ⟨hb, hd, hformUV⟩ := terminalOuter_recoding F e j hA hw U f hc hf
  exact diamond_class_eq_of_tag_recode cov Pin U V hU hV
    (fun t => encodeTerminal e F.select (t ∘ f.symm)) hb hd hformUV

end IntegrationTCVF.Section5

end

/-! ## Realization and change of generated base -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ}

attribute [local instance] Preorder.topology

/-- A tuple with coordinates in the named base generates a substructure of that base. -/
theorem baseAt_le_of_vf_mem {a b : Fin n → K}
    (hb : ∀ i, b i ∈ (baseAt (L := L) (O := O) (P := P) S a).carrier .vf) :
    ∀ s, (baseAt (L := L) (O := O) (P := P) S b).carrier s ⊆ (baseAt S a).carrier s := by
  apply termGenerated_carrier_subset_of_generators (baseAt S a) (namedTuple S (fieldTupleAssignment b))
  intro s j
  rcases j with c | i
  · exact le_baseAt (S := S) a s c.property
  · cases s with
    | vf => exact hb i
    | rv => exact i.elim

private theorem sameFiber_definable {m : ℕ}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    (hA : MixedPred (J := L) (O := O) (P := P) S (fun v t => (v, t) ∈ A)) (a : Fin n → K) :
    MixedPred (J := L) (O := O) (P := P) (baseAt S a) (I := Fin n) (R := Empty)
      (fun b _ => ∀ t, (a, t) ∈ A ↔ (b, t) ∈ A) := by
  have hb : MixedPred (J := L) (O := O) (P := P) (baseAt S a) (fun v t => (v, t) ∈ A) :=
    SortedDefinableOver.mono hA (le_baseAt (S := S) a)
  have ha : MixedPred (J := L) (O := O) (P := P) (baseAt S a)
      (fun (_ : Fin n → K) t => (a, t) ∈ A) := by
    let τ : ∀ s, VRVars (Fin n) (Fin m) s → SumVariables (MixedVariables n Empty)
        (VRVars (Fin n) (Fin m)) s
      | .vf => Sum.inl
      | .rv => Sum.inr
    exact definable_scheme_at_fiber (fieldTupleAssignment a) _ (hA.pullback_relabel τ)
  have hsame := (ha.imp hb).and (hb.imp ha)
  have hwrong := hsame.not.comap id (Sum.inr : Fin m → Empty ⊕ Fin m)
  exact (DefFnRep.mixedExistsRV hwrong).not.congr fun b t => by
    have he (x : Fin m → RV0 O) : Sum.elim t x ∘ Sum.inr = x := rfl
    simp only [not_exists, Function.comp_id, not_not, he, iff_iff_implies_and_implies]

private theorem sameFiber_isOpen {m : ℕ} {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} (hA : IsProperInvariant O A) (a : Fin n → K) :
    IsOpen {b : Fin n → K | ∀ t, (a, t) ∈ A ↔ (b, t) ∈ A} := by
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨γ, hγ, hinv⟩ := hA.radius
  apply IsInvariant.isOpen hO.out hc0 hc hγ
  exact isInvariant_iff.mpr fun b b' hb => forall_congr' fun t =>
    iff_congr Iff.rfl (isInvariant_iff.mp (hinv t) b b' hb)

/-- Outside any smaller-dimensional locus there is a tuple in the named base with the
same fibers in a finite collection of proper invariant families. -/
theorem exists_named_point_same_proper_fibers {ι : Type*} [Finite ι] {m : ι → ℕ}
    (A : ∀ i, Set ((Fin n → K) × (Fin (m i) → RV0 O)))
    (hA : ∀ i, MixedPred (J := L) (O := O) (P := P) S (fun v t => (v, t) ∈ A i))
    (hproper : ∀ i, IsProperInvariant O (A i)) {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (a : Fin n → K) (pts : BaseVFPoints (L := L) (O := O) (P := P) (baseAt S a)) {N : Set (Fin n → K)}
    (hN : MixedPred (J := L) (O := O) (P := P) S (R := Empty) (fun v _ => v ∈ N))
    (hsmall : VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n) :
    ∃ b : Fin n → K, (∀ i, b i ∈ (baseAt (L := L) (O := O) (P := P) S a).carrier .vf) ∧ b ∉ N ∧
      ∀ i t, (a, t) ∈ A i ↔ (b, t) ∈ A i := by
  let C : Set (Fin n → K) := ⋂ i, {b | ∀ t, (a, t) ∈ A i ↔ (b, t) ∈ A i}
  have hC : IsOpen C := isOpen_iInter_of_finite fun i => sameFiber_isOpen hc0 hc (hproper i) a
  have ha : a ∈ C := mem_iInter.mpr fun i t => Iff.rfl
  have hNint : interior N = ∅ := by
    let t : Fin 0 → RV0 O := Fin.elim0
    have h := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hsmall t
    have he : sortedFiber (mixedTuple '' {x : SortedAssignment (CanonicalSort O)
        (MixedVariables n (Fin 0)) | x .vf ∈ N}) t = N := by
      ext v
      change (v, t) ∈ mixedTuple '' _ ↔ v ∈ N
      refine ⟨?_, fun hv => ⟨mixedPoint v t, hv, rfl⟩⟩
      rintro ⟨u, hu, he⟩
      have huv : u .vf = v := congrArg Prod.fst he
      exact huv ▸ hu
    rwa [he] at h
  have hn : ∃ b ∈ C, b ∉ N := by
    by_contra! h
    have := interior_maximal h hC ha
    rw [hNint] at this
    exact this.elim
  have hN' : MixedPred (J := L) (O := O) (P := P) (baseAt S a) (R := Empty) (fun v _ => v ∈ N) :=
    SortedDefinableOver.mono hN (le_baseAt (S := S) a)
  exact exists_base_point pts ((hN'.not.and (MixedPred.iInter fun i =>
    sameFiber_definable (hA i) a))) (by
      obtain ⟨b, hb, hbN⟩ := hn
      exact ⟨b, hbN, mem_iInter.mp hb⟩)

section BoundedBaseChange

variable {T : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  (h : ∀ s, S.carrier s ⊆ T.carrier s)

include h in
/-- Change the parameter base of a doubly bounded object. -/
@[expose] def dbBaseChangeObj {k : ℕ} (U : (muRVdb M₀ S).Obj k) : (muRVdb M₀ T).Obj k :=
  ⟨baseChangeObj h U.1, U.2⟩

private theorem dbBlowupStep_baseChange {k : ℕ} {U V : (muRVdb M₀ S).Obj k}
    (hUV : DbBlowupStep U V) : DbBlowupStep (dbBaseChangeObj h U) (dbBaseChangeObj h V) := by
  cases k with
  | zero => exact hUV
  | succ d =>
      obtain ⟨D, hD, hV⟩ := hUV
      exact ⟨blowupData_baseChange h D, hD,
        (congrArg (baseChangeObj h) hV).trans (blowupData_result_baseChange h D).symm⟩

private theorem dbBlowupLength_baseChange {k j : ℕ} {U V : (muRVdb M₀ S).Obj k}
    (hUV : IsDbBlowupOfLength j U V) :
    IsDbBlowupOfLength j (dbBaseChangeObj h U) (dbBaseChangeObj h V) := by
  induction j generalizing U with
  | zero => exact congrArg (dbBaseChangeObj h) (show U = V from hUV)
  | succ j ih =>
      obtain ⟨W, hUW, hWV⟩ := hUV
      exact ⟨dbBaseChangeObj h W, dbBlowupStep_baseChange h hUW, ih hWV⟩

/-- Extension of parameters on the doubly bounded Grothendieck semiring. -/
@[expose] def dbBaseChange (h : ∀ s, S.carrier s ⊆ T.carrier s) :
    (muRVdb M₀ S).Semiring →+* (muRVdb M₀ T).Semiring :=
  GradedScissors.semiringMap (muRVdb M₀ S) (muRVdb M₀ T) (dbBaseChangeObj h)
    (isomorphic_baseChangeObj h) id id
    (by
      intro k U V W hcut
      obtain ⟨A, B, hA, hB, hAU, hBU, hd, hu, hV, hW⟩ := hcut
      exact ⟨A, B, SortedDefinableOver.mono hA h, SortedDefinableOver.mono hB h,
        hAU, hBU, hd, hu, isomorphic_baseChangeObj h hV, isomorphic_baseChangeObj h hW⟩)
    (by
      rintro k l U V W ⟨f⟩
      exact ⟨rvHom_baseChange h f⟩)

private theorem dbBaseChange_cls {k : ℕ} (U : (muRVdb M₀ S).Obj k) :
    dbBaseChange h ((muRVdb M₀ S).cls U) = (muRVdb M₀ T).cls (dbBaseChangeObj h U) := by
  simp [dbBaseChange, GradedScissors.semiringMap, GradedScissors.cls]

/-- Extension of parameters preserves annular blowup equivalence. -/
@[expose] def ispDbQuotientBaseChange (h : ∀ s, S.carrier s ⊆ T.carrier s) :
    (ispDbRingCon S).Quotient →+* (ispDbRingCon T).Quotient :=
  (ispDbRingCon S).lift ((ispDbRingCon T).mk'.comp (dbBaseChange h))
    (RingCon.ringConGen_le.mpr (by
      rintro _ _ ⟨k, U, V, hUV, rfl, rfl⟩
      simp only [RingCon.ker_apply, RingHom.comp_apply, dbBaseChange_cls]
      exact Quotient.sound (RingConGen.Rel.of _ _ ⟨k, _, _, ispDb_baseChange h hUV, rfl, rfl⟩)))

theorem ispDbQuotientBaseChange_cls {k : ℕ} (U : (muRVdb M₀ S).Obj k) :
    ispDbQuotientBaseChange h ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls U)) =
      (ispDbRingCon T).mk' ((muRVdb M₀ T).cls (dbBaseChangeObj h U)) :=
  congrArg (ispDbRingCon T).mk' (dbBaseChange_cls h U)

theorem ispDbQuotientBaseChange_of_eq (I : RVAlgebraInputs S) (e : S = T)
    (x : (ispDbRingCon S).Quotient) :
    (e ▸ x : (ispDbRingCon T).Quotient) = ispDbQuotientBaseChange h x := by
  subst T
  have hid : dbBaseChange h = RingHom.id _ :=
    RingHom.ext fun c => DFunLike.congr_fun
      ((muRVdbPlusProducts I.laws I.sat).semiring_addHom_ext
        (f := (dbBaseChange h).toAddMonoidHom) (g := (RingHom.id _).toAddMonoidHom)
        (fun U => dbBaseChange_cls h U)) c
  refine Quotient.inductionOn x fun c => ?_
  change _ = (ispDbRingCon S).mk' (dbBaseChange h c)
  rw [hid]
  rfl

end BoundedBaseChange

/-- Equal values give equal classes of the measured lifts over the named point. -/
theorem DefFnRep.fiberLifts_eq_of_value_eq {A : Set (Fin n → K)} {R T : DefFnRep S A}
    (a : Fin n → K) (H : IntegrationBaseInputs (baseAt S a))
    (fibers : ∀ {r : ℕ} (b : Fin r → K), IntegrationBaseInputs (baseAt (baseAt S a) b))
    (cov : CovarianceInputs (L := L) O P H.rv.terms) (h : R.value a = T.value a) :
    (∑ J : Finset (Fin R.m), (muVF (baseAt S a)).cls
      (MuRVObject.lift ((R.patternPair J).fiberComponent a J.card))) =
    ∑ J : Finset (Fin T.m), (muVF (baseAt S a)).cls
      (MuRVObject.lift ((T.patternPair J).fiberComponent a J.card)) := by
  let e := (theorem_5_28_graded H fibers cov).choose
  apply e.injective
  have lift_eval (U : DefFnRep S A) :
      e (∑ J : Finset (Fin U.m), (muVF (baseAt S a)).cls
        (MuRVObject.lift ((U.patternPair J).fiberComponent a J.card))) = U.value a := by
    unfold DefFnRep.value
    rw [U.fiberClass_eq_sum_patterns a H.rv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun J _ =>
      (theorem_5_28_graded H fibers cov).choose_spec ((U.patternPair J).fiberComponent a J.card)
  exact (lift_eval R).trans (h.trans (lift_eval T).symm)

private theorem componentOfProj_congr {m k i : ℕ} (hk : k ≤ m) (j : Fin m)
    {D D' : Set (Fin m → RV0 O)} (e : D = D')
    (hD : isRVSet M₀ S D) (hD' : isRVSet M₀ S D')
    (hfin : ∀ y : Fin k → RV0 O, {x ∈ D | x ∘ Fin.castLE hk = y}.Finite)
    (hfin' : ∀ y : Fin k → RV0 O, {x ∈ D' | x ∘ Fin.castLE hk = y}.Finite)
    (hn : ∀ t ∈ D, t j ≠ 0) (hn' : ∀ t ∈ D', t j ≠ 0) :
    componentWithCoordinateForm (RVLeObject.ofProj hk D hD hfin) j hn i =
      componentWithCoordinateForm (RVLeObject.ofProj hk D' hD' hfin') j hn' i := by
  subst D'
  rfl

/-- Equal formed fibers have equal objects after extending parameters to the same base. -/
theorem ContractionPair.baseChange_fiberComponent {m k i : ℕ}
    (Q : ContractionPair S n m k) {a b : Fin n → K}
    (hle : ∀ s, (baseAt (L := L) (O := O) (P := P) S b).carrier s ⊆ (baseAt S a).carrier s)
    (he : ∀ t, (a, t) ∈ Q.graphFamily.carrier ↔ (b, t) ∈ Q.graphFamily.carrier) :
    baseChangeObj hle (Q.fiberComponent b i) = Q.fiberComponent a i := by
  apply componentOfProj_congr (Nat.le.step Q.head.le) (Fin.last m) (Set.ext fun t => (he t).symm)
    (SortedDefinableOver.mono (Q.graphFiber_definable b) hle) (Q.graphFiber_definable a)
    (Q.graphFamily.finiteFibers b) (Q.graphFamily.finiteFibers a)
    (fun _ ht => Q.graphFamily_form_ne_zero ht) (fun _ ht => Q.graphFamily_form_ne_zero ht)

theorem ContractionPair.fiberComponent_congr {m k i : ℕ}
    (Q U : ContractionPair S n m k) (a : Fin n → K)
    (he : ∀ t, (a, t) ∈ Q.graphFamily.carrier ↔ (a, t) ∈ U.graphFamily.carrier) :
    Q.fiberComponent a i = U.fiberComponent a i := by
  apply componentOfProj_congr (Nat.le.step Q.head.le) (Fin.last m) (Set.ext he)
    (Q.graphFiber_definable a) (U.graphFiber_definable a)
    (Q.graphFamily.finiteFibers a) (U.graphFamily.finiteFibers a)
    (fun _ ht => Q.graphFamily_form_ne_zero ht) (fun _ ht => U.graphFamily_form_ne_zero ht)

/-- The class of an empty formed fiber vanishes, including in the bounded presentation. -/
theorem ContractionPair.fiberComponent_db_cls_eq_zero {m k i : ℕ}
    (Q : ContractionPair S n m k) (a : Fin n → K)
    (hproper : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form)
    (he : ∀ t, (a, t) ∉ Q.graphFamily.carrier) :
    (muRVdb M₀ (baseAt S a)).cls
      ⟨Q.fiberComponent a i, Q.proper_fiberComponent_doublyBounded a hproper i⟩ = 0 := by
  apply GradedScissors.cls_eq_zero
  exact Set.eq_empty_iff_forall_notMem.mpr fun t ht => he t ht.1

end IntegrationTCVF.Section5

end
