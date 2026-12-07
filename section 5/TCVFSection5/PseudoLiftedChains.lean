module

public import TCVFSection4.PaperSpecialChain
public import TCVFSection4.Lifting
public import TCVFSection5.PaperSetting
import TCVFSection4.Definability
import all TCVFSection4.SpecialCovariantChain
import all TCVFSection4.PaperSpecialPrepared
import all TCVFSection4.Lemma431PaperPseudo

/-! The zero aperture of a pseudo step and the initial regularity of alternating chains. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

section Chains

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" r "]" => (Fin 1 → K) × (Fin r → RV0 O)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A pseudo centripetal step has zero aperture, zero centre, and zero lift point. -/
theorem pseudoCentripetal_center_liftPoint_eq_zero {n r : ℕ} {T : Centripetal O n r}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (hT : T.Valid .pseudo A) :
    T.center = 0 ∧ T.liftPoint = 0 := by
  have hp : T.liftPoint = 0 := (Valuation.zero_iff _).mp (by
    rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value, hT.kind_spec.1])
  exact ⟨by rw [← hT.liftPoint_rv, hp, map_zero], hp⟩

/-- The centripetal steps of an alternating pseudo chain give an ordinary pseudo chain of
the same length. Every set is an admissible pseudo domain for the regularizations. -/
theorem pseudoAlternatingChain_toOfLength {S : SortedSubstructure M₀} {n ℓ r s : ℕ}
    {D : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {g : ((Fin (n + 1) → K) × (Fin r → RV0 O)) → ((Fin (n + 1) → K) × (Fin s → RV0 O))}
    (hg : IsSpecialCovariantChain S .pseudo ℓ D g) : IsSpecialCovariantOfLength S .pseudo ℓ D g := by
  induction hg with
  | nil D hD => exact .id D hD
  | cons _ T hT hdef hD ih =>
    simpa only [Nat.add_zero, Function.comp_assoc] using
      ih.comp ((IsSpecialCovariantOfLength.centripetal _ T hT hdef hD).comp (.regularize _ trivial))

/-- The polydisc label of a unary point, with its leading term in the first slot. -/
@[expose] def unaryPseudoLabels {r : ℕ} (x : Pt[r]) : Unit ⊕ Fin r → RV0 O :=
  Sum.elim (fun _ => rv O (x.1 0)) x.2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unaryPseudoLabels_eq_iff {r : ℕ} {x y : Pt[r]} :
    unaryPseudoLabels x = unaryPseudoLabels y ↔ polydiscRVMap O x = polydiscRVMap O y := by
  constructor
  · intro h
    exact Prod.ext (funext fun i => by
      rw [Fin.eq_zero i]
      exact congrFun h (.inl ())) (funext fun i => congrFun h (.inr i))
  · intro h
    funext i
    cases i with
    | inl i => exact congrFun (congrArg Prod.fst h) 0
    | inr i => exact congrFun (congrArg Prod.snd h) i

private theorem mixedPred_pairUnaryLabels {S : SortedSubstructure M₀}
    {r a b : ℕ} {D : Set Pt[r]} {f : Pt[r] → Pt[a]} {g : Pt[r] → Pt[b]}
    (hf : MixedPred (J := L) S (GraphOn D f)) (hg : MixedPred (J := L) S (GraphOn D g)) :
    MixedPred (J := L) S (I := Empty) (R := (Unit ⊕ Fin a) ⊕ (Unit ⊕ Fin b))
      (fun _ t => ∃ x ∈ D, unaryPseudoLabels (f x) = t ∘ Sum.inl ∧
        unaryPseudoLabels (g x) = t ∘ Sum.inr) := by
  let I := Empty ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1))
  let R := (Unit ⊕ Fin a) ⊕ (Unit ⊕ Fin b)
  let Z := Fin r ⊕ (Fin a ⊕ Fin b)
  let vfSrc : Fin 1 → I := Sum.inr ∘ Sum.inl
  let vfF : Fin 1 → I := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let vfG : Fin 1 → I := Sum.inr ∘ Sum.inr ∘ Sum.inr
  let rvSrc : Fin r → R ⊕ Z := Sum.inr ∘ Sum.inl
  let rvF : Fin a → R ⊕ Z := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let rvG : Fin b → R ⊕ Z := Sum.inr ∘ Sum.inr ∘ Sum.inr
  have hF := hf.comap (Sum.elim vfSrc vfF) (Sum.elim rvSrc rvF)
  have hG := hg.comap (Sum.elim vfSrc vfG) (Sum.elim rvSrc rvG)
  have hleadF := mixedPred_rv_eq (S := S) (vfF 0) (Sum.inl (Sum.inl (Sum.inl ())) : R ⊕ Z)
  have hleadG := mixedPred_rv_eq (S := S) (vfG 0) (Sum.inl (Sum.inr (Sum.inl ())) : R ⊕ Z)
  have htagsF := MixedPred.iInter fun j : Fin a => MixedPred.eq_rv (S := S) (I := I)
    (Sum.inl (Sum.inl (Sum.inr j))) (rvF j)
  have htagsG := MixedPred.iInter fun j : Fin b => MixedPred.eq_rv (S := S) (I := I)
    (Sum.inl (Sum.inr (Sum.inr j))) (rvG j)
  refine (((hF.and hG).and (hleadF.and htagsF)).and (hleadG.and htagsG)).exists_mixed.congr
    fun _ t => ?_
  constructor
  · rintro ⟨v, u, ⟨⟨⟨hx, hf⟩, _, hg⟩, hlf, htf⟩, hlg, htg⟩
    refine ⟨(v ∘ Sum.inl, u ∘ Sum.inl), hx, ?_, ?_⟩
    · rw [show f (v ∘ Sum.inl, u ∘ Sum.inl) = (v ∘ Sum.inr ∘ Sum.inl,
          u ∘ Sum.inr ∘ Sum.inl) from hf]
      funext i
      cases i with
      | inl i => exact hlf.symm
      | inr i => exact (htf i).symm
    · rw [show g (v ∘ Sum.inl, u ∘ Sum.inl) = (v ∘ Sum.inr ∘ Sum.inr,
          u ∘ Sum.inr ∘ Sum.inr) from hg]
      funext i
      cases i with
      | inl i => exact hlg.symm
      | inr i => exact (htg i).symm
  · rintro ⟨x, hx, hf, hg⟩
    exact ⟨Sum.elim x.1 (Sum.elim (f x).1 (g x).1), Sum.elim x.2 (Sum.elim (f x).2 (g x).2),
      ⟨⟨⟨hx, rfl⟩, hx, rfl⟩, (congrFun hf (.inl ())).symm,
        fun j => (congrFun hf (.inr j)).symm⟩,
      (congrFun hg (.inl ())).symm, fun j => (congrFun hg (.inr j)).symm⟩

/-- An ordinary unary pseudo chain becomes a descending lift of the same length after
regularization. The recoding identifies the occurring polydisc labels by a definable injection
and preserves the field map. -/
theorem pseudoSpecialOfLength_exists_paperLift {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {ℓ r a : ℕ} {D : Set Pt[r]} {f : Pt[r] → Pt[a]}
    (hf : IsSpecialCovariantOfLength S .pseudo ℓ D f)
    (hD : MixedPred (J := L) S (fun v t => (v, t) ∈ D)) :
    ∃ (s : ℕ) (g : Pt[1 + r] → Pt[s]) (decode : (Unit ⊕ Fin s → RV0 O) → (Unit ⊕ Fin a → RV0 O)),
      IsPaperSpecialCovariantOfLength S .pseudo ℓ (regularize O '' D) g ∧
      InjOn decode (unaryPseudoLabels '' ((g ∘ regularize O) '' D)) ∧
      isRVSet M₀ S {t | t ∘ Sum.inl ∈ unaryPseudoLabels '' ((g ∘ regularize O) '' D) ∧
        decode (t ∘ Sum.inl) = t ∘ Sum.inr} ∧
      ∀ x ∈ D, (g (regularize O x)).1 = (f x).1 ∧
        decode (unaryPseudoLabels (g (regularize O x))) = unaryPseudoLabels (f x) := by
  classical
  obtain ⟨f', J, hdesc, _, hfield, hlabel⟩ := IntegrationTCVF.Section4.unaryPseudo_descending hf
    (b := id) (J := fun _ => Finset.univ) (image_id' D)
    (fun x _ => IntegrationTCVF.Section4.unaryPseudoAgreement_refl (S := S) x)
    (fun _ _ i hi => (hi (Finset.mem_univ i)).elim) (fun _ _ _ _ => Iff.rfl)
  let e : LabelRecoding 1 r (1 + r) := ⟨Fin.natAdd 1, Fin.addCases Sum.inl Sum.inr⟩
  let b := e.pull (O := O)
  have hb (x : Pt[r]) : b (regularize O x) = x :=
    Prod.ext rfl (funext fun j => Fin.append_right _ _ j)
  have hbD : b '' (regularize O '' D) = D := by
    rw [image_image]
    change (b ∘ regularize O) '' D = D
    rw [show b ∘ regularize O = id from funext hb, image_id]
  have he (x : Pt[r]) : e.Agrees x (regularize O x) := by
    refine ⟨hb x, Prod.ext rfl (funext (Fin.addCases (fun i => ?_) (fun j => ?_)))⟩ <;>
      simp [e, LabelRecoding.push, LabelRecoding.extend, polydiscRVMap, regularize]
  obtain ⟨s, g, J', hg, _, ⟨recoding, hrecoding⟩, _⟩ := hdesc.extend_liftedChain
    (m := 0) (b := b) (g := id) hbD (.nil _ (fun _ => Finset.univ) trivial)
    ⟨Fin.castAdd r, by rintro _ ⟨x, hx, rfl⟩ i; exact Fin.append_left _ _ i⟩
    ⟨e, by rintro _ ⟨x, hx, rfl⟩; simpa only [hb, id] using he x⟩ (fun _ _ => rfl)
  have hg' : IsLiftedSpecialChain S .pseudo ℓ (regularize O '' D) (fun _ => Finset.univ) g J' := by
    simpa only [Nat.zero_add] using hg
  have hc x (hx : x ∈ D) : recoding.Agrees (f' x) (g (regularize O x)) := by
    simpa only [hb] using hrecoding _ (mem_image_of_mem (regularize O) hx)
  let G := g ∘ regularize O
  have hlabels x (hx : x ∈ D) y (hy : y ∈ D) :
      unaryPseudoLabels (G x) = unaryPseudoLabels (G y) ↔
        unaryPseudoLabels (f x) = unaryPseudoLabels (f y) := by
    rw [unaryPseudoLabels_eq_iff, unaryPseudoLabels_eq_iff, ← hlabel x hx y hy]
    exact ⟨fun h => (LabelRecoding.recover_label recoding (hc x hx)).symm.trans
      ((congrArg (LabelRecoding.recover recoding) h).trans (LabelRecoding.recover_label recoding (hc y hy))),
      fun h => (LabelRecoding.extend_label recoding (hc x hx)).symm.trans
        ((congrArg (LabelRecoding.extend recoding) h).trans (LabelRecoding.extend_label recoding (hc y hy)))⟩
  let decode (t : Unit ⊕ Fin s → RV0 O) : Unit ⊕ Fin a → RV0 O :=
    if h : ∃ x ∈ D, unaryPseudoLabels (G x) = t then unaryPseudoLabels (f h.choose) else fun _ => 0
  have hdecode x (hx : x ∈ D) : decode (unaryPseudoLabels (G x)) = unaryPseudoLabels (f x) := by
    have h : ∃ y ∈ D, unaryPseudoLabels (G y) = unaryPseudoLabels (G x) := ⟨x, hx, rfl⟩
    simp only [decode, dite_eq_left h]
    exact (hlabels h.choose h.choose_spec.1 x hx).mp h.choose_spec.2
  refine ⟨s, g, decode, ⟨J', hg'⟩, ?_, ?_, fun x hx =>
    ⟨(congrArg Prod.fst (hc x hx).1).trans (hfield x hx).field_eq.symm, hdecode x hx⟩⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ h
    rw [hdecode x hx, hdecode y hy] at h
    exact (hlabels x hx y hy).mpr h
  · have hG : IsSpecialCovariantOfLength S .pseudo ℓ D G := by
      simpa only [Nat.zero_add] using
        (IsSpecialCovariantOfLength.regularize (kind := .pseudo) D trivial).comp
          (pseudoAlternatingChain_toOfLength hg'.toChain)
    apply IntegrationTCVF.Section4.isRVSet_of_mixedPred
    refine (mixedPred_pairUnaryLabels
      (IsSpecialCovariant.mixedPred_graph hF ⟨ℓ, hG⟩ hD)
      (IsSpecialCovariant.mixedPred_graph hF ⟨ℓ, hf⟩ hD)).congr fun _ t => ?_
    change (∃ x ∈ D, unaryPseudoLabels (G x) = t ∘ Sum.inl ∧
        unaryPseudoLabels (f x) = t ∘ Sum.inr) ↔
      t ∘ Sum.inl ∈ unaryPseudoLabels '' (G '' D) ∧ decode (t ∘ Sum.inl) = t ∘ Sum.inr
    constructor
    · rintro ⟨x, hx, hl, hr⟩
      rw [← hl, ← hr]
      exact ⟨mem_image_of_mem _ (mem_image_of_mem _ hx), hdecode x hx⟩
    · rintro ⟨⟨_, ⟨x, hx, rfl⟩, hl⟩, hr⟩
      exact ⟨x, hx, hl, (hdecode x hx).symm.trans (hl ▸ hr)⟩

/-- A nonempty alternating unary chain requires an input tag recording the initial leading
term throughout its source. -/
theorem liftedUnaryChain_exists_initial_lead {S : SortedSubstructure M₀} {kind : SpecialKind}
    {ℓ r s : ℕ} {A : Set Pt[r]} {J : Pt[r] → Finset (Fin 1)}
    {G : Pt[r] → Pt[s]} {J' : Pt[s] → Finset (Fin 1)}
    (h : IsLiftedSpecialChain S kind ℓ A J G J') (hℓ : ℓ ≠ 0) :
    ∃ i : Fin r, ∀ x ∈ A, x.2 i = rv O (x.1 0) := by
  induction h with
  | nil => exact (hℓ rfl).elim
  | @cons m r q A J G J' hG T hT hdef hA hdesc J'' hJ'' ih =>
    by_cases hm : m = 0
    · subst m
      cases hG
      refine ⟨T.lead, fun x hx => ?_⟩
      simpa only [Fin.eq_zero T.coord] using hT.regular x ⟨x, hx, rfl⟩
    · exact ih hm

/-- A unary pseudo lift fixes the field coordinate when its source has no tag recording
the initial leading term. -/
theorem paperPseudoUnary_fst_eq_of_no_lead {S : SortedSubstructure M₀}
    {r s : ℕ} {A : Set Pt[r]} {G : Pt[r] → Pt[s]}
    (h : IsPaperSpecialCovariant S .pseudo A G)
    (hlead : ¬ ∃ i : Fin r, ∀ x ∈ A, x.2 i = rv O (x.1 0)) :
    ∀ x ∈ A, (G x).1 = x.1 := by
  obtain ⟨ℓ, J', h⟩ := h
  have hℓ : ℓ = 0 := Classical.byContradiction fun hn =>
    hlead (liftedUnaryChain_exists_initial_lead h hn)
  subst ℓ
  cases h
  intro x hx
  rfl

private theorem pseudoUnary_regularize_then_collapse {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (S : SortedSubstructure M₀) :
    let A : Set Pt[1] := {x | x.2 0 = rv O 1}
    let p : Pt[1] := (fun _ => 2, fun _ => rv O 1)
    ∃ G : Pt[1] → Pt[3],
      IsSpecialCovariantOfLength S .pseudo 1 A G ∧ (G p).1 0 = 0 := by
  classical
  let A : Set Pt[1] := {x | x.2 0 = rv O 1}
  let p : Pt[1] := (fun _ => 2, fun _ => rv O 1)
  let B := regularize O '' A
  let T : Centripetal O 0 2 :=
    ⟨0, 0, {u | u.1 0 = rv O 2 ∧ u.2 0 = rv O 2 ∧ u.2 1 = rv O 1},
      fun _ => 2, fun _ => 0, fun _ => 0, 0, 0, 0⟩
  have hT : T.Valid .pseudo B := by
    refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ hy => hy.1.symm, ?_, ?_,
      by simp [T], by simp [T], by simp [T], by simp [T], by simp [T]⟩
    · rintro _ ⟨x, _, rfl⟩
      exact Fin.append_left (rv O ∘ x.1) x.2 0
    · intro u hu
      refine ⟨regularize O p, ⟨p, rfl, rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
      · rw [Fin.eq_zero i]
        exact hu.1.symm
      · refine Fin.cases hu.2.1.symm (fun j => ?_) i
        rw [Fin.eq_zero j]
        exact hu.2.2.symm
    · intro u _
      simpa only [T, ite_self] using isInvariant_infty (O := O)
        {a : Fin 1 → K | (a, u.2) ∈ B ∧ rv O ∘ a = u.1}
    · intro u _
      simpa only [T, ite_self] using isCovariant_infty (O := O) (fun _ : Unit => 0)
        {a : Fin 1 → K | (a, u.2) ∈ B ∧ rv O ∘ a = u.1} (fun _ _ => 2)
  let W := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
  have hnum (j : ℕ) : (j : K) ∈ S.carrier .vf :=
    (mem_subfieldOfFieldSubstructure F hF _ _).mp (natCast_mem W j)
  have hrv (j : ℕ) : rv O (j : K) ∈ S.carrier .rv := by
    rw [← canonicalStructure_rvMap (L := L) O hO.out P]
    exact S.rvMap_mem (hnum j)
  have hzero : (0 : RV0 O) ∈ S.carrier .rv := by simpa only [Nat.cast_zero, map_zero] using hrv 0
  have hL : MixedPred (J := L) S (I := Empty) (R := Fin 1 ⊕ Fin 2)
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ T.locus) :=
    (mixedPred_rv_eq_param (R := Fin 1 ⊕ Fin 2) (Sum.inl 0) (rv O 2) (by exact_mod_cast hrv 2)).and
      ((mixedPred_rv_eq_param (R := Fin 1 ⊕ Fin 2) (Sum.inr 0) (rv O 2) (by exact_mod_cast hrv 2)).and
        (mixedPred_rv_eq_param (R := Fin 1 ⊕ Fin 2) (Sum.inr 1) (rv O 1) (by exact_mod_cast hrv 1)))
  have hrad : MixedPred (J := L) S (I := Empty) (R := (Fin 1 ⊕ Fin 2) ⊕ Unit)
      (fun _ t => (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr) ∈ T.locus ∧
        unsignedValue O (t (Sum.inr ())) = 0) := by
    refine ((hL.comap id Sum.inl).and
      (mixedPred_rv_eq_param (Sum.inr ()) (0 : RV0 O) hzero)).congr fun _ t => ?_
    refine and_congr_right fun _ => ?_
    obtain ⟨a, ha⟩ := rv_surjective O (t (Sum.inr ()))
    rw [← ha, unsignedValue_rv, rv_eq_zero_iff, map_eq_zero]
  have hd : CentripetalDefinable S T :=
    ⟨hL, SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
        (Var := VRVars (Fin 1 ⊕ Unit) (Fin 2)) .vf (.inr ()) ⟨2, by exact_mod_cast hnum 2⟩,
      hrad, hrad, hzero, by simpa only [Nat.cast_zero] using hnum 0⟩
  refine ⟨T.lift ∘ regularize O, IsSpecialCovariantOfLength.comp (kind := .pseudo) (.regularize A trivial)
    (.centripetal B T hT hd trivial), ?_⟩
  have hp : T.Collapsed (regularize O p) :=
    ⟨⟨rfl, rfl, rfl⟩, by simp [Centripetal.collapseRadius, sameClass_zero, T, regularize, p]⟩
  change (T.lift (regularize O p)).1 T.coord = 0
  simp only [Centripetal.lift, Function.update_self, ite_eq_left hp]
  change (2 : K) - 2 * (1 - 0) = 0
  simp

end Chains

section Model

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {powerGraph : E → L.Formula (Fin 2)}

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- On the unary source with the sole tag fixed to `rv(1)`, regularizing and collapsing the
point `2` gives a field map that no alternating lift before regularization can realize. -/
theorem TCVFModel.pseudoUnary_no_paper_field_recoding (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field
    letI := M.d.order
    letI := M.d.orderedRing
    letI := M.d.languageStructure
    letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S →
      let A : Set ((Fin 1 → K) × (Fin 1 → RV0 M.d.ring)) := {x | x.2 0 = rv M.d.ring 1}
      let p : (Fin 1 → K) × (Fin 1 → RV0 M.d.ring) := (fun _ => 2, fun _ => rv M.d.ring 1)
      ∃ G : ((Fin 1 → K) × (Fin 1 → RV0 M.d.ring)) → ((Fin 1 → K) × (Fin 3 → RV0 M.d.ring)),
        IsSpecialCovariantOfLength S .pseudo 1 A G ∧ (G p).1 0 = 0 ∧
        ∀ {s : ℕ} (G' : ((Fin 1 → K) × (Fin 1 → RV0 M.d.ring)) →
            ((Fin 1 → K) × (Fin s → RV0 M.d.ring))),
          IsPaperSpecialCovariant S .pseudo A G' → (G' p).1 0 ≠ (G p).1 0 := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidueStructure := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S _hS A p
  obtain ⟨G, hG, hp⟩ := pseudoUnary_regularize_then_collapse M.d.orderedTerms S
  refine ⟨G, hG, hp, fun G' hG' => ?_⟩
  have hlead : ¬ ∃ i : Fin 1, ∀ x ∈ A, x.2 i = rv M.d.ring (x.1 0) := by
    rintro ⟨i, hi⟩
    exact rv_two_ne_rv_one M.d.ring (hi p rfl).symm
  have hp' := congrFun (paperPseudoUnary_fst_eq_of_no_lead hG' hlead p rfl) 0
  rw [hp, hp']
  exact two_ne_zero

end Model

end IntegrationTCVF.Section5
