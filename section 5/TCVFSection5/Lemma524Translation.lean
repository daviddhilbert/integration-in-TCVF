module

public import TCVFSection5.Lemma524SlicesAndTags
public import TCVFSection5.Lemma516FinalSameSource
public import TCVFSection5.Lemma516
public import TCVFSection5.Corollary517
public import TCVFSection5.Lemma523
import all Section2.RVReduct
import all TCVFSection4.FormGraph
import all TCVFSection4.Covariance
import all TCVFSection5.StandardContractions
import all TCVFSection5.Lemma514
import all TCVFSection5.Lemma515
import all TCVFSection5.Lemma516UnaryComparison
import all TCVFSection5.Lemma516FinalSameSource
import all TCVFSection5.ContractionComparison

/-!
# Translations of proper contractions

Translate proper pairs and heads in their field coordinates while preserving their RV labels.
Compare unary endpoints under translation and use translated preparations to reduce proper plane
comparisons to doubly bounded pairs.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ## Field translations of proper pairs and heads -/

section

local notation "Pt" => fun (n r : ℕ) => (Fin n → K) × (Fin r → RV0 O)

local instance properTranslationTopology : TopologicalSpace K := Preorder.topology K

variable {n m k r : ℕ}

@[expose] def translateField (c : Fin n → K) (p : Pt n r) : Pt n r :=
  (p.1 + c, p.2)

omit hO in
theorem translateField_injective (c : Fin n → K) :
    Function.Injective (translateField (O := O) (r := r) c) := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext (add_right_cancel h₁) h₂

private theorem translateField_mem (c : Fin n → K) (D : Set (Pt n r)) (p : Pt n r) :
    p ∈ translateField c '' D ↔ (p.1 - c, p.2) ∈ D := by
  rcases p with ⟨a, t⟩
  constructor
  · rintro ⟨⟨b, u⟩, hb, he⟩
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    change b + c = a at he₁
    simpa only [← he₁, ← he₂, add_sub_cancel_right] using hb
  · intro h
    exact ⟨(a - c, t), h, Prod.ext (sub_add_cancel _ _) rfl⟩

private theorem translateField_sameClass (γ : O.ValueGroup) {a b c : K}
    (h : SameClass O γ a b) : SameClass O γ (a - c) (b - c) := by
  rcases h with h | h
  · exact Or.inl (by rwa [sub_sub_sub_cancel_right])
  · exact Or.inr (congrArg (· - c) h)

theorem translateField_proper {D : Set (Pt n r)} (hD : IsProperInvariant O D)
    (c : Fin n → K) (β : O.ValueGroup) (hc : ∀ i, O.valuation (c i) ≤ β) :
    IsProperInvariant O (translateField c '' D) := by
  obtain ⟨δ, hδ, hb⟩ := (isBoundedVF_iff _).mp hD.bounded
  obtain ⟨γ, hγ, hinv⟩ := hD.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨max δ β, ((zero_lt_iff.mpr hδ).trans_le (le_max_left _ _)).ne', ?_⟩,
    ?_, γ, hγ, fun t => isInvariant_iff.mpr fun x y hxy => ?_⟩
  · rintro a ⟨p, ⟨q, hq, rfl⟩, rfl⟩ i
    exact (Valuation.map_add _ _ _).trans
      (max_le_max (hb _ ⟨q, hq, rfl⟩ i) (hc i))
  · rw [image_image]
    exact hD.doublyBounded
  · change ((x, t) ∈ translateField c '' D) ↔ ((y, t) ∈ translateField c '' D)
    rw [translateField_mem, translateField_mem]
    exact isInvariant_iff.mp (hinv t) _ _ fun i => translateField_sameClass γ (hxy i)

private theorem mixedPred_addField {F : OrderedFieldTerms L} {R : Type}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (c : Fin n → K)
    (hc : ∀ j, c j ∈ S.carrier .vf) :
    MixedPred S (I := Fin n ⊕ Fin n) (R := R)
      (fun v _ => (v ∘ Sum.inl) + c = v ∘ Sum.inr) := by
  refine (MixedPred.iInter fun i : Fin n => ?_).congr (fun _ _ => funext_iff.symm)
  let Q : Set K := {c i}
  let q : Q := ⟨c i, rfl⟩
  let v (j : Fin 2) : (convexLanguage L).Term (Q ⊕ Fin 2) := .var (.inr j)
  refine (mixedPredS_eq_term hF (singleton_subset_iff.mpr (hc i))
    (I := Fin n ⊕ Fin n) (R := R)
    (cSub F.toFieldTerms (v 1) (.var (.inl q))) (v 0) ![.inl i, .inr i]).congr fun _ _ => ?_
  simp only [v, realize_cSub hF.toInterpretsFieldTerms, q, Pi.add_apply, Function.comp_apply]
  exact sub_eq_iff_eq_add.trans eq_comm

theorem mixedPred_translateField {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (c : Fin n → K)
    (hc : ∀ j, c j ∈ S.carrier .vf) :
    MixedPred S (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin r)
      (fun v t => translateField c (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  have hr := MixedPred.iInter fun i : Fin r =>
    MixedPred.eq_rv (S := S) (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin r) (.inl i) (.inr i)
  exact ((mixedPred_addField hF c hc).and hr).congr (fun _ _ =>
    ⟨fun h => Prod.ext h.1 (funext h.2), fun h => ⟨congrArg Prod.fst h, congrFun (congrArg Prod.snd h)⟩⟩)

/-- Translation of all field fibers by a constant vector preserves proper covariance. -/
theorem translateField_covariant {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {D : Set (Pt n r)}
    (hD : MixedPred S (fun v t => (v, t) ∈ D))
    (hDproper : IsProperInvariant O D) (c : Fin n → K)
    (hc : ∀ j, c j ∈ S.carrier .vf) (β : O.ValueGroup) (hβ : ∀ j, O.valuation (c j) ≤ β) :
    IsProperCovariant (L := L) O P D (translateField c) := by
  let B := translateField c '' D
  have hB : IsProperInvariant O B := translateField_proper hDproper c β hβ
  let g := translateField (O := O) (r := r) c
  have dom (t u : Fin r → RV0 O) :
      fiberDom D g t u = {a | (a, t) ∈ D ∧ t = u} := rfl
  have ran (t u : Fin r → RV0 O) :
      fiberRan D g t u = {a | (a, u) ∈ B ∧ t = u} := by
    ext a
    constructor
    · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem g hx, rfl⟩
    · rintro ⟨⟨x, hx, he⟩, rfl⟩
      have htag : x.2 = t := congrArg (fun p : Pt n r => p.2) he
      have hv : x.1 + c = a := congrArg (fun p : Pt n r => p.1) he
      exact ⟨x.1, ⟨htag ▸ hx, rfl⟩, hv⟩
  have htop : OrderTopology K := ⟨rfl⟩
  have cont (t u : Fin r → RV0 O) : ContinuousOn (fiberMap g t) (fiberDom D g t u) :=
    (continuous_pi fun i => (continuous_apply i).add continuous_const).continuousOn
  obtain ⟨ε, hε0, hε⟩ := I.section2.nontrivial
  obtain ⟨δ, hδ, hi⟩ := hDproper.radius
  obtain ⟨δ', hδ', hi'⟩ := hB.radius
  have hgo : MapDefinable (L := L) (P := P) g := MixedPred.toTop
    (mixedPred_translateField I.section2.terms c hc)
  refine isProperCovariant_of_bijective I (MixedPred.toTop hD) hgo
    hDproper hB rfl (translateField_injective c).injOn cont (fun t u => ?_) (fun t u => ?_)
  · rw [dom]
    by_cases ht : t = u
    · simpa only [ht, and_true, vfFiber] using (hi u).isOpen hO.out hε0 hε hδ
    · simp [ht]
  · rw [ran]
    by_cases ht : t = u
    · simpa only [ht, and_true, vfFiber] using (hi' u).isOpen hO.out hε0 hε hδ'
    · simp [ht]

theorem translationBase_sub_mem {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {a b : K}
    (ha : a ∈ S.carrier .vf) (hb : b ∈ S.carrier .vf) : a - b ∈ S.carrier .vf := by
  let W : TCsort → Type u
    | .vf => ULift (Fin 2)
    | .rv => PEmpty
  let t : SortedTerm L E W .vf := vfSubTerm F (.var ⟨0⟩) (.var ⟨1⟩)
  let v : ∀ s, W s → CanonicalSort O s
    | .vf => fun i => ![a, b] i.down
    | .rv => PEmpty.elim
  have ht : t.realize M₀ v = a - b := by
    dsimp only [t]
    rw [realize_vfSubTerm O hO.out P hF]
    rfl
  rw [← ht]
  apply SortedTerm.realize_mem S v
  intro s i
  cases s with
  | vf =>
    obtain ⟨i⟩ := i
    fin_cases i
    · exact ha
    · exact hb
  | rv => exact i.elim

theorem translationBase_zero_mem {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) : (0 : K) ∈ S.carrier .vf := by
  let W : TCsort → Type u := fun _ => PEmpty
  let v : ∀ s, W s → CanonicalSort O s := fun _ => PEmpty.elim
  rw [← realize_vfZeroTerm O hO.out P hF v]
  exact SortedTerm.realize_mem S v (fun _ i => i.elim) _

theorem translationBase_neg_mem {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {a : K}
    (ha : a ∈ S.carrier .vf) : -a ∈ S.carrier .vf := by
  simpa only [zero_sub] using translationBase_sub_mem hF (translationBase_zero_mem hF) ha

theorem baseAt_sub_translation {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (a c : Fin n → K)
    (hc : ∀ j, c j ∈ S.carrier .vf) :
    baseAt S (a - c) = baseAt S a := by
  have sub_le (a c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) :
      ∀ s, (baseAt S (a - c)).carrier s ⊆ (baseAt S a).carrier s := by
    refine termGenerated_carrier_subset_of_generators (baseAt S a)
      (namedTuple S (fieldTupleAssignment (a - c))) ?_
    intro s x
    rcases x with x | x
    · exact le_baseAt a s x.property
    · cases s with
      | vf =>
        have ha := ((M₀).termGeneratedAssignment (namedTuple S (fieldTupleAssignment a))
          .vf (.inr x)).property
        exact translationBase_sub_mem hF ha (le_baseAt a .vf (hc x))
      | rv => exact x.elim
  exact sortedSubstructure_eq_of_carriers fun s =>
    (sub_le a c hc s).antisymm
      (by simpa only [sub_neg_eq_add, sub_add_cancel] using
        sub_le (a - c) (-c) (fun j => translationBase_neg_mem hF (hc j)) s)

theorem exists_translationBase_above {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {D : Set (Pt n r)} (hD : MixedPred S (fun v t => (v, t) ∈ D))
    (hb : IsBoundedVF O (Prod.fst '' D)) :
    ∃ c ∈ S.carrier .vf, c ≠ 0 ∧ ∀ p ∈ D, ∀ i, O.valuation (p.1 i) < O.valuation c := by
  have hF := I.section2.terms
  have hval (i : Fin n) : MixedPred S (I := Fin 1 ⊕ Fin n) (R := Fin r)
      (fun v _ => O.valuation (v (.inr i)) < O.valuation (v (.inl 0))) := by
    have h := mixedPredS_val_le (S := S) (I := Fin 1 ⊕ Fin n) (R := Fin r)
      hF (Q := ∅) (empty_subset _)
      (FirstOrder.Language.Term.var (.inr (0 : Fin 2))) (FirstOrder.Language.Term.var (.inr 1))
      (![Sum.inl 0, Sum.inr i] : Fin 2 → Fin 1 ⊕ Fin n)
    exact h.not.congr fun _ _ => not_le
  apply exists_base_point_ne_zero pts hF (mixedPred_forall_mem hD (MixedPred.iInter hval))
  obtain ⟨δ, hδ, hDδ⟩ := (isBoundedVF_iff _).mp hb
  obtain ⟨x, hx⟩ := O.valuation_surjective δ
  obtain ⟨ε, hε0, hε⟩ := I.section2.nontrivial
  have hz : x ≠ 0 := by
    intro he
    exact hδ (hx.symm.trans (he ▸ map_zero _))
  have hbig : δ < O.valuation (x / ε) := by
    rw [map_div₀, ← hx]
    exact (lt_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hε0))).mpr
      (mul_lt_of_lt_one_right (zero_lt_iff.mpr ((map_ne_zero _).mpr hz)) hε)
  exact ⟨x / ε, div_ne_zero hz hε0, fun p hp i =>
    (hDδ p.1 (mem_image_of_mem Prod.fst hp) i).trans_lt hbig⟩

/-- Conjugate a map by a constant field translation, leaving its tags unchanged. -/
@[expose] def conjugateFieldTranslation {n : ℕ} {R R' : Type}
    (c : Fin n → K) (f : ((Fin n → K) × (R → RV0 O)) → ((Fin n → K) × (R' → RV0 O)))
    (p : (Fin n → K) × (R → RV0 O)) : (Fin n → K) × (R' → RV0 O) :=
  let q := f (p.1 - c, p.2)
  (q.1 + c, q.2)

private theorem translateField_conjugate_image {s : ℕ} {D : Set (Pt n r)}
    (f : Pt n r → Pt n s) (c : Fin n → K) :
    conjugateFieldTranslation c f '' (translateField c '' D) =
      translateField c '' (f '' D) := by
  rw [image_image, image_image]
  exact image_congr fun p hp => by simp only [conjugateFieldTranslation, translateField,
    add_sub_cancel_right, Prod.eta]

theorem conjugateFieldTranslation_graph {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {s : ℕ} {D : Set (Pt n r)} {f : Pt n r → Pt n s}
    (hf : MixedPred S (GraphOn D f)) (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) :
    MixedPred S (GraphOn (translateField c '' D) (conjugateFieldTranslation c f)) := by
  have h₁ : MixedPred S (GraphOn (translateField c '' D) (translateField (-c))) :=
    ((mixedPred_graph_domain hf).comap Sum.inr Sum.inr |>.and
      ((mixedPred_translateField (r := r) hF c hc).comap Sum.swap Sum.swap)).congr fun v t => by
      let p : Pt n r := (v ∘ Sum.inl, t ∘ Sum.inl)
      let q : Pt n r := (v ∘ Sum.inr, t ∘ Sum.inr)
      change (q ∈ D ∧ translateField c q = p) ↔ p ∈ translateField c '' D ∧ translateField (-c) p = q
      constructor
      · rintro ⟨hq, he⟩
        refine ⟨⟨q, hq, he⟩, ?_⟩
        simp only [← he, translateField, add_neg_cancel_right, Prod.eta]
      · rintro ⟨h, he⟩
        rw [← he]
        exact ⟨by simpa only [translateField, ← sub_eq_add_neg] using (translateField_mem c D p).mp h,
          by simp only [translateField, ← sub_eq_add_neg, sub_add_cancel, Prod.eta]⟩
  have image₁ : translateField (-c) '' (translateField c '' D) = D := by
    rw [image_image]
    rw [show (fun p : Pt n r => translateField (-c) (translateField c p)) = id by
      funext p
      simp only [id_eq, translateField, add_neg_cancel_right, Prod.eta], image_id]
  have h₂ := mixedPred_graph_comp h₁ (image₁.symm ▸ hf)
  have image₂ : (f ∘ translateField (-c)) '' (translateField c '' D) = f '' D := by
    rw [image_comp, image₁]
  have h₃ : MixedPred S (GraphOn (f '' D) (translateField c)) :=
    ((mixedPred_image hf).comap Sum.inl Sum.inl).and (mixedPred_translateField hF c hc)
  exact (mixedPred_graph_comp h₂ (image₂.symm ▸ h₃)).congr fun _ _ => by
    simp only [GraphOn, conjugateFieldTranslation, translateField, Function.comp_apply, ← sub_eq_add_neg]

theorem conjugateFieldTranslation_covariant {s : ℕ}
    {D : Set (Pt n r)} {f : Pt n r → Pt n s}
    (hf : IsProperCovariant (L := L) O P D f) (c : Fin n → K)
    (β : O.ValueGroup) (hb : ∀ i, O.valuation (c i) ≤ β) :
    IsProperCovariant (L := L) O P (translateField c '' D) (conjugateFieldTranslation c f) := by
  let D' := translateField c '' D
  let f' := conjugateFieldTranslation c f
  have dom (u : Fin r → RV0 O) (v : Fin s → RV0 O) (a : Fin n → K) :
      a ∈ fiberDom D' f' u v ↔ a - c ∈ fiberDom D f u v :=
    and_congr (translateField_mem c D (a, u)) Iff.rfl
  have ran (u : Fin r → RV0 O) (v : Fin s → RV0 O) (a : Fin n → K) :
      a ∈ fiberRan D' f' u v ↔ a - c ∈ fiberRan D f u v := by
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x - c, (dom u v x).mp hx, (eq_sub_of_add_eq he)⟩
    · rintro ⟨x, hx, he⟩
      have hx' : x + c ∈ fiberDom D' f' u v :=
        (dom u v _).mpr (by rwa [add_sub_cancel_right])
      exact ⟨x + c, hx', by
        change (f (x + c - c, u)).1 + c = a
        rw [add_sub_cancel_right, show (f (x, u)).1 = a - c from he, sub_add_cancel]⟩
  have idx : fiberIndex D' f' = fiberIndex D f := by
    ext u
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x - c, (dom _ _ _).mp hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x + c, (dom _ _ _).mpr (by rwa [add_sub_cancel_right])⟩
  have bound {v : ℕ} {D : Set (Pt n v)} (hbD : IsBoundedVF O (Prod.fst '' D)) :
      IsBoundedVF O (Prod.fst '' (translateField c '' D)) := by
    obtain ⟨δ, hδ, hD⟩ := (isBoundedVF_iff _).mp hbD
    refine (isBoundedVF_iff _).mpr ⟨max δ β, ((zero_lt_iff.mpr hδ).trans_le (le_max_left _ _)).ne', ?_⟩
    rintro a ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
    exact (Valuation.map_add _ _ _).trans (max_le_max (hD _ ⟨p, hp, rfl⟩ i) (hb i))
  have image := translateField_conjugate_image (D := D) f c
  obtain ⟨δ, ε, hδ, hε, hr⟩ := hf.radii
  refine ⟨bound hf.bounded_dom, ?_, ?_, ?_, δ, ε, idx ▸ hδ, idx ▸ hε, ?_⟩
  · rw [image]
    exact bound hf.bounded_ran
  · change IsDoublyBoundedRV O (Prod.snd '' (translateField c '' D))
    rw [image_image]
    exact hf.doublyBounded_dom
  · rw [image, image_image]
    exact hf.doublyBounded_ran
  · intro u hu
    obtain ⟨ha, hb, hc, hd, he⟩ := hr u (idx ▸ hu)
    refine ⟨ha, hb, fun x hx y hy hxy i => ?_,
      isInvariant_iff.mpr fun x y hxy => (dom _ _ _).trans
        ((isInvariant_iff.mp hd _ _ fun j => translateField_sameClass _ (hxy j)).trans
          (dom _ _ _).symm),
      isInvariant_iff.mpr fun x y hxy => (ran _ _ _).trans
        ((isInvariant_iff.mp he _ _ fun j => translateField_sameClass _ (hxy j)).trans
          (ran _ _ _).symm)⟩
    have h := hc (x - c) ((dom _ _ _).mp hx) (y - c) ((dom _ _ _).mp hy)
      (fun j => translateField_sameClass _ (hxy j)) i
    simpa only [fiberMap, f', conjugateFieldTranslation, Pi.add_apply, sub_neg_eq_add] using
      (translateField_sameClass _ (c := -c i) h)

namespace RetainedFieldFamily

/-- Translate the field variables of a retained family, preserving its tag coordinates. -/
@[expose] def shiftField {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : RetainedFieldFamily M₀ S n k) (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) :
    RetainedFieldFamily M₀ S n k where
  tags := A.tags
  finiteTags := A.finiteTags
  select := A.select
  carrier := {p | (p.1 - c, p.2) ∈ A.carrier}
  definable := by
    have hA : MixedPred S (fun a t => (a, t) ∈ A.carrier) := A.definable
    have h : MixedPred S (fun v t => (v - c, t) ∈ A.carrier) := by
      refine (((hA.comap Sum.inr id).and ((mixedPred_addField hF c hc).comap Sum.swap id)).exists_vf)
        |>.congr (fun v t => ?_)
      change (∃ x : Fin n → K, (x, t) ∈ A.carrier ∧ x + c = v) ↔ (v - c, t) ∈ A.carrier
      exact ⟨fun ⟨x, hx, he⟩ => (eq_sub_of_add_eq he) ▸ hx, fun h => ⟨v - c, h, sub_add_cancel _ _⟩⟩
    exact h
  finiteFibers a t := A.finiteFibers (a - c) t

theorem shiftField_proper {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : RetainedFieldFamily M₀ S n k) (hA : IsProperInvariant O A.carrier)
    (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) (β : O.ValueGroup)
    (hβ : ∀ i, O.valuation (c i) ≤ β) :
    IsProperInvariant O (shiftField hF A c hc).carrier := by
  obtain ⟨δ, hδ, hAb⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨γ, hγ, hAi⟩ := hA.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨max δ β, ((zero_lt_iff.mpr hδ).trans_le (le_max_left _ _)).ne', ?_⟩,
    isDoublyBoundedRV_mono hA.doublyBounded ?_, γ, hγ, fun t => ?_⟩
  · rintro a ⟨⟨x, t⟩, hp, rfl⟩ i
    have hv := hAb (x - c) ⟨(x - c, t), hp, rfl⟩ i
    change O.valuation (x i) ≤ _
    rw [show x i = x i - c i + c i from (sub_add_cancel _ _).symm]
    exact (Valuation.map_add _ _ _).trans (max_le_max hv (hβ i))
  · rintro _ ⟨⟨x, t⟩, hp, rfl⟩
    exact ⟨(x - c, t), hp, rfl⟩
  · exact isInvariant_iff.mpr fun x y h =>
      (isInvariant_iff.mp (hAi t)) _ _ (fun j => translateField_sameClass _ (h j))

theorem shiftField_numberedFamily {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : RetainedFieldFamily M₀ S n k) (e : Fin r ≃ A.tags)
    (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) :
    numberedFamily (shiftField hF A c hc) e = translateField c '' numberedFamily A e :=
  Set.ext fun p => (translateField_mem c (numberedFamily A e) p).symm

end RetainedFieldFamily

theorem translationBase_cons_zero_mem {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (c : Fin n → K)
    (hc : ∀ i, c i ∈ S.carrier .vf) (i : Fin (n + 1)) :
    Fin.cons (α := fun _ => K) 0 c i ∈ S.carrier .vf :=
  Fin.cases (translationBase_zero_mem hF) hc i

/-- Translate the uncontracted field coordinates of a proper head. -/
@[expose] def ProperContractionHead.shiftFieldTail {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {n k : ℕ}
    {A : RetainedFieldFamily M₀ S (n + 1) k} {U : RetainedFieldFamily M₀ S n (k + 1)} {f}
    (H : ProperContractionHead A U f) (c : Fin n → K) (hc : ∀ i, c i ∈ S.carrier .vf)
    (β : O.ValueGroup) (hb : ∀ i, O.valuation (c i) ≤ β) :
    ProperContractionHead
      (RetainedFieldFamily.shiftField I.section2.terms A (Fin.cons 0 c)
        (translationBase_cons_zero_mem I.section2.terms c hc))
      (RetainedFieldFamily.shiftField I.section2.terms U c hc) (conjugateFieldTranslation (Fin.cons 0 c) f) := by
  let d : Fin (n + 1) → K := Fin.cons 0 c
  let hF := I.section2.terms
  have hd : ∀ i, d i ∈ S.carrier .vf := translationBase_cons_zero_mem hF c hc
  have hdb : ∀ i, O.valuation (d i) ≤ β := Fin.cases (by simp [d]) hb
  let A' := RetainedFieldFamily.shiftField hF A d hd
  let U' := RetainedFieldFamily.shiftField hF U c hc
  let g := conjugateFieldTranslation d f
  let D := numberedFamily A H.src
  let D' := numberedFamily A' H.src
  let M := numberedMap H.src H.dst f
  let M' := numberedMap H.src H.dst g
  have hD : D' = translateField d '' D := RetainedFieldFamily.shiftField_numberedFamily hF A H.src d hd
  have hM : M' = conjugateFieldTranslation d M := rfl
  have hsub (x : K) (a : Fin n → K) : Fin.cons x a - d = Fin.cons x (a - c) := by
    funext i
    exact Fin.cases (by simp [d]) (fun j => rfl) i
  have eTail (x : Fin (n + 1) → K) : (x - d) ∘ Fin.succ = (x ∘ Fin.succ) - c := rfl
  have eZero (x : Fin (n + 1) → K) : (x - d) 0 = x 0 := by simp [d]
  refine {
    srcArity := H.srcArity
    dstArity := H.dstArity
    src := H.src
    dst := H.dst
    old := H.old
    keep := ?_
    selected := H.selected
    image := ?_
    sourceProper := RetainedFieldFamily.shiftField_proper hF A H.sourceProper d hd β hdb
    targetProper := RetainedFieldFamily.shiftField_proper hF U H.targetProper c hc β hb
    graph := ?_
    continuous := ?_
    covariant := ?_
    special := ?_ }
  · intro p hp
    have hk := H.keep (p.1 - d, p.2) hp
    refine ⟨funext fun i => ?_, hk.2⟩
    change (f (p.1 - d, p.2)).1 i.succ + c i = p.1 i.succ
    exact (congrArg (· + c i) (congrFun (H.keep (p.1 - d, p.2) hp).1 i)).trans
      (sub_add_cancel _ _)
  · ext p
    have align : p ∈ g '' A'.carrier ↔ (p.1 - d, p.2) ∈ f '' A.carrier := by
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨(q.1 - d, q.2), hq, ?_⟩
        simp only [g, conjugateFieldTranslation, add_sub_cancel_right]
        rfl
      · rintro ⟨q, hq, eq⟩
        refine ⟨(q.1 + d, q.2), ?_, ?_⟩
        · change (q.1 + d - d, q.2) ∈ A.carrier
          rwa [add_sub_cancel_right, Prod.eta]
        · change ((f (q.1 + d - d, q.2)).1 + d, (f (q.1 + d - d, q.2)).2) = p
          rw [add_sub_cancel_right, Prod.eta, eq]
          exact Prod.ext (sub_add_cancel p.1 d) rfl
    change p ∈ g '' A'.carrier ↔ _
    rw [align, H.image]
    change ((((p.1 - d) ∘ Fin.succ), p.2) ∈ U.carrier ∧
      rv O ((p.1 - d) 0) = p.2 (U.select (Fin.last k))) ↔
      (((p.1 ∘ Fin.succ) - c, p.2) ∈ U.carrier ∧ rv O (p.1 0) = p.2 (U.select (Fin.last k)))
    rw [eTail, eZero]
  · change MixedPred S (GraphOn D' M')
    rw [hD, hM]
    exact conjugateFieldTranslation_graph hF H.graph d hd
  · intro s t
    have htop : OrderTopology K := ⟨rfl⟩
    have hcont : Continuous (fun a : Fin (n + 1) → K => a - d) :=
      continuous_pi fun i => (continuous_apply i).sub continuous_const
    have hm : MapsTo (fun a : Fin (n + 1) → K => a - d) (fiberDom D' M' s t) (fiberDom D M s t) :=
      fun x hx => hx
    exact ((H.continuous s t).comp hcont.continuousOn hm).add continuousOn_const
  · change IsProperCovariant (L := L) O P D' M'
    rw [hD, hM]
    exact conjugateFieldTranslation_covariant H.covariant d β hdb
  · intro a
    have gen (x : Fin n → K) : (M₀).termGenerated (centerAssignment O hO.out P S x) = baseAt S x := by
      rw [show centerAssignment O hO.out P S x = namedTuple S (fieldTupleAssignment x) by
        funext s
        cases s <;> rfl]
    have hname : (M₀).termGenerated (centerAssignment O hO.out P S (a - c)) =
        (M₀).termGenerated (centerAssignment O hO.out P S a) := by
      rw [gen, gen, baseAt_sub_translation hF a c hc]
    have hDom : headFiber D' a = headFiber D (a - c) := by
      ext p
      change (Fin.cons (p.1 0) a - d, p.2 ∘ H.src.symm) ∈ A.carrier ↔ _
      rw [hsub]
      rfl
    have hMap : headFiberMap M' a = headFiberMap M (a - c) := by
      funext p
      change (fun _ : Fin 1 => ((M (Fin.cons (p.1 0) a - d, p.2)).1 + d) 0,
        (M (Fin.cons (p.1 0) a - d, p.2)).2) = _
      simp only [hsub, Pi.add_apply, d, Fin.cons_zero, add_zero]
      rfl
    change IsProperSpecialCovariant _ (headFiber D' a) (headFiberMap M' a)
    rw [hDom, hMap, ← hname]
    exact H.special (a - c)

namespace ContractionPair

@[expose] def translate {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : ContractionPair S n m k) (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) :
    ContractionPair S n m k where
  carrier := translateField c '' A.carrier
  definable := (mixedPred_image
    ((MixedPred.of_set A.definable |>.comap Sum.inl Sum.inl).and (mixedPred_translateField hF c hc))).to_set
  head :=
    { le := A.head.le
      nonzero := by
        rintro _ ⟨p, hp, rfl⟩ j
        exact A.head.nonzero p hp j
      finite := by
        intro a v
        refine (A.head.finite (a - c) v).subset ?_
        rintro t ⟨ht, he⟩
        exact ⟨(translateField_mem c A.carrier (a, t)).mp ht, he⟩ }
  form p := A.form (p.1 - c, p.2)
  nonzero p hp := by exact A.nonzero _ ((translateField_mem c A.carrier p).mp hp)
  graph := by
    have h := mixedPred_image
      ((MixedPred.of_set A.graph |>.comap Sum.inl Sum.inl).and (mixedPred_translateField hF c hc))
    refine MixedPred.to_set (Q := fun a t => (a, t) ∈
      IntegrationTCVF.Section4.formGraph (fun (p : Pt n m) => A.form (p.1 - c, p.2)) ''
        (translateField c '' A.carrier)) (h.congr fun a t => ?_)
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, eq⟩
      refine ⟨translateField c p, ⟨p, hp, rfl⟩, ?_⟩
      simpa only [translateField, IntegrationTCVF.Section4.formGraph, add_sub_cancel_right] using eq
    · rintro ⟨_, ⟨p, hp, rfl⟩, eq⟩
      refine ⟨IntegrationTCVF.Section4.formGraph A.form p, ⟨p, hp, rfl⟩, ?_⟩
      simpa only [translateField, IntegrationTCVF.Section4.formGraph, add_sub_cancel_right] using eq

theorem translate_graphFamily {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (A : ContractionPair S n m k)
    (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) :
    (A.translate hF c hc).graphFamily.carrier = translateField c '' A.graphFamily.carrier := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, eq⟩
    refine ⟨IntegrationTCVF.Section4.formGraph A.form q, ⟨q, hq, rfl⟩, ?_⟩
    simpa only [translateField, IntegrationTCVF.Section4.formGraph, translate, add_sub_cancel_right] using eq
  · rintro ⟨_, ⟨q, hq, rfl⟩, eq⟩
    refine ⟨translateField c q, ⟨q, hq, rfl⟩, ?_⟩
    simpa only [translateField, IntegrationTCVF.Section4.formGraph, translate, add_sub_cancel_right] using eq

theorem translate_orderedGraphFamily {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (A : ContractionPair S n m k)
    (σ : Equiv.Perm (Fin n)) (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) :
    (A.translate hF (c ∘ σ.symm) (fun j => hc (σ.symm j))).graphFamily.permuteVF σ =
      RetainedFieldFamily.shiftField hF (A.graphFamily.permuteVF σ) c hc := by
  have he : ((A.translate hF (c ∘ σ.symm) (fun j => hc (σ.symm j))).graphFamily.permuteVF σ).carrier =
      (RetainedFieldFamily.shiftField hF (A.graphFamily.permuteVF σ) c hc).carrier := by
    ext p
    change (p.1 ∘ σ.symm, p.2) ∈ (A.translate hF (c ∘ σ.symm) _).graphFamily.carrier ↔
      ((p.1 - c) ∘ σ.symm, p.2) ∈ A.graphFamily.carrier
    rw [translate_graphFamily]
    exact translateField_mem _ _ _
  unfold RetainedFieldFamily.permuteVF RetainedFieldFamily.shiftField graphFamily translate at he ⊢
  congr

theorem translate_translate {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (A : ContractionPair S n m k)
    (c d : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf) (hd : ∀ j, d j ∈ S.carrier .vf)
    (hcd : ∀ j, (c + d) j ∈ S.carrier .vf) :
    (A.translate hF c hc).translate hF d hd = A.translate hF (c + d) hcd := by
  have carrier : translateField d '' translateField c '' A.carrier =
      translateField (c + d) '' A.carrier := by
    rw [image_image]
    exact image_congr fun p hp => Prod.ext (add_assoc p.1 c d) rfl
  have form (p : Pt n m) : A.form (p.1 - d - c, p.2) = A.form (p.1 - (c + d), p.2) := by
    rw [sub_sub, add_comm]
  unfold translate
  congr
  funext p
  exact form p

theorem translate_proper {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : ContractionPair S n m k) (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf)
    (β : O.ValueGroup) (hβ : ∀ j, O.valuation (c j) ≤ β) :
    IsProperInvariantPair (L := L) (P := P) (A.translate hF c hc).carrier (A.translate hF c hc).form := by
  let B := A.translate hF c hc
  have hB : IsProperInvariant O B.carrier := translateField_proper hA.1 c β hβ
  have dom (s : Fin m → RV0 O) (t : Fin 1 → RV0 O) (a : Fin n → K) :
      a ∈ fiberDom B.carrier (formValue B.form) s t ↔
        a - c ∈ fiberDom A.carrier (formValue A.form) s t := by
    exact and_congr (translateField_mem c A.carrier (a, s)) Iff.rfl
  have idx : fiberIndex B.carrier (formValue B.form) = fiberIndex A.carrier (formValue A.form) := by
    ext u
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a - c, (dom _ _ _).mp ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a + c, (dom _ _ _).mpr (by rwa [add_sub_cancel_right])⟩
  have ran : formValue B.form '' B.carrier = formValue A.form '' A.carrier := by
    ext p
    constructor
    · rintro ⟨q, ⟨x, hx, rfl⟩, eq⟩
      exact ⟨x, hx, by simpa only [B, translate, translateField, formValue, add_sub_cancel_right,
        Prod.eta] using eq⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨translateField c q, ⟨q, hq, rfl⟩, by simp only [B, translate, translateField,
        formValue, add_sub_cancel_right, Prod.eta]⟩
  obtain ⟨δ, ε, hd, he, hr⟩ := hA.2.radii
  refine ⟨hB, hB.bounded, ?_, hB.doublyBounded, ?_, δ, ε, ?_, ?_, ?_⟩
  · rw [ran]
    exact hA.2.bounded_ran
  · rw [ran]
    exact hA.2.doublyBounded_ran
  · rwa [idx]
  · rwa [idx]
  · intro u hu
    obtain ⟨hδ, hε, -, hinv, -⟩ := hr u (idx ▸ hu)
    refine ⟨hδ, hε, fun _ _ _ _ _ i => i.elim0, isInvariant_iff.mpr fun x y hxy => ?_,
      isInvariant_iff.mpr fun x y _ => Subsingleton.elim x y ▸ Iff.rfl⟩
    exact (dom _ _ _).trans ((isInvariant_iff.mp hinv _ _ fun i =>
      translateField_sameClass _ (hxy i)).trans (dom _ _ _).symm)

theorem translate_doublyBoundedVF {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : ContractionPair S n m k) (c : K) (hc : c ∈ S.carrier .vf) (hc0 : c ≠ 0)
    (hsmall : ∀ p ∈ A.carrier, ∀ i, O.valuation (p.1 i) < O.valuation c) :
    IsDoublyBoundedVF O (Prod.fst '' (A.translate hF (fun _ => c) (fun _ => hc)).carrier) := by
  let δ := min (O.valuation c) (O.valuation c)⁻¹
  have hδ : δ ≠ 0 :=
    (lt_min (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hc0))
      (zero_lt_iff.mpr (inv_ne_zero ((map_ne_zero O.valuation).mpr hc0)))).ne'
  refine (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
  change δ ≤ O.valuation (p.1 i + c) ∧ O.valuation (p.1 i + c) ≤ δ⁻¹
  rw [Valuation.map_add_eq_of_lt_right _ (hsmall p hp i)]
  refine ⟨min_le_left _ _, ?_⟩
  simpa only [inv_inv] using inv_anti₀ (zero_lt_iff.mpr hδ)
    (min_le_right (O.valuation c) (O.valuation c)⁻¹)

private theorem fromSorted_sharp_zero (A : ContractionPair S n m 0) :
    fromSorted A.sharp.carrier = A.graphFamily.carrier := by
  ext p
  change ((p.1 ∘ Fin.castAdd 0, p.2) ∈ A.graphFamily.carrier ∧
    rv O ∘ p.1 ∘ Fin.natAdd n = p.2 ∘ A.graphFamily.select) ↔ _
  have hv : p.1 ∘ Fin.castAdd 0 = p.1 := funext fun i => congrArg p.1 (Fin.ext rfl)
  rw [hv]
  exact ⟨And.left, fun hp => ⟨hp, Subsingleton.elim _ _⟩⟩

/-- A constant translation in a single coordinate is a diamond step on the sharp pair. -/
theorem exists_translateDiamondStep {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (A : ContractionPair S n m 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (c : Fin n → K) (hc : ∀ j, c j ∈ S.carrier .vf)
    (β : O.ValueGroup) (hβ : ∀ j, O.valuation (c j) ≤ β)
    (i : Fin n) (hi : ∀ j ≠ i, c j = 0) :
    ∃ f : DiamondStep A.sharp (A.translate I.section2.terms c hc).sharp,
      f.map = translateField c ∧ RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map := by
  let B := A.translate I.section2.terms c hc
  let f := translateField (O := O) (r := m + 1) c
  have hA' : IsProperInvariant O (fromSorted A.sharp.carrier) :=
    (fromSorted_sharp_zero A).symm ▸ hA.isProperInvariant_formGraph I
  have hpred : MixedPred S (fun v t => (v, t) ∈ fromSorted A.sharp.carrier) :=
    mixedPred_of_sorted mem_fromSorted_iff A.sharp.definable
  have himg : f '' fromSorted A.sharp.carrier = fromSorted B.sharp.carrier :=
    (congrArg (fun D : Set (Pt n (m + 1)) => f '' D) (fromSorted_sharp_zero A)).trans
      ((translate_graphFamily I.section2.terms A c hc).symm.trans (fromSorted_sharp_zero B).symm)
  have hbij := himg ▸ (translateField_injective c).injOn.bijOn_image
    (s := fromSorted A.sharp.carrier)
  have graph : MixedPred S (GraphOn (fromSorted A.sharp.carrier) f) :=
    (hpred.comap Sum.inl Sum.inl).and (mixedPred_translateField I.section2.terms c hc)
  have cov := translateField_covariant I hpred hA' c hc β hβ
  have htop : OrderTopology K := ⟨rfl⟩
  have cont (t u : Fin (m + 1) → RV0 O) :
      ContinuousOn (fiberMap f t) (fiberDom (fromSorted A.sharp.carrier) f t u) :=
    (continuous_pi fun j => (continuous_apply j).add continuous_const).continuousOn
  have unary : RelativelyUnaryOn i (fromSorted A.sharp.carrier) f := by
    intro p _ j hj
    change p.1 j + c j = p.1 j
    rw [hi j hj, add_zero]
  refine ⟨diamondStepOfUnimodular (X := A.sharp) (Y := B.sharp)
    (Or.inl ⟨i, unary⟩) hbij graph cont cov (fun p _ _ hJ => ?_) (fun p hp => ?_), rfl, unary⟩
  · exact jacobian_eq_one_of_translation isOpen_univ (mem_univ p.1) c
      (fun _ _ => rfl) hJ
  · obtain ⟨a, t⟩ := p
    have hp' : mixedPoint (a + c) t ∈ B.sharp.carrier := hbij.mapsTo hp
    exact (MuVFObject.formExt_of_mem A.sharp hp).trans (MuVFObject.formExt_of_mem B.sharp hp').symm

end ContractionPair

end

/-! ## Unary terminals under translation -/

section

local notation "Pt[" r "]" => (Fin 1 → K) × (Fin r → RV0 O)
local notation "Fam" => RetainedFieldFamily M₀ S

local instance terminalTranslationTopology : TopologicalSpace K := Preorder.topology K

variable {r s t k : ℕ}

private theorem exists_transitionDiamondStep (I : ContractionComparisonInputs S)
    {X Y : MuVFObject M₀ S 1}
    (hX : IsProperInvariant O (fromSorted X.carrier))
    (hY : IsProperInvariant O (fromSorted Y.carrier))
    (dbX : IsDoublyBoundedVF O (Prod.fst '' fromSorted X.carrier))
    (dbY : IsDoublyBoundedVF O (Prod.fst '' fromSorted Y.carrier))
    {D : Set (Pt[t])}
    {F : Pt[t] → Pt[X.rvArity]} {G : Pt[t] → Pt[Y.rvArity]}
    (hF : BijOn F D (fromSorted X.carrier)) (hG : BijOn G D (fromSorted Y.carrier))
    (gF : MixedPred S (GraphOn D F)) (gG : MixedPred S (GraphOn D G))
    (forms : ∀ p ∈ D, MuVFObject.formExt X (F p) = MuVFObject.formExt Y (G p))
    (localF : ∀ p ∈ D, ∀ x : Fin 1 → K,
      O.valuation (x 0 - p.1 0) < O.valuation ((F p).1 0) →
      (x, p.2) ∈ D ∧ F (x, p.2) = (fun _ => x 0 - p.1 0 + (F p).1 0, (F p).2))
    (localG : ∀ p ∈ D, ∀ x : Fin 1 → K,
      O.valuation (x 0 - p.1 0) < O.valuation ((G p).1 0) →
      (x, p.2) ∈ D ∧ G (x, p.2) = (fun _ => x 0 - p.1 0 + (G p).1 0, (G p).2)) :
    Nonempty (DiamondStep X Y) := by
  classical
  let h (q : Pt[X.rvArity]) := if hq : q ∈ fromSorted X.carrier then G (hF.surjOn hq).choose else (0, 0)
  have eval (p : Pt[t]) (hp : p ∈ D) : h (F p) = G p := by
    have hm : F p ∈ fromSorted X.carrier := hF.mapsTo hp
    rw [show h (F p) = _ from dite_eq_left hm]
    exact congrArg G (hF.injOn (hF.surjOn hm).choose_spec.1 hp (hF.surjOn hm).choose_spec.2)
  have hb : BijOn h (fromSorted X.carrier) (fromSorted Y.carrier) := by
    refine ⟨fun q hq => ?_, fun q hq w hw he => ?_, fun y hy => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hF.surjOn hq
      rw [eval p hp]
      exact hG.mapsTo hp
    · obtain ⟨p, hp, rfl⟩ := hF.surjOn hq
      obtain ⟨z, hz, rfl⟩ := hF.surjOn hw
      rw [eval p hp, eval z hz] at he
      exact congrArg F (hG.injOn hp hz he)
    · obtain ⟨p, hp, rfl⟩ := hG.surjOn hy
      exact ⟨F p, hF.mapsTo hp, eval p hp⟩
  have graph : MixedPred S (GraphOn (fromSorted X.carrier) h) := by
    let vρ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)
    let vσ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    let tρ : Fin t ⊕ Fin X.rvArity → (Fin X.rvArity ⊕ Fin Y.rvArity) ⊕ Fin t :=
      Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)
    let tσ : Fin t ⊕ Fin Y.rvArity → (Fin X.rvArity ⊕ Fin Y.rvArity) ⊕ Fin t :=
      Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    refine (((gF.comap vρ tρ).and (gG.comap vσ tσ)).exists_mixed).congr fun v t => ?_
    let x := (v ∘ Sum.inl, t ∘ Sum.inl)
    let y := (v ∘ Sum.inr, t ∘ Sum.inr)
    change (∃ (u : Fin 1 → K) (z : Fin _ → RV0 O), ((u, z) ∈ D ∧ F (u, z) = x) ∧
      ((u, z) ∈ D ∧ G (u, z) = y)) ↔ x ∈ fromSorted X.carrier ∧ h x = y
    constructor
    · rintro ⟨u, z, ⟨hp, hpx⟩, _, he⟩
      exact ⟨hpx ▸ hF.mapsTo hp, (congrArg h hpx).symm.trans ((eval _ hp).trans he)⟩
    · rintro ⟨hx, he⟩
      obtain ⟨⟨u, z⟩, hp, eq⟩ := hF.surjOn hx
      exact ⟨u, z, ⟨hp, eq⟩, hp, (eval _ hp).symm.trans ((congrArg h eq).trans he)⟩
  refine exists_unaryDiamondStep_of_translation I hX hY dbX dbY hb graph (fun q hq => ?_)
  obtain ⟨p, hp, rfl⟩ := hF.surjOn hq
  rw [eval p hp]
  refine ⟨forms p hp, fun x hnear => ?_⟩
  let w : Fin 1 → K := fun _ => x 0 - (F p).1 0 + p.1 0
  have diff : w 0 - p.1 0 = x 0 - (F p).1 0 := add_sub_cancel_right _ _
  obtain ⟨hw, hf⟩ := localF p hp w (diff.symm ▸ hnear.trans_le (min_le_left _ _))
  obtain ⟨_, hg⟩ := localG p hp w (diff.symm ▸ hnear.trans_le (min_le_right _ _))
  have hf' : F (w, p.2) = (x, (F p).2) := hf.trans (Prod.ext (funext fun i => by
    rw [Fin.eq_zero i, diff, sub_add_cancel]) rfl)
  have hg' : G (w, p.2) = (fun _ => x 0 - (F p).1 0 + (G p).1 0, (G p).2) :=
    hg.trans (Prod.ext (funext fun i => congrArg (· + (G p).1 0) diff) rfl)
  exact ⟨hf' ▸ hF.mapsTo hw, hf' ▸ (eval _ hw).trans hg'⟩

private theorem ContractionHead.proper_numbered_local {A : Fam 1 k} {U : Fam 0 (k + 1)} {f}
    (H : ContractionHead .proper A U f) (a : Fin t ≃ A.tags) (e : Fin r ≃ U.tags)
    (p : Pt[t]) (hp : p ∈ numberedFamily A a) (x : Fin 1 → K)
    (hx : O.valuation (x 0 - p.1 0) < O.valuation ((numberedMap a e f p).1 0)) :
    (x, p.2) ∈ numberedFamily A a ∧
      numberedMap a e f (x, p.2) =
        (fun _ => x 0 - p.1 0 + (numberedMap a e f p).1 0, (numberedMap a e f p).2) := by
  let q : (Fin 1 → K) × (A.tags → RV0 O) := (p.1, p.2 ∘ a.symm)
  have hn := H.proper_new_lead_ne_zero q hp
  obtain ⟨hy, he⟩ := H.unary_head_translation_at q hp hn x hx
  exact ⟨hy, congrArg (fun z : (Fin 1 → K) × (U.tags → RV0 O) => (z.1, z.2 ∘ e)) he⟩

theorem ContractionHead.compare_translated_unaryTerminalFiber {A B : Fam 1 k}
    {U V : Fam 0 (k + 1)} {f g}
    (H : ContractionHead .proper A U f) (J : ContractionHead .proper B V g)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (a : Fin t ≃ A.tags) (a' : Fin t ≃ B.tags) (e : Fin r ≃ U.tags) (e' : Fin s ≃ V.tags)
    (c : K) (hc : c ∈ S.carrier .vf)
    (source : ∀ p : Pt[t], translateField (fun _ => c) p ∈ numberedFamily B a' ↔ p ∈ numberedFamily A a)
    (labels : ∀ i, a.symm (A.select i) = a'.symm (B.select i))
    (b : Fin k → RV0 O) (i : A.tags) (i' : B.tags) (forms : a.symm i = a'.symm i')
    (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ B.carrier, (g p).2 j' = p.2 i') :
    retainedRVComparison .proper (unaryTerminalFiber U e b j nz) (unaryTerminalFiber V e' b j' nz') := by
  obtain ⟨w, _, hST, down⟩ := exists_baseAt_rv_definition_descent Ia b
  let T := baseAt S w
  let X := baseChangeObj hST (unaryTerminalFiber U e b j nz)
  let Y := baseChangeObj hST (unaryTerminalFiber V e' b j' nz')
  have dbT : IsDoublyBoundedRV O (Prod.snd '' U.carrier) := by
    cases H with
    | proper H => exact H.targetProper.doublyBounded
  have dbT' : IsDoublyBoundedRV O (Prod.snd '' V.carrier) := by
    cases J with
    | proper J => exact J.targetProper.doublyBounded
  obtain ⟨hcX, dbX⟩ := unaryTerminalFiber_doublyBounded U e b j nz dbT
  obtain ⟨hcY, dbY⟩ := unaryTerminalFiber_doublyBounded V e' b j' nz' dbT'
  obtain ⟨hX, hvX⟩ := MuRVObject.isProperInvariant_lift X dbX hcX
  obtain ⟨hY, hvY⟩ := MuRVObject.isProperInvariant_lift Y dbY hcY
  let W := {p : Pt[t] | p ∈ numberedFamily A a ∧ (p.2 ∘ a.symm) ∘ A.select = b}
  let W' := {p : Pt[t] | p ∈ numberedFamily B a' ∧ (p.2 ∘ a'.symm) ∘ B.select = b}
  let h := translateField (O := O) (r := t) (fun _ : Fin 1 => c)
  let F := numberedMap a e f
  let G := numberedMap a' e' g
  have eW : ∀ p : Pt[t], h p ∈ W' ↔ p ∈ W := fun p =>
    and_congr (source p) (by
      change ((p.2 ∘ a'.symm) ∘ B.select = b) ↔ ((p.2 ∘ a.symm) ∘ A.select = b)
      rw [show (p.2 ∘ a.symm) ∘ A.select = (p.2 ∘ a'.symm) ∘ B.select from
        funext fun i => congrArg p.2 (labels i)])
  have hn (p : Pt[t]) (hp : p ∈ numberedFamily A a) : (F p).1 0 ≠ 0 :=
    H.proper_new_lead_ne_zero (p.1, p.2 ∘ a.symm) hp
  have hn' (p : Pt[t]) (hp : p ∈ numberedFamily B a') : (G p).1 0 ≠ 0 :=
    J.proper_new_lead_ne_zero (p.1, p.2 ∘ a'.symm) hp
  have hW : {p ∈ numberedFamily A a | (p.2 ∘ a.symm) ∘ A.select = b ∧ (F p).1 0 ≠ 0} = W :=
    Set.ext fun p => ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun hp => ⟨hp.1, hp.2, hn p hp.1⟩⟩
  have hW' : {p ∈ numberedFamily B a' | (p.2 ∘ a'.symm) ∘ B.select = b ∧ (G p).1 0 ≠ 0} = W' :=
    Set.ext fun p => ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun hp => ⟨hp.1, hp.2, hn' p hp.1⟩⟩
  have hF : BijOn F W (fromSorted (MuRVObject.lift X).carrier) :=
    hW ▸ H.bijOn_lift_unaryTerminalFiber a e b j nz
  have hG : BijOn G W' (fromSorted (MuRVObject.lift Y).carrier) :=
    hW' ▸ J.bijOn_lift_unaryTerminalFiber a' e' b j' nz'
  have hh : BijOn h W W' := by
    refine ⟨fun p hp => (eW p).mpr hp, (translateField_injective _).injOn, ?_⟩
    intro p hp
    let q : Pt[t] := (p.1 - fun _ => c, p.2)
    have eq : h q = p := Prod.ext (sub_add_cancel _ _) rfl
    exact ⟨q, (eW q).mp (eq.symm ▸ hp), eq⟩
  have gF : MixedPred T (GraphOn W F) :=
    (hW ▸ H.graph_lift_unaryTerminalFiber a e b j nz).mono hST
  have gG : MixedPred T (GraphOn W' G) :=
    (hW' ▸ J.graph_lift_unaryTerminalFiber a' e' b j' nz').mono hST
  have gh : MixedPred T (GraphOn W h) :=
    ((mixedPred_graph_domain gF).comap Sum.inl Sum.inl).and
      (mixedPred_translateField (Ia w).covariance.section2.terms _ (fun _ => le_baseAt w .vf hc))
  have formMatch (p : Pt[t]) (hp : p ∈ W) :
      MuVFObject.formExt (MuRVObject.lift X) (F p) = MuVFObject.formExt (MuRVObject.lift Y) (G (h p)) := by
    have hp' := (eW p).mpr hp
    have formF := H.unaryTerminalFiber_preserves_form a e b i j nz keep p hp.1 hp.2 (hn p hp.1)
    have formG := J.unaryTerminalFiber_preserves_form a' e' b i' j' nz' keep' (h p) hp'.1 hp'.2 (hn' _ hp'.1)
    exact (formExt_lift_baseChange hST _ _ (hF.mapsTo hp)).trans (formF.trans
      ((congrArg p.2 forms).trans (formG.symm.trans
        (formExt_lift_baseChange hST _ _ (hG.mapsTo hp')).symm)))
  have localF (p : Pt[t]) (hp : p ∈ W) (x : Fin 1 → K)
      (hx : O.valuation (x 0 - p.1 0) < O.valuation ((F p).1 0)) :
      (x, p.2) ∈ W ∧ F (x, p.2) = (fun _ => x 0 - p.1 0 + (F p).1 0, (F p).2) := by
    obtain ⟨hx', he⟩ := H.proper_numbered_local a e p hp.1 x hx
    exact ⟨⟨hx', hp.2⟩, he⟩
  have localG (p : Pt[t]) (hp : p ∈ W) (x : Fin 1 → K)
      (hx : O.valuation (x 0 - p.1 0) < O.valuation ((G (h p)).1 0)) :
      (x, p.2) ∈ W ∧ G (h (x, p.2)) =
        (fun _ => x 0 - p.1 0 + (G (h p)).1 0, (G (h p)).2) := by
    have hp' := (eW p).mpr hp
    have hshift : O.valuation ((x + (fun _ : Fin 1 => c)) 0 - (h p).1 0) <
        O.valuation ((G (h p)).1 0) := by
      simpa only [translateField, h, Pi.add_apply, add_sub_add_right_eq_sub] using hx
    obtain ⟨hx', he⟩ := J.proper_numbered_local a' e' (h p) hp'.1 (x + fun _ : Fin 1 => c) hshift
    refine ⟨⟨(source (x, p.2)).mp hx', hp.2⟩, ?_⟩
    simpa only [Function.comp_apply, h, translateField, Pi.add_apply, add_sub_add_right_eq_sub] using he
  obtain ⟨step⟩ := exists_transitionDiamondStep (Ia w) hX hY hvX hvY hF (hG.comp hh) gF
    (mixedPred_graph_comp gh (hh.image_eq.symm ▸ gG)) formMatch localF localG
  exact ⟨dbX, dbY, ispDb_of_rvDefinitionsDescend hST down
    (compareDiamondLifts (Ia w) ⟨X, dbX⟩ ⟨Y, dbY⟩ hcX hcY step)⟩

/-- Translate the unary field coordinate while retaining the structural RV labels and form. -/
theorem ContractionHead.compare_translated_unaryTerminal {A B : Fam 1 k}
    {U V : Fam 0 (k + 1)} {f g}
    (H : ContractionHead .proper A U f) (J : ContractionHead .proper B V g)
    (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (a : Fin t ≃ A.tags) (a' : Fin t ≃ B.tags) (e : Fin r ≃ U.tags) (e' : Fin s ≃ V.tags)
    (c : K) (hc : c ∈ S.carrier .vf)
    (source : ∀ p : Pt[t], translateField (fun _ => c) p ∈ numberedFamily B a' ↔ p ∈ numberedFamily A a)
    (labels : ∀ i, a.symm (A.select i) = a'.symm (B.select i))
    (i : A.tags) (i' : B.tags) (forms : a.symm i = a'.symm i')
    (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ B.carrier, (g p).2 j' = p.2 i') :
    retainedRVComparison .proper (retainedTerminalComponent U e j nz) (retainedTerminalComponent V e' j' nz') := by
  let D := unaryTerminalIndex U V e e'
  obtain ⟨m, hU⟩ := unaryTerminalFiberScheme_exists_bound U e j nz (saturation_sum_rv516 I k 1)
  obtain ⟨n, hV⟩ := unaryTerminalFiberScheme_exists_bound V e' j' nz' (saturation_sum_rv516 I k 1)
  let B₁ := unaryTerminalFiberScheme U e j m
  let B₂ := unaryTerminalFiberScheme V e' j' n
  let G : GluedMuRVObject D B₁ := GluedMuRVObject.ofValid (fun p _ => hU (rvTupleAssignment p))
  let G' : GluedMuRVObject D B₂ := GluedMuRVObject.ofValid (fun p _ => hV (rvTupleAssignment p))
  have isoU : (G.regrade rfl).Isomorphic (retainedTerminalComponent U e j nz) :=
    glued_unaryTerminalFiber_isomorphic I.algebra U e j nz m rfl subset_union_left G
  have isoV : (G'.regrade rfl).Isomorphic (retainedTerminalComponent V e' j' nz') :=
    glued_unaryTerminalFiber_isomorphic I.algebra V e' j' nz' n rfl subset_union_right G'
  have cover (b : Fin k → RV0 O) :
      ∃ F : RelativeMuRVCommonPathScheme B₁ B₂ 0, F.valid true (rvTupleAssignment b) := by
    let p := rvTupleAssignment (X := CanonicalSort O) b
    have cmp := H.compare_translated_unaryTerminalFiber J Ia a a' e e' c hc source labels
      b i i' forms j j' nz nz' keep keep'
    have cmpG := retainedRVComparison_baseChange_eq (adjoinRV_eq_generated516 (S := S) b)
      (fun s => (S.adjoinRV_range b s).le) cmp
    rw [← ContractionHead.unaryTerminalFiberScheme_eq U e j nz m b (hU p),
      ← ContractionHead.unaryTerminalFiberScheme_eq V e' j' nz' n b (hV p)] at cmpG
    obtain ⟨dbU, dbV, cmpG⟩ := cmpG
    exact RelativeMuRVCommonPathScheme.exists_of_ispDb p
      (adjoinRV_eq_generated516 (S := S) b ▸ rvAlgebraInputs_adjoinRV I Ia b)
      (saturation_namedRV516 Ia b) (hU p) (hV p) rfl rfl dbU dbV cmpG
  have bounded (W : Fam 0 (k + 1)) {u : ℕ} (e : Fin u ≃ W.tags)
      (j : W.tags) (nz : ∀ p ∈ W.carrier, p.2 j ≠ 0)
      (hW : IsDoublyBoundedRV O (Prod.snd '' W.carrier)) :
      (retainedTerminalComponent W e j nz).IsDoublyBounded := by
    obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hW
    refine component_isDoublyBounded_of_labels (retainedTerminalLe W e) (k + 1) hδ (fun x l => ?_)
    have hx : (Fin.elim0, x.val ∘ e.symm) ∈ W.carrier := x.property
    exact hb (x.val ∘ e.symm) ⟨_, hx, rfl⟩ (W.select l)
  have dbU := bounded U e j nz (by cases H with | proper H => exact H.targetProper.doublyBounded)
  have dbV := bounded V e' j' nz' (by cases J with | proper J => exact J.targetProper.doublyBounded)
  have dbG := MuRVObject.isDoublyBounded_of_iso516 I dbU (MuRVObject.isomorphic_symm' I.algebra isoU)
  have dbG' := MuRVObject.isDoublyBounded_of_iso516 I dbV (MuRVObject.isomorphic_symm' I.algebra isoV)
  refine ⟨dbU, dbV, corollary_5_7_db I.algebra
    ((muRVdb_lpcls_eq_iff I.algebra (U := ⟨G.regrade rfl, dbG⟩)).mpr isoU)
    ((muRVdb_lpcls_eq_iff I.algebra (U := ⟨G'.regrade rfl, dbG'⟩)).mpr isoV) ?_⟩
  have inj : Set.InjOn (fun t => t ∘ D.select) D.labels := fun _ _ _ _ h => h
  exact glued_ispDb_of_cover I (I.lift.satRV k)
    (fun b _ => (adjoinRV_eq_generated516 (S := S) b ▸ rvAlgebraInputs_adjoinRV I Ia b).sat)
    inj G G' rfl rfl dbG dbG' (fun b _ => cover b)

namespace ContractionPair

/-- Shifting the second coordinate in run order preserves the measured endpoint. -/
theorem exists_compareProperTailTranslation (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {m : ℕ} (A : ContractionPair S 2 m 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    {σ : Equiv.Perm (Fin 2)} (C : StandardContraction .proper A.graphFamily σ)
    (c : K) (hc : c ∈ S.carrier .vf) :
    let d : Fin 2 → K := Fin.cons 0 (fun _ : Fin 1 => c)
    let B := A.translate I.covariance.section2.terms (d ∘ σ.symm)
      (fun j => translationBase_cons_zero_mem I.covariance.section2.terms _ (fun _ => hc) (σ.symm j))
    ∃ D : StandardContraction .proper B.graphFamily σ, IspDb (A.measuredDb C) (B.measuredDb D) := by
  let hF := I.covariance.section2.terms
  let d : Fin 2 → K := Fin.cons 0 (fun _ : Fin 1 => c)
  let cd := fun j => translationBase_cons_zero_mem hF _ (fun _ => hc) (σ.symm j)
  let B := A.translate hF (d ∘ σ.symm) cd
  have bound (j : Fin 2) : O.valuation (d j) ≤ O.valuation c :=
    Fin.cases (by simp [d]) (fun _ => le_rfl) j
  have hB := A.translate_proper hF hA _ cd (O.valuation c) (fun j => bound (σ.symm j))
  have hGraph := hA.isProperInvariant_formGraph I.covariance
  have hP := properInvariant_permuteVF A.graphFamily hGraph σ
  obtain ⟨U, f, ⟨H⟩⟩ := exists_properContractionHead I.covariance I.preparation I.points
    (A.graphFamily.permuteVF σ) hP
  obtain ⟨V, g, ⟨J⟩⟩ := exists_properContractionHead I.covariance I.preparation I.points U H.targetProper
  let Hs := H.shiftFieldTail I.covariance (fun _ : Fin 1 => c) (fun _ => hc) (O.valuation c) (fun _ => le_rfl)
  let X := RetainedFieldFamily.shiftField hF U (fun _ : Fin 1 => c) (fun _ => hc)
  let hs := (ContractionHead.proper Hs).changeSource
    (A.translate_orderedGraphFamily hF σ d (translationBase_cons_zero_mem hF _ (fun _ => hc)))
  obtain ⟨Y, g', ⟨J'⟩⟩ := exists_properContractionHead I.covariance I.preparation I.points X Hs.targetProper
  let C₀ : StandardContraction .proper A.graphFamily σ :=
    StandardContraction.ofTwoHeads A.graphFamily_headStart (fun _ => hGraph) (.proper H) (.proper J)
  let D : StandardContraction .proper B.graphFamily σ :=
    StandardContraction.ofTwoHeads B.graphFamily_headStart
      (fun _ => hB.isProperInvariant_formGraph I.covariance) hs (.proper J')
  let j := Fin.last m
  have hn (p : (Fin 2 → K) × (Fin (m + 1) → RV0 O)) (hp : p ∈ (A.graphFamily.permuteVF σ).carrier) :
      p.2 j ≠ 0 := A.graphFamily_form_ne_zero (p := (p.1 ∘ σ.symm, p.2)) hp
  obtain ⟨i, hi, nz⟩ := (ContractionHead.proper H).form_ne_zero j hn
  have nzX : ∀ p ∈ X.carrier, p.2 i ≠ 0 := fun p hp => nz (p.1 - (fun _ => c), p.2) hp
  obtain ⟨u, hu, nzV⟩ := (ContractionHead.proper J).form_ne_zero i nz
  obtain ⟨v, hv, nzY⟩ := (ContractionHead.proper J').form_ne_zero i nzX
  have keepC : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (C₀.lift p).2 u = p.2 j := by
    intro p hp
    have hU : contractHead f p ∈ U.carrier :=
      (ContractionHead.proper H).image_contractHead.2.subset (mem_image_of_mem _ hp)
    exact (hu _ hU).trans (hi p hp)
  have keepD : ∀ p ∈ (B.graphFamily.permuteVF σ).carrier, (D.lift p).2 v = p.2 j := by
    intro p hp
    let q : (Fin 2 → K) × (Fin (m + 1) → RV0 O) := (p.1 - d, p.2)
    have member {F G : RetainedFieldFamily M₀ S 2 0} (eq : F = G)
        (p : PreparationPoint O (Fin 2) F.tags) (hp : p ∈ F.carrier) :
        cast (congrArg (fun X : RetainedFieldFamily M₀ S 2 0 => PreparationPoint O (Fin 2) X.tags) eq) p
          ∈ G.carrier := by
      subst G
      exact hp
    have hp' : p ∈ (RetainedFieldFamily.shiftField hF (A.graphFamily.permuteVF σ) d
        (translationBase_cons_zero_mem hF _ (fun _ => hc))).carrier :=
      member (A.translate_orderedGraphFamily hF σ d (translationBase_cons_zero_mem hF _ (fun _ => hc))) p hp
    have hX : contractHead (conjugateFieldTranslation d f) p ∈ X.carrier :=
      (ContractionHead.proper Hs).image_contractHead.2.subset (mem_image_of_mem _ hp')
    exact (hv _ hX).trans (hi q hp')
  have source (p : (Fin 1 → K) × (Fin H.dstArity → RV0 O)) :
      translateField (fun _ => c) p ∈ numberedFamily X H.dst ↔ p ∈ numberedFamily U H.dst := by
    change (p.1 + (fun _ => c) - (fun _ => c), p.2 ∘ H.dst.symm) ∈ U.carrier ↔ _
    rw [add_sub_cancel_right]
    rfl
  have cmp := (ContractionHead.proper J).compare_translated_unaryTerminal (.proper J') I Ia H.dst H.dst
    C₀.tags D.tags c hc source (fun _ => rfl) i i rfl u v nzV nzY hu hv
  have cmpr := retainedRVComparison_relabel I.algebra I.rv_neg_one_mem
    (terminalReadingOrder (k := 0) σ).symm cmp
  have cmpm := retainedRVComparison_of_isomorphic I.algebra
    (A.measured_isomorphic_relabel_readingOrder I.algebra C₀ u nzV keepC)
    (B.measured_isomorphic_relabel_readingOrder I.algebra D v nzY keepD)
    (fun _ => A.proper_measured_doublyBounded C₀) (fun _ => B.proper_measured_doublyBounded D) cmpr
  obtain ⟨_, _, cmpm⟩ := cmpm
  let E := lemma524IspDb_equivalence I.algebra 2
  exact ⟨D, E.trans
    (lemma_5_16_db A I Ia A rfl hA hA (fun a _ => (lemma524IspDb_equivalence (Ia a).algebra 0).refl _) C C₀)
    cmpm⟩

end ContractionPair

end

/-! ## Comparison on doubly bounded proper planes -/

section

namespace ContractionPair

/-- Lemma 5.23 and Corollary 5.17 compare the two orders on a doubly bounded plane. -/
theorem compareProperPlane_orders_of_doublyBounded {m : ℕ}
    (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S 2 m 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.carrier))
    (C : StandardContraction .proper A.graphFamily order12)
    (D : StandardContraction .proper A.graphFamily order21) :
    IspDb (A.measuredDb C) (A.measuredDb D) := by
  obtain ⟨r, B, f, hB, unary, C', D', _, _, h⟩ :=
    lemma_5_23_proper I.algebra I.preparation I.covariance I.charts I.head I.points A hA hdb
  have hC := corollary_5_17_db I Ia A B hA hB 0 f (unary 0) order12 rfl C C'
  have hD := corollary_5_17_db I Ia A B hA hB 1 f (unary 1) order21 (by decide) D D'
  have he := lemma524IspDb_equivalence I.algebra 2
  exact he.trans hC (he.trans
    (corollary_5_7_db I.algebra rfl h (he.refl (B.measuredDb C'))) (he.symm hD))

end ContractionPair

end

/-! ## Reduction to doubly bounded planes -/

section

local notation "Fam" => RetainedFieldFamily M₀ S

local instance properTranslationReductionTopology : TopologicalSpace K := Preorder.topology K

namespace ContractionPair

/-- Any proper plane is compared to a doubly bounded translate in both orders. -/
theorem compareProperPlane_orders (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {m : ℕ} (A : ContractionPair S 2 m 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (C : StandardContraction .proper A.graphFamily order12)
    (D : StandardContraction .proper A.graphFamily order21) :
    IspDb (A.measuredDb C) (A.measuredDb D) := by
  let hF := I.covariance.section2.terms
  obtain ⟨c, hc, hc0, hb⟩ := exists_translationBase_above I.covariance I.points
    (MixedPred.of_set A.definable) hA.1.bounded
  let B := A.translate hF (fun _ => c) (fun _ => hc)
  have hB := A.translate_proper hF hA _ (fun _ => hc) (O.valuation c) (fun _ => le_rfl)
  have hdb := A.translate_doublyBoundedVF hF c hc hc0 hb
  let E := lemma524IspDb_equivalence I.algebra 2
  have compare (σ : Equiv.Perm (Fin 2)) (F : StandardContraction .proper A.graphFamily σ) :
      ∃ G : StandardContraction .proper B.graphFamily σ, IspDb (A.measuredDb F) (B.measuredDb G) := by
    let d : Fin 2 → K := Fin.cons c (fun _ : Fin 1 => 0)
    let e : Fin 2 → K := Fin.cons 0 (fun _ : Fin 1 => c)
    have hd : ∀ i, d i ∈ S.carrier .vf := Fin.cases hc (fun _ => translationBase_zero_mem hF)
    have he := translationBase_cons_zero_mem hF (fun _ : Fin 1 => c) (fun _ => hc)
    have hval : ∀ i, O.valuation (d i) ≤ O.valuation c :=
      Fin.cases le_rfl (fun _ => by simp [d])
    let c₁ := d ∘ σ.symm
    let c₂ := e ∘ σ.symm
    let B₁ := A.translate hF c₁ (fun j => hd (σ.symm j))
    let B₂ := B₁.translate hF c₂ (fun j => he (σ.symm j))
    have hB₁ := A.translate_proper hF hA c₁ (fun j => hd (σ.symm j)) (O.valuation c)
      (fun j => hval (σ.symm j))
    obtain ⟨G₁⟩ := B₁.lemma_5_14 I.covariance I.preparation I.points hB₁ σ
    have hunary : ∀ j ≠ σ 0, c₁ j = 0 := by
      intro j hj
      obtain ⟨l, rfl⟩ := σ.surjective j
      unfold c₁
      rw [Function.comp_apply, σ.symm_apply_apply]
      fin_cases l
      · exact (hj rfl).elim
      · rfl
    obtain ⟨f, _, h⟩ := A.exists_translateDiamondStep I.covariance hA c₁ (fun j => hd (σ.symm j))
      (O.valuation c) (fun j => hval (σ.symm j)) (σ 0) hunary
    have cmp := corollary_5_17_db I Ia A B₁ hA hB₁ (σ 0) f h σ rfl F G₁
    obtain ⟨G₂, cmp'⟩ := B₁.exists_compareProperTailTranslation I Ia hB₁ G₁ c hc
    have hsum : c₁ + c₂ = (fun _ => c) := by
      funext j
      obtain ⟨l, rfl⟩ := σ.surjective j
      simp only [c₁, c₂, Pi.add_apply, Function.comp_apply, σ.symm_apply_apply]
      fin_cases l <;> simp [d, e]
    have hEq (x y : Fin 2 → K) (h : x = y) (hx : ∀ j, x j ∈ S.carrier .vf)
        (hy : ∀ j, y j ∈ S.carrier .vf) :
        A.translate hF x hx = A.translate hF y hy := by
      subst y
      rfl
    have hcd : ∀ i, (c₁ + c₂) i ∈ S.carrier .vf := hsum.symm ▸ (fun _ => hc)
    have h : B₂ = B := (A.translate_translate hF c₁ c₂ _ _ hcd).trans
      (hEq _ _ hsum hcd (fun _ => hc))
    have transport (X : ContractionPair S 2 m 0) (e : X = B)
        (h : ∃ G : StandardContraction .proper X.graphFamily σ, IspDb (A.measuredDb F) (X.measuredDb G)) :
        ∃ G : StandardContraction .proper B.graphFamily σ, IspDb (A.measuredDb F) (B.measuredDb G) := by
      subst X
      exact h
    exact transport B₂ h ⟨G₂, E.trans cmp cmp'⟩
  obtain ⟨C', hc'⟩ := compare order12 C
  obtain ⟨D', hd'⟩ := compare order21 D
  exact E.trans hc' (E.trans (B.compareProperPlane_orders_of_doublyBounded I Ia hB hdb C' D') (E.symm hd'))

end ContractionPair

end

end IntegrationTCVF.Section5
