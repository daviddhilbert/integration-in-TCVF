module

public import Section5.TaggedStandardHeadDegree
public import TCVFSection3.ZeroPatterns
public import TCVFSection4.Proposition413
public import TCVFSection4.DiamondMorphisms

/-!
# Standard contraction heads and runs

A head contracts one field coordinate while retaining the earlier RV labels. Pseudo heads
store their translation histories as tags. Proper heads are proper special covariant
bijections on the unary fibers over the named field tail. Each focus is constant when the
RV tags are fixed, and the head map has a separate continuity condition. Runs iterate these
heads in the specified field order.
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
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

variable {n m k d : ℕ}

/-- The head-start condition on the original RV fibers. New leading terms may vanish. -/
structure HeadStart (A : Set (Pt n (Fin m))) (k : ℕ) : Prop where
  le : k ≤ m
  nonzero : ∀ p ∈ A, ∀ i : Fin k, p.2 (Fin.castLE le i) ≠ 0
  finite : ∀ a v, {t : Fin m → RV0 O | (a, t) ∈ A ∧ t ∘ Fin.castLE le = v}.Finite

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Adding field coordinates constrained by existing tags preserves proper invariance. -/
theorem isProperInvariant_pad {I : Type} {D : Set (Pt n I)} (hD : IsProperInvariant O D)
    (select : Fin k → I) :
    IsProperInvariant O {p : Pt (n + k) I | (p.1 ∘ Fin.castAdd k, p.2) ∈ D ∧
      rv O ∘ p.1 ∘ Fin.natAdd n = p.2 ∘ select} := by
  let B : Set (Pt (n + k) I) := {p | (p.1 ∘ Fin.castAdd k, p.2) ∈ D ∧
    rv O ∘ p.1 ∘ Fin.natAdd n = p.2 ∘ select}
  change IsProperInvariant O B
  obtain ⟨β, hβ, hDb⟩ := (isBoundedVF_iff _).mp hD.bounded
  obtain ⟨δ, hδ, hDdb⟩ := (isDoublyBoundedRV_iff _).mp hD.doublyBounded
  obtain ⟨γ, hγ, hDi⟩ := hD.radius
  have htag {p : Pt (n + k) I} (hp : p ∈ B) (j : Fin k) :
      δ ≤ O.valuation (p.1 (Fin.natAdd n j)) ∧ O.valuation (p.1 (Fin.natAdd n j)) ≤ δ⁻¹ := by
    have hj : rv O (p.1 (Fin.natAdd n j)) = p.2 (select j) := congrFun hp.2 j
    rw [← unsignedValue_rv, hj]
    exact hDdb _ ⟨_, hp.1, rfl⟩ _
  have hρ : min γ δ ≠ 0 := (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hδ)).ne'
  refine ⟨(isBoundedVF_iff _).mpr ⟨max β δ⁻¹, ?_, ?_⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩,
    min γ δ, hρ, fun t => (isInvariant_const_iff hρ).mpr ?_⟩
  · exact ((zero_lt_iff.mpr hβ).trans_le (le_max_left _ _)).ne'
  · rintro a ⟨⟨b, t⟩, hp, rfl⟩ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact (hDb (b ∘ Fin.castAdd k) ⟨_, hp.1, rfl⟩ i).trans (le_max_left _ _)
    · exact (htag hp i).2.trans (le_max_right _ _)
  · rintro t ⟨p, hp, rfl⟩ i
    exact hDdb p.2 ⟨_, hp.1, rfl⟩ i
  · intro a ha b hb
    change (a, t) ∈ B at ha
    change (b, t) ∈ B
    refine ⟨(isInvariant_const_iff hγ).mp (hDi t) _ ha.1 (fun j =>
      (hb (Fin.castAdd k j)).trans_le (min_le_left _ _)), funext fun j => ?_⟩
    have hval := (htag ha j).1
    change δ ≤ O.valuation (a (Fin.natAdd n j)) at hval
    have ha0 : a (Fin.natAdd n j) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hval
      exact hδ (le_antisymm hval zero_le)
    exact ((rv_eq_rv_iff_valuation O ha0).mpr
      ((hb (Fin.natAdd n j)).trans_le ((min_le_right _ _).trans hval))).trans
        (congrFun ha.2 j)

@[expose] def HeadStart.family {A : Set (Pt n (Fin m))} (h : HeadStart A k)
    (hA : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ A}) : Fam n k where
  tags := Fin m
  finiteTags := inferInstance
  select := Fin.castLE h.le
  carrier := A
  definable := hA
  finiteFibers := h.finite

/-- Read a retained family in numbered RV coordinates for the Section 4 predicates. -/
@[expose] def numberedFamily (A : Fam n k) {r : ℕ} (e : Fin r ≃ A.tags) :
    Set (Pt n (Fin r)) := {p | (p.1, p.2 ∘ e.symm) ∈ A.carrier}

/-- The same map read in finite numbered coordinates. -/
@[expose] def numberedMap {I J : Type} {r s : ℕ} (e : Fin r ≃ I) (b : Fin s ≃ J)
    (f : Pt n I → Pt n J) (p : Pt n (Fin r)) : Pt n (Fin s) :=
  let q := f (p.1, p.2 ∘ e.symm)
  (q.1, q.2 ∘ b)

/-- The unary fiber over the other VF coordinates. -/
@[expose] def headFiber {r : ℕ} (D : Set (Pt (n + 1) (Fin r))) (a : Fin n → K) :
    Set (Pt 1 (Fin r)) := {p | (Fin.cons (p.1 0) a, p.2) ∈ D}

private theorem unarySpecial_toContinuous {S' : SortedSubstructure M₀} {kind : SpecialKind}
    {r s : ℕ} {D : Set (Pt 1 (Fin r))} {f : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : IsSpecialCovariant S' kind D f) : IsContSpecialCovariant S' kind D f := by
  obtain ⟨ℓ, h⟩ := h
  refine ⟨ℓ, ?_⟩
  induction h with
  | id A hA => exact .id A hA
  | regularize A hA => exact .regularize A hA
  | centripetal A T hT hdef hA =>
    refine .centripetal A T hT hdef (fun t => ?_) hA
    apply continuousOn_const.congr
    intro a _
    have ha : Function.update (fun _ : Fin 1 => (0 : K)) T.coord (a T.coord) = a :=
      funext fun j => by
        rw [Subsingleton.elim j T.coord]
        exact Function.update_self _ _ _
    simpa only [ha] using hT.focus_update ((fun _ => 0), t) (a T.coord)
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | congr _ he ih => exact .congr ih he

/-- With one VF coordinate, every focus is constant for fixed RV tags. -/
theorem unaryProperSpecial_toContinuous {S' : SortedSubstructure M₀} {r s : ℕ}
    {D : Set (Pt 1 (Fin r))} {f : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : IsProperSpecialCovariant S' D f) : IsContProperSpecialCovariant S' D f := by
  cases h with
  | special hf => exact .special (unarySpecial_toContinuous hf)
  | prepared b hb hb0 hD hinv hg => exact .prepared b hb hb0 hD hinv (unarySpecial_toContinuous hg)

/-- A proper preparation fixes the tail. Its image over each target tag is exactly the
whole leading-term fiber. Section 4 supplies the proper centripetal chains in each unary
fiber, with the chain length quantified inside the fiber condition. -/
structure ProperContractionHead (A : Fam (n + 1) k) (B : Fam n (k + 1))
    (f : Pt (n + 1) A.tags → Pt (n + 1) B.tags) where
  srcArity : ℕ
  dstArity : ℕ
  src : Fin srcArity ≃ A.tags
  dst : Fin dstArity ≃ B.tags
  old : A.tags → B.tags
  keep : ∀ p ∈ A.carrier, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ ∧ (f p).2 ∘ old = p.2
  selected : ∀ j, B.select (Fin.castSucc j) = old (A.select j)
  image : f '' A.carrier =
    {q | (q.1 ∘ Fin.succ, q.2) ∈ B.carrier ∧ rv O (q.1 0) = q.2 (B.select (Fin.last k))}
  sourceProper : IsProperInvariant O A.carrier
  targetProper : IsProperInvariant O B.carrier
  graph : MixedPred (O := O) (J := L) (P := P) S
    (GraphOn (numberedFamily A src) (numberedMap src dst f))
  continuous : ∀ s t, ContinuousOn (fiberMap (numberedMap src dst f) s)
    (fiberDom (numberedFamily A src) (numberedMap src dst f) s t)
  covariant : IsProperCovariant (L := L) O P (numberedFamily A src) (numberedMap src dst f)
  special : ∀ a : Fin n → K,
    IsProperSpecialCovariant (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a))
      (headFiber (numberedFamily A src) a) (fun p =>
        let q := numberedMap src dst f (Fin.cons (p.1 0) a, p.2)
        (fun _ => q.1 0, q.2))

/-- One relatively special bijection and its contracted target. Dropping coordinate zero
from the value of the lift gives the induced head contraction. -/
inductive ContractionHead : (kind : SpecialKind) → (A : Fam (n + 1) k) → (B : Fam n (k + 1)) →
    (Pt (n + 1) A.tags → Pt (n + 1) B.tags) → Prop
  | pseudo {A} (H : TaggedHeadContractionData A) : ContractionHead .pseudo A H.target H.liftPoint
  | proper {A B f} (H : ProperContractionHead A B f) : ContractionHead .proper A B f

/-- The induced map T̂ on one head and its image Aᵢ. -/
@[expose] def contractHead {I J : Type} (f : Pt (n + 1) I → Pt (n + 1) J) (p : Pt (n + 1) I) : Pt n J :=
  ((f p).1 ∘ Fin.succ, (f p).2)

theorem ContractionHead.lift_image {kind : SpecialKind} {A : Fam (n + 1) k}
    {B : Fam n (k + 1)} {f} (h : ContractionHead kind A B f) :
    f '' A.carrier =
      {q | (q.1 ∘ Fin.succ, q.2) ∈ B.carrier ∧ rv O (q.1 0) = q.2 (B.select (Fin.last k))} := by
  cases h with
  | pseudo H => simpa [TaggedHeadContractionData.liftedCarrier, H.target_select_last] using H.liftPoint_image
  | proper H => exact H.image

theorem ContractionHead.oldTags {kind : SpecialKind} {A : Fam (n + 1) k}
    {B : Fam n (k + 1)} {f} (h : ContractionHead kind A B f) :
    ∃ old : A.tags → B.tags, (∀ p ∈ A.carrier, (f p).2 ∘ old = p.2) ∧
      ∀ i, B.select (Fin.castSucc i) = old (A.select i) := by
  cases h with
  | pseudo H => exact ⟨Sum.inr, fun p _ => H.liftPoint_tags p, H.target_select_castSucc⟩
  | proper H => exact ⟨H.old, fun p hp => (H.keep p hp).2, H.selected⟩

omit hO in
private theorem centripetal_unary_tags_sub {kind : SpecialKind} {r : ℕ}
    {T : Centripetal O 0 r} {D : Set (Pt 1 (Fin r))} (hT : T.Valid kind D)
    {p q : Pt 1 (Fin r)} (hp : p ∈ D) (hq : q ∈ D)
    (he : (T.lift p).2 = (T.lift q).2) :
    p.2 = q.2 ∧ (T.lift p).1 0 - (T.lift q).1 0 = p.1 0 - q.1 0 := by
  classical
  have ht : p.2 = q.2 := funext fun j => by
    simpa only [Centripetal.lift, Fin.snoc_castSucc] using congrFun he j.castSucc
  have hcoord : T.coord = 0 := Fin.eq_zero _
  have hl : T.InLocus p ↔ T.InLocus q := by
    have hpoly : polydiscRVMap O p = polydiscRVMap O q := Prod.ext (funext fun i => by
      have hi : i = T.coord := (Fin.eq_zero i).trans hcoord.symm
      subst i
      change rv O (p.1 T.coord) = rv O (q.1 T.coord)
      rw [← hT.regular p hp, ← hT.regular q hq, ht]) ht
    simp only [Centripetal.InLocus, hpoly]
  have hfoc : T.focus p = T.focus q := by
    have heq : (Function.update p.1 T.coord (q.1 T.coord), p.2) = q :=
      Prod.ext (funext fun i => by
        have hi : i = T.coord := (Fin.eq_zero i).trans hcoord.symm
        subst i
        exact Function.update_self _ _ _) ht
    exact (hT.focus_update p _).symm.trans (congrArg T.focus heq)
  have hc : T.Collapsed p ↔ T.Collapsed q := by
    have htag : (if T.Collapsed p then rv O 2 else rv O 1) =
        if T.Collapsed q then rv O 2 else rv O 1 := by
      simpa only [Centripetal.lift, Fin.snoc_last] using congrFun he (Fin.last r)
    by_cases hp' : T.Collapsed p <;> by_cases hq' : T.Collapsed q
    · exact iff_of_true hp' hq'
    · exact False.elim (rv_two_ne_rv_one O (by simpa [hp', hq'] using htag))
    · exact False.elim (rv_two_ne_rv_one O (by simpa [hp', hq'] using htag.symm))
    · exact iff_of_false hp' hq'
  exact ⟨ht, by simp only [Centripetal.lift, hcoord, Function.update_self, hc, hl,
    hfoc, sub_sub_sub_cancel_right]⟩

private theorem unarySpecial_tags_sub {S' : SortedSubstructure M₀} {kind : SpecialKind}
    {r s ℓ : ℕ} {D : Set (Pt 1 (Fin r))} {f : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : IsSpecialCovariantOfLength S' kind ℓ D f) :
    ∀ p ∈ D, ∀ q ∈ D, (f p).2 = (f q).2 →
      p.2 = q.2 ∧ (f p).1 0 - (f q).1 0 = p.1 0 - q.1 0 := by
  induction h with
  | id _ _ => exact fun _ _ _ _ h => ⟨h, rfl⟩
  | regularize _ _ =>
    intro p _ q _ h
    refine ⟨funext fun j => ?_, rfl⟩
    simpa only [IntegrationTCVF.Section4.regularize, Fin.append_right] using
      congrFun h (Fin.natAdd 1 j)
  | centripetal _ _ hT _ _ => exact fun p hp q hq h => centripetal_unary_tags_sub hT hp hq h
  | comp hf hg ihf ihg =>
    intro p hp q hq he
    obtain ⟨hmid, hsub⟩ := ihg _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq) he
    obtain ⟨ht, hd⟩ := ihf p hp q hq hmid
    exact ⟨ht, hsub.trans hd⟩
  | congr _ he ih =>
    intro p hp q hq ht
    rw [← he hp, ← he hq] at ht ⊢
    exact ih p hp q hq ht

private theorem properUnary_sub {S' : SortedSubstructure M₀} {r s : ℕ}
    {D : Set (Pt 1 (Fin r))} {f : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : IsProperSpecialCovariant S' D f) {p q : Pt 1 (Fin r)} (hp : p ∈ D) (hq : q ∈ D)
    (he : (f p).2 = (f q).2) : (f p).1 0 - (f q).1 0 = p.1 0 - q.1 0 := by
  cases h with
  | special hf =>
    obtain ⟨_, hf⟩ := hf
    exact (unarySpecial_tags_sub hf p hp q hq he).2
  | prepared b _ _ _ _ hg =>
    obtain ⟨_, hg⟩ := hg
    obtain ⟨ht, hsub⟩ := unarySpecial_tags_sub hg _ (mem_image_of_mem _ hp) _
      (mem_image_of_mem _ hq) he
    apply hsub.trans
    have hc := congrFun ht (Fin.natAdd r (0 : Fin 1))
    simp only [boundedPreparation, Fin.append_right] at hc ⊢
    by_cases hpv : O.valuation (p.1 0) < O.valuation b <;>
      by_cases hqv : O.valuation (q.1 0) < O.valuation b
    · simp only [hpv, hqv, ite_true]
      ring
    · exact False.elim (rv_two_ne_rv_one O (by simpa [hpv, hqv] using hc))
    · exact False.elim (rv_two_ne_rv_one O (by simpa [hpv, hqv] using hc.symm))
    · simp only [hpv, hqv, ite_false]

theorem ContractionHead.head_sub_eq {kind : SpecialKind} {A : Fam (n + 1) k}
    {B : Fam n (k + 1)} {f} (h : ContractionHead kind A B f) (p : Pt (n + 1) A.tags)
    (hp : p ∈ A.carrier) (q : Pt (n + 1) A.tags) (hq : q ∈ A.carrier)
    (ht : p.1 ∘ Fin.succ = q.1 ∘ Fin.succ)
    (he : (f p).2 = (f q).2) :
    (f p).1 0 - (f q).1 0 = p.1 0 - q.1 0 := by
  cases h with
  | pseudo H =>
    have htags : p.2 = q.2 := (H.liftPoint_tags p).symm.trans
      ((congrArg (· ∘ Sum.inr) he).trans (H.liftPoint_tags q))
    let T := H.preparation (p.1 ∘ Fin.succ) p.2
    let U := H.preparation (q.1 ∘ Fin.succ) q.2
    have hTU : T = U := congrArg₂ H.preparation ht htags
    have hl := congrArg (fun t => decodeHistory O H.length (t ∘ Sum.inl)) he
    change decodeHistory O H.length (encodeHistory O H.length (T.label (p.1 0))) =
      decodeHistory O H.length (encodeHistory O H.length (U.label (q.1 0))) at hl
    rw [decode_encode_history, decode_encode_history, ← hTU] at hl
    change p.1 0 - T.offset (T.label (p.1 0)) - (q.1 0 - U.offset (U.label (q.1 0))) = _
    rw [← hTU, hl, sub_sub_sub_cancel_right]
  | proper H =>
    have recover (t : A.tags → RV0 O) : (t ∘ H.src) ∘ H.src.symm = t :=
      funext fun i => congrArg t (H.src.apply_symm_apply i)
    have hp₁ : Fin.cons (p.1 0) (p.1 ∘ Fin.succ) = p.1 := Fin.cons_self_tail _
    have hq₁ : Fin.cons (q.1 0) (p.1 ∘ Fin.succ) = q.1 := ht ▸ Fin.cons_self_tail q.1
    have hp' : ((fun _ : Fin 1 => p.1 0), p.2 ∘ H.src) ∈
        headFiber (numberedFamily A H.src) (p.1 ∘ Fin.succ) := by
      change (Fin.cons (p.1 0) (p.1 ∘ Fin.succ), (p.2 ∘ H.src) ∘ H.src.symm) ∈ A.carrier
      rwa [hp₁, recover]
    have hq' : ((fun _ : Fin 1 => q.1 0), q.2 ∘ H.src) ∈
        headFiber (numberedFamily A H.src) (p.1 ∘ Fin.succ) := by
      change (Fin.cons (q.1 0) (p.1 ∘ Fin.succ), (q.2 ∘ H.src) ∘ H.src.symm) ∈ A.carrier
      rwa [hq₁, recover]
    have hs := properUnary_sub (H.special (p.1 ∘ Fin.succ)) hp' hq' (by
      simp only [numberedMap, hp₁, hq₁, recover, he])
    simpa only [numberedMap, hp₁, hq₁, recover] using hs

theorem ContractionHead.image_contractHead {kind : SpecialKind} {A : Fam (n + 1) k}
    {B : Fam n (k + 1)} {f} (h : ContractionHead kind A B f) :
    InjOn f A.carrier ∧ contractHead f '' A.carrier = B.carrier := by
  refine ⟨?_, ?_⟩
  · cases h with
    | pseudo H => exact H.liftPoint_injective.injOn
    | proper H =>
      intro p hp q hq he
      have htail : p.1 ∘ Fin.succ = q.1 ∘ Fin.succ :=
        (H.keep p hp).1.symm.trans ((congrArg (fun z => z.1 ∘ Fin.succ) he).trans (H.keep q hq).1)
      have htag := congrArg Prod.snd he
      have hs := (ContractionHead.proper H).head_sub_eq p hp q hq htail htag
      have eh : p.1 0 = q.1 0 := sub_eq_zero.mp
        (hs.symm.trans (sub_eq_zero.mpr (congrArg (fun z => z.1 0) he)))
      have et : p.2 = q.2 := (H.keep p hp).2.symm.trans
        ((congrArg (· ∘ H.old) htag).trans (H.keep q hq).2)
      exact Prod.ext (by
        rw [← Fin.cons_self_tail p.1, ← Fin.cons_self_tail q.1]
        exact congrArg₂ Fin.cons eh htail) et
  · ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : f p ∈ f '' A.carrier := mem_image_of_mem f hp
      rw [h.lift_image] at hp'
      exact hp'.1
    · intro hz
      obtain ⟨x, hx⟩ := rv_surjective O (z.2 (B.select (Fin.last k)))
      have hq : (Fin.cons x z.1, z.2) ∈ f '' A.carrier := by
        rw [h.lift_image]
        simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_comp_succ] using And.intro hz hx
      obtain ⟨p, hp, he⟩ := hq
      exact ⟨p, hp, by simp only [contractHead, he, Fin.cons_comp_succ]⟩

/-- Apply the remaining heads to the contracted point, carrying the prepared head along. -/
@[expose] def consLift {I J T : Type} (f : Pt (n + 1) I → Pt (n + 1) J) (g : Pt n J → Pt n T)
    (p : Pt (n + 1) I) : Pt (n + 1) T :=
  let q := f p
  let z := g (contractHead f p)
  (Fin.cons (q.1 0) z.1, z.2)

/-- A run is indexed by its actual composite, in contraction order. -/
inductive ContractionRun (kind : SpecialKind) : {n k d : ℕ} → (A : Fam n k) → (B : Fam 0 d) →
    (Pt n A.tags → Pt n B.tags) → Prop
  | done {k : ℕ} (A : Fam 0 k) : ContractionRun kind A A id
  | next {n k d : ℕ} {A : Fam (n + 1) k} {B : Fam n (k + 1)} {C : Fam 0 d} {f g}
      (head : ContractionHead kind A B f) (tail : ContractionRun kind B C g) :
      ContractionRun kind A C (consLift f g)

/-- Forgetting the composite gives precisely the first paper's tagged run. Ordinary
`HeadContractionRun`s enter by `HeadContractionRun.toTagged`. -/
theorem pseudoRun_iff (A : Fam n k) (B : Fam 0 d) :
    (∃ f, ContractionRun .pseudo A B f) ↔ TaggedHeadContractionRun A B := by
  constructor
  · rintro ⟨f, h⟩
    induction h with
    | done A => exact .done A
    | next head _ ih =>
      cases head with
      | pseudo H => exact .next H ih
  · intro h
    induction h with
    | done A => exact ⟨id, .done A⟩
    | next H _ ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨consLift H.liftPoint g, .next (.pseudo H) hg⟩

theorem ContractionRun.terminal_image {kind : SpecialKind} {A : Fam n k} {B : Fam 0 d}
    {f} (h : ContractionRun kind A B f) :
    (fun p => (Fin.elim0, (f p).2)) '' A.carrier = B.carrier := by
  induction h with
  | done A =>
    have e : (fun p : Pt 0 A.tags => (Fin.elim0, p.2)) = id := by
      funext p
      exact Prod.ext (Subsingleton.elim _ _) rfl
    simp only [id_eq, e, image_id]
  | @next n k d A B C f g head tail ih =>
    change ((fun p => (Fin.elim0, (g p).2)) ∘ contractHead f) '' A.carrier = C.carrier
    rw [Set.image_comp, head.image_contractHead.2, ih]

theorem ContractionRun.oldTags {kind : SpecialKind} {A : Fam n k} {B : Fam 0 d}
    {f} (h : ContractionRun kind A B f) :
    ∃ old : A.tags → B.tags, ∀ p ∈ A.carrier, (f p).2 ∘ old = p.2 := by
  induction h with
  | done A => exact ⟨id, fun _ _ => rfl⟩
  | @next n k d A B C f g head tail ih =>
    obtain ⟨old, hold, _⟩ := head.oldTags
    obtain ⟨tailOld, htailOld⟩ := ih
    refine ⟨tailOld ∘ old, fun p hp => ?_⟩
    have hc : contractHead f p ∈ B.carrier := by
      rw [← head.image_contractHead.2]
      exact mem_image_of_mem _ hp
    change ((g (contractHead f p)).2 ∘ tailOld) ∘ old = p.2
    rw [htailOld _ hc]
    exact hold p hp

theorem ContractionRun.selected_count {kind : SpecialKind} {A : Fam n k} {B : Fam 0 d}
    {f} (h : ContractionRun kind A B f) : k + n = d := by
  induction h with
  | done => simp
  | next _ _ ih => omega

theorem ContractionRun.selected {kind : SpecialKind} {A : Fam n k} {B : Fam 0 d}
    {f} (h : ContractionRun kind A B f) {p : Pt n A.tags} (hp : p ∈ A.carrier) (i : Fin k) :
    (f p).2 (B.select (Fin.cast h.selected_count (Fin.castAdd n i))) = p.2 (A.select i) := by
  induction h with
  | done A => rfl
  | @next n k d A B C f g head tail ih =>
    have hc : contractHead f p ∈ B.carrier := by
      rw [← head.image_contractHead.2]
      exact mem_image_of_mem _ hp
    obtain ⟨old, hold, hselect⟩ := head.oldTags
    have hi : Fin.cast tail.selected_count (Fin.castAdd n i.castSucc) =
        Fin.cast (ContractionRun.next head tail).selected_count (Fin.castAdd (n + 1) i) := Fin.ext rfl
    change (g (contractHead f p)).2 (C.select _) = _
    rw [← hi, ih hc i.castSucc, hselect]
    exact congrFun (hold p hp) (A.select i)

theorem ContractionRun.lift_image {kind : SpecialKind} {A : Fam n k} {B : Fam 0 d}
    {f} (h : ContractionRun kind A B f) :
    f '' A.carrier = {q | (Fin.elim0, q.2) ∈ B.carrier ∧
      ∀ i : Fin n, rv O (q.1 i) = q.2 (B.select (Fin.cast h.selected_count (Fin.natAdd k i)))} := by
  induction h with
  | done A =>
    ext q
    have hq : (Fin.elim0, q.2) = q := Prod.ext (Subsingleton.elim _ _) rfl
    simp only [image_id, mem_ofPred_eq, hq]
    exact ⟨fun h => ⟨h, fun i => i.elim0⟩, And.left⟩
  | @next n k d A B C f g head tail ih =>
    have hzero : Fin.cast tail.selected_count (Fin.castAdd n (Fin.last k)) =
        Fin.cast (ContractionRun.next head tail).selected_count (Fin.natAdd k 0) := Fin.ext (by simp)
    have hsucc (i : Fin n) : Fin.cast tail.selected_count (Fin.natAdd (k + 1) i) =
        Fin.cast (ContractionRun.next head tail).selected_count (Fin.natAdd k i.succ) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hf : f p ∈ f '' A.carrier := mem_image_of_mem _ hp
      rw [head.lift_image] at hf
      have hg : g (contractHead f p) ∈ g '' B.carrier := mem_image_of_mem _ hf.1
      rw [ih] at hg
      refine ⟨hg.1, fun i => ?_⟩
      refine Fin.cases (motive := fun i => rv O ((consLift f g p).1 i) =
        (g (contractHead f p)).2 (C.select
          (Fin.cast (ContractionRun.next head tail).selected_count (Fin.natAdd k i)))) ?_ (fun j => ?_) i
      · change rv O ((f p).1 0) = (g (contractHead f p)).2 (C.select _)
        rw [← hzero]
        exact hf.2.trans (tail.selected (p := contractHead f p) hf.1 (Fin.last k)).symm
      · change rv O ((g (contractHead f p)).1 j) = (g (contractHead f p)).2 (C.select _)
        rw [← hsucc j]
        exact hg.2 j
    · intro hq
      have hg : (q.1 ∘ Fin.succ, q.2) ∈ g '' B.carrier := by
        rw [ih]
        refine ⟨hq.1, fun i => ?_⟩
        rw [hsucc i]
        exact hq.2 i.succ
      obtain ⟨b, hb, hg⟩ := hg
      have hl : rv O (q.1 0) = b.2 (B.select (Fin.last k)) := by
        have hlead := hq.2 0
        rw [← hzero, ← show (g b).2 = q.2 from congrArg Prod.snd hg, tail.selected hb] at hlead
        exact hlead
      have hf : (Fin.cons (q.1 0) b.1, b.2) ∈ f '' A.carrier := by
        rw [head.lift_image]
        simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_comp_succ] using And.intro hb hl
      obtain ⟨p, hp, hf⟩ := hf
      have hc : contractHead f p = b := by
        unfold contractHead
        rw [hf, Fin.cons_comp_succ]
      refine ⟨p, hp, ?_⟩
      unfold consLift
      rw [hc, hg, hf]
      exact Prod.ext (Fin.cons_self_tail q.1) rfl

theorem ContractionRun.injOn {kind : SpecialKind} {A : Fam n k} {B : Fam 0 d}
    {f} (h : ContractionRun kind A B f) : InjOn f A.carrier := by
  induction h with
  | done A => exact Function.injective_id.injOn
  | @next n k d A B C f g head tail ih =>
    intro p hp q hq he
    have hmaps : MapsTo (contractHead f) A.carrier B.carrier := by
      rw [← head.image_contractHead.2]
      exact mapsTo_image _ _
    have hs : g (contractHead f p) = g (contractHead f q) :=
      Prod.ext (congrArg (fun x : Pt (n + 1) C.tags => x.1 ∘ Fin.succ) he)
        (congrArg (fun x : Pt (n + 1) C.tags => x.2) he)
    have ht := ih (hmaps hp) (hmaps hq) hs
    apply head.image_contractHead.1 hp hq
    refine Prod.ext ?_ (congrArg (fun x : Pt n B.tags => x.2) ht)
    funext i
    refine Fin.cases (motive := fun i => (f p).1 i = (f q).1 i)
      (congrArg (fun x : Pt (n + 1) C.tags => x.1 0) he)
      (fun j => congrArg (fun x : Pt n B.tags => x.1 j) ht) i

/-- In arbitrary tag coordinates the initial projection selects distinct nonzero coordinates.
Its fiberwise finiteness is already a field of `RetainedFieldFamily`. -/
@[expose] def IsRVHeadStart (A : Fam n k) : Prop :=
  Function.Injective A.select ∧ ∀ p ∈ A.carrier, ∀ i, p.2 (A.select i) ≠ 0

/-- The terminal labels and their provenance in the specified order. -/
structure StandardContraction (kind : SpecialKind) (A : Fam n k) (σ : Equiv.Perm (Fin n)) where
  headStart : IsRVHeadStart A
  properDomain : kind = .proper → IsProperInvariant O A.carrier
  terminal : Fam 0 (k + n)
  lift : Pt n A.tags → Pt n terminal.tags
  run : ContractionRun kind (A.permuteVF σ) terminal lift
  arity : ℕ
  tags : Fin arity ≃ terminal.tags

/-- Retain the endpoint and enumeration of a tagged output (or an ordinary
`StandardHeadOutput` via `TaggedStandardHeadOutput.ofStandard`). -/
@[expose] def ofTaggedOutput {A : Fam n k} {σ} (D : TaggedStandardHeadOutput A σ)
    (h : IsRVHeadStart A) : StandardContraction .pseudo A σ where
  headStart := h
  properDomain := by intro h; cases h
  terminal := D.terminal
  lift := ((pseudoRun_iff _ _).2 D.run).choose
  run := ((pseudoRun_iff _ _).2 D.run).choose_spec
  arity := D.arity
  tags := D.tags

/-- The ordinary, tag-independent output is a special case of the tagged construction. -/
@[expose] def ofStandardOutput {A : Fam n k} {σ} (D : StandardHeadOutput A σ)
    (h : IsRVHeadStart A) : StandardContraction .pseudo A σ :=
  ofTaggedOutput (TaggedStandardHeadOutput.ofStandard D) h

namespace StandardContraction

variable {kind : SpecialKind} {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S n k}
  {σ : Equiv.Perm (Fin n)} (C : StandardContraction kind A σ)

/-- The induced map to all terminal RV data, in the original input coordinates. -/
@[expose] def contract (p : Pt n A.tags) : Fin C.arity → RV0 O :=
  (C.lift (p.1 ∘ σ, p.2)).2 ∘ C.tags

/-- Index the selected labels by original VF coordinate, followed by the head start.
This undoes the permutation also on the lifted VF coordinates. -/
@[expose] def labelIndex : Fin (n + k) → Fin C.arity :=
  C.terminal.terminalSelect C.tags ∘
    Fin.addCases (fun i => Fin.natAdd k (σ.symm i)) (Fin.castAdd n)

private theorem labelOrder_surjective (σ : Equiv.Perm (Fin n)) :
    Function.Surjective (Fin.addCases (fun i => Fin.natAdd k (σ.symm i)) (Fin.castAdd n) :
      Fin (n + k) → Fin (k + n)) := by
  let r : Fin (n + k) → Fin (k + n) :=
    Fin.addCases (fun i => Fin.natAdd k (σ.symm i)) (Fin.castAdd n)
  intro i
  change ∃ j, r j = i
  refine Fin.addCases (motive := fun i => ∃ j, r j = i) (fun j => ?_) (fun j => ?_) i
  · exact ⟨Fin.natAdd n j, Fin.addCases_right j⟩
  · exact ⟨Fin.castAdd k (σ j), by simp [r]⟩

/-- The terminal object of RV[≤ n + k], including the lower-degree zero patterns. -/
@[expose] def terminalObject : RVLeObject M₀ S (n + k) where
  arity := C.arity
  carrier := C.terminal.terminalLabels C.tags
  definable := C.terminal.terminalLabels_definable C.tags
  label x := x.val ∘ C.labelIndex
  graph := rvGraph_comp_coords (fun x : C.terminal.terminalLabels C.tags => x.val)
    (definable_identity_label M₀ S (C.terminal.terminalLabels_definable C.tags)) C.labelIndex
  finiteFibers y := by
    let r : Fin (n + k) → Fin (k + n) :=
      Fin.addCases (fun i => Fin.natAdd k (σ.symm i)) (Fin.castAdd n)
    let s := Function.surjInv (labelOrder_surjective (k := k) σ)
    apply ((C.terminal.terminalLabels_finite C.tags (y ∘ s)).preimage
      (f := fun x : C.terminal.terminalLabels C.tags => x.val) Subtype.val_injective.injOn).subset
    intro x hx
    refine ⟨x.property, ?_⟩
    have he : (x.val ∘ C.terminal.terminalSelect C.tags) ∘ r = y := hx
    funext i
    have hi : x.val (C.terminal.terminalSelect C.tags (r (s i))) = y (s i) :=
      congrFun he (s i)
    rw [show r (s i) = i from Function.rightInverse_surjInv (labelOrder_surjective (k := k) σ) i] at hi
    exact hi

private theorem permute_mem {p : Pt n A.tags} (hp : p ∈ A.carrier) :
    (p.1 ∘ σ, p.2) ∈ (A.permuteVF σ).carrier := by
  change ((p.1 ∘ σ) ∘ σ.symm, p.2) ∈ A.carrier
  rw [show (p.1 ∘ σ) ∘ σ.symm = p.1 from funext fun i => congrArg p.1 (σ.apply_symm_apply i)]
  exact hp

theorem contract_image : C.contract '' A.carrier = C.terminalObject.carrier := by
  ext t
  change t ∈ C.contract '' A.carrier ↔ (Fin.elim0, t ∘ C.tags.symm) ∈ C.terminal.carrier
  rw [← C.run.terminal_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.1 ∘ σ, p.2), permute_mem hp, Prod.ext rfl ?_⟩
    funext i
    exact congrArg (C.lift (p.1 ∘ σ, p.2)).2 (C.tags.apply_symm_apply i).symm
  · rintro ⟨p, hp, he⟩
    refine ⟨(p.1 ∘ σ.symm, p.2), hp, ?_⟩
    have ep : ((p.1 ∘ σ.symm) ∘ σ, p.2) = p :=
      Prod.ext (funext fun i => congrArg p.1 (σ.symm_apply_apply i)) rfl
    apply (congrArg (fun z : Pt n (A.permuteVF σ).tags => (C.lift z).2 ∘ C.tags) ep).trans
    funext i
    exact (congrFun (congrArg Prod.snd he) (C.tags i)).trans (congrArg t (C.tags.symm_apply_apply i))

/-- Old tags, including the graph coordinate of a form, survive every step. -/
theorem exists_oldTags : ∃ old : A.tags → Fin C.arity,
    ∀ p ∈ A.carrier, C.contract p ∘ old = p.2 := by
  obtain ⟨old, hold⟩ := C.run.oldTags
  refine ⟨C.tags.symm ∘ old, fun p hp => ?_⟩
  funext i
  exact (congrArg (C.lift (p.1 ∘ σ, p.2)).2 (C.tags.apply_symm_apply (old i))).trans
    (congrFun (hold _ (permute_mem hp)) i)

end StandardContraction

/-- Existence in every order, by unary preparation (Remark 4.12) and compactness. -/
theorem exists_pseudoContraction (H : HeadPreparationHypotheses (L := L) O hO.out P S)
    {A : Set (Pt n (Fin m))} (hA : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ A})
    (_ : IsInvariantMixed O A) (h : HeadStart A k) (σ : Equiv.Perm (Fin n)) :
    Nonempty (StandardContraction .pseudo (h.family hA) σ) := by
  obtain ⟨D⟩ := tagged_standard_head_output_exists H (h.family hA) σ
  exact ⟨ofTaggedOutput D ⟨Fin.castLE_injective h.le, h.nonzero⟩⟩

end IntegrationTCVF.Section5
