module

public import TCVFSection4.PaperSpecialChain
public import TCVFSection4.ProperPreparation
public import TCVFSection4.DiamondCategories
public import TCVFSection4.PaperCovarianceUniform
public import TCVFSection4.LiftJacobian

/-!
# Remark 4.9 and Lemma 4.31
Scaling two tagged open unit discs by different values obstructs simultaneous proper preparation
when each side uses one radius across both tags.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" r "]" => ((Fin 1 → K) × (Fin r → RV0 O))

attribute [local instance] Preorder.topology

local notation "live[" r "]" => (fun x : Pt[r + 1] =>
  @ite (Finset (Fin 1)) (Prod.snd x (Fin.natAdd r 0) = rv O 2)
    (Classical.propDecidable _) ∅ Finset.univ)

/-- Remark 4.9 and Definition 4.8 with a single preparation radius. One base point prepares the
whole set, and the subsequent proper chain starts with only the unmoved coordinates live. -/
@[expose]
def IsSingleRadiusProperSpecial {S : SortedSubstructure M₀} {r q : ℕ}
    (A : Set Pt[r]) (T : Pt[r] → Pt[q]) : Prop :=
  IsProperInvariant O A ∧ ∃ b ∈ S.carrier .vf, b ≠ 0 ∧
    (∀ t, IsInvariant O (fun _ : Fin 1 => O.valuation b) (vfFiber A t)) ∧
    ∃ (ℓ : ℕ) (g : Pt[r + 1] → Pt[q]) (J : Pt[q] → Finset (Fin 1)),
      IsLiftedSpecialChain S .proper ℓ (boundedPreparation O b '' A) live[r] g J ∧
      T = g ∘ boundedPreparation O b

private theorem chain_keeps_tags {S : SortedSubstructure M₀} {r q ℓ : ℕ}
    {A : Set Pt[r]} {g : Pt[r] → Pt[q]} {J J'}
    (h : IsLiftedSpecialChain S .proper ℓ A J g J') :
    ∃ e : Fin r → Fin q, ∀ x, ∀ i, (g x).2 (e i) = x.2 i := by
  induction h with
  | nil => exact ⟨id, fun _ _ => rfl⟩
  | cons _ T _ _ _ _ _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨fun i => Fin.natAdd 1 (Fin.castSucc (e i)), fun x i => by
      simpa only [Function.comp_apply, IntegrationTCVF.Section4.regularize, Fin.append_right,
        Centripetal.lift, Fin.snoc_castSucc] using he x i⟩

private theorem label_at_zero {S : SortedSubstructure M₀} {r q ℓ : ℕ} {A : Set Pt[r]}
    {b : K} (hb : b ≠ 0) {g : Pt[r + 1] → Pt[q]} {J}
    (hg : IsLiftedSpecialChain S .proper ℓ (boundedPreparation O b '' A) live[r] g J)
    {x : Pt[r]} (hx : x ∈ A) (hz : (0, x.2) ∈ A) :
    polydiscRVMap O (g (boundedPreparation O b x)) =
      polydiscRVMap O (g (boundedPreparation O b (0, x.2))) ↔
      O.valuation (x.1 0) < O.valuation b := by
  have hzero : O.valuation (0 : K) < O.valuation b := by
    rw [map_zero]
    exact zero_lt_iff.mpr ((map_ne_zero _).mpr hb)
  have hzero' := (map_zero O.valuation) ▸ hzero
  constructor
  · intro h
    obtain ⟨e, he⟩ := chain_keeps_tags hg
    have ht := congrArg (fun p => p.2 (e (Fin.natAdd r 0))) h
    simp only [polydiscRVMap, he, boundedPreparation, Fin.append_right, Pi.zero_apply,
      ite_eq_left hzero] at ht
    by_contra hn
    rw [ite_eq_right hn] at ht
    exact IntegrationTCVF.Section4.rv_two_ne_rv_one O ht.symm
  · intro h
    have hall (i : Fin 1) : O.valuation (x.1 i) < O.valuation b := by
      simpa only [Fin.fin_one_eq_zero i] using h
    have hrv (i : Fin 1) : rv O (x.1 i + b) = rv O b :=
      (rv_eq_rv_iff_valuation O hb).mpr (by simpa only [add_sub_cancel_right] using hall i)
    have hJ : live[r] (boundedPreparation O b x) = live[r] (boundedPreparation O b (0, x.2)) := by
      simp [boundedPreparation, hall, hzero']
    have hu : unliftPoint (live[r] (boundedPreparation O b x)) (boundedPreparation O b x) =
        unliftPoint (live[r] (boundedPreparation O b (0, x.2))) (boundedPreparation O b (0, x.2)) :=
      by simp [unliftPoint, boundedPreparation, hall, hzero', hrv]
    obtain ⟨hj, hp⟩ := IntegrationTCVF.Section4.IsLiftedSpecialChain.unliftPoint_eq hg
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hz) hJ hu
    rw [← hj] at hp
    exact IntegrationTCVF.Section4.polydiscRVMap_eq_of_unliftPoint hp

private def taggedDiscs (c d : K) (ρ : (Fin 1 → RV0 O) → O.ValueGroup) : Set Pt[1] :=
  {x | O.valuation (x.1 0) < ρ x.2 ∧ (x.2 0 = rv O c ∨ x.2 0 = rv O d)}

open Classical in
private def slope (c d : K) (t : Fin 1 → RV0 O) : K :=
  if t 0 = rv O c then c else d

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem disc_invariant {ρ δ : O.ValueGroup} (hδ : δ ≠ 0)
    (hle : δ ≤ ρ) (p : Prop) :
    IsInvariant O (fun _ : Fin 1 => δ) {a | O.valuation (a 0) < ρ ∧ p} := by
  refine (IntegrationTCVF.Section4.isInvariant_const_iff hδ).mpr fun a ha w hw => ⟨?_, ha.2⟩
  have hh := O.valuation.map_add_lt ((mem_openPolydisc.mp hw 0).trans_le hle) ha.1
  simpa only [sub_add_cancel] using hh

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem tagged_proper {c d : K} {ρ : (Fin 1 → RV0 O) → O.ValueGroup}
    (hc : O.valuation c ≠ 0) (hd : O.valuation d ≠ 0)
    (hc' : O.valuation c ≤ 1) (hd' : O.valuation d ≤ 1)
    {δ : O.ValueGroup} (hδ : δ ≠ 0) (hρ : ∀ t, δ ≤ ρ t) (hρ' : ∀ t, ρ t ≤ 1) :
    IsProperInvariant O (taggedDiscs c d ρ) := by
  have hm : 0 < min (O.valuation c) (O.valuation d) :=
    lt_min (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hd)
  refine ⟨(isBoundedVF_iff _).mpr ⟨1, one_ne_zero, ?_⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨_, hm.ne', ?_⟩, δ, hδ,
    fun t => disc_invariant hδ (hρ t) (t 0 = rv O c ∨ t 0 = rv O d)⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    rw [Fin.fin_one_eq_zero i]
    exact hx.1.le.trans (hρ' _)
  · rintro _ ⟨x, hx, rfl⟩ j
    rw [Fin.fin_one_eq_zero j]
    have hi := (one_le_inv₀ hm).mpr ((min_le_left _ _).trans hc')
    rcases hx.2 with h | h
    · rw [h, unsignedValue_rv]
      exact ⟨min_le_left _ _, hc'.trans hi⟩
    · rw [h, unsignedValue_rv]
      exact ⟨min_le_right _ _, hd'.trans hi⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem preparation_radius_le {c d b a : K} {ρ : (Fin 1 → RV0 O) → O.ValueGroup}
    {t : Fin 1 → RV0 O} (hb : b ≠ 0) (ha : O.valuation a = ρ t) (hp : 0 < ρ t)
    (ht : t 0 = rv O c ∨ t 0 = rv O d)
    (hi : IsInvariant O (fun _ : Fin 1 => O.valuation b) (vfFiber (taggedDiscs c d ρ) t)) :
    O.valuation b ≤ ρ t := by
  by_contra! h
  have hz : (0 : Fin 1 → K) ∈ vfFiber (taggedDiscs c d ρ) t := ⟨by simpa using hp, ht⟩
  have hw : (fun _ : Fin 1 => a) ∈ openPolydisc O 0 (O.valuation b) := by
    exact mem_openPolydisc.mpr fun i => by simpa [ha] using h
  have := (IntegrationTCVF.Section4.isInvariant_const_iff ((map_ne_zero _).mpr hb)).mp hi 0 hz hw
  exact (lt_irrefl (ρ t)) (ha ▸ this.1)

/-- Lemma 4.31 with the single-radius reading of Remark 4.9 fails for two tagged copies of the
open unit disc scaled by nonzero base elements of distinct values below one. The scaling is a
definable, relatively unary, continuous proper covariant bijection. -/
theorem remark_4_9_single_radius_counterexample {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {c₁ c₂ : K} (hc₁ : c₁ ∈ S.carrier .vf) (hc₂ : c₂ ∈ S.carrier .vf)
    (hn₁ : c₁ ≠ 0) (hn₂ : c₂ ≠ 0)
    (hl₁ : O.valuation c₁ < 1) (hl₂ : O.valuation c₂ < 1)
    (hne : O.valuation c₁ ≠ O.valuation c₂) :
    ∃ (A B : Set Pt[1]) (f : Pt[1] → Pt[1]),
      IsProperInvariant O A ∧ IsProperInvariant O B ∧
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) ∧
      MixedPred (J := L) S (fun v t => (v, t) ∈ B) ∧
      BijOn f A B ∧ RelativelyUnaryOn 0 A f ∧
      (∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t)) ∧ IsProperCovariantOver S A f ∧
      ¬ ∃ (qA qB : ℕ) (TA : Pt[1] → Pt[qA]) (TB : Pt[1] → Pt[qB]),
        IsSingleRadiusProperSpecial (S := S) A TA ∧ IsSingleRadiusProperSpecial (S := S) B TB ∧
        ∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O (TA x) = polydiscRVMap O (TA y) ↔
          polydiscRVMap O (TB (f x)) = polydiscRVMap O (TB (f y)) := by
  classical
  let k := slope (O := O) c₁ c₂
  let A := taggedDiscs (O := O) c₁ c₂ (fun _ => 1)
  let B := taggedDiscs c₁ c₂ (fun t => O.valuation (k t))
  let f : Pt[1] → Pt[1] := fun x => (fun i => k x.2 * x.1 i, x.2)
  have hv₁ := (map_ne_zero O.valuation).mpr hn₁
  have hv₂ := (map_ne_zero O.valuation).mpr hn₂
  have hk (t) : k t ≠ 0 := by dsimp [k, slope]; split <;> assumption
  have hkval (t) : 0 < O.valuation (k t) := zero_lt_iff.mpr ((map_ne_zero _).mpr (hk t))
  have hmin : 0 < min (O.valuation c₁) (O.valuation c₂) :=
    lt_min (zero_lt_iff.mpr hv₁) (zero_lt_iff.mpr hv₂)
  have hA : IsProperInvariant O A :=
    tagged_proper hv₁ hv₂ hl₁.le hl₂.le one_ne_zero (fun _ => le_rfl) (fun _ => le_rfl)
  have hB : IsProperInvariant O B := tagged_proper hv₁ hv₂ hl₁.le hl₂.le hmin.ne'
    (fun t => by dsimp [k, slope]; split; exact min_le_left _ _; exact min_le_right _ _)
    (fun t => by dsimp [k, slope]; split; exact hl₁.le; exact hl₂.le)
  have hscale (t : Fin 1 → RV0 O) (a : K) :
      O.valuation (k t * a) < O.valuation (k t) ↔ O.valuation a < 1 := by
    simpa only [map_mul, mul_one] using
      (mul_lt_mul_iff_right₀ (hkval t) (b := O.valuation a) (c := 1))
  have hmem (x) : f x ∈ B ↔ x ∈ A := and_congr (hscale x.2 (x.1 0)) Iff.rfl
  have himage : f '' A = B := by
    refine Subset.antisymm (fun y ⟨x, hx, he⟩ => he ▸ (hmem x).mpr hx) ?_
    intro y hy
    let x : Pt[1] := (fun i => y.1 i / k y.2, y.2)
    have he : f x = y := Prod.ext (funext fun i => by simp [f, x, mul_div_cancel₀, hk]) rfl
    exact ⟨x, (hmem x).mp (he.symm ▸ hy), he⟩
  have hinj : Function.Injective f := by
    rintro ⟨a, t⟩ ⟨b, s⟩ he
    have hs : t = s := congrArg Prod.snd he
    subst s
    exact Prod.ext (funext fun i => mul_left_cancel₀ (hk t)
      (congrArg (fun z => z.1 i) he)) rfl
  have h1 : (1 : K) ∈ S.carrier .vf := hF.one ▸
    Term.realize_mem (S := vfReductOfSortedSubstructure O hO.out P S) F.one _ (fun i => i.elim)
  have htag {I R : Type} (j : R) {c : K} (hc : c ∈ S.carrier .vf) :
      MixedPred (J := L) S (fun (_ : I → K) (t : R → RV0 O) => t j = rv O c) :=
    IntegrationTCVF.Section4.mixedPred_rv_eq_param j _
      (canonicalStructure_rvMap (L := L) O hO.out P c ▸ S.rvMap_mem hc)
  have hs : MixedPred (J := L) S (I := Fin 1) (R := Fin 1) (fun v _ => O.valuation (v 0) < 1) :=
    (IntegrationTCVF.Section4.mixedPredS_val_le hF (singleton_subset_iff.mpr h1)
      (.var (.inl ⟨1, rfl⟩)) (.var (.inr 0)) ![0]).not.congr fun _ _ => by
        simp [not_le]
  have hAd : MixedPred (J := L) S (fun v t => (v, t) ∈ A) :=
    hs.and ((htag 0 hc₁).or (htag 0 hc₂))
  have hm₁ := IntegrationTCVF.Section4.mixedPred_eq_const_mul hF c₁ hc₁
    (I := Fin 1 ⊕ Fin 1) (R := Fin 1 ⊕ Fin 1) (.inr 0) (.inl 0)
  have hm₂ := IntegrationTCVF.Section4.mixedPred_eq_const_mul hF c₂ hc₂
    (I := Fin 1 ⊕ Fin 1) (R := Fin 1 ⊕ Fin 1) (.inr 0) (.inl 0)
  have ht := htag (I := Fin 1 ⊕ Fin 1) (R := Fin 1 ⊕ Fin 1) (.inl 0) hc₁
  have hg : MixedPred (J := L) S (GraphOn A f) := by
    refine ((hAd.comap Sum.inl Sum.inl).and ((MixedPred.eq_rv (.inl 0) (.inr 0)).and
      ((ht.and hm₁).or (ht.not.and hm₂)))).congr fun v t => ?_
    refine and_congr_right fun _ => ?_
    by_cases h : t (.inl 0) = rv O c₁ <;>
      simp [f, k, slope, h, Prod.ext_iff, funext_iff, Fin.forall_fin_one, eq_comm, and_comm]
  have : OrderTopology K := ⟨rfl⟩
  refine ⟨A, B, f, hA, hB, hAd, himage ▸ IntegrationTCVF.Section4.mixedPred_image hg,
    ⟨fun x hx => (hmem x).mpr hx, hinj.injOn, ?_⟩,
    fun x hx j hj => (hj (Fin.fin_one_eq_zero j)).elim,
    fun s _ => (show Continuous (fun a : Fin 1 → K => fun i => k s * a i) from
      continuous_pi fun i => continuous_const.mul (continuous_apply i)).continuousOn,
    ?_, ?_⟩
  · intro y hy
    rw [← himage] at hy
    exact hy
  · refine ⟨hg, hA.bounded, himage.symm ▸ hB.bounded, hA.doublyBounded,
      himage.symm ▸ hB.doublyBounded, fun u hu => ?_⟩
    let t := leftPart u
    have he : t = rightPart u := by obtain ⟨_, _, he⟩ := hu; exact he
    have hdom : fiberDom A f t (rightPart u) = vfFiber A t := by
      ext a
      simp [fiberDom, vfFiber, f, ← he]
    have hran : fiberRan A f t (rightPart u) = vfFiber B t := by
      ext a
      rw [fiberRan, hdom]
      exact ⟨fun ⟨x, hx, h⟩ => (h : (f (x, t)).1 = a) ▸ (hmem (x, t)).mpr hx,
        fun ha => by
          obtain ⟨⟨x, s⟩, hx, h⟩ := himage.symm ▸ (ha : (a, t) ∈ B)
          have hs : s = t := congrArg Prod.snd h
          subst s
          exact ⟨x, hx, congrArg Prod.fst h⟩⟩
    have hbase : k t ∈ S.carrier .vf := by dsimp [k, slope]; split <;> assumption
    have hdef {a : K} (ha : a ∈ S.carrier .vf) :=
      IntegrationTCVF.Section4.ValueDefinableOver.mono
        (IntegrationTCVF.Section4.valueDefinableOver_valuation ha)
        (IntegrationTCVF.Section4.carrier_subset_rvTupleBase u)
    refine ⟨fun _ => 1, fun _ => O.valuation (k t), fun _ => by simpa using hdef h1,
      fun _ => hdef hbase, fun _ => one_ne_zero, fun _ => (hkval t).ne', ?_, ?_, ?_⟩
    · intro a _ w _ haw i
      have hi := (IntegrationTCVF.Section4.sameClass_iff one_ne_zero).mp (haw i)
      exact Or.inl (by simpa [fiberMap, f, ← mul_sub] using (hscale t (a i - w i)).mpr hi)
    · rw [hdom]
      exact disc_invariant (O := O) one_ne_zero le_rfl (t 0 = rv O c₁ ∨ t 0 = rv O c₂)
    · rw [hran]
      exact disc_invariant (hkval t).ne' le_rfl (t 0 = rv O c₁ ∨ t 0 = rv O c₂)
  · rintro ⟨qA, qB, TA, TB, ⟨_, a, _, ha, hia, _, gA, _, hga, rfl⟩,
      ⟨_, b, _, hb, hib, _, gB, _, hgb, rfl⟩, hmatch⟩
    have eq_radius (t : Fin 1 → RV0 O) (ht : t 0 = rv O c₁ ∨ t 0 = rv O c₂) :
        O.valuation (k t) * O.valuation a = O.valuation b := by
      have hza : (0, t) ∈ A := ⟨by simp, ht⟩
      have hzb : (0, t) ∈ B := ⟨by simpa using hkval t, ht⟩
      have hal := preparation_radius_le ha (map_one O.valuation) zero_lt_one ht (hia t)
      have hbl := preparation_radius_le hb rfl (hkval t) ht (hib t)
      have test (z : K) (hz : O.valuation z < 1) :
          O.valuation z < O.valuation a ↔ O.valuation (k t * z) < O.valuation b := by
        let x : Pt[1] := (fun _ => z, t)
        have hx : x ∈ A := ⟨hz, ht⟩
        have hfz : f (0, t) = (0, t) := Prod.ext (funext fun _ => mul_zero _) rfl
        have hm := hmatch x hx (0, t) hza
        simp only [Function.comp_apply, hfz] at hm
        exact (label_at_zero ha hga hx hza).symm.trans
          (hm.trans (label_at_zero hb hgb ((hmem x).mpr hx) hzb))
      apply le_antisymm
      · by_contra! h
        let z := b / k t
        have he : O.valuation (k t * z) = O.valuation b := by simp [z, mul_div_cancel₀, hk]
        have hz : O.valuation z < O.valuation a := by
          rw [← he, map_mul, mul_lt_mul_iff_right₀ (hkval t)] at h
          exact h
        exact (lt_irrefl _) (he ▸ (test z (hz.trans_le hal)).mp hz)
      · by_contra! h
        rw [← map_mul] at h
        exact (lt_irrefl _) ((test a ((hscale t a).mp (h.trans_le hbl))).mpr h)
    have he : rv O c₂ ≠ rv O c₁ := fun h =>
      hne (by simpa only [unsignedValue_rv] using congrArg (unsignedValue O) h.symm)
    apply hne (mul_right_cancel₀ ((map_ne_zero O.valuation).mpr ha) ?_)
    have e₁ := eq_radius (fun _ => rv O c₁) (Or.inl rfl)
    have e₂ := eq_radius (fun _ => rv O c₂) (Or.inr rfl)
    simpa [k, slope, he] using e₁.trans e₂.symm

end IntegrationTCVF.Section4
