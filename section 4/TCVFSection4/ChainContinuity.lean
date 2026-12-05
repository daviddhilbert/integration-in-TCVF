module

public import TCVFSection4.ContinuousSpecial
public import TCVFSection4.CovariantRestriction
public import TCVFSection4.SpecialRestriction
public import TCVFSection4.CentripetalImage

/-!
# Continuity of the components

Proposition 4.13: continuous focus maps make the components continuous. On a `VF`-fiber of a
proper invariant, doubly bounded set (no coordinate is `0`, so `rv` is locally constant):

* the lift of a centripetal transformation with a continuous focus has a continuous `VF`-part and
  a locally constant `RV`-part: the locus is read through `rv`, and the second clause of (CT) is
  membership in an open disc of locally constant radius, which is clopen
  (`Centripetal.continuousOn_lift_fiber`);
* the same holds along a special covariant bijection with continuous foci
  (`IsContSpecialCovariant.continuousOn_fiber`), and for the preparation of Remark 4.9, a
  translation on clopen pieces (`continuousOn_boundedPreparation_fiber`,
  `continuousOn_fiber_prepared`).

Corollary 2.37 for maps with a definable graph on a definable set
(`exists_homeomorph_fiber_of_graphOn`): a continuous injective `VF`-fiber with closed bounded
domain is a homeomorphism onto its range.
-/

public section

noncomputable section

/-!
## Images along proper special covariant bijections

* Remark 4.10 along a chain: the image of a proper invariant, doubly bounded set under a proper
  special covariant bijection is proper invariant and doubly bounded
  (`IsSpecialCovariant.isProperInvariant_image`).
* The coordinates of the image of a lift are bounded below by `δ · γ`, if those of `A` are by `δ`
  and `γ` is the aperture (`Centripetal.le_valuation_lift`).
* The invariance radius of the images of subsets (`Centripetal.isInvariant_lift_image_restrict`,
  `isInvariant_regularize_image`): for a subset `B ⊆ A` on which the restricted transformation is
  valid, the image `T.lift '' B` is `ρ`-invariant for an explicit `ρ` that does not depend on `B`
  (the quantitative form of Remark 4.10, `Centripetal.lift_mem_image_of_close`).
* Restricted validity (`Centripetal.Valid.restrictLocus_of_isInvariant`): if the radii of `T` are
  at most `ρ` and `ρ` is at most the values of the coordinates of `A`, the transformation
  restricted to any `ρ`-invariant subset `B ⊆ A` is valid on `B`.
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Remark 4.10 along a chain**: the image of a proper invariant, doubly bounded set under a
proper special covariant bijection is proper invariant and doubly bounded. -/
theorem IsSpecialCovariant.isProperInvariant_image {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {n r r' : ℕ}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariant S .proper A f) (hA : IsProperInvariant O A)
    (hAdb : IsDoublyBoundedVF O (Prod.fst '' A)) :
    IsProperInvariant O (f '' A) ∧ IsDoublyBoundedVF O (Prod.fst '' (f '' A)) := by
  induction h using IsSpecialCovariant.inductionOn with
  | id A _ => simpa only [image_id] using And.intro hA hAdb
  | regularize A _ =>
    refine ⟨IsProperInvariant.regularize hA hAdb, ?_⟩
    rw [image_image]
    exact hAdb
  | centripetal A T hT hdef _ => exact Centripetal.isProperInvariant_lift_image I hT hdef
  | comp hf hg ihf ihg =>
    rw [image_comp]
    obtain ⟨hfi, hfdb⟩ := ihf hA hAdb
    exact ihg hfi hfdb
  | congr hf he ih =>
    rw [← he.image_eq]
    exact ih hA hAdb

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The coordinates of the image of a lift are bounded below by `δ · γ`. -/
theorem Centripetal.le_valuation_lift {n r : ℕ} {T : Centripetal O n r}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (hT : T.Valid .proper A)
    {δ : O.ValueGroup} (hδ0 : δ ≠ 0) (hδ : ∀ y ∈ A, ∀ i, δ ≤ O.valuation (y.1 i)) :
    ∀ y ∈ A, ∀ i, δ * T.aperture ≤ O.valuation ((T.lift y).1 i) := by
  classical
  intro y hy i
  have hδγ : δ * T.aperture ≤ δ := mul_le_of_le_one_right' hT.aperture_le
  by_cases hi : i = T.coord
  · subst hi
    have hγp : δ * T.aperture ≤ T.collapseRadius y :=
      mul_le_mul_of_nonneg_right (hδ y hy _) zero_le
    have hγ0 := hT.kind_spec.1
    have hγp0 : T.collapseRadius y ≠ 0 :=
      ((mul_pos (zero_lt_iff.mpr hδ0) (zero_lt_iff.mpr hγ0)).trans_le hγp).ne'
    simp only [Centripetal.lift, Function.update_self]
    split_ifs with hc hl
    · have hfoc : O.valuation (T.focus y) = O.valuation (y.1 T.coord) := by
        rw [← unsignedValue_rv, hT.focus_rv y hy hc.1, unsignedValue_rv]
      have hcv : O.valuation T.liftPoint = T.aperture := by
        rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value]
      have heq : y.1 T.coord - T.focus y * (1 - T.liftPoint) =
          (y.1 T.coord - T.focus y) + T.focus y * T.liftPoint := by ring
      rw [heq, Valuation.map_add_eq_of_lt_right, map_mul, hfoc, hcv]
      · exact hγp
      · rw [map_mul, hfoc, hcv]
        exact (sameClass_iff hγp0).mp hc.2
    · have hnc : ¬ SameClass O (T.collapseRadius y) (y.1 T.coord) (T.focus y) :=
        fun h => hc ⟨hl, h⟩
      rw [sameClass_iff hγp0, not_lt] at hnc
      exact hγp.trans hnc
    · simpa using hδγ.trans (hδ y hy T.coord)
  · simp only [Centripetal.lift, Function.update_of_ne hi]
    exact hδγ.trans (hδ y hy i)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **The invariance radius of the image of a subset** under a lift, when the restricted
transformation is valid on it. -/
theorem Centripetal.isInvariant_lift_image_restrict [CharZero K] {n r : ℕ}
    {T : Centripetal O n r} {A B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {ε δ γB : O.ValueGroup}
    (hεb : ∀ u ∈ T.locus, ε ≤ T.radiusOther u ∧ ε ≤ T.radiusFocus u)
    (hδb : ∀ y ∈ A, ∀ i, δ ≤ O.valuation (y.1 i)) (hBA : B ⊆ A)
    (hB : (T.restrictLocus B).Valid .proper B)
    (hinvB : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => γB) (vfFiber B t))
    {ρ : O.ValueGroup} (hρ0 : ρ ≠ 0) (hργ : ρ ≤ γB) (hρδ : ρ ≤ δ) (hρε : ρ ≤ ε)
    (hρc : ρ ≤ δ * T.aperture) :
    ∀ t, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber (T.lift '' B) t) := by
  rw [← (Centripetal.restrictLocus_lift_eqOn (T := T) (C := B)).image_eq]
  intro t
  refine (isInvariant_const_iff hρ0).mpr ?_
  rintro a ⟨y, hy, hya⟩ b hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hya
  exact IntegrationTCVF.Section4.Centripetal.lift_mem_image_of_close hB (fun u hu => hεb u hu.1)
    (fun y hy => hδb y (hBA hy)) hinvB hρ0 hργ hρδ hρε hρc hy hb

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The invariance radius of the image of a set under the regularization. -/
theorem isInvariant_regularize_image {n r : ℕ} {B : Set ((Fin n → K) × (Fin r → RV0 O))}
    {γB δ ρ : O.ValueGroup} (hγB : γB ≠ 0)
    (hinvB : ∀ t, IsInvariant O (fun _ : Fin n => γB) (vfFiber B t))
    (hδb : ∀ y ∈ B, ∀ i, δ ≤ O.valuation (y.1 i)) (hρ0 : ρ ≠ 0) (hργ : ρ ≤ γB)
    (hρδ : ρ ≤ δ) :
    ∀ t, IsInvariant O (fun _ : Fin n => ρ) (vfFiber (regularize O '' B) t) := by
  intro u
  refine (isInvariant_const_iff hρ0).mpr ?_
  rintro a ⟨⟨a₀, t⟩, ha, hreg⟩ b hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hreg
  have hbB : (b, t) ∈ B := (isInvariant_const_iff hγB).mp (hinvB t) a₀ ha
    (openPolydisc_mono a₀ hργ hb)
  have hrv : rv O ∘ b = rv O ∘ a₀ := funext fun i =>
    IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt
      ((hb i).trans_le (hρδ.trans (hδb (a₀, t) ha i)))
  exact ⟨(b, t), hbB, Prod.ext rfl (congrArg (fun v => Fin.append v t) hrv)⟩

omit [IsStrictOrderedRing K] hO in
/-- **Restricted validity**: if the radii of `T` are at most `ρ` and `ρ` is at most the values of
the coordinates of `A`, the transformation restricted to any `ρ`-invariant subset of `A` is valid
on it. -/
theorem Centripetal.Valid.restrictLocus_of_isInvariant {n r : ℕ} {T : Centripetal O n r}
    {A B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (hT : T.Valid .proper A)
    {ρ : O.ValueGroup} (hρ0 : ρ ≠ 0)
    (hrad : ∀ u ∈ T.locus, T.radiusOther u ≤ ρ ∧ T.radiusFocus u ≤ ρ)
    (hρA : ∀ y ∈ A, ∀ i, ρ ≤ O.valuation (y.1 i)) (hBA : B ⊆ A)
    (hinvB : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber B t)) :
    (T.restrictLocus B).Valid .proper B := by
  refine Centripetal.Valid.restrictLocus hT hBA (fun u hu _ => ?_) (fun _ => ?_)
  · refine IsInvariant.mono ((isInvariant_const_iff hρ0).mpr ?_) (fun i => ?_)
    · rintro a ⟨ha, hrv⟩ b hb
      refine ⟨(isInvariant_const_iff hρ0).mp (hinvB u.2) a ha hb, ?_⟩
      rw [← hrv]
      exact funext fun i => IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt
        ((hb i).trans_le (hρA _ (hBA ha) i))
    · split_ifs
      · exact (hrad u hu).2
      · exact (hrad u hu).1
  · obtain ⟨_, _, hA, hAdb⟩ := hT.kind_spec
    obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedVF_iff _).mp hAdb
    exact ⟨IsProperInvariant.subset_bounded hA hBA ⟨ρ, hρ0, hinvB⟩,
      (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, fun a ha => hb a (image_mono hBA ha)⟩⟩

end IntegrationTCVF.Section4

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

include hO in
/-- The tuple of leading terms is locally constant at a point of a doubly bounded set. -/
private theorem eventually_rv_tuple_eq {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {n : ℕ} {D : Set (Fin n → K)} (hD : IsDoublyBoundedVF O D)
    {a : Fin n → K} (ha : a ∈ D) :
    ∀ᶠ a' in 𝓝 a, rv O ∘ a' = rv O ∘ a := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨δ, hδ, hδD⟩ := (isDoublyBoundedVF_iff D).mp hD
  have hclose i : ∀ᶠ a' in 𝓝 a, rv O (a' i) = rv O (a i) := by
    have hi : a i ≠ 0 := by
      intro hz
      have h := (hδD a ha i).1
      rw [hz, map_zero] at h
      exact hδ (le_antisymm h zero_le)
    refine (continuous_apply i).continuousAt.tendsto.eventually
      (GeneralizedEuler.Section3.eventually_rv_eq O hO.out (abs_pos.mpr hc0) ?_ hi)
    rwa [valuation_abs]
  exact (Filter.eventually_all.mpr hclose).mono fun _ h => funext h

include hO in
/-- Membership in a positive-radius valuation disc is locally constant. -/
private theorem eventually_mem_disc_iff {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {γ : O.ValueGroup} (hγ : γ ≠ 0) (x : K) :
    ∀ᶠ y in 𝓝 x, O.valuation y < γ ↔ O.valuation x < γ := by
  have : OrderTopology K := ⟨rfl⟩
  suffices ∀ᶠ y in 𝓝 x, y ∈ openDisc O 0 γ ↔ x ∈ openDisc O 0 γ by
    simpa only [openDisc, mem_ofPred_eq, sub_zero] using this
  by_cases hx : x ∈ openDisc O 0 γ
  · filter_upwards [(isOpen_openDisc hO.out hc0 hc 0 hγ).mem_nhds hx] with _ hy
    exact iff_of_true hy hx
  · have hopen := (isClosed_openDisc hO.out hc0 hc 0 hγ).isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with _ hy
    exact iff_of_false hy hx

include hO in
/-- **The components of a lift are continuous** on the `VF`-fibers of a proper invariant, doubly
bounded set, if the focus is: the `VF`-part is continuous and the `RV`-part locally constant (for a
nontrivial valuation, given by an element `c ≠ 0` of value `< 1`). -/
theorem Centripetal.continuousOn_lift_fiber {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) {n r : ℕ} {T : Centripetal O n r}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (hT : T.Valid .proper A)
    (hcont : T.FocusContinuousOn A) (s : Fin r → RV0 O) :
    ContinuousOn (fun a => (T.lift (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a,
        (T.lift (a', s)).2 = (T.lift (a, s)).2 := by
  have : OrderTopology K := ⟨rfl⟩
  classical
  suffices ∀ a ∈ vfFiber A s,
      ContinuousWithinAt (fun w => (T.lift (w, s)).1) (vfFiber A s) a ∧
      ∀ᶠ a' in 𝓝[vfFiber A s] a, (T.lift (a', s)).2 = (T.lift (a, s)).2 by
    exact ⟨fun a ha => (this a ha).1, fun a ha => (this a ha).2⟩
  intro a ha
  obtain ⟨hap, _, _, hdb⟩ := hT.kind_spec
  have hrv : ∀ᶠ w in 𝓝[vfFiber A s] a, rv O ∘ w = rv O ∘ a :=
    nhdsWithin_le_nhds (eventually_rv_tuple_eq hc0 hc hdb ⟨(a, s), ha, rfl⟩)
  have hlocus : ∀ᶠ w in 𝓝[vfFiber A s] a, T.InLocus (w, s) ↔ T.InLocus (a, s) := by
    filter_upwards [hrv] with w hw
    simp only [Centripetal.InLocus, polydiscRVMap, hw]
  by_cases hl : T.InLocus (a, s)
  · have hfocus : ContinuousWithinAt (fun w => T.focus (w, s)) (vfFiber A s) a := by
      refine (hcont s a ⟨ha, hl⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, hlocus] with w hw hw'
      exact ⟨hw, hw'.mpr hl⟩
    have hδ : T.collapseRadius (a, s) ≠ 0 := by
      obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hdb
      have hpos := (zero_lt_iff.mpr hδ).trans_le (hbound a ⟨(a, s), ha, rfl⟩ T.coord).1
      exact mul_ne_zero hpos.ne' hap
    have hsub : ContinuousWithinAt (fun w => w T.coord - T.focus (w, s)) (vfFiber A s) a :=
      (continuous_apply T.coord).continuousWithinAt.sub hfocus
    have htest := hsub.tendsto.eventually (eventually_mem_disc_iff hc0 hc hδ
      (a T.coord - T.focus (a, s)))
    have hcoll : ∀ᶠ w in 𝓝[vfFiber A s] a, T.Collapsed (w, s) ↔ T.Collapsed (a, s) := by
      filter_upwards [hrv, hlocus, htest] with w hw hwl hwt
      have hr : T.collapseRadius (w, s) = T.collapseRadius (a, s) := by
        simpa only [Centripetal.collapseRadius, Function.comp_apply, unsignedValue_rv] using
          congrArg (fun t => unsignedValue O (t T.coord) * T.aperture) hw
      simp only [Centripetal.Collapsed, hr, sameClass_iff hδ, hwl, hwt]
    let k : K := if T.Collapsed (a, s) then 1 - T.liftPoint else 1
    have hmove : ContinuousWithinAt (fun w => w T.coord - T.focus (w, s) * k)
        (vfFiber A s) a :=
      (continuous_apply T.coord).continuousWithinAt.sub (hfocus.mul continuousWithinAt_const)
    have hupdate : ContinuousWithinAt
        (fun w => Function.update w T.coord (w T.coord - T.focus (w, s) * k)) (vfFiber A s) a :=
      continuousWithinAt_id.tendsto.update T.coord hmove.tendsto
    refine ⟨hupdate.congr_of_eventuallyEq_of_mem ?_ ha, ?_⟩
    · filter_upwards [hlocus, hcoll] with w hwl hwc
      simp only [Centripetal.lift, k, hwc, hwl, ite_eq_left hl]
      split_ifs <;> simp
    · filter_upwards [hcoll] with w hw
      simp only [Centripetal.lift, hw]
  · refine ⟨continuousWithinAt_id.congr_of_eventuallyEq_of_mem ?_ ha, ?_⟩
    · filter_upwards [hlocus] with w hw
      have hn : ¬ T.InLocus (w, s) := fun h => hl (hw.mp h)
      have hnc : ¬ T.Collapsed (w, s) := fun h => hn h.1
      simp [Centripetal.lift, hn, hnc]
    · filter_upwards [hlocus] with w hw
      have hnc : ¬ T.Collapsed (w, s) := fun h => hl (hw.mp h.1)
      have hnc' : ¬ T.Collapsed (a, s) := fun h => hl h.1
      simp only [Centripetal.lift, ite_eq_right hnc, ite_eq_right hnc']


/-- Fiberwise continuity and local constancy of the labels are preserved by composition. -/
private theorem fiber_components_comp {X n m k U V W : Type*} [TopologicalSpace X]
    {A : Set ((n → X) × U)} {f : (n → X) × U → (m → X) × V}
    {g : (m → X) × V → (k → X) × W} {s : U}
    (hf : ContinuousOn (fun a => (f (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a, (f (a', s)).2 = (f (a, s)).2)
    (hg : ∀ t, ContinuousOn (fun b => (g (b, t)).1) (vfFiber (f '' A) t) ∧
      ∀ b ∈ vfFiber (f '' A) t, ∀ᶠ b' in 𝓝[vfFiber (f '' A) t] b,
        (g (b', t)).2 = (g (b, t)).2) :
    ContinuousOn (fun a => ((g ∘ f) (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a,
        ((g ∘ f) (a', s)).2 = ((g ∘ f) (a, s)).2 := by
  suffices ∀ a ∈ vfFiber A s,
      ContinuousWithinAt (fun w => ((g ∘ f) (w, s)).1) (vfFiber A s) a ∧
      ∀ᶠ a' in 𝓝[vfFiber A s] a, ((g ∘ f) (a', s)).2 = ((g ∘ f) (a, s)).2 by
    exact ⟨fun a ha => (this a ha).1, fun a ha => (this a ha).2⟩
  intro a ha
  let t := (f (a, s)).2
  have hfa : (f (a, s)).1 ∈ vfFiber (f '' A) t := ⟨(a, s), ha, rfl⟩
  have hlabel := hf.2 a ha
  have ht : Tendsto (fun w => (f (w, s)).1) (𝓝[vfFiber A s] a)
      (𝓝[vfFiber (f '' A) t] (f (a, s)).1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hf.1 a ha, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hlabel] with w hw hwt
    exact ⟨(w, s), hw, Prod.ext rfl hwt⟩
  have hcont : ContinuousWithinAt (fun w => (g ((f (w, s)).1, t)).1) (vfFiber A s) a :=
    ((hg t).1 _ hfa).tendsto.comp ht
  refine ⟨hcont.congr_of_eventuallyEq_of_mem ?_ ha, ?_⟩
  · filter_upwards [hlabel] with w hw
    exact congrArg (fun v => (g v).1) (Prod.ext rfl hw)
  · filter_upwards [hlabel, ht.eventually ((hg t).2 _ hfa)] with w hw hgw
    have he : f (w, s) = ((f (w, s)).1, t) := Prod.ext rfl hw
    exact (congrArg (fun v => (g v).2) he).trans hgw

/-- **The components of a special covariant bijection with continuous foci are continuous** on
the `VF`-fibers of a proper invariant, doubly bounded set. -/
theorem IsContSpecialCovariant.continuousOn_fiber (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {n r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsContSpecialCovariant S .proper A f) (hA : IsProperInvariant O A)
    (hAdb : IsDoublyBoundedVF O (Prod.fst '' A)) (s : Fin r → RV0 O) :
    ContinuousOn (fun a => (f (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a, (f (a', s)).2 = (f (a, s)).2 := by
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  induction h using IsContSpecialCovariant.inductionOn with
  | id A _ => exact ⟨continuous_id.continuousOn, fun _ _ => Eventually.of_forall fun _ => rfl⟩
  | regularize A _ =>
    refine ⟨continuous_id.continuousOn, fun a ha => ?_⟩
    have hrv := eventually_rv_tuple_eq hc0 hc hAdb (show a ∈ Prod.fst '' A from
      ⟨(a, s), ha, rfl⟩)
    filter_upwards [nhdsWithin_le_nhds hrv] with w hw
    change Fin.append (rv O ∘ w) s = Fin.append (rv O ∘ a) s
    rw [hw]
  | centripetal A T hT _ hcont _ => exact Centripetal.continuousOn_lift_fiber hc0 hc hT hcont s
  | comp hf _ ihf ihg =>
    obtain ⟨hfi, hfdb⟩ :=
      IsSpecialCovariant.isProperInvariant_image I (IsContSpecialCovariant.toSpecial hf) hA hAdb
    exact fiber_components_comp (ihf hA hAdb s) (ihg hfi hfdb)
  | congr _ he ih =>
    obtain ⟨hcont, hlocal⟩ := ih hA hAdb s
    refine ⟨hcont.congr (fun a ha => (congrArg Prod.fst (he ha)).symm), fun a ha => ?_⟩
    filter_upwards [self_mem_nhdsWithin, hlocal a ha] with w hw h
    exact (congrArg Prod.snd (he hw)).symm.trans (h.trans (congrArg Prod.snd (he ha)))

include hO in
/-- The preparation of Remark 4.9 is continuous with locally constant new coordinates (for a
nontrivial valuation): it is a translation on pieces with constant labels. -/
theorem continuousOn_boundedPreparation_fiber {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) {n r : ℕ} {b : K} (hb : b ≠ 0)
    (A : Set ((Fin n → K) × (Fin r → RV0 O))) (s : Fin r → RV0 O) :
    ContinuousOn (fun a => (boundedPreparation O b (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a,
        (boundedPreparation O b (a', s)).2 = (boundedPreparation O b (a, s)).2 := by
  have : OrderTopology K := ⟨rfl⟩
  suffices ∀ a ∈ vfFiber A s,
      ContinuousWithinAt (fun w => (boundedPreparation O b (w, s)).1) (vfFiber A s) a ∧
      ∀ᶠ w in 𝓝[vfFiber A s] a,
        (boundedPreparation O b (w, s)).2 = (boundedPreparation O b (a, s)).2 by
    exact ⟨fun a ha => (this a ha).1, fun a ha => (this a ha).2⟩
  intro a ha
  have hmoved : ∀ᶠ w in 𝓝 a, ∀ i, O.valuation (w i) < O.valuation b ↔
      O.valuation (a i) < O.valuation b :=
    Filter.eventually_all.mpr fun i => (continuous_apply i).continuousAt.tendsto.eventually
      (eventually_mem_disc_iff hc0 hc ((map_ne_zero O.valuation).mpr hb) (a i))
  have heq := hmoved.filter_mono (nhdsWithin_le_nhds (s := vfFiber A s))
  have heq := heq.mono fun _ hw => boundedPreparation_of_moved_iff (y := (a, s)) hw
  have htrans : Continuous (fun w : Fin n → K =>
      fun i => if O.valuation (a i) < O.valuation b then w i + b else w i) := by
    refine continuous_pi fun i => ?_
    split_ifs
    · exact (continuous_apply i).add continuous_const
    · exact continuous_apply i
  refine ⟨htrans.continuousWithinAt.congr_of_eventuallyEq_of_mem
    (heq.mono fun _ h => congrArg Prod.fst h) ha, ?_⟩
  exact heq.mono fun _ h => (Prod.ext_iff.mp h).2


/-- **The components of the preparation followed by a special covariant bijection with continuous
foci are continuous** on the `VF`-fibers of a proper invariant set (the second case of
`IsContProperSpecialCovariant`). -/
theorem continuousOn_fiber_prepared (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {n r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {b : K} (hb0 : b ≠ 0) (hA : IsProperInvariant O A)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber A t))
    {g : (Fin (n + 1) → K) × (Fin (r + (n + 1)) → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (hg : IsContSpecialCovariant S .proper (boundedPreparation O b '' A) g)
    (s : Fin r → RV0 O) :
    ContinuousOn (fun a => ((g ∘ boundedPreparation O b) (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ a' in 𝓝[vfFiber A s] a,
        ((g ∘ boundedPreparation O b) (a', s)).2 = ((g ∘ boundedPreparation O b) (a, s)).2 := by
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  exact fiber_components_comp (continuousOn_boundedPreparation_fiber hc0 hc hb0 A s)
    (IsContSpecialCovariant.continuousOn_fiber I hg
      (isProperInvariant_boundedPreparation_image hb0 hA hinv)
      (isDoublyBoundedVF_boundedPreparation_image hb0 hA.bounded))

/-- The graph of a `VF`-fiber of a map with a definable graph on a definable set is definable in
the one-sorted valued field. -/
theorem def_graphOn_fiberMap_of_graphOn (I : CovarianceInputs (L := L) O P F) {n n' m m' : ℕ}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred ⊤ₛ (GraphOn A f)) (s : Fin m → RV0 O) (s' : Fin m' → RV0 O) :
    letI := convexStructure O L
    Def (convexLanguage L) (graphOn (fiberDom A f s s') (fiberMap f s)) :=
  IntegrationTCVF.Section4.def_fiberMap_graph I hf s s'

/-- **Corollary 2.37 for the `VF`-fibers of a map with a definable graph on a definable set.** -/
theorem exists_homeomorph_fiber_of_graphOn (I : CovarianceInputs (L := L) O P F) {n n' m m' : ℕ}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred ⊤ₛ (GraphOn A f)) (s : Fin m → RV0 O) (s' : Fin m' → RV0 O)
    (hcont : ContinuousOn (fiberMap f s) (fiberDom A f s s'))
    (hinj : InjOn (fiberMap f s) (fiberDom A f s s')) (hclosed : IsClosed (fiberDom A f s s'))
    (hbd : IsBoundedVF O (fiberDom A f s s')) :
    ∃ e : fiberDom A f s s' ≃ₜ fiberRan A f s s', ∀ a, (e a : Fin n' → K) = fiberMap f s a :=
  IntegrationTCVF.Section4.exists_fiberMap_homeomorph I hf s s' hcont hinj hclosed hbd

end IntegrationTCVF.Section4
