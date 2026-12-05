module

public import TCVFSection4.CentripetalImage
public import TCVFSection4.DiamondCategories

/-!
# Geometry of preparations and changes of aperture

The preparation in Remark 4.9 replaces zero-centred field discs by leading terms, with
translations as their field lifts. Remark 4.10 describes the change in the two summands of the
unlifted image. The last clause of Definition 4.21 tests special covariance on unary fibers.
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
local notation "Pt[" n ", " r "]" => ((Fin n → K) × (Fin r → RV0 O))

/-- **Remark 4.9.** Translating the zero-centred disc of radius `v(b)` by `b` bijects it with
the field fiber of the single leading term `rv(b)`. The translation has derivative one. -/
theorem boundedPreparation_translation {S : SortedSubstructure M₀} {b : K}
    (_hb : b ∈ S.carrier .vf) (hδ : 0 < O.valuation b ∧ O.valuation b < 1) :
    BijOn (fun a : K => a + b) {a | O.valuation a < O.valuation b}
      {a | rv O a = rv O b} ∧
    ∀ a : K, HasOrderDerivativeAt (fun x : K => x + b) a 1 := by
  have hb : b ≠ 0 := (map_ne_zero _).mp hδ.1.ne'
  refine ⟨⟨?_, fun _ _ _ _ h => add_right_cancel h, ?_⟩, ?_⟩
  · intro a ha
    change rv O (a + b) = rv O b
    exact (rv_eq_rv_iff_valuation O hb).mpr (by simpa using ha)
  · intro a ha
    exact ⟨a - b, (rv_eq_rv_iff_valuation O hb).mp ha, sub_add_cancel _ _⟩
  · intro a
    rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
    intro ε hε
    refine ⟨1, one_pos, fun h hh _ => ?_⟩
    have he : (a + h + b - (a + b)) / h = 1 := by
      rw [show a + h + b - (a + b) = h by ring, div_self hh]
    change |(a + h + b - (a + b)) / h - 1| < ε
    simpa only [he, sub_self, abs_zero] using hε

local notation "prepare" => IntegrationTCVF.Section4.boundedPreparation
local notation "δInvariant" => IntegrationTCVF.Section4.IsInvariant
local notation "fieldFiber" => IntegrationTCVF.Section4.vfFiber

/-- **Remark 4.9.** At fixed old `RV`-coordinates and fixed unmoved field coordinates, each moved
zero-centred disc is replaced by the full field fiber of `rv(b)`. The new tags are constant on
this product. The whole prepared set is proper invariant, invariant at radius `v(b)`, and has
doubly bounded field and `RV` projections. -/
theorem boundedPreparation_fiber_image {S : SortedSubstructure M₀} [CharZero K] {n r : ℕ}
    {A : Set Pt[n, r]} {b : K} (hb : b ∈ S.carrier .vf)
    (hδ : 0 < O.valuation b ∧ O.valuation b < 1)
    (hA : IntegrationTCVF.Section4.IsProperInvariant O A)
    (hinv : ∀ t, δInvariant O (fun _ : Fin n => O.valuation b) (fieldFiber A t)) :
    IntegrationTCVF.Section4.IsProperInvariant O (prepare O b '' A) ∧
    (∀ t, δInvariant O (fun _ : Fin n => O.valuation b) (fieldFiber (prepare O b '' A) t)) ∧
    IsDoublyBoundedVF O (Prod.fst '' (prepare O b '' A)) ∧
    IsDoublyBoundedRV O (Prod.snd '' (prepare O b '' A)) ∧
    ∀ y ∈ A, prepare O b '' {w ∈ A | w.2 = y.2 ∧ ∀ i,
        if O.valuation (y.1 i) < O.valuation b then O.valuation (w.1 i) < O.valuation b
        else w.1 i = y.1 i} =
      {z | z.2 = Fin.append y.2
        (fun i => if O.valuation (y.1 i) < O.valuation b then rv O 2 else rv O 1) ∧ ∀ i,
        if O.valuation (y.1 i) < O.valuation b then rv O (z.1 i) = rv O b
        else z.1 i = y.1 i} := by
  classical
  have hb₀ : b ≠ 0 := (map_ne_zero _).mp hδ.1.ne'
  have htranslate := (IntegrationTCVF.Section4.boundedPreparation_translation hb hδ).1
  refine ⟨IntegrationTCVF.Section4.isProperInvariant_boundedPreparation_image hb₀ hA hinv,
    IntegrationTCVF.Section4.isInvariant_boundedPreparation_image hb₀ hinv,
    IntegrationTCVF.Section4.isDoublyBoundedVF_boundedPreparation_image hb₀ hA.bounded,
    IntegrationTCVF.Section4.isDoublyBoundedRV_boundedPreparation_image hA.doublyBounded, ?_⟩
  rintro ⟨a, t⟩ hy
  ext z
  constructor
  · rintro ⟨⟨w, s⟩, ⟨_, hst, hw⟩, rfl⟩
    change s = t at hst
    subst s
    have hm : ∀ i, O.valuation (w i) < O.valuation b ↔ O.valuation (a i) < O.valuation b := by
      intro i
      specialize hw i
      split_ifs at hw with hi
      · exact iff_of_true hw hi
      · change w i = a i at hw
        rw [hw]
    rw [IntegrationTCVF.Section4.boundedPreparation_of_moved_iff (y := (a, t)) hm]
    refine ⟨rfl, fun i => ?_⟩
    specialize hw i
    by_cases hi : O.valuation (a i) < O.valuation b
    · simpa only [ite_true, hi, mem_ofPred_eq] using
        htranslate.1 (show w i ∈ _ from by simpa [hi] using hw)
    · simpa [hi] using hw
  · rintro ⟨ht, hz⟩
    let w : Fin n → K := fun i =>
      if O.valuation (a i) < O.valuation b then z.1 i - b else a i
    have hw : ∀ i, if O.valuation (a i) < O.valuation b then O.valuation (w i) < O.valuation b
        else w i = a i := by
      intro i
      specialize hz i
      by_cases hi : O.valuation (a i) < O.valuation b
      · have hrv : rv O (z.1 i) = rv O b := by simpa [hi] using hz
        simpa [w, hi] using (rv_eq_rv_iff_valuation O hb₀).mp hrv
      · simp [w, hi]
    have hclose : w ∈ openPolydisc O a (O.valuation b) := by
      intro i
      specialize hw i
      split_ifs at hw with hi
      · exact Valuation.map_sub_lt _ hw hi
      · simpa [hw] using hδ.1
    have hwA : (w, t) ∈ A :=
      (IntegrationTCVF.Section4.isInvariant_const_iff hδ.1.ne').mp (hinv t) a hy hclose
    have hm : ∀ i, O.valuation (w i) < O.valuation b ↔ O.valuation (a i) < O.valuation b :=
      fun i => IntegrationTCVF.Section4.moved_iff_of_close (hclose i)
    refine ⟨(w, t), ⟨hwA, rfl, hw⟩, ?_⟩
    rw [IntegrationTCVF.Section4.boundedPreparation_of_moved_iff (y := (a, t)) hm]
    refine Prod.ext (funext fun i => ?_) ht.symm
    specialize hz i
    by_cases hi : O.valuation (a i) < O.valuation b
    · simp [w, hi]
    · simpa [w, hi, eq_comm] using hz

set_option linter.unusedVariables false in
/-- **Remark 4.9.** The piece for `J` retains the field coordinates outside `J` and appends one
copy of `rv(b)` for each coordinate in `J` to the old `RV` labels. The source points have
coordinates in the open zero-centred disc of radius `v(b)` exactly on `J`. -/
@[expose]
def boundedPreparation_unliftedPiece {S : SortedSubstructure M₀} {n r : ℕ}
    (b : K) (J : Set (Fin n)) (A : Set Pt[n, r]) :
    Set (({i // i ∉ J} → K) × (Fin r ⊕ {i // i ∈ J} → RV0 O)) :=
  (fun y : Pt[n, r] => (fun i => y.1 i, Sum.elim y.2 (fun _ => rv O b))) ''
    {y ∈ A | ∀ i, O.valuation (y.1 i) < O.valuation b ↔ i ∈ J}

/-- Each unlifted piece is invariant at radius `v(b)` in its retained field coordinates. -/
theorem boundedPreparation_unliftedPiece_invariant {S : SortedSubstructure M₀} {n r : ℕ}
    {A : Set Pt[n, r]} {b : K} (hb : b ≠ 0) (J : Set (Fin n))
    (hinv : ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin n => O.valuation b)
      (IntegrationTCVF.Section4.vfFiber A t)) :
    ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : {i // i ∉ J} => O.valuation b)
      (IntegrationTCVF.Section4.vfFiber
        (IntegrationTCVF.Section4.boundedPreparation_unliftedPiece (S := S) b J A) t) := by
  classical
  have hδ : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb
  intro t
  refine (IntegrationTCVF.Section4.isInvariant_const_iff hδ).mpr ?_
  rintro a ⟨y, ⟨hy, hJ⟩, he⟩ w hw
  obtain ⟨ha, ht⟩ := Prod.mk.inj he
  let z : Fin n → K := fun i => if hi : i ∈ J then y.1 i else w ⟨i, hi⟩
  have hclose : z ∈ openPolydisc O y.1 (O.valuation b) := by
    intro i
    by_cases hi : i ∈ J
    · simp [z, hi, zero_lt_iff.mpr hδ]
    · simpa only [z, dite_eq_right hi, ← ha] using hw ⟨i, hi⟩
  refine ⟨(z, y.2), ⟨?_, ?_⟩, Prod.ext ?_ ht⟩
  · exact (IntegrationTCVF.Section4.isInvariant_const_iff hδ).mp (hinv y.2) y.1 hy hclose
  · intro i
    exact (IntegrationTCVF.Section4.moved_iff_of_close (hclose i)).trans (hJ i)
  · exact funext fun i => by simp [z, i.property]

/-- The retained field coordinates and the augmented `RV` coordinates of each unlifted
piece are doubly bounded. -/
theorem boundedPreparation_unliftedPiece_doublyBounded {S : SortedSubstructure M₀} {n r : ℕ}
    {A : Set Pt[n, r]} {b : K} (hb : b ≠ 0) (J : Set (Fin n))
    (hA : IntegrationTCVF.Section4.IsProperInvariant O A) :
    let B := IntegrationTCVF.Section4.boundedPreparation_unliftedPiece (S := S) b J A
    IsDoublyBoundedVF O (Prod.fst '' B) ∧ IsDoublyBoundedRV O (Prod.snd '' B) := by
  obtain ⟨γ, hγ, hfield⟩ := (isDoublyBoundedVF_iff _).mp
    (IntegrationTCVF.Section4.isDoublyBoundedVF_boundedPreparation_image hb hA.bounded)
  refine ⟨(isDoublyBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩, ?_⟩
  · rintro a ⟨_, ⟨y, ⟨hy, hJ⟩, rfl⟩, rfl⟩ i
    have hi : ¬ O.valuation (y.1 i) < O.valuation b := fun h => i.property ((hJ i).mp h)
    have h := hfield (IntegrationTCVF.Section4.boundedPreparation O b y).1
      ⟨_, ⟨y, hy, rfl⟩, rfl⟩ i
    simpa only [IntegrationTCVF.Section4.boundedPreparation, ite_eq_right hi] using h
  · obtain ⟨ε, hε, hRV⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
    have hδ : 0 < O.valuation b := zero_lt_iff.mpr ((map_ne_zero _).mpr hb)
    let β := min ε (min (O.valuation b) (O.valuation b)⁻¹)
    have hβ : 0 < β := lt_min (zero_lt_iff.mpr hε) (lt_min hδ (inv_pos.mpr hδ))
    have hβε : β ≤ ε := min_le_left _ _
    have hβδ : β ≤ O.valuation b := (min_le_right _ _).trans (min_le_left _ _)
    have hβδ' : O.valuation b ≤ β⁻¹ := by
      have h : β ≤ (O.valuation b)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
      simpa only [inv_inv] using inv_anti₀ hβ h
    refine (isDoublyBoundedRV_iff _).mpr ⟨β, hβ.ne', ?_⟩
    rintro t ⟨_, ⟨y, ⟨hy, _⟩, rfl⟩, rfl⟩ (j | i)
    · have h := hRV y.2 ⟨y, hy, rfl⟩ j
      exact ⟨hβε.trans h.1, h.2.trans (inv_anti₀ hβ hβε)⟩
    · change β ≤ unsignedValue O (rv O b) ∧ unsignedValue O (rv O b) ≤ β⁻¹
      rw [unsignedValue_rv]
      exact ⟨hβδ, hβδ'⟩

/-- The prepared point agrees with its unlifted piece on the retained field coordinates and
the old `RV` labels. On `J`, each translated field coordinate lifts the appended `rv(b)`. -/
theorem boundedPreparation_unliftedPiece_lift {S : SortedSubstructure M₀} {n r : ℕ}
    {A : Set Pt[n, r]} {b : K} {J : Set (Fin n)} {y : Pt[n, r]} (hy : y ∈ A)
    (hJ : ∀ i, O.valuation (y.1 i) < O.valuation b ↔ i ∈ J) :
    let p := IntegrationTCVF.Section4.boundedPreparation O b y
    ∃ z ∈ IntegrationTCVF.Section4.boundedPreparation_unliftedPiece (S := S) b J A,
      (∀ i : {i // i ∉ J}, p.1 i = z.1 i) ∧
      (∀ j : Fin r, p.2 (Fin.castAdd n j) = z.2 (Sum.inl j)) ∧
      ∀ i : {i // i ∈ J}, rv O (p.1 i) = z.2 (Sum.inr i) ∧
        z.2 (Sum.inr i) = rv O b := by
  refine ⟨(fun i => y.1 i, Sum.elim y.2 (fun _ => rv O b)), ⟨y, ⟨hy, hJ⟩, rfl⟩, ?_, ?_, ?_⟩
  · intro i
    have hi : ¬ O.valuation (y.1 i) < O.valuation b := fun h => i.property ((hJ i).mp h)
    simp only [IntegrationTCVF.Section4.boundedPreparation, ite_eq_right hi]
  · intro j
    simp only [IntegrationTCVF.Section4.boundedPreparation, Fin.append_left, Sum.elim_inl]
  · intro i
    have hi := (hJ i).mpr i.property
    refine ⟨?_, rfl⟩
    simp only [IntegrationTCVF.Section4.boundedPreparation, ite_eq_left hi, Sum.elim_inr]
    apply IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt
    simpa only [add_sub_cancel_right] using hi

section Aperture

variable {n r : ℕ} {T : IntegrationTCVF.Section4.Centripetal O n r}
  {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
  {γ' : O.ValueGroup} {t' : RV0 O} {c' : K}

local notation "withAperture" => IntegrationTCVF.Section4.Centripetal.withAperture
local notation "Valid" => IntegrationTCVF.Section4.Centripetal.Valid
local notation "Collapsed" => IntegrationTCVF.Section4.Centripetal.Collapsed
local notation "collapseRadius" => IntegrationTCVF.Section4.Centripetal.collapseRadius
local notation "InLocus" => IntegrationTCVF.Section4.Centripetal.InLocus
local notation "transform" => IntegrationTCVF.Section4.Centripetal.transform
local notation "rvLabel" => GeneralizedEuler.Section2.polydiscRVMap

set_option linter.unusedVariables false in
private theorem proper_coord_ne_zero {S : SortedSubstructure M₀} (hT : Valid T .proper A)
    {y : Pt[n + 1, r]} (hy : y ∈ A) : y.1 T.coord ≠ 0 := by
  obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hT.kind_spec.2.2.2
  have hval := (hbound _ ⟨y, hy, rfl⟩ T.coord).1
  exact (map_ne_zero O.valuation).mp ((zero_lt_iff.mpr hδ).trans_le hval).ne'

private theorem collapseRadius_ne_zero {S : SortedSubstructure M₀} (hT : Valid T .proper A)
    {y : Pt[n + 1, r]} (hy : y ∈ A) : collapseRadius T y ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr (proper_coord_ne_zero (S := S) hT hy)) hT.kind_spec.1

set_option linter.unusedVariables false in
private theorem collapsed_transform_eq {S : SortedSubstructure M₀} {y : Pt[n + 1, r]}
    (hc : Collapsed T y) :
    transform T y = Sum.inr (T.coord.removeNth y.1, Fin.snoc y.2 (T.center * rv O (y.1 T.coord))) :=
  ite_eq_left hc

set_option linter.unusedVariables false in
private theorem collapsed_of_withAperture {S : SortedSubstructure M₀} (hlt : γ' < T.aperture)
    {y : Pt[n + 1, r]} (hc : Collapsed (withAperture T γ' t' c') y) : Collapsed T y :=
  ⟨hc.1, IntegrationTCVF.Section4.SameClass.mono hc.2
    (mul_le_mul_of_nonneg_left hlt.le zero_le)⟩

private theorem transform_withAperture_eq {S : SortedSubstructure M₀} (hlt : γ' < T.aperture)
    {y : Pt[n + 1, r]} (hc : ¬ Collapsed T y) :
    transform (withAperture T γ' t' c') y = transform T y := by
  have hc' : ¬ Collapsed (withAperture T γ' t' c') y :=
    fun h => hc (collapsed_of_withAperture (S := S) hlt h)
  classical
  simp only [IntegrationTCVF.Section4.Centripetal.transform, hc, hc', ite_false]
  rfl

private theorem transform_withAperture_ne_of_collapsed {S : SortedSubstructure M₀}
    (hT : Valid T .proper A) (hT' : Valid (withAperture T γ' t' c') .proper A)
    (hlt : γ' < T.aperture) {y z : Pt[n + 1, r]} (hy : y ∈ A) (hz : z ∈ A)
    (hc : Collapsed T y) :
    transform (withAperture T γ' t' c') z ≠ transform T y := by
  classical
  let T' := withAperture T γ' t' c'
  rw [collapsed_transform_eq (S := S) hc]
  by_cases hc' : Collapsed T' z
  · change transform T' z ≠ _
    rw [collapsed_transform_eq (S := S) hc']
    intro he
    have htags := congrArg Prod.snd (Sum.inr.inj he)
    have hx : z.2 = y.2 := funext fun j => by simpa using congrFun htags (Fin.castSucc j)
    have hrv : rv O (z.1 T.coord) = rv O (y.1 T.coord) := by
      rw [← hT.regular z hz, ← hT.regular y hy, hx]
    have hlast := congrArg (unsignedValue O) (congrFun htags (Fin.last r))
    have hcenter : unsignedValue O T'.center = γ' := hT'.center_value
    simp only [Fin.snoc_last] at hlast
    change unsignedValue O (T'.center * rv O (z.1 T.coord)) =
      unsignedValue O (T.center * rv O (y.1 T.coord)) at hlast
    rw [hrv, map_mul, map_mul, hcenter, hT.center_value, unsignedValue_rv] at hlast
    exact hlt.ne (mul_right_cancel₀
      ((map_ne_zero _).mpr (proper_coord_ne_zero (S := S) hT hy)) hlast)
  · change transform T' z ≠ _
    by_cases hl' : InLocus T' z <;>
      simp [IntegrationTCVF.Section4.Centripetal.transform, hc', hl']

set_option linter.unusedVariables false in
private theorem mem_collapse_disc {S : SortedSubstructure M₀} (hT : Valid T .proper A)
    {y : Pt[n + 1, r]} (hy : y ∈ A) (hc : Collapsed T y) {a : K}
    (ha : O.valuation (a - T.focus y) < collapseRadius T y) :
    let w : Pt[n + 1, r] := (Function.update y.1 T.coord a, y.2)
    w ∈ A ∧ rvLabel O w = rvLabel O y := by
  classical
  let w : Pt[n + 1, r] := (Function.update y.1 T.coord a, y.2)
  have hclose := IntegrationTCVF.Section4.SameClass.trans
    (Or.inl ha : IntegrationTCVF.Section4.SameClass O (collapseRadius T y) a (T.focus y))
    (IntegrationTCVF.Section4.SameClass.symm hc.2)
  have hrad : collapseRadius T y ≤ T.radiusFocus (rvLabel O y) := by
    simpa only [IntegrationTCVF.Section4.Centripetal.collapseRadius,
      GeneralizedEuler.Section2.polydiscRVMap, Function.comp_apply, unsignedValue_rv] using
      hT.aperture_radius _ hc.1
  have hw := IntegrationTCVF.Section4.Centripetal.mem_polydiscPart hT hy hc.1 (a := w.1)
    (by simpa [w] using IntegrationTCVF.Section4.SameClass.mono hclose hrad)
    (fun j hj => by simpa [w, Function.update_of_ne hj] using
      IntegrationTCVF.Section4.sameClass_refl (O := O) (T.radiusOther (rvLabel O y)) (y.1 j))
  exact ⟨hw.1, Prod.ext hw.2 rfl⟩

/-- **Remark 4.10.** At fixed other field and old `RV`-coordinates, the preimage in `A` of
an old collapsed point is the full open disc of its collapse radius around the focus. -/
theorem Centripetal.collapsed_fiber_eq_openDisc {S : SortedSubstructure M₀}
    (hT : Valid T .proper A) {y : Pt[n + 1, r]} (hy : y ∈ A) (hc : Collapsed T y) :
    {a : K | let w := (Function.update y.1 T.coord a, y.2)
      w ∈ A ∧ transform T w = transform T y} =
    {a : K | O.valuation (a - T.focus y) < collapseRadius T y} := by
  classical
  ext a
  let w : Pt[n + 1, r] := (Function.update y.1 T.coord a, y.2)
  change w ∈ A ∧ transform T w = transform T y ↔ _
  have hf : T.focus w = T.focus y := hT.focus_update y a
  have hcoord : w.1 T.coord = a := Function.update_self _ _ _
  have hrv (hw : w ∈ A) : rv O (w.1 T.coord) = rv O (y.1 T.coord) := by
    rw [← hT.regular w hw, ← hT.regular y hy]
  have hrad (hw : w ∈ A) : collapseRadius T w = collapseRadius T y := by
    unfold IntegrationTCVF.Section4.Centripetal.collapseRadius
    rw [← unsignedValue_rv, hrv hw, unsignedValue_rv]
  constructor
  · rintro ⟨hw, h⟩
    have hcw : Collapsed T w := by
      by_contra hn
      rw [collapsed_transform_eq (S := S) hc] at h
      by_cases hl : InLocus T w <;>
        simp [IntegrationTCVF.Section4.Centripetal.transform, hn, hl] at h
    have hdisc := (IntegrationTCVF.Section4.sameClass_iff
      (collapseRadius_ne_zero (S := S) hT hw)).mp hcw.2
    rwa [hcoord, hf, hrad hw] at hdisc
  · intro ha
    obtain ⟨hw, hpoly⟩ := mem_collapse_disc (S := S) hT hy hc ha
    have hl : InLocus T w := by
      change rvLabel O w ∈ T.locus
      rw [hpoly]
      exact hc.1
    have hcw : Collapsed T w := ⟨hl, Or.inl (by rwa [hcoord, hf, hrad hw])⟩
    refine ⟨hw, ?_⟩
    rw [collapsed_transform_eq (S := S) hc, collapsed_transform_eq (S := S) hcw, hrv hw]
    simp [w]

/-- **Remark 4.10.** The points lost under a strictly smaller aperture are exactly the old
collapsed points, with the old tag `t · rv(yᵢ)` and the old remaining coordinates. -/
theorem Centripetal.transform_image_diff_withAperture {S : SortedSubstructure M₀}
    (hT : Valid T .proper A) (hT' : Valid (withAperture T γ' t' c') .proper A)
    (hlt : γ' < T.aperture) :
    transform T '' A \ transform (withAperture T γ' t' c') '' A =
      (fun y : Pt[n + 1, r] =>
        Sum.inr (T.coord.removeNth y.1, Fin.snoc y.2 (T.center * rv O (y.1 T.coord)))) ''
        {y ∈ A | Collapsed T y} := by
  ext p
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
    have hc : Collapsed T y := by
      by_contra hn
      exact hnot ⟨y, hy, transform_withAperture_eq (S := S) hlt hn⟩
    exact ⟨y, ⟨hy, hc⟩, (collapsed_transform_eq (S := S) hc).symm⟩
  · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
    dsimp only
    rw [← collapsed_transform_eq (S := S) hc]
    exact ⟨⟨y, hy, rfl⟩, fun ⟨z, hz, he⟩ =>
      transform_withAperture_ne_of_collapsed (S := S) hT hT' hlt hy hz hc he⟩

private theorem transform_withAperture_notMem_of_collapsed {S : SortedSubstructure M₀}
    (hT : Valid T .proper A) (hT' : Valid (withAperture T γ' t' c') .proper A)
    (hlt : γ' < T.aperture) {y : Pt[n + 1, r]} (hy : y ∈ A) (hc : Collapsed T y) :
    transform (withAperture T γ' t' c') y ∉ transform T '' A := by
  classical
  let T' := withAperture T γ' t' c'
  rintro ⟨z, hz, he⟩
  have hn : ¬ Collapsed T z := fun h =>
    transform_withAperture_ne_of_collapsed (S := S) hT hT' hlt hz hy h he.symm
  have hsame : transform T' z = transform T z := transform_withAperture_eq (S := S) hlt hn
  have hl : InLocus T' y := hc.1
  by_cases hc' : Collapsed T' y
  · rw [← hsame, collapsed_transform_eq (S := S) hc'] at he
    have hn' : ¬ Collapsed T' z := fun h => hn (collapsed_of_withAperture (S := S) hlt h)
    by_cases hl' : InLocus T' z <;>
      simp [IntegrationTCVF.Section4.Centripetal.transform, hn', hl'] at he
  · have hleft : transform T' y =
        Sum.inl (Function.update y.1 T.coord (y.1 T.coord - T.focus y), y.2) := by
      rw [IntegrationTCVF.Section4.Centripetal.transform, ite_eq_right hc', ite_eq_left hl]
      rfl
    have hyLift := IntegrationTCVF.Section4.Centripetal.transform_eq_inl_iff.mp hleft
    have hzLift := IntegrationTCVF.Section4.Centripetal.transform_eq_inl_iff.mp
      (hsame.trans (he.trans hleft))
    have hzy := IntegrationTCVF.Section4.Centripetal.lift_injOn T' hT' hz hy
      (hzLift.2.trans hyLift.2.symm)
    exact hn (hzy.symm ▸ hc)

/-- **Remark 4.10.** The new image of the fiber over an old collapsed point is the translated
annulus (the first clause) together with the point carrying the smaller aperture's tag. -/
theorem Centripetal.transform_withAperture_collapsed_fiber_image {S : SortedSubstructure M₀}
    (hT : Valid T .proper A) (hT' : Valid (withAperture T γ' t' c') .proper A)
    (hlt : γ' < T.aperture) {y : Pt[n + 1, r]} (hy : y ∈ A) (hc : Collapsed T y) :
    transform (withAperture T γ' t' c') '' {w ∈ A | transform T w = transform T y} =
      insert (Sum.inr (T.coord.removeNth y.1, Fin.snoc y.2 (t' * rv O (y.1 T.coord))))
        ((fun d : K => Sum.inl (Function.update y.1 T.coord d, y.2)) ''
          {d | O.valuation d < collapseRadius T y ∧
            collapseRadius (withAperture T γ' t' c') y ≤ O.valuation d}) := by
  classical
  let T' := withAperture T γ' t' c'
  let tag : Pt[n + 1, r] ⊕ Pt[n, r + 1] :=
    Sum.inr (T.coord.removeNth y.1, Fin.snoc y.2 (t' * rv O (y.1 T.coord)))
  let shift (d : K) : Pt[n + 1, r] ⊕ Pt[n, r + 1] :=
    Sum.inl (Function.update y.1 T.coord d, y.2)
  let pt (d : K) : Pt[n + 1, r] := (Function.update y.1 T.coord (d + T.focus y), y.2)
  have hdisc := IntegrationTCVF.Section4.Centripetal.collapsed_fiber_eq_openDisc (S := S) hT hy hc
  have hpoint (d : K) (hd : O.valuation d < collapseRadius T y) :
      (pt d ∈ A ∧ transform T (pt d) = transform T y) ∧
      transform T' (pt d) = if O.valuation d < collapseRadius T' y then tag else shift d := by
    have hwDisc : d + T.focus y ∈ {a : K | O.valuation (a - T.focus y) < collapseRadius T y} :=
      by simpa using hd
    have hw' := hwDisc
    rw [← hdisc] at hw'
    have hw : pt d ∈ A ∧ transform T (pt d) = transform T y := hw'
    have hrv : rv O ((pt d).1 T.coord) = rv O (y.1 T.coord) := by
      rw [← hT.regular _ hw.1, ← hT.regular y hy]
    have hl : InLocus T' (pt d) := by
      obtain ⟨_, hpoly⟩ := mem_collapse_disc (S := S) hT hy hc hwDisc
      change rvLabel O (pt d) ∈ T.locus
      rw [hpoly]
      exact hc.1
    have hsub : (pt d).1 T.coord - T.focus (pt d) = d := by
      rw [show T.focus (pt d) = T.focus y from hT.focus_update y _]
      simp [pt]
    have hrad : collapseRadius T' (pt d) = collapseRadius T' y := by
      change O.valuation ((pt d).1 T.coord) * γ' = O.valuation (y.1 T.coord) * γ'
      rw [← unsignedValue_rv, hrv, unsignedValue_rv]
    have hsmall : Collapsed T' (pt d) ↔ O.valuation d < collapseRadius T' y := by
      change (InLocus T' (pt d) ∧ IntegrationTCVF.Section4.SameClass O
        (collapseRadius T' (pt d)) ((pt d).1 T.coord) (T.focus (pt d))) ↔ _
      rw [and_iff_right hl, IntegrationTCVF.Section4.sameClass_iff
        (collapseRadius_ne_zero (S := S) hT' hw.1), hsub, hrad]
    refine ⟨hw, ?_⟩
    by_cases hd' : O.valuation d < collapseRadius T' y
    · rw [ite_eq_left hd', collapsed_transform_eq (S := S) (hsmall.mpr hd')]
      change Sum.inr (α := Pt[n + 1, r])
        ((T.coord.removeNth (pt d).1, Fin.snoc y.2 (t' * rv O ((pt d).1 T.coord))) :
          Pt[n, r + 1]) = tag
      rw [hrv]
      simp [pt, tag]
    · rw [ite_eq_right hd', IntegrationTCVF.Section4.Centripetal.transform,
        ite_eq_right (fun h => hd' (hsmall.mp h)), ite_eq_left hl]
      change Sum.inl (Function.update (pt d).1 T.coord ((pt d).1 T.coord -
        T.focus (pt d)), y.2) = shift d
      rw [hsub]
      simp [pt, shift, Function.update_idem]
  ext p
  change p ∈ transform T' '' {w ∈ A | transform T w = transform T y} ↔
    p ∈ insert tag (shift '' {d | O.valuation d < collapseRadius T y ∧
      collapseRadius T' y ≤ O.valuation d})
  simp only [mem_insert_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hw, hwy⟩, rfl⟩
    have hcw : Collapsed T w := by
      by_contra hn
      rw [collapsed_transform_eq (S := S) hc] at hwy
      by_cases hl : InLocus T w <;>
        simp [IntegrationTCVF.Section4.Centripetal.transform, hn, hl] at hwy
    obtain ⟨hrest, htags⟩ := Prod.mk.inj (Sum.inr.inj
      ((collapsed_transform_eq (S := S) hcw).symm.trans
        (hwy.trans (collapsed_transform_eq (S := S) hc))))
    have hlabels : w.2 = y.2 := funext fun j => by
      simpa using congrFun htags (Fin.castSucc j)
    let d := w.1 T.coord - T.focus y
    have hwEq : w = pt d := by
      refine Prod.ext ?_ hlabels
      change w.1 = Function.update y.1 T.coord (d + T.focus y)
      rw [sub_add_cancel]
      rw [← Fin.insertNth_removeNth, ← hrest, Fin.insertNth_self_removeNth]
    have hw' : d + T.focus y ∈ {a : K | let v := (Function.update y.1 T.coord a, y.2)
        v ∈ A ∧ transform T v = transform T y} := by
      change pt d ∈ A ∧ transform T (pt d) = transform T y
      rw [← hwEq]
      exact ⟨hw, hwy⟩
    have hd : O.valuation d < collapseRadius T y := by
      have h := hdisc ▸ hw'
      simpa only [mem_ofPred_eq, add_sub_cancel_right] using h
    rw [hwEq, (hpoint d hd).2]
    split_ifs with hd'
    · exact Or.inl rfl
    · exact Or.inr ⟨d, ⟨hd, le_of_not_gt hd'⟩, rfl⟩
  · rintro (rfl | ⟨d, ⟨hd, hd'⟩, rfl⟩)
    · have hp : O.valuation (0 : K) < collapseRadius T' y := by
        rw [map_zero]
        exact zero_lt_iff.mpr (collapseRadius_ne_zero (S := S) hT' hy)
      have hle : collapseRadius T' y ≤ collapseRadius T y :=
        mul_le_mul_of_nonneg_left hlt.le zero_le
      obtain ⟨hw, he⟩ := hpoint 0 (hp.trans_le hle)
      exact ⟨pt 0, hw, he.trans (ite_eq_left hp)⟩
    · obtain ⟨hw, he⟩ := hpoint d hd
      exact ⟨pt d, hw, he.trans (ite_eq_right (not_lt_of_ge hd'))⟩

/-- **Remark 4.10.** The union of the annuli and new collapsed points over all old collapsed
points is exactly the new-minus-old image. -/
theorem Centripetal.transform_withAperture_image_diff {S : SortedSubstructure M₀}
    (hT : Valid T .proper A) (hT' : Valid (withAperture T γ' t' c') .proper A)
    (hlt : γ' < T.aperture) :
    transform (withAperture T γ' t' c') '' A \ transform T '' A =
      ⋃ y ∈ {y ∈ A | Collapsed T y},
        insert (Sum.inr (T.coord.removeNth y.1, Fin.snoc y.2 (t' * rv O (y.1 T.coord))))
          ((fun d : K => Sum.inl (Function.update y.1 T.coord d, y.2)) ''
            {d | O.valuation d < collapseRadius T y ∧
              collapseRadius (withAperture T γ' t' c') y ≤ O.valuation d}) := by
  let T' := withAperture T γ' t' c'
  ext p
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
    have hc : Collapsed T y := by
      by_contra hn
      have he : transform T' y = transform T y := transform_withAperture_eq (S := S) hlt hn
      exact hnot ⟨y, hy, he.symm⟩
    refine ⟨y, ⟨hy, hc⟩, ?_⟩
    rw [← IntegrationTCVF.Section4.Centripetal.transform_withAperture_collapsed_fiber_image
      (S := S) hT hT' hlt hy hc]
    exact ⟨y, ⟨hy, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hc⟩, hp⟩
    rw [← IntegrationTCVF.Section4.Centripetal.transform_withAperture_collapsed_fiber_image
      (S := S) hT hT' hlt hy hc] at hp
    obtain ⟨w, ⟨hw, hwy⟩, rfl⟩ := hp
    have hcw : Collapsed T w := by
      by_contra hn
      have he : transform T' w = transform T w := transform_withAperture_eq (S := S) hlt hn
      exact transform_withAperture_ne_of_collapsed (S := S) hT hT' hlt hy hw hc (he.trans hwy)
    exact ⟨⟨w, hw, rfl⟩,
      transform_withAperture_notMem_of_collapsed (S := S) hT hT' hlt hw hcw⟩

end Aperture

section Relative

variable {n r r' : ℕ}

/-- **Definition 4.21.** A relatively unary map is relatively special covariant when its unary
restriction on each nonempty fiber is special covariant of the given kind over the term-generated
base obtained by adjoining the fixed field coordinates. The fiber retains all old `RV` labels
and its map retains all output `RV` labels. -/
@[expose]
def IsRelativelySpecialCovariantOn {S : SortedSubstructure M₀}
    (kind : IntegrationTCVF.Section4.SpecialKind) (i : Fin (n + 1)) (A : Set Pt[n + 1, r])
    (G : Pt[n + 1, r] → Pt[n + 1, r']) : Prop :=
  IntegrationTCVF.Section4.RelativelyUnaryOn i A G ∧
    ∀ a ∈ (fun y : Pt[n + 1, r] => i.removeNth y.1) '' A,
      IntegrationTCVF.Section4.IsSpecialCovariant
        (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)) kind
        {z : Pt[1, r] | (i.insertNth (z.1 0) a, z.2) ∈ A}
        (fun z => let w := G (i.insertNth (z.1 0) a, z.2)
                  ((fun _ : Fin 1 => w.1 i), w.2))

/-- A relatively special covariant map fixes the other field coordinates on its source. -/
theorem IsRelativelySpecialCovariantOn.relativelyUnaryOn {S : SortedSubstructure M₀}
    {kind : IntegrationTCVF.Section4.SpecialKind} {i : Fin (n + 1)} {A : Set Pt[n + 1, r]}
    {G : Pt[n + 1, r] → Pt[n + 1, r']}
    (hG : IntegrationTCVF.Section4.IsRelativelySpecialCovariantOn (S := S) kind i A G) :
    IntegrationTCVF.Section4.RelativelyUnaryOn i A G :=
  hG.1

/-- The identity is relatively special covariant if every nonempty unary fiber is an admissible
domain for the chosen kind. -/
theorem IsRelativelySpecialCovariantOn.id {S : SortedSubstructure M₀}
    {kind : IntegrationTCVF.Section4.SpecialKind} {i : Fin (n + 1)} {A : Set Pt[n + 1, r]}
    (hA : ∀ a ∈ (fun y : Pt[n + 1, r] => i.removeNth y.1) '' A,
      IntegrationTCVF.Section4.SpecialKind.Domain O kind
        {z : Pt[1, r] | (i.insertNth (z.1 0) a, z.2) ∈ A}) :
    IntegrationTCVF.Section4.IsRelativelySpecialCovariantOn (S := S) kind i A id := by
  refine ⟨fun _ _ _ _ => rfl, fun a ha => ?_⟩
  refine IntegrationTCVF.Section4.IsSpecialCovariant.congr
    (IntegrationTCVF.Section4.IsSpecialCovariant.id _ (hA a ha)) ?_
  intro z _
  refine Prod.ext (funext fun j => ?_) rfl
  rw [Fin.fin_one_eq_zero j]
  simp

end Relative

end IntegrationTCVF.Section4
