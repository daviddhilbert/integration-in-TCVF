module

public import TCVFSection4.SpecialCovariant

/-!
# Remark 4.10 · Images of proper centripetal transformations

Remark 4.10: if `η` is a proper centripetal transformation on `A` of aperture `(γ, t)`, then
`η(A)` is proper invariant and doubly bounded (`Centripetal.isProperInvariant_transform_inl`,
`Centripetal.isProperInvariant_transform_inr`, for the two summands of the disjoint union), and
`η(A) = η'(A)` for a transformation `η'` that differs only by a larger aperture `γ'` exactly when
the second clause of (CT) does not occur (`Centripetal.transform_image_eq_iff`).

The same holds for the lift (`Centripetal.isProperInvariant_lift_image`), which is the domain of
the next step of a special covariant bijection; the statements about `η(A)` are read off from it.

The proof: the radii `α_𝔭`, `β_𝔭` are bounded away from `∞` uniformly in `𝔭` by Lemma 2.31
(`Centripetal.exists_radius_bound`). For `ρ` below these bounds, the radius of invariance of `A`,
the lower bound `δ` of the values of `A_VF` and `δ · γ`, the open polydisc of radius `ρ` around a
point of the image consists of images: around `(a - λ(x), x)` the preimage of `(a', x')` is
`(a' + λ(x'), x')`, which stays in `𝔭 ∩ A` by the covariance of `λ` and the invariance of
`𝔭 ∩ A`, and stays in the same clause because `ρ ≤ γ_𝔭` (in the second clause also because
`β_𝔭 ≤ rad(pr_1(𝔭))`, `Centripetal.radiusFocus_le`).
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
  {E : Type u} {P : E → RV0 O → RV0 O} {n r : ℕ} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

namespace Centripetal

variable {T : Centripetal O n r} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}

/-- The points of the `RV`-polydisc `u` in `A`. -/
@[expose]
def polydiscPart (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (u : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O)) : Set (Fin (n + 1) → K) :=
  {a | (a, u.2) ∈ A ∧ rv O ∘ a = u.1}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A point close to a point of `𝔭 ∩ A` (radius `β_𝔭` in the moved coordinate, `α_𝔭` in the
others) is in `𝔭 ∩ A`. -/
theorem mem_polydiscPart {kind : SpecialKind} (hT : T.Valid kind A) {y} (hy : y ∈ A)
    (hl : T.InLocus y) {a : Fin (n + 1) → K}
    (hc : SameClass O (T.radiusFocus (polydiscRVMap O y)) (a T.coord) (y.1 T.coord))
    (ho : ∀ j ≠ T.coord, SameClass O (T.radiusOther (polydiscRVMap O y)) (a j) (y.1 j)) :
    a ∈ polydiscPart A (polydiscRVMap O y) := by
  have hy' : y.1 ∈ polydiscPart A (polydiscRVMap O y) := ⟨hy, rfl⟩
  refine (isInvariant_iff.mp (hT.invariant _ hl) y.1 a fun j => ?_).mp hy'
  by_cases hj : j = T.coord
  · subst hj
    simpa using hc.symm
  · simpa [hj] using (ho j hj).symm

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The focus at a point close to a point of `𝔭 ∩ A` in the other coordinates is `β_𝔭`-close. -/
theorem focus_sameClass {kind : SpecialKind} (hT : T.Valid kind A) {y} (hy : y ∈ A)
    (hl : T.InLocus y) {a : Fin (n + 1) → K}
    (ho : ∀ j ≠ T.coord, SameClass O (T.radiusOther (polydiscRVMap O y)) (a j) (y.1 j)) :
    SameClass O (T.radiusFocus (polydiscRVMap O y)) (T.focus (a, y.2)) (T.focus y) := by
  classical
  let a' := Function.update a T.coord (y.1 T.coord)
  have ha' : a' ∈ polydiscPart A (polydiscRVMap O y) := by
    refine mem_polydiscPart hT hy hl (by simp [a', sameClass_refl]) fun j hj => ?_
    simpa [a', Function.update_of_ne hj] using ho j hj
  have hfoc : T.focus (a', y.2) = T.focus (a, y.2) := hT.focus_update (a, y.2) _
  rw [← hfoc]
  have hcov := hT.covariant _ hl a' ha' y.1 ⟨hy, rfl⟩ (fun j => ?_) ()
  · exact hcov
  · by_cases hj : j = T.coord
    · subst hj
      simp [a', sameClass_refl]
    · simpa [a', hj, Function.update_of_ne hj] using ho j hj

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `β_𝔭 ≤ rad(pr_1(𝔭))` on a polydisc of a set without zero coordinates. -/
theorem radiusFocus_le {kind : SpecialKind} (hT : T.Valid kind A) {y} (hy : y ∈ A)
    (hl : T.InLocus y) (hy0 : y.1 T.coord ≠ 0) :
    T.radiusFocus (polydiscRVMap O y) ≤ O.valuation (y.1 T.coord) := by
  classical
  by_contra! hlt
  have hmem := mem_polydiscPart hT hy hl (a := Function.update y.1 T.coord 0)
    (by simp only [Function.update_self]; exact Or.inl (by simpa using hlt))
    (fun j hj => by simp [Function.update_of_ne hj, sameClass_refl])
  have := congrFun hmem.2 T.coord
  simp only [Function.comp_apply, Function.update_self, map_zero, polydiscRVMap] at this
  exact hy0 ((rv_eq_zero_iff O).mp this.symm)

/-- The `RV`-data `(u, x)` of a polydisc, as one tuple of `RV^{(n+1)+r}`. -/
@[expose]
def joinRV (u : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O)) : Fin (n + 1 + r) → RV0 O :=
  Fin.appendEquiv (n + 1) r u

/-- The tuple of `RV^{(n+1)+r}` split into the two blocks. -/
@[expose]
def splitRV (w : Fin (n + 1 + r) → RV0 O) : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) :=
  (Fin.appendEquiv (n + 1) r).symm w

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem splitRV_joinRV (u : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O)) : splitRV (joinRV u) = u :=
  (Fin.appendEquiv (n + 1) r).symm_apply_apply u

/-- The graph of a radius function of a definable centripetal transformation, in the coding of
Lemma 2.31. -/
theorem valueGraphDefinable_radius {S : SortedSubstructure M₀}
    {g : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) → O.ValueGroup}
    (h : MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := (Fin (n + 1) ⊕ Fin r) ⊕ Unit)
      (fun _ t => (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr) ∈ T.locus ∧
        unsignedValue O (t (Sum.inr ())) = g (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr))) :
    ValueGraphDefinable (L := L) O P {w | splitRV w ∈ T.locus} (fun w => g (splitRV w)) := by
  have h' := MixedPred.toTop h
  refine valueGraphDefinable_of_mixedPred ((h'.comap id
    (Sum.elim (Sum.elim (fun i => Fin.castSucc (Fin.castAdd r i))
      (fun j => Fin.castSucc (Fin.natAdd (n + 1) j))) (fun _ => Fin.last _))).congr
    fun v t => Iff.rfl)

/-- **Lemma 2.31 for the radii**: the radii `α_𝔭`, `β_𝔭` of a proper definable centripetal
transformation are bounded away from `∞` uniformly in `𝔭`. -/
theorem exists_radius_bound {S : SortedSubstructure M₀} (I : CovarianceInputs (L := L) O P F)
    (hT : T.Valid .proper A) (hdef : CentripetalDefinable S T) :
    ∃ ε : O.ValueGroup, ε ≠ 0 ∧
      ∀ u ∈ T.locus, ε ≤ T.radiusOther u ∧ ε ≤ T.radiusFocus u := by
  obtain ⟨-, hrad, hAi, hAdb⟩ := hT.kind_spec
  -- the polydiscs of the locus form a doubly bounded set
  have hU : IsDoublyBoundedRV O {w : Fin (n + 1 + r) → RV0 O | splitRV w ∈ T.locus} := by
    obtain ⟨δ, hδ, hδb⟩ := (isDoublyBoundedVF_iff _).mp hAdb
    obtain ⟨ε, hε, hεb⟩ := (isDoublyBoundedRV_iff _).mp hAi.doublyBounded
    have hm : min δ ε ≠ 0 := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε)).ne'
    refine (isDoublyBoundedRV_iff _).mpr ⟨min δ ε, hm, fun w hw j => ?_⟩
    obtain ⟨y, hy, hyw⟩ := hT.locus_subset hw
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have h1 : w (Fin.castAdd r i) = rv O (y.1 i) := (congrFun (congrArg Prod.fst hyw) i).symm
      rw [h1, unsignedValue_rv]
      have hb := hδb y.1 ⟨y, hy, rfl⟩ i
      exact ⟨(min_le_left _ _).trans hb.1,
        hb.2.trans (inv_anti₀ (zero_lt_iff.mpr hm) (min_le_left _ _))⟩
    · have h1 : w (Fin.natAdd (n + 1) i) = y.2 i := (congrFun (congrArg Prod.snd hyw) i).symm
      rw [h1]
      have hb := hεb y.2 ⟨y, hy, rfl⟩ i
      exact ⟨(min_le_right _ _).trans hb.1,
        hb.2.trans (inv_anti₀ (zero_lt_iff.mpr hm) (min_le_right _ _))⟩
  obtain ⟨ε₁, hε₁, hb₁⟩ := I.value_bound _ _ hU (fun w hw => (hrad _ hw).1)
    (valueGraphDefinable_radius hdef.radiusOther)
  obtain ⟨ε₂, hε₂, hb₂⟩ := I.value_bound _ _ hU (fun w hw => (hrad _ hw).2)
    (valueGraphDefinable_radius hdef.radiusFocus)
  refine ⟨min ε₁ ε₂, (lt_min (zero_lt_iff.mpr hε₁) (zero_lt_iff.mpr hε₂)).ne', fun u hu => ?_⟩
  have hu' : splitRV (joinRV u) ∈ T.locus := by rwa [splitRV_joinRV]
  have h1 := (hb₁ _ ⟨joinRV u, hu', rfl⟩ ()).1
  have h2 := (hb₂ _ ⟨joinRV u, hu', rfl⟩ ()).1
  simp only [splitRV_joinRV] at h1 h2
  exact ⟨(min_le_left _ _).trans h1, (min_le_right _ _).trans h2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The closure step of Remark 4.10: points near a point of the image of the lift, at a radius
below the bounds of the radii, of the invariance of `A`, of `δ` and of `δ · γ`, are images. -/
theorem lift_mem_image_of_close {kind : SpecialKind} [CharZero K] (hT : T.Valid kind A)
    {ε δ γA : O.ValueGroup}
    (hεb : ∀ u ∈ T.locus, ε ≤ T.radiusOther u ∧ ε ≤ T.radiusFocus u)
    (hδb : ∀ y ∈ A, ∀ i, δ ≤ O.valuation (y.1 i))
    (hinvA : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => γA) (vfFiber A t))
    {ρ : O.ValueGroup} (hρ0 : ρ ≠ 0) (hργ : ρ ≤ γA) (hρδ : ρ ≤ δ) (hρε : ρ ≤ ε)
    (hρc : ρ ≤ δ * T.aperture) {y} (hy : y ∈ A) {w' : Fin (n + 1) → K}
    (hw' : w' ∈ openPolydisc O (T.lift y).1 ρ) : (w', (T.lift y).2) ∈ T.lift '' A := by
  classical
  have hρpos := zero_lt_iff.mpr hρ0
  have hγA := (hρpos.trans_le hργ).ne'
  have hγ0 := right_ne_zero_of_mul (hρpos.trans_le hρc).ne'
  have hy0 : ∀ i, y.1 i ≠ 0 := fun i h0 => by
    have := hδb y hy i
    rw [h0, map_zero] at this
    exact (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hρ0) hρδ)) (le_antisymm this zero_le)
  have hwj : ∀ j ≠ T.coord, (T.lift y).1 j = y.1 j := fun j hj => by
    simp [lift, Function.update_of_ne hj]
  have hclose : ∀ j ≠ T.coord, O.valuation (w' j - y.1 j) < ρ := fun j hj => by
    have := hw' j
    rwa [hwj j hj] at this
  by_cases hl : T.InLocus y
  swap
  · -- off the locus nothing moves
    have hcol : ¬ T.Collapsed y := fun h => hl h.1
    have hly : T.lift y = (y.1, Fin.snoc y.2 (rv O 1)) := by
      refine Prod.ext ?_ (by simp [lift, hcol])
      funext i
      by_cases hi : i = T.coord
      · subst hi
        simp [lift, hcol, hl]
      · simp [lift, Function.update_of_ne hi]
    rw [hly] at hw' ⊢
    have hw'A : (w', y.2) ∈ A := (isInvariant_const_iff hγA).mp (hinvA y.2) y.1 hy
      (openPolydisc_mono _ hργ hw')
    have hpoly : polydiscRVMap O (w', y.2) = polydiscRVMap O y := by
      refine Prod.ext (funext fun i => ?_) rfl
      exact (rv_eq_rv_iff_valuation O (hy0 i)).mpr
        (lt_of_lt_of_le ((hw' i).trans_le hρδ) (hδb y hy i))
    have hl' : ¬ T.InLocus (w', y.2) := by
      simp only [InLocus, hpoly]
      exact hl
    have hcol' : ¬ T.Collapsed (w', y.2) := fun h => hl' h.1
    refine ⟨(w', y.2), hw'A, Prod.ext ?_ (by simp [lift, hcol'])⟩
    funext i
    by_cases hi : i = T.coord
    · subst hi
      simp [lift, hcol', hl']
    · simp [lift, Function.update_of_ne hi]
  -- on the locus
  set u := polydiscRVMap O y with hu
  have hu_mem : u ∈ T.locus := hl
  obtain ⟨hεα, hεβ⟩ := hεb u hu_mem
  have hβ0 := (hρpos.trans_le (hρε.trans hεβ)).ne'
  have hβle : T.radiusFocus u ≤ O.valuation (y.1 T.coord) := radiusFocus_le hT hy hl (hy0 T.coord)
  have hother : ∀ j ≠ T.coord, SameClass O (T.radiusOther u) (w' j) (y.1 j) := fun j hj =>
    Or.inl (lt_of_lt_of_le (hclose j hj) (hρε.trans hεα))
  -- the focus at the new point
  set μ := T.focus (w', y.2) with hμ
  have hμf : O.valuation (μ - T.focus y) < T.radiusFocus u :=
    (sameClass_iff hβ0).mp (focus_sameClass hT hy hl hother)
  have hγp0 : O.valuation (y.1 T.coord) * T.aperture ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr (hy0 T.coord)) hγ0
  have hργp : ρ ≤ O.valuation (y.1 T.coord) * T.aperture :=
    hρc.trans (mul_le_mul_of_nonneg_right (hδb y hy T.coord) zero_le)
  have hwc := hw' T.coord
  by_cases hcol : T.Collapsed y
  · -- second clause
    have hwy : (T.lift y).1 T.coord = y.1 T.coord - T.focus y * (1 - T.liftPoint) := by
      simp [lift, hcol]
    rw [hwy] at hwc
    set b := w' T.coord + μ * (1 - T.liftPoint) with hb
    have hcv : O.valuation (T.liftPoint) = T.aperture := by
      rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value]
    have h1c : O.valuation (1 - T.liftPoint) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le (by simp) ?_)
      rw [hcv]
      exact hT.aperture_le
    have hbc : O.valuation (b - y.1 T.coord) < T.radiusFocus u := by
      have : b - y.1 T.coord = (w' T.coord - (y.1 T.coord - T.focus y * (1 - T.liftPoint))) +
          (μ - T.focus y) * (1 - T.liftPoint) := by rw [hb]; ring
      rw [this]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · exact lt_of_lt_of_le hwc (hρε.trans hεβ)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' h1c) hμf
    set y' : (Fin (n + 1) → K) × (Fin r → RV0 O) := (Function.update w' T.coord b, y.2) with hy'
    have hy'mem : y'.1 ∈ polydiscPart A u := mem_polydiscPart hT hy hl
      (by simp only [y', Function.update_self]; exact Or.inl hbc)
      (fun j hj => by simp only [y', Function.update_of_ne hj]; exact hother j hj)
    have hpoly' : polydiscRVMap O y' = u := Prod.ext hy'mem.2 rfl
    have hl' : T.InLocus y' := by simp only [InLocus, hpoly']; exact hu_mem
    have hfoc' : T.focus y' = μ := hT.focus_update (w', y.2) b
    have hval' : O.valuation (y'.1 T.coord) = O.valuation (y.1 T.coord) := by
      rw [← unsignedValue_rv, ← unsignedValue_rv]
      exact congrArg _ (congrFun (congrArg Prod.fst hpoly') T.coord)
    have hcol' : T.Collapsed y' := by
      refine ⟨hl', ?_⟩
      rw [collapseRadius, hval', sameClass_iff hγp0, hfoc']
      simp only [y', Function.update_self]
      have hcy := (sameClass_iff hγp0).mp hcol.2
      have hcv' : O.valuation ((T.focus y - μ) * T.liftPoint) <
          O.valuation (y.1 T.coord) * T.aperture := by
        rw [map_mul, hcv]
        refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr hγ0)
        rw [← Valuation.map_neg, neg_sub]
        exact lt_of_lt_of_le hμf hβle
      have : b - μ = (w' T.coord - (y.1 T.coord - T.focus y * (1 - T.liftPoint))) +
          (y.1 T.coord - T.focus y) + (T.focus y - μ) * T.liftPoint := by rw [hb]; ring
      rw [this]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt
        (Valuation.map_add _ _ _) (max_lt (lt_of_lt_of_le hwc hργp) ?_)) hcv')
      simpa [collapseRadius] using hcy
    refine ⟨y', ⟨hy'mem.1, ?_⟩⟩
    have hlift' : T.lift y' = (Function.update y'.1 T.coord
        (y'.1 T.coord - μ * (1 - T.liftPoint)), Fin.snoc y'.2 (rv O 2)) := by
      simp only [lift, ite_eq_left hcol', hfoc']
    have hly : (T.lift y).2 = Fin.snoc y.2 (rv O 2) := by simp only [lift, ite_eq_left hcol]
    rw [hlift', hly]
    refine Prod.ext ?_ rfl
    simp only [y', Function.update_self, Function.update_idem, hb]
    rw [show w' T.coord + μ * (1 - T.liftPoint) - μ * (1 - T.liftPoint) = w' T.coord by ring]
    exact Function.update_eq_self _ _
  · -- first clause
    have hwy : (T.lift y).1 T.coord = y.1 T.coord - T.focus y := by simp [lift, hcol, hl]
    rw [hwy] at hwc
    set b := w' T.coord + μ with hb
    have hbc : O.valuation (b - y.1 T.coord) < T.radiusFocus u := by
      have : b - y.1 T.coord = (w' T.coord - (y.1 T.coord - T.focus y)) + (μ - T.focus y) := by
        rw [hb]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_lt_of_le hwc (hρε.trans hεβ)) hμf)
    set y' : (Fin (n + 1) → K) × (Fin r → RV0 O) := (Function.update w' T.coord b, y.2) with hy'
    have hy'mem : y'.1 ∈ polydiscPart A u := mem_polydiscPart hT hy hl
      (by simp only [y', Function.update_self]; exact Or.inl hbc)
      (fun j hj => by simp only [y', Function.update_of_ne hj]; exact hother j hj)
    have hpoly' : polydiscRVMap O y' = u := Prod.ext hy'mem.2 rfl
    have hl' : T.InLocus y' := by simp only [InLocus, hpoly']; exact hu_mem
    have hfoc' : T.focus y' = μ := hT.focus_update (w', y.2) b
    have hval' : O.valuation (y'.1 T.coord) = O.valuation (y.1 T.coord) := by
      rw [← unsignedValue_rv, ← unsignedValue_rv]
      exact congrArg _ (congrFun (congrArg Prod.fst hpoly') T.coord)
    have hcol' : ¬ T.Collapsed y' := by
      rintro ⟨-, h⟩
      rw [collapseRadius, hval', sameClass_iff hγp0, hfoc'] at h
      simp only [y', Function.update_self, hb, add_sub_cancel_right] at h
      have hnot :
          ¬ O.valuation (y.1 T.coord - T.focus y) < O.valuation (y.1 T.coord) * T.aperture := by
        intro h'
        exact hcol ⟨hl, (sameClass_iff hγp0).mpr (by simpa [collapseRadius] using h')⟩
      have heq : O.valuation (w' T.coord) = O.valuation (y.1 T.coord - T.focus y) :=
        Valuation.map_eq_of_sub_lt _ (lt_of_lt_of_le hwc (hργp.trans (not_lt.mp hnot)))
      rw [heq] at h
      exact hnot h
    refine ⟨y', ⟨hy'mem.1, ?_⟩⟩
    have hlift' : T.lift y' = (Function.update y'.1 T.coord (y'.1 T.coord - μ),
        Fin.snoc y'.2 (rv O 1)) := by
      simp only [lift, ite_eq_right hcol', ite_eq_left hl', hfoc']
    have hly : (T.lift y).2 = Fin.snoc y.2 (rv O 1) := by simp only [lift, ite_eq_right hcol]
    rw [hlift', hly]
    refine Prod.ext ?_ rfl
    simp only [y', Function.update_self, Function.update_idem, hb, add_sub_cancel_right]
    exact Function.update_eq_self _ _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The value of the moved coordinate of the lift: it changes by at most the value of the
coordinate itself. -/
theorem valuation_lift_le {kind : SpecialKind} (hT : T.Valid kind A) {y} (hy : y ∈ A) :
    O.valuation ((T.lift y).1 T.coord) ≤ O.valuation (y.1 T.coord) := by
  classical
  have hfoc : T.InLocus y → O.valuation (T.focus y) = O.valuation (y.1 T.coord) := fun hl => by
    rw [← unsignedValue_rv, hT.focus_rv y hy hl, unsignedValue_rv]
  have h1c : O.valuation (1 - T.liftPoint) ≤ 1 := by
    refine (Valuation.map_sub _ _ _).trans (max_le (by simp) ?_)
    rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value]
    exact hT.aperture_le
  simp only [lift, Function.update_self]
  refine (Valuation.map_sub _ _ _).trans (max_le le_rfl ?_)
  split_ifs with hc hl
  · rw [map_mul, ← hfoc hc.1]
    exact mul_le_of_le_one_right' h1c
  · exact (hfoc hl).le
  · simp

/-- **Remark 4.10 for the lift**: the image of a proper invariant doubly bounded set under the
lift of a proper definable centripetal transformation is proper invariant and doubly bounded. -/
theorem isProperInvariant_lift_image {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (hT : T.Valid .proper A)
    (hdef : CentripetalDefinable S T) :
    IsProperInvariant O (T.lift '' A) ∧ IsDoublyBoundedVF O (Prod.fst '' (T.lift '' A)) := by
  classical
  obtain ⟨hγ0, -, hAi, hAdb⟩ := hT.kind_spec
  obtain ⟨ε, hε, hεb⟩ := exists_radius_bound I hT hdef
  obtain ⟨δ, hδ, hδb⟩ := (isDoublyBoundedVF_iff _).mp hAdb
  obtain ⟨γA, hγA, hinvA⟩ := hAi.radius
  obtain ⟨ε₀, hε₀, hε₀b⟩ := (isDoublyBoundedRV_iff _).mp hAi.doublyBounded
  have hδy : ∀ y ∈ A, ∀ i, δ ≤ O.valuation (y.1 i) ∧ O.valuation (y.1 i) ≤ δ⁻¹ :=
    fun y hy i => hδb y.1 ⟨y, hy, rfl⟩ i
  have hδγ0 : δ * T.aperture ≠ 0 := mul_ne_zero hδ hγ0
  have hδγ : δ * T.aperture ≤ δ := mul_le_of_le_one_right' hT.aperture_le
  set ρ := min (min γA δ) (min ε (δ * T.aperture)) with hρ
  have hρ0 : ρ ≠ 0 := (lt_min (lt_min (zero_lt_iff.mpr hγA) (zero_lt_iff.mpr hδ))
    (lt_min (zero_lt_iff.mpr hε) (zero_lt_iff.mpr hδγ0))).ne'
  have hclose := fun y (hy : y ∈ A) (w' : Fin (n + 1) → K) hw' =>
    lift_mem_image_of_close hT hεb (fun y hy i => (hδy y hy i).1) hinvA
      hρ0 ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) (w' := w') hy hw'
  -- the values of the coordinates of the image
  have hvals : ∀ y ∈ A, ∀ i, δ * T.aperture ≤ O.valuation ((T.lift y).1 i) ∧
      O.valuation ((T.lift y).1 i) ≤ δ⁻¹ := by
    intro y hy i
    by_cases hi : i = T.coord
    · subst hi
      refine ⟨?_, (valuation_lift_le hT hy).trans (hδy y hy _).2⟩
      have hy0 : y.1 T.coord ≠ 0 := fun h0 => hδ (le_antisymm (by
        simpa [h0] using (hδy y hy T.coord).1) zero_le)
      have hγp : δ * T.aperture ≤ O.valuation (y.1 T.coord) * T.aperture :=
        mul_le_mul_of_nonneg_right (hδy y hy _).1 zero_le
      have hγp0 : O.valuation (y.1 T.coord) * T.aperture ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hy0) hγ0
      simp only [lift, Function.update_self]
      split_ifs with hc hl
      · -- second clause: the value is `γ_𝔭`
        have hfoc : O.valuation (T.focus y) = O.valuation (y.1 T.coord) := by
          rw [← unsignedValue_rv, hT.focus_rv y hy hc.1, unsignedValue_rv]
        have hcv : O.valuation T.liftPoint = T.aperture := by
          rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value]
        have heq : y.1 T.coord - T.focus y * (1 - T.liftPoint) =
            (y.1 T.coord - T.focus y) + T.focus y * T.liftPoint := by ring
        rw [heq, Valuation.map_add_eq_of_lt_right]
        · rw [map_mul, hfoc, hcv]
          exact hγp
        · rw [map_mul, hfoc, hcv]
          exact (sameClass_iff hγp0).mp hc.2
      · -- first clause
        have hnc : ¬ SameClass O (O.valuation (y.1 T.coord) * T.aperture) (y.1 T.coord)
            (T.focus y) := fun h => hc ⟨hl, h⟩
        rw [sameClass_iff hγp0, not_lt] at hnc
        exact hγp.trans hnc
      · simpa using hδγ.trans (hδy y hy _).1
    · simp only [lift, Function.update_of_ne hi]
      exact ⟨hδγ.trans (hδy y hy i).1, (hδy y hy i).2⟩
  have hv2 : O.valuation (2 : K) ≤ 1 := by
    have : ((2 : O) : K) = 2 := by norm_cast
    rw [← this]
    exact O.valuation_le_one _
  have hv20 : O.valuation (2 : K) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
  refine ⟨⟨?_, ?_, ρ, hρ0, fun x' => (isInvariant_const_iff hρ0).mpr ?_⟩, ?_⟩
  · refine (isBoundedVF_iff _).mpr ⟨δ⁻¹, inv_ne_zero hδ, ?_⟩
    rintro a ⟨_, ⟨y, hy, rfl⟩, rfl⟩ i
    exact (hvals y hy i).2
  · set δ' := min ε₀ (min (O.valuation (2 : K)) 1) with hδ'
    have hδ'0 : δ' ≠ 0 := (lt_min (zero_lt_iff.mpr hε₀) (lt_min (zero_lt_iff.mpr hv20)
      zero_lt_one)).ne'
    have hδ'1 : δ' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have h1inv : 1 ≤ δ'⁻¹ := one_le_inv₀ (zero_lt_iff.mpr hδ'0) |>.mpr hδ'1
    refine (isDoublyBoundedRV_iff _).mpr ⟨δ', hδ'0, ?_⟩
    rintro t ⟨_, ⟨y, hy, rfl⟩, rfl⟩ j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [lift, Fin.snoc_last]
      split_ifs
      · rw [unsignedValue_rv]
        exact ⟨(min_le_right _ _).trans (min_le_left _ _), hv2.trans h1inv⟩
      · rw [unsignedValue_rv, map_one]
        exact ⟨hδ'1, h1inv⟩
    · simp only [lift, Fin.snoc_castSucc]
      have hb := hε₀b y.2 ⟨y, hy, rfl⟩ j
      exact ⟨(min_le_left _ _).trans hb.1,
        hb.2.trans (inv_anti₀ (zero_lt_iff.mpr hδ'0) (min_le_left _ _))⟩
  · rintro a ⟨y, hy, hya⟩ w' hw'
    have := hclose y hy w' (by rw [show (T.lift y).1 = a from congrArg Prod.fst hya]; exact hw')
    rwa [show (T.lift y).2 = x' from congrArg Prod.snd hya] at this
  · refine (isDoublyBoundedVF_iff _).mpr ⟨δ * T.aperture, hδγ0, ?_⟩
    rintro a ⟨_, ⟨y, hy, rfl⟩, rfl⟩ i
    exact ⟨(hvals y hy i).1, (hvals y hy i).2.trans (inv_anti₀ (zero_lt_iff.mpr hδγ0) hδγ)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The first summand of `η` is the lift with the clause coordinate `rv(1)` removed. -/
theorem transform_eq_inl_iff {y z} :
    T.transform y = .inl z ↔ ¬ T.Collapsed y ∧ T.lift y = (z.1, Fin.snoc z.2 (rv O 1)) := by
  classical
  by_cases hc : T.Collapsed y
  · simp [transform, hc]
  · by_cases hl : T.InLocus y
    · simp only [transform, hc, hl, ite_false, ite_true, Sum.inl.injEq, not_false_eq_true,
        true_and, lift]
      constructor
      · rintro rfl
        rfl
      · intro h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        refine Prod.ext h1 (funext fun j => ?_)
        simpa using congrFun h2 (Fin.castSucc j)
    · simp only [transform, hc, hl, ite_false, Sum.inl.injEq, not_false_eq_true, true_and, lift,
        sub_zero, Function.update_eq_self]
      constructor
      · rintro rfl
        rfl
      · intro h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        refine Prod.ext h1 (funext fun j => ?_)
        simpa using congrFun h2 (Fin.castSucc j)

/-- **Remark 4.10**: the part of `η(A)` given by the first and third clauses of (CT) is proper
invariant and doubly bounded. -/
theorem isProperInvariant_transform_inl {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (hT : T.Valid .proper A)
    (hdef : CentripetalDefinable S T) :
    IsProperInvariant O {z | Sum.inl z ∈ T.transform '' A} ∧
      IsDoublyBoundedVF O (Prod.fst '' {z | Sum.inl z ∈ T.transform '' A}) := by
  obtain ⟨⟨hb, hdb, ρ, hρ, hinv⟩, hvdb⟩ := isProperInvariant_lift_image I hT hdef
  have hmem : ∀ z, Sum.inl z ∈ T.transform '' A ↔ (z.1, Fin.snoc z.2 (rv O 1)) ∈ T.lift '' A := by
    intro z
    constructor
    · rintro ⟨y, hy, hyz⟩
      exact ⟨y, hy, (transform_eq_inl_iff.mp hyz).2⟩
    · rintro ⟨y, hy, hyz⟩
      refine ⟨y, hy, transform_eq_inl_iff.mpr ⟨fun hc => ?_, hyz⟩⟩
      have := congrFun (congrArg Prod.snd hyz) (Fin.last r)
      simp only [lift, Fin.snoc_last, ite_eq_left hc] at this
      exact rv_two_ne_rv_one O this
  have hfst : Prod.fst '' {z | Sum.inl z ∈ T.transform '' A} ⊆ Prod.fst '' (T.lift '' A) := by
    rintro a ⟨z, hz, rfl⟩
    exact ⟨_, (hmem z).mp hz, rfl⟩
  refine ⟨⟨?_, ?_, ρ, hρ, fun x => ?_⟩, ?_⟩
  · obtain ⟨β, hβ, hβb⟩ := (isBoundedVF_iff _).mp hb
    exact (isBoundedVF_iff _).mpr ⟨β, hβ, fun a ha i => hβb a (hfst ha) i⟩
  · obtain ⟨β, hβ, hβb⟩ := (isDoublyBoundedRV_iff _).mp hdb
    refine (isDoublyBoundedRV_iff _).mpr ⟨β, hβ, ?_⟩
    rintro t ⟨z, hz, rfl⟩ j
    have := hβb _ ⟨_, (hmem z).mp hz, rfl⟩ (Fin.castSucc j)
    simpa using this
  · refine (isInvariant_iff.mpr fun a b hab => ?_)
    have h := isInvariant_iff.mp (hinv (Fin.snoc x (rv O 1))) a b hab
    exact (hmem (a, x)).trans (h.trans (hmem (b, x)).symm)
  · obtain ⟨β, hβ, hβb⟩ := (isDoublyBoundedVF_iff _).mp hvdb
    exact (isDoublyBoundedVF_iff _).mpr ⟨β, hβ, fun a ha i => hβb a (hfst ha) i⟩

/-- **Remark 4.10**: the part of `η(A)` given by the second clause of (CT) (the moved coordinate
replaced by `t_𝔭`) is proper invariant and doubly bounded. -/
theorem isProperInvariant_transform_inr {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (hT : T.Valid .proper A)
    (hdef : CentripetalDefinable S T) :
    IsProperInvariant O {z | Sum.inr z ∈ T.transform '' A} ∧
      IsDoublyBoundedVF O (Prod.fst '' {z | Sum.inr z ∈ T.transform '' A}) := by
  classical
  obtain ⟨hγ0, hrad, hAi, hAdb⟩ := hT.kind_spec
  obtain ⟨⟨hb, hdb, ρ, hρ, hinv⟩, hvdb⟩ := isProperInvariant_lift_image I hT hdef
  obtain ⟨δ, hδ, hδb⟩ := (isDoublyBoundedVF_iff _).mp hAdb
  -- the values of the second clause
  have hinr : ∀ y z, T.transform y = .inr z ↔ T.Collapsed y ∧
      z = (T.coord.removeNth y.1, Fin.snoc y.2 (T.center * rv O (y.1 T.coord))) := by
    intro y z
    by_cases hc : T.Collapsed y
    · simp [transform, hc, eq_comm]
    · by_cases hl : T.InLocus y <;> simp [transform, hc, hl]
  have hrem : ∀ y, T.coord.removeNth (T.lift y).1 = T.coord.removeNth y.1 := fun y => by
    funext i
    simp [Fin.removeNth, lift]
  refine ⟨⟨?_, ?_, ρ, hρ, fun x => (isInvariant_const_iff hρ).mpr ?_⟩, ?_⟩
  · obtain ⟨β, hβ, hβb⟩ := (isBoundedVF_iff _).mp hb
    refine (isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩
    rintro a ⟨z, ⟨y, hy, hyz⟩, rfl⟩ i
    obtain ⟨-, rfl⟩ := (hinr y z).mp hyz
    have := hβb _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ (T.coord.succAbove i)
    simpa [Fin.removeNth, lift, Function.update_of_ne (Fin.succAbove_ne T.coord i)] using this
  · obtain ⟨β, hβ, hβb⟩ := (isDoublyBoundedRV_iff _).mp hdb
    have hm : min β (δ * T.aperture) ≠ 0 :=
      (lt_min (zero_lt_iff.mpr hβ) (zero_lt_iff.mpr (mul_ne_zero hδ hγ0))).ne'
    refine (isDoublyBoundedRV_iff _).mpr ⟨min β (δ * T.aperture), hm, ?_⟩
    rintro t ⟨z, ⟨y, hy, hyz⟩, rfl⟩ j
    obtain ⟨-, rfl⟩ := (hinr y z).mp hyz
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, map_mul, hT.center_value, unsignedValue_rv]
      have hyb := hδb y.1 ⟨y, hy, rfl⟩ T.coord
      refine ⟨(min_le_right _ _).trans ?_, ?_⟩
      · rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left hyb.1 zero_le
      · calc T.aperture * O.valuation (y.1 T.coord) ≤ O.valuation (y.1 T.coord) :=
              mul_le_of_le_one_left' hT.aperture_le
          _ ≤ δ⁻¹ := hyb.2
          _ ≤ (min β (δ * T.aperture))⁻¹ := inv_anti₀ (zero_lt_iff.mpr hm)
              ((min_le_right _ _).trans (mul_le_of_le_one_right' hT.aperture_le))
    · simp only [Fin.snoc_castSucc]
      have := hβb _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ (Fin.castSucc j)
      simp only [lift, Fin.snoc_castSucc] at this
      exact ⟨(min_le_left _ _).trans this.1,
        this.2.trans (inv_anti₀ (zero_lt_iff.mpr hm) (min_le_left _ _))⟩
  · rintro a ⟨y, hy, hya⟩ z' hz'
    obtain ⟨hc, hz⟩ := (hinr y _).mp hya
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    -- move the lifted point
    let w' : Fin (n + 1) → K := T.coord.insertNth ((T.lift y).1 T.coord) z'
    have hw' : w' ∈ openPolydisc O (T.lift y).1 ρ := by
      intro i
      by_cases hi : i = T.coord
      · subst hi
        simp [w', zero_lt_iff.mpr hρ]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have := hz' j
        simpa [w', Fin.removeNth, lift, Function.update_of_ne (Fin.succAbove_ne T.coord j)]
          using this
    obtain ⟨y', hy', hly'⟩ := (isInvariant_const_iff hρ).mp (hinv (T.lift y).2) _
      ⟨y, hy, rfl⟩ hw'
    have hc' : T.Collapsed y' := by
      by_contra hc'
      have := congrFun (congrArg Prod.snd hly') (Fin.last r)
      simp only [lift, Fin.snoc_last, ite_eq_right hc', ite_eq_left hc] at this
      exact rv_two_ne_rv_one O this.symm
    have h2 : y'.2 = y.2 := by
      funext j
      have := congrFun (congrArg Prod.snd hly') (Fin.castSucc j)
      simpa [lift] using this
    have hrv : rv O (y'.1 T.coord) = rv O (y.1 T.coord) := by
      rw [← hT.regular y' hy', ← hT.regular y hy, h2]
    refine ⟨y', hy', (hinr y' _).mpr ⟨hc', ?_⟩⟩
    rw [h2, hrv, ← hrem y', congrArg Prod.fst hly']
    simp [w']
  · obtain ⟨β, hβ, hβb⟩ := (isDoublyBoundedVF_iff _).mp hvdb
    refine (isDoublyBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩
    rintro a ⟨z, ⟨y, hy, hyz⟩, rfl⟩ i
    obtain ⟨-, rfl⟩ := (hinr y z).mp hyz
    have := hβb _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ (T.coord.succAbove i)
    simpa [Fin.removeNth, lift, Function.update_of_ne (Fin.succAbove_ne T.coord i)] using this

/-- The same centripetal transformation with another aperture `(γ', t')` and lift point `c'`. -/
@[expose]
def withAperture (T : Centripetal O n r) (γ' : O.ValueGroup) (t' : RV0 O) (c' : K) :
    Centripetal O n r :=
  { T with aperture := γ', center := t', liftPoint := c' }

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **Remark 4.10**: changing the aperture to a larger one (`γ' > γ` in the paper, `γ' < γ` in
Lean's order) does not change `η(A)` exactly when the second clause of (CT) does not occur. -/
theorem transform_image_eq_iff {kind : SpecialKind} (hT : T.Valid kind A) {γ' : O.ValueGroup}
    {t' : RV0 O} {c' : K} (hT' : (T.withAperture γ' t' c').Valid kind A) (hlt : γ' < T.aperture)
    (h0 : ∀ y ∈ A, y.1 T.coord ≠ 0) :
    (T.withAperture γ' t' c').transform '' A = T.transform '' A ↔ ∀ y ∈ A, ¬ T.Collapsed y := by
  classical
  set T' := T.withAperture γ' t' c'
  have hcol : ∀ y, T'.Collapsed y → T.Collapsed y := fun y ⟨hl, h⟩ =>
    ⟨hl, h.mono (mul_le_mul_of_nonneg_left hlt.le zero_le)⟩
  constructor
  · intro heq y hy hc
    have hmem : T.transform y ∈ T'.transform '' A := heq ▸ mem_image_of_mem _ hy
    obtain ⟨y', hy', hyy'⟩ := hmem
    have hty : T.transform y = .inr (T.coord.removeNth y.1,
        Fin.snoc y.2 (T.center * rv O (y.1 T.coord))) := by simp [transform, hc]
    rw [hty] at hyy'
    by_cases hc' : T'.Collapsed y'
    · simp only [transform, hc', ite_true, Sum.inr.injEq, Prod.mk.injEq] at hyy'
      obtain ⟨-, h2⟩ := hyy'
      have hy2 : y'.2 = y.2 := funext fun j => by
        simpa using congrFun h2 (Fin.castSucc j)
      have hlast := congrFun h2 (Fin.last r)
      simp only [Fin.snoc_last] at hlast
      have hreg' : y'.2 T.lead = rv O (y'.1 T.coord) := hT'.regular y' hy'
      have hrv : rv O (y'.1 T.coord) = rv O (y.1 T.coord) := by
        rw [← hreg', ← hT.regular y hy, hy2]
      change T'.center * rv O (y'.1 T.coord) = _ at hlast
      rw [hrv] at hlast
      have hv := congrArg (unsignedValue O) hlast
      simp only [map_mul, unsignedValue_rv] at hv
      change unsignedValue O t' * _ = unsignedValue O T.center * _ at hv
      rw [hT.center_value] at hv
      have hc'v : unsignedValue O t' = γ' := hT'.center_value
      rw [hc'v] at hv
      exact hlt.ne (mul_right_cancel₀ ((map_ne_zero _).mpr (h0 y hy)) hv)
    · by_cases hl' : T'.InLocus y' <;> simp [transform, hc', hl'] at hyy'
  · intro hno
    refine image_congr fun y hy => ?_
    have hc : ¬ T.Collapsed y := hno y hy
    have hc' : ¬ T'.Collapsed y := fun h => hc (hcol y h)
    by_cases hl : T.InLocus y
    · have hl' : T'.InLocus y := hl
      simp only [transform, hc, hc', hl, hl', ite_false, ite_true]
      rfl
    · have hl' : ¬ T'.InLocus y := hl
      simp only [transform, hc, hc', hl, hl', ite_false]

end Centripetal

end IntegrationTCVF.Section4
