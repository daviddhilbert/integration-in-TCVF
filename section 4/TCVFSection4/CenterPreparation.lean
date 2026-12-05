module

public import TCVFSection4.SpecialFamilies
public import TCVFSection4.ChainContinuity
public import TCVFSection4.ContinuousCovariance
public import TCVFSection4.ContinuousSpecial
public import TCVFSection4.SpecialCovariant

/-!
# Preparing the head coordinate along continuous centres

The head step of Proposition 4.13 prepares a definable, proper invariant, doubly bounded
`RV`-pullback along continuous centres. Each centre reads only the coordinates after the head
and the `RV`-coordinates. Its labels, truncated at `v(d)`, are constant on `RV`-polydiscs.

After regularization, a centripetal step moves the head where the centre shares its leading term
and has value at least `v(d)`. The step uses constant radii and collapses discs of radius strictly
less than `v(d)`. The surviving centres are translated by the same offset.

The chain has continuous foci frozen below the head and restricts to invariant subsets of the
domain. Their images are invariant at a common output radius. The domain and every subset
decided by the original polydisc and truncated head labels become `RV`-pullbacks. Radii and
apertures are values of nonzero base points satisfying definable conditions.
-/

public section

noncomputable section

/-!
## Truncated leading terms

In the head coordinate of Proposition 4.13 the leading terms `rv(x - c)` of the distances to the
centres `c` are read only down to the radius `δ = v(d)`: `truncRV d z` is a marker
`(rv(2), rv(1))` if `z` lies in the open disc of radius `δ` around `0`, and `(rv(1), rv(z))`
otherwise (a pair of nonzero `RV`-values, so that sets of labels stay doubly bounded).

* Equal truncated labels for all centres give equal leading terms for all centres, or two points
  in one open disc of radius `δ` (`truncRV_decide`); so they decide `δ`-invariant sets.
* Adding a term in the disc of radius `δ` around `0` does not change the label
  (`truncRV_add_of_lt`); off the `RV`-disc of the centre, the label of `x - c` is a function of
  `rv(x)` and of the label of `c` (`truncRV_sub_eq_of_off`).
* `CentersRVConst d c A`: the labels of the centres and of their differences are constant on the
  `RV`-polydiscs of `A`. `IsCenterPullback k d c B`: membership in `B` is decided by the
  `RV`-polydisc and the labels of `y_k - c_j(y)`; with no centres this says that `B` is an
  `RV`-pullback (`isCenterPullback_zero_iff`).
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 IntegrationTCVF.Section2
  IntegrationTCVF.Section3 Set

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The leading term of `z` truncated at the radius `v(d)`: a marker in the open disc of radius
`v(d)` around `0`, and `rv(z)` (tagged) outside it. -/
@[expose]
def truncRV (d z : K) : RV0 O × RV0 O :=
  if O.valuation z < O.valuation d then (rv O 2, rv O 1) else (rv O 1, rv O z)

variable {O} {d : K}

/-- Equal leading terms have equal valuations. -/
private theorem valuation_eq_of_same_rv {a b : K} (h : rv O a = rv O b) :
    O.valuation a = O.valuation b := by
  simpa only [unsignedValue_rv] using congrArg (unsignedValue O) h

theorem truncRV_of_lt {z : K} (h : O.valuation z < O.valuation d) :
    truncRV O d z = (rv O 2, rv O 1) := by
  simp [truncRV, h]

theorem truncRV_of_not_lt {z : K} (h : ¬ O.valuation z < O.valuation d) :
    truncRV O d z = (rv O 1, rv O z) := by
  simp [truncRV, h]

theorem truncRV_eq_marker_iff [CharZero K] {z : K} :
    truncRV O d z = (rv O 2, rv O 1) ↔ O.valuation z < O.valuation d := by
  refine ⟨fun h => ?_, Section4.truncRV_of_lt⟩
  by_contra hz
  rw [Section4.truncRV_of_not_lt hz] at h
  exact Section4.rv_two_ne_rv_one O (congrArg Prod.fst h).symm

/-- Two labels agree exactly when both points lie in the disc of radius `v(d)` around `0`, or
neither does and their leading terms agree. -/
theorem truncRV_eq_truncRV_iff [CharZero K] {z z' : K} :
    truncRV O d z = truncRV O d z' ↔
      (O.valuation z < O.valuation d ∧ O.valuation z' < O.valuation d) ∨
        (¬ O.valuation z < O.valuation d ∧ rv O z = rv O z') := by
  by_cases hz : O.valuation z < O.valuation d
  · rw [Section4.truncRV_of_lt hz, eq_comm, Section4.truncRV_eq_marker_iff]
    simp [hz]
  by_cases hz' : O.valuation z' < O.valuation d
  · have hne : rv O z ≠ rv O z' := fun h =>
      hz ((Section4.valuation_eq_of_same_rv h).trans_lt hz')
    rw [Section4.truncRV_of_lt hz', Section4.truncRV_eq_marker_iff]
    simp [hz, hne]
  · simp [truncRV, hz, hz']

theorem truncRV_eq_of_rv_eq {z z' : K} (h : rv O z = rv O z') :
    truncRV O d z = truncRV O d z' := by
  simp only [truncRV, Section4.valuation_eq_of_same_rv h, h]

/-- Adding a term of the disc of radius `v(d)` around `0` does not change the label. -/
theorem truncRV_add_of_lt {z w : K} (hw : O.valuation w < O.valuation d) :
    truncRV O d (z + w) = truncRV O d z := by
  by_cases hz : O.valuation z < O.valuation d
  · rw [Section4.truncRV_of_lt (O.valuation.map_add_lt hz hw), Section4.truncRV_of_lt hz]
  apply Section4.truncRV_eq_of_rv_eq
  apply Section4.rv_eq_of_valuation_sub_lt
  simpa only [add_sub_cancel_left] using hw.trans_le (le_of_not_gt hz)

/-- **Decision by truncated labels**: equal labels for all centres give equal leading terms for
all centres, or two points in one open disc of radius `v(d)`. -/
theorem truncRV_decide [CharZero K] {ι : Type*} {c : ι → K} {x x' : K}
    (h : ∀ j, truncRV O d (x - c j) = truncRV O d (x' - c j)) :
    (∀ j, rv O (x - c j) = rv O (x' - c j)) ∨ O.valuation (x - x') < O.valuation d := by
  by_cases hxx' : O.valuation (x - x') < O.valuation d
  · exact Or.inr hxx'
  refine Or.inl fun j => ?_
  rcases Section4.truncRV_eq_truncRV_iff.mp (h j) with ⟨hj, hj'⟩ | ⟨_, he⟩
  · exact (hxx' (by simpa only [sub_sub_sub_cancel_right] using
      O.valuation.map_sub_lt hj hj')).elim
  · exact he

/-- Subtracting a point with a different leading term preserves equality of leading terms. -/
private theorem rv_sub_eq_of_same_rv {a b c : K} (h : rv O a = rv O b)
    (hc : rv O b ≠ rv O c) : rv O (a - c) = rv O (b - c) := by
  by_cases hb : b = 0
  · subst b
    simp only [map_zero, rv_eq_zero_iff] at h
    rw [h]
  have hle : O.valuation b ≤ O.valuation (b - c) := le_of_not_gt fun hlt =>
    hc (Section4.rv_eq_of_valuation_sub_lt
      ((O.valuation.map_sub_swap c b).trans_lt hlt)).symm
  apply Section4.rv_eq_of_valuation_sub_lt
  rw [sub_sub_sub_cancel_right]
  exact ((rv_eq_rv_iff_valuation O hb).mp h).trans_le hle

/-- Off the `RV`-disc of the centre (or for a centre in the disc of radius `v(d)` around `0`), the
label of `x - c` depends only on `rv(x)` and on the label of `c`. -/
theorem truncRV_sub_eq_of_off [CharZero K] {x x' c c' : K} (hx : rv O x = rv O x')
    (hc : truncRV O d c = truncRV O d c')
    (hoff : O.valuation c < O.valuation d ∨ rv O c ≠ rv O x) :
    truncRV O d (x - c) = truncRV O d (x' - c') := by
  rcases Section4.truncRV_eq_truncRV_iff.mp hc with ⟨hc, hc'⟩ | ⟨hc, he⟩
  · rw [sub_eq_add_neg x c, sub_eq_add_neg x' c',
      Section4.truncRV_add_of_lt ((O.valuation.map_neg c).trans_lt hc),
      Section4.truncRV_add_of_lt ((O.valuation.map_neg c').trans_lt hc')]
    exact Section4.truncRV_eq_of_rv_eq hx
  have hne : rv O c ≠ rv O x' := hx ▸ hoff.resolve_left hc
  apply Section4.truncRV_eq_of_rv_eq
  calc
    rv O (x - c) = rv O (x' - c) := Section4.rv_sub_eq_of_same_rv hx hne.symm
    _ = rv O (x' - c') := by
      have h := Section4.rv_sub_eq_of_same_rv he (he ▸ hne)
      simpa only [← map_mul, neg_one_mul, neg_sub] using congrArg (rv O (-1) * ·) h

variable {n r M : ℕ}

/-- The labels of the centres and of their differences are constant on the `RV`-polydiscs of
`A`. -/
@[expose]
def CentersRVConst (d : K) (c : Fin M → (Fin (n + 1) → K) × (Fin r → RV0 O) → K)
    (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) : Prop :=
  ∀ y ∈ A, ∀ y' ∈ A, polydiscRVMap O y' = polydiscRVMap O y → ∀ i j,
    truncRV O d (c i y' - c j y') = truncRV O d (c i y - c j y) ∧
      truncRV O d (c i y') = truncRV O d (c i y)

/-- Membership in `B` is decided by the `RV`-polydisc and the labels of `y_k - c_j(y)`. -/
@[expose]
def IsCenterPullback (k : Fin (n + 1)) (d : K)
    (c : Fin M → (Fin (n + 1) → K) × (Fin r → RV0 O) → K)
    (B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) : Prop :=
  ∀ y ∈ B, ∀ y', polydiscRVMap O y' = polydiscRVMap O y →
    (∀ j, truncRV O d (y'.1 k - c j y') = truncRV O d (y.1 k - c j y)) → y' ∈ B

/-- With no centres, `IsCenterPullback` says that `B` is an `RV`-pullback. -/
theorem isCenterPullback_zero_iff (k : Fin (n + 1)) (d : K)
    (c : Fin 0 → (Fin (n + 1) → K) × (Fin r → RV0 O) → K)
    (B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) :
    IsCenterPullback k d c B ↔ rvHull O B ⊆ B := by
  constructor
  · rintro h y' ⟨y, hy, he⟩
    exact h y hy y' he.symm fun j => Fin.elim0 j
  · intro h y hy y' he _
    exact h ⟨y, hy, he.symm⟩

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

attribute [local instance] Preorder.topology

local notation "Point[" n ", " r "]" => (Fin (n + 1) → K) × (Fin r → RV0 O)

/-- The graph of a centre is definable over the base. -/
private abbrev CenterGraph {S : SortedSubstructure M₀} {n r : ℕ} (c : Point[n, r] → K) : Prop :=
  MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
    (fun v t => v (Sum.inr ()) = c (v ∘ Sum.inl, t))

/-- A centre reads only the VF coordinates after the head and the RV coordinates. -/
private abbrev CenterFrozen {n r : ℕ} (k : Fin (n + 1)) (c : Point[n, r] → K) : Prop :=
  ∀ y y' : Point[n, r], (∀ i, k < i → y.1 i = y'.1 i) → y.2 = y'.2 → c y = c y'

section RegularizeCenters

variable {n r M : ℕ}
variable {A B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
variable {c : Fin M → (Fin (n + 1) → K) × (Fin r → RV0 O) → K}

/-- A centre on the regularized space uses the original RV coordinates. -/
private def regularizedCenter
    (c : Fin M → (Fin (n + 1) → K) × (Fin r → RV0 O) → K) (j : Fin M)
    (y : (Fin (n + 1) → K) × (Fin (n + 1 + r) → RV0 O)) : K :=
  c j (y.1, y.2 ∘ Fin.natAdd (n + 1))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Evaluating a regularized centre at a regularization gives the original centre. -/
private theorem regularizedCenter_apply (j : Fin M)
    (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) :
    regularizedCenter c j (regularize O y) = c j y := by
  simp [regularizedCenter, regularize, Function.comp_def, Fin.append_right]

omit [IsStrictOrderedRing K] hO in
/-- Regularization preserves continuity on each VF fiber. -/
private theorem continuousOn_regularizedCenter {j : Fin M}
    (hc : ∀ t, ContinuousOn (fun a => c j (a, t)) (vfFiber A t))
    (s : Fin (n + 1 + r) → RV0 O) :
    ContinuousOn (fun a => regularizedCenter c j (a, s))
      (vfFiber (regularize O '' A) s) := by
  apply (hc (s ∘ Fin.natAdd (n + 1))).mono
  rintro a ⟨y, hy, he⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  simpa [vfFiber, regularize, Function.comp_def, Fin.append_right] using hy

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Regularization preserves the constancy of centre labels on RV-polydiscs. -/
private theorem centersRVConst_regularize {d : K} (hc : CentersRVConst d c A) :
    CentersRVConst d (regularizedCenter c) (regularize O '' A) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h i j
  have hv := congrArg Prod.fst h
  simp only [regularizedCenter_apply]
  apply hc y hy y' hy' (Prod.ext hv ?_)
  simpa [polydiscRVMap, regularize, Function.comp_def, Fin.append_right] using
    congrArg (fun u => u.2 ∘ Fin.natAdd (n + 1)) h

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A target decided by centre labels remains decided by those labels after regularization. -/
private theorem isCenterPullback_regularize {k : Fin (n + 1)} {d : K}
    (hB : IsCenterPullback k d c B) :
    IsCenterPullback k d (regularizedCenter c) (regularize O '' B) := by
  rintro _ ⟨y, hy, rfl⟩ z hrv hl
  obtain ⟨y', rfl, hy'⟩ := Section4.regularize_preimage_of_polydisc hrv
  refine ⟨y', hB y hy y' hy' ?_, rfl⟩
  simpa [regularizedCenter, regularize, Function.comp_def, Fin.append_right] using hl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Regularization transports invariant subsets at the original radius. -/
private theorem regularize_mem_invClass {ρ : O.ValueGroup} (hρ : ρ ≠ 0)
    (hval : ∀ y ∈ A, ∀ i, ρ ≤ O.valuation (y.1 i)) (hB : B ∈ invClass O ρ A) :
    regularize O '' B ∈ invClass O ρ (regularize O '' A) :=
  ⟨image_mono hB.1,
    isInvariant_regularize_image hρ hB.2 (fun y hy => hval y (hB.1 hy)) hρ le_rfl le_rfl⟩

end RegularizeCenters

section StepRadius

open Term in
/-- A nonzero base point can be chosen with value bounded by both the other radius
and the product of the focus radius with the aperture. -/
private theorem exists_center_image_radius {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {α ρ e : K} (hα : α ∈ S.carrier .vf) (hα0 : α ≠ 0)
    (hρ : ρ ∈ S.carrier .vf) (hρ0 : ρ ≠ 0) (he : e ∈ S.carrier .vf) (he0 : e ≠ 0) :
    ∃ b ∈ S.carrier .vf, b ≠ 0 ∧
      O.valuation b ≤ O.valuation α ∧ O.valuation b ≤ O.valuation ρ * O.valuation e := by
  let Q : Set K := {α, ρ, e}
  have hQ : Q ⊆ S.carrier .vf :=
    insert_subset_iff.mpr ⟨hα, insert_subset_iff.mpr ⟨hρ, singleton_subset_iff.mpr he⟩⟩
  let a : Q := ⟨α, by simp [Q]⟩
  let p : Q := ⟨ρ, by simp [Q]⟩
  let q : Q := ⟨e, by simp [Q]⟩
  have hdef : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty)
      (fun v _ => O.valuation (v 0) ≤ O.valuation α ∧
        O.valuation (v 0) ≤ O.valuation ρ * O.valuation e) := by
    refine ((mixedPredS_val_le hF hQ (var (.inr 0)) (var (.inl a)) id).and
      (mixedPredS_val_le hF hQ (var (.inr 0))
        (cMul F.toFieldTerms (var (.inl p)) (var (.inl q))) id)).congr fun _ _ => ?_
    simp [a, p, q, realize_cMul hF.toInterpretsFieldTerms]
  refine exists_base_point_ne_zero pts hF hdef ?_
  rcases le_total (O.valuation α) (O.valuation ρ * O.valuation e) with h | h
  · exact ⟨α, hα0, le_rfl, h⟩
  · exact ⟨ρ * e, mul_ne_zero hρ0 he0, by rwa [map_mul], by simp only [map_mul, le_refl]⟩

end StepRadius

namespace Centripetal

variable {K : Type*} [Field K] {O : ValuationSubring K} {n r : ℕ}
  {T : Centripetal O n r} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}

/-- The last `RV`-coordinate of the lift detects the collapsed clause. -/
private theorem collapsed_iff_tag [CharZero K] (T : Centripetal O n r)
    (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) :
    T.Collapsed y ↔ (T.lift y).2 (Fin.last r) = rv O 2 := by
  classical
  by_cases h : T.Collapsed y
  · simp [lift, h]
  · simpa only [lift, Fin.snoc_last, ite_eq_right h] using
      iff_of_false h (Ne.symm (rv_two_ne_rv_one O))

/-- For a valid proper lift, any point in the image polydisc can be lifted from the original
polydisc of a point with nonzero moved coordinate, if the domain contains that polydisc. -/
private theorem exists_preimage_of_polydisc [LinearOrder K] [IsStrictOrderedRing K]
    (hT : T.Valid .proper A) (hA : rvHull O A ⊆ A)
    (hnz : ∀ y ∈ A, y.1 T.coord ≠ 0) {p : (Fin (n + 1) → K) × (Fin r → RV0 O)}
    (hp : p ∈ A) {z : (Fin (n + 1) → K) × (Fin (r + 1) → RV0 O)}
    (hz : polydiscRVMap O z = polydiscRVMap O (T.lift p)) :
    ∃ q ∈ A, T.lift q = z ∧ polydiscRVMap O q = polydiscRVMap O p := by
  classical
  have hrv (i : Fin (n + 1)) : rv O (z.1 i) = rv O ((T.lift p).1 i) :=
    congrFun (congrArg Prod.fst hz) i
  have hzRV := congrArg Prod.snd hz
  change z.2 = (T.lift p).2 at hzRV
  let point (b : K) := (Function.update z.1 T.coord b, p.2)
  have hpoly (b : K) (hb : rv O b = rv O (p.1 T.coord)) :
      polydiscRVMap O (point b) = polydiscRVMap O p := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases eq_or_ne i T.coord with rfl | hi
    · simpa [polydiscRVMap, point] using hb
    · simpa [polydiscRVMap, point, lift, Function.update_of_ne hi] using hrv i
  have hmem (b : K) (hb : rv O b = rv O (p.1 T.coord)) : point b ∈ A :=
    hA ⟨p, hp, (hpoly b hb).symm⟩
  have hloc (b : K) (hb : rv O b = rv O (p.1 T.coord)) :
      T.InLocus (point b) ↔ T.InLocus p := by simp only [InLocus, hpoly b hb]
  have hfinish (b : K) (hb : rv O b = rv O (p.1 T.coord))
      (hc : T.Collapsed (point b) ↔ T.Collapsed p)
      (hm : (T.lift (point b)).1 T.coord = z.1 T.coord) :
      ∃ q ∈ A, T.lift q = z ∧ polydiscRVMap O q = polydiscRVMap O p := by
    refine ⟨point b, hmem b hb, Prod.ext (funext fun i => ?_) ?_, hpoly b hb⟩
    · rcases eq_or_ne i T.coord with rfl | hi
      · exact hm
      · simp [lift, point, Function.update_of_ne hi]
    · rw [hzRV]
      simp [lift, point, hc]
  by_cases hpL : T.InLocus p
  swap
  · have hpC : ¬ T.Collapsed p := fun h => hpL h.1
    have hb : rv O (z.1 T.coord) = rv O (p.1 T.coord) := by
      simpa [lift, hpC, hpL] using hrv T.coord
    have hn := mt ((hloc _ hb).mp) hpL
    have hc : ¬ T.Collapsed (point (z.1 T.coord)) := fun h => hn h.1
    apply hfinish _ hb (iff_of_false hc hpC)
    simp only [lift, Function.update_self, ite_eq_right hc, ite_eq_right hn, point, sub_zero]
  let μ := T.focus (z.1, p.2)
  have hfocus (b : K) : T.focus (point b) = μ := hT.focus_update (z.1, p.2) b
  have hμrv : rv O μ = rv O (p.1 T.coord) := by
    simpa only [hfocus, point, Function.update_self] using
      hT.focus_rv _ (hmem _ rfl) ((hloc _ rfl).mpr hpL)
  let R := O.valuation (p.1 T.coord)
  have hval {a b : K} (he : rv O a = rv O b) : O.valuation a = O.valuation b := by
    simpa only [unsignedValue_rv] using congrArg (unsignedValue O) he
  have hμv : O.valuation μ = R := hval hμrv
  have hR : R ≠ 0 := (map_ne_zero _).mpr (hnz _ hp)
  have hRγ : R * T.aperture ≠ 0 := mul_ne_zero hR hT.kind_spec.1
  have he : O.valuation T.liftPoint = T.aperture := by
    rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value]
  have hv (b : K) (hb : rv O b = rv O (p.1 T.coord)) :
      O.valuation (b * T.liftPoint) = R * T.aperture := by rw [map_mul, hval hb, he]
  have hsmall (b : K) (hb : rv O b = rv O (p.1 T.coord)) :
      T.Collapsed (point b) ↔ O.valuation (b - μ) < R * T.aperture := by
    simp only [Collapsed, hloc b hb, hpL, true_and, hfocus, collapseRadius, point,
      Function.update_self, hval hb]
    exact sameClass_iff hRγ
  have hpf := hT.focus_rv p hp hpL
  by_cases hpC : T.Collapsed p
  · have hr : rv O ((T.lift p).1 T.coord) = rv O (T.focus p * T.liftPoint) := by
      apply Section4.rv_eq_of_valuation_sub_lt
      rw [hv _ hpf]
      simp only [lift, Function.update_self, ite_eq_left hpC]
      convert (sameClass_iff hRγ).mp hpC.2 using 2
      ring
    have hne : μ * T.liftPoint ≠ 0 := (map_ne_zero O.valuation).mp ((hv _ hμrv).trans_ne hRγ)
    have hw : O.valuation (z.1 T.coord - μ * T.liftPoint) < R * T.aperture := by
      rw [← hv _ hμrv, ← rv_eq_rv_iff_valuation O hne, hrv, hr, map_mul, map_mul, hpf, hμrv]
    let b := μ + (z.1 T.coord - μ * T.liftPoint)
    have hb : rv O b = rv O (p.1 T.coord) := by
      rw [← hμrv]
      apply Section4.rv_eq_of_valuation_sub_lt
      simpa [b, hμv] using hw.trans_le (mul_le_of_le_one_right' hT.aperture_le)
    have hc := (hsmall b hb).mpr (by simpa [b] using hw)
    refine hfinish b hb (iff_of_true hc hpC) ?_
    simp only [lift, Function.update_self, ite_eq_left hc, hfocus, point, b]
    ring
  · have hp_lt : O.valuation (p.1 T.coord - T.focus p) < R :=
      (O.valuation.map_sub_swap _ _).trans_lt ((rv_eq_rv_iff_valuation O (hnz p hp)).mp hpf)
    have hw : O.valuation (z.1 T.coord) = O.valuation (p.1 T.coord - T.focus p) :=
      hval (by simpa [lift, hpC, hpL] using hrv T.coord)
    let b := μ + z.1 T.coord
    have hb : rv O b = rv O (p.1 T.coord) := by
      rw [← hμrv]
      apply Section4.rv_eq_of_valuation_sub_lt
      simpa [b, hμv, hw] using hp_lt
    have hc : ¬ T.Collapsed (point b) := by
      rw [hsmall b hb]
      exact fun h => hpC ⟨hpL, (sameClass_iff hRγ).mpr (by simpa [b, hw] using h)⟩
    exact hfinish b hb (iff_of_false hc hpC)
      (by simp [lift, hc, (hloc b hb).mpr hpL, hfocus, point, b])

/-- A proper lift on an `RV`-pullback with nonzero moved coordinates has `RV`-pullback image. -/
private theorem isRVPullback_lift [LinearOrder K] [IsStrictOrderedRing K]
    (hT : T.Valid .proper A) (hA : rvHull O A ⊆ A) (hnz : ∀ y ∈ A, y.1 T.coord ≠ 0) :
    rvHull O (T.lift '' A) = T.lift '' A := by
  refine Subset.antisymm ?_ (subset_rvHull O _)
  rintro z ⟨_, ⟨p, hp, rfl⟩, hz⟩
  obtain ⟨q, hq, he, -⟩ := exists_preimage_of_polydisc hT hA hnz hp hz.symm
  exact ⟨q, hq, he⟩

end Centripetal

section CenterStepConstruction

variable {n r M : ℕ}

/-- The centripetal step for a head centre on a regularized domain. -/
private def centerStep (k : Fin (n + 1)) (lead : Fin r) (A : Set (Point[n, r]))
    (c : Point[n, r] → K) (d ρ α e : K) : Centripetal O n r where
  coord := k
  lead := lead
  locus := {u | ∃ y ∈ A, polydiscRVMap O y = u ∧
    ¬ O.valuation (c y) < O.valuation d ∧ rv O (c y) = u.1 k}
  focus := c
  radiusOther := fun _ => O.valuation α
  radiusFocus := fun _ => O.valuation ρ
  aperture := O.valuation e
  center := rv O e
  liftPoint := e

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The test for the locus holds at every point of a selected polydisc in the domain. -/
private theorem centerStep_inLocus_iff [CharZero K] {k : Fin (n + 1)} {lead : Fin r}
    {A : Set (Point[n, r])} {c : Fin (M + 1) → Point[n, r] → K} {d ρ α e : K}
    (hcrv : CentersRVConst d c A) {y : Point[n, r]} (hy : y ∈ A) :
    (centerStep k lead A (c 0) d ρ α e).InLocus y ↔
      ¬ O.valuation (c 0 y) < O.valuation d ∧ rv O (c 0 y) = rv O (y.1 k) := by
  constructor
  · rintro ⟨z, hz, hzy, hv, hrv⟩
    have he := (hcrv y hy z hz hzy 0 0).2
    rcases truncRV_eq_truncRV_iff.mp he with h | ⟨_, h⟩
    · exact (hv h.1).elim
    · refine ⟨?_, h.symm.trans hrv⟩
      have heq : O.valuation (c 0 z) = O.valuation (c 0 y) := by
        simpa only [unsignedValue_rv] using congrArg (unsignedValue O) h
      exact heq ▸ hv
  · rintro ⟨hv, hrv⟩
    exact ⟨y, hy, rfl, hv, hrv⟩

/-- A centre whose graph is definable yields a definable locus test. -/
private theorem mixedPred_centerStep_locus {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k : Fin (n + 1)} {lead : Fin r} {A : Set (Point[n, r])} {c : Point[n, r] → K}
    {d ρ α e : K} (hd : d ∈ S.carrier .vf)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hc : CenterGraph (S := S) c) :
    MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := Fin (n + 1) ⊕ Fin r)
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ (centerStep k lead A c d ρ α e).locus) := by
  let Q : Set K := {d}
  have hv : MixedPred (O := O) (J := L) (P := P) S
      (I := Empty ⊕ (Fin (n + 1) ⊕ Unit)) (R := Fin (n + 1) ⊕ Fin r)
      (fun v _ => ¬ O.valuation (v (Sum.inr (Sum.inr ()))) < O.valuation d) :=
    (mixedPredS_val_le hF (singleton_subset_iff.mpr hd) (Term.var (.inl (⟨d, rfl⟩ : Q)))
      (Term.var (.inr 0)) ![.inr (.inr ())]).congr fun _ _ => by simp [not_lt]
  have ht := (hA.comap (Sum.inr ∘ Sum.inl) Sum.inr).and ((hc.comap Sum.inr Sum.inr).and
    ((MixedPred.iInter fun i => mixedPred_rv_eq (Sum.inr (Sum.inl i)) (Sum.inl i)).and
      (hv.and (mixedPred_rv_eq (Sum.inr (Sum.inr ())) (Sum.inl k)))))
  refine ht.exists_vf.congr fun _ t => ?_
  constructor
  · rintro ⟨a, ha, he, hr, hv, hk⟩
    refine ⟨(a ∘ Sum.inl, t ∘ Sum.inr), ha,
      Prod.ext (funext fun i => (hr i).symm) rfl, ?_, ?_⟩
    · exact he ▸ hv
    · exact he ▸ hk.symm
  · rintro ⟨⟨a, s⟩, ha, hr, hv, hk⟩
    obtain rfl : s = t ∘ Sum.inr := congrArg Prod.snd hr
    exact ⟨Sum.elim a (fun _ => c (a, t ∘ Sum.inr)), ha, rfl,
      fun i => (congrFun (congrArg Prod.fst hr) i).symm, hv, hk.symm⟩

/-- A radius equal to the value of a base point has a definable graph on the locus. -/
private theorem mixedPred_centerStep_radius {S : SortedSubstructure M₀}
    {U : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) → Prop}
    (hU : MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := Fin (n + 1) ⊕ Fin r)
      (fun _ t => U (t ∘ Sum.inl, t ∘ Sum.inr))) {a : K} (ha : a ∈ S.carrier .vf) :
    MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := (Fin (n + 1) ⊕ Fin r) ⊕ Unit)
      (fun _ t => U (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr) ∧
        unsignedValue O (t (Sum.inr ())) = O.valuation a) := by
  have hra : rv O a ∈ S.carrier .rv := by
    rw [← canonicalStructure_rvMap (L := L) O hO.out P]
    exact S.rvMap_mem ha
  have h : MixedPred (O := O) (J := L) (P := P) S (I := Empty ⊕ Empty)
      (R := ((Fin (n + 1) ⊕ Fin r) ⊕ Unit) ⊕ Unit)
      (fun _ t => unsignedValue O (t (Sum.inl (Sum.inr ()))) = unsignedValue O (t (Sum.inr ())) ∧
        t (Sum.inr ()) = rv O a) :=
    (mixedPred_unsignedValue_eq (Sum.inl (Sum.inr ())) (Sum.inr ())).and
      (mixedPred_rv_eq_param (Sum.inr ()) (rv O a) hra)
  refine (hU.comap id Sum.inl).and (h.exists_mixed.congr fun _ t => ?_)
  change (∃ _ : Empty → K, ∃ s : Unit → RV0 O,
    unsignedValue O (t (Sum.inr ())) = unsignedValue O (s ()) ∧ s () = rv O a) ↔ _
  simp only [← unsignedValue_rv O a]
  exact ⟨fun ⟨_, s, hs, he⟩ => hs.trans (congrArg (unsignedValue O) he),
    fun he => ⟨Empty.elim, fun _ => rv O a, he, rfl⟩⟩

/-- Uniform covariance for a centre can be witnessed by a nonzero base point. -/
private theorem exists_center_radius (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {ρ : K} (hρ : ρ ∈ S.carrier .vf) (hρ0 : ρ ≠ 0)
    {A : Set (Point[n, r])} {c : Point[n, r] → K}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hprop : IsProperInvariant O A)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber A t))
    (hc : CenterGraph (S := S) c)
    (hcont : ∀ t, ContinuousOn (fun a => c (a, t)) (vfFiber A t)) :
    ∃ α ∈ S.carrier .vf, α ≠ 0 ∧ O.valuation α ≤ O.valuation ρ ∧
      ∀ y ∈ A, ∀ b : Fin (n + 1) → K, (b, y.2) ∈ A →
        (∀ i, O.valuation (b i - y.1 i) < O.valuation α) →
        SameClass O (O.valuation ρ) (c y) (c (b, y.2)) := by
  have hF := I.section2.terms
  let : OrderTopology K := ⟨rfl⟩
  have hρv : O.valuation ρ ≠ 0 := by exact (Valuation.ne_zero_iff _).2 hρ0
  refine exists_base_point_ne_zero pts hF ?_ ?_
  · let Q : Set K := {ρ}
    have hQ : Q ⊆ S.carrier .vf := singleton_subset_iff.mpr hρ
    let rTerm {m : ℕ} : (convexLanguage L).Term (Q ⊕ Fin m) := .var (.inl ⟨ρ, rfl⟩)
    have hle : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty)
        (fun v _ => O.valuation (v 0) ≤ O.valuation ρ) :=
      (mixedPredS_val_le hF hQ (.var (.inr 0)) rTerm ![0]).congr fun _ _ => by simp [rTerm]
    let X := Fin 1 ⊕ Fin (n + 1)
    let Y := X ⊕ Fin (n + 1)
    have hcls : MixedPred (O := O) (J := L) (P := P) S (I := Y) (R := Fin r)
        (fun v t => SameClass O (O.valuation ρ)
          (c (v ∘ Sum.inl ∘ Sum.inr, t)) (c (v ∘ Sum.inr, t))) := by
      have hval : MixedPred (O := O) (J := L) (P := P) S (I := Y ⊕ Fin 2) (R := Fin r)
          (fun v _ => O.valuation (v (.inr 0) - v (.inr 1)) < O.valuation ρ) :=
        (mixedPredS_val_le hF hQ rTerm
          (cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))) ![.inr 0, .inr 1]).not.congr
          fun _ _ => by simp [rTerm, realize_cSub (O := O) hF.toInterpretsFieldTerms]
      have h := (hc.comap (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inr) (fun _ => Sum.inr 0)) id).and
        ((hc.comap (Sum.elim (Sum.inl ∘ Sum.inr) (fun _ => Sum.inr 1)) id).and hval)
      refine h.exists_vf.congr fun v t => ?_
      change (∃ w : Fin 2 → K, w 0 = c (v ∘ Sum.inl ∘ Sum.inr, t) ∧
        w 1 = c (v ∘ Sum.inr, t) ∧ _) ↔ _
      simp [Fin.exists_fin_succ_pi, sameClass_iff hρv]
    have hclose : MixedPred (O := O) (J := L) (P := P) S (I := Y) (R := Fin r)
        (fun v _ => ∀ i, O.valuation (v (.inr i) - v (.inl (.inr i))) <
          O.valuation (v (.inl (.inl 0)))) :=
      MixedPred.iInter fun i : Fin (n + 1) => mixedPredS_val_sub_lt_val hF (I := Y)
        (Sum.inr i) (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl 0))
    have hpair := ((hA.comap (Sum.inr : Fin (n + 1) → Y) id).imp
      (hclose.imp hcls)).forall_vf
    exact hle.and (mixedPred_forall_mem hA hpair)
  · obtain ⟨s, hs0, hs⟩ := I.section2.nontrivial
    obtain ⟨γ, hγ, hcov⟩ := IntegrationTCVF.Section4.exists_covariance_radius_of_continuousOn I
      (IntegrationTCVF.Section4.MixedPred.toTop hA)
      (fun t => (hinv t).isClosed hO.out hs0 hs hρv)
      (fun t => (hinv t).isOpen hO.out hs0 hs hρv) hprop.bounded hprop.doublyBounded
      (IntegrationTCVF.Section4.MixedPred.toTop hc) hcont hρv
    obtain ⟨α, hα⟩ := O.valuation_surjective (min γ (O.valuation ρ))
    have hα0 : α ≠ 0 := (map_ne_zero O.valuation).mp
      (hα.trans_ne (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hρv)).ne')
    refine ⟨α, hα0, hα.le.trans (min_le_right _ _), fun y hy b _ hb => ?_⟩
    exact (hcov y.2 y.1 hy b (mem_openPolydisc.mpr fun i =>
      (hb i).trans_le (hα.le.trans (min_le_left _ _)))).2

/-- A sufficiently small aperture can be witnessed by a nonzero base point. -/
private theorem exists_center_aperture (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {k : Fin (n + 1)} {d ρ : K}
    (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) (hρ : ρ ∈ S.carrier .vf) (hρ0 : ρ ≠ 0)
    {A : Set (Point[n, r])}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hbd : IsBoundedVF O (Prod.fst '' A)) :
    ∃ e ∈ S.carrier .vf, e ≠ 0 ∧ O.valuation e ≤ 1 ∧
      ∀ y ∈ A, O.valuation (y.1 k) * O.valuation e < O.valuation d ∧
        O.valuation (y.1 k) * O.valuation e ≤ O.valuation ρ := by
  have hF := I.section2.terms
  refine exists_base_point_ne_zero pts hF ?_ ?_
  · let Q : Set K := {d, ρ}
    have hQ : Q ⊆ S.carrier .vf := insert_subset_iff.mpr ⟨hd, singleton_subset_iff.mpr hρ⟩
    have hdQ : d ∈ Q := by simp [Q]
    have hρQ : ρ ∈ Q := by simp [Q]
    let mulTerm : (convexLanguage L).Term (Q ⊕ Fin 2) :=
      cMul F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))
    have hone : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty)
        (fun v _ => O.valuation (v 0) ≤ 1) := by
      refine (mixedPredS_val_le hF hQ
        (cMul F.toFieldTerms (.var (.inr 0)) (.var (.inl ⟨ρ, hρQ⟩)))
        (.var (.inl ⟨ρ, hρQ⟩)) ![0]).congr fun v _ => ?_
      simp only [realize_cMul (O := O) hF.toInterpretsFieldTerms, Term.realize_var]
      change O.valuation (v 0 * ρ) ≤ O.valuation ρ ↔ O.valuation (v 0) ≤ 1
      rw [map_mul, mul_le_iff_le_one_left (zero_lt_iff.mpr ((map_ne_zero _).mpr hρ0))]
    have hlt : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1 ⊕ Fin (n + 1)) (R := Fin r)
        (fun v _ => O.valuation (v (.inr k)) * O.valuation (v (.inl 0)) < O.valuation d) :=
      (mixedPredS_val_le hF hQ (.var (.inl ⟨d, hdQ⟩)) mulTerm ![.inr k, .inl 0]).not.congr
        fun _ _ => by simp [mulTerm, realize_cMul (O := O) hF.toInterpretsFieldTerms]
    have hle : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1 ⊕ Fin (n + 1)) (R := Fin r)
        (fun v _ => O.valuation (v (.inr k)) * O.valuation (v (.inl 0)) ≤ O.valuation ρ) :=
      (mixedPredS_val_le hF hQ mulTerm (.var (.inl ⟨ρ, hρQ⟩)) ![.inr k, .inl 0]).congr
        fun _ _ => by simp [mulTerm, realize_cMul (O := O) hF.toInterpretsFieldTerms]
    exact hone.and (mixedPred_forall_mem hA (hlt.and hle))
  · obtain ⟨s, hs0, hs⟩ := I.section2.nontrivial
    obtain ⟨β, hβ, hbound⟩ := (isBoundedVF_iff _).mp hbd
    let γ := min 1 (min (O.valuation d) (O.valuation ρ) / β * O.valuation s)
    have hρv : 0 < O.valuation ρ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hρ0)
    have hdv : 0 < O.valuation d := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hd0)
    have hγ : 0 < γ := lt_min zero_lt_one (mul_pos (div_pos (lt_min hdv hρv)
      (zero_lt_iff.mpr hβ)) (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hs0)))
    obtain ⟨e, he⟩ := O.valuation_surjective γ
    have he0 : e ≠ 0 := (Valuation.ne_zero_iff _).mp (he.trans_ne hγ.ne')
    refine ⟨e, he0, he.le.trans (min_le_left _ _), fun y hy => ?_⟩
    have hp : O.valuation (y.1 k) * O.valuation e < min (O.valuation d) (O.valuation ρ) := calc
      _ ≤ β * O.valuation e := mul_le_mul_of_nonneg_right (hbound _ ⟨y, hy, rfl⟩ k) zero_le
      _ ≤ β * (min (O.valuation d) (O.valuation ρ) / β * O.valuation s) :=
        mul_le_mul_of_nonneg_left (he.le.trans (min_le_right _ _)) zero_le
      _ = min (O.valuation d) (O.valuation ρ) * O.valuation s := by
        rw [← mul_assoc, mul_comm β, div_mul_cancel₀ _ hβ]
      _ < _ := mul_lt_of_lt_one_right (lt_min hdv hρv) hs
    exact ⟨hp.trans_le (min_le_left _ _), hp.le.trans (min_le_right _ _)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The centre, covariance radius and aperture give a valid proper centripetal step. -/
private theorem centerStep_valid [CharZero K]
    {k : Fin (n + 1)} {lead : Fin r} {A : Set (Point[n, r])}
    {c : Fin (M + 1) → Point[n, r] → K} {d ρ α e : K}
    (hprop : IsProperInvariant O A) (hdb : IsDoublyBoundedVF O (Prod.fst '' A))
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber A t))
    (hval : ∀ y ∈ A, ∀ i, O.valuation ρ ≤ O.valuation (y.1 i))
    (hreg : ∀ y ∈ A, y.2 lead = rv O (y.1 k))
    (hfrozen : CenterFrozen k (c 0))
    (hcrv : CentersRVConst d c A) (hρ0 : ρ ≠ 0) (hα0 : α ≠ 0) (he0 : e ≠ 0)
    (hαρ : O.valuation α ≤ O.valuation ρ) (he1 : O.valuation e ≤ 1)
    (hcov : ∀ y ∈ A, ∀ b : Fin (n + 1) → K, (b, y.2) ∈ A →
      (∀ i, O.valuation (b i - y.1 i) < O.valuation α) →
      SameClass O (O.valuation ρ) (c 0 y) (c 0 (b, y.2)))
    (hap : ∀ y ∈ A, O.valuation (y.1 k) * O.valuation e ≤ O.valuation ρ) :
    (centerStep k lead A (c 0) d ρ α e).Valid .proper A := by
  have hρv := (Valuation.ne_zero_iff O.valuation).mpr hρ0
  have hαv := (Valuation.ne_zero_iff O.valuation).mpr hα0
  refine
    { regular := hreg
      locus_subset := fun u ⟨y, hy, he, _, _⟩ => ⟨y, hy, he⟩
      focus_update := fun y a => hfrozen (Function.update y.1 k a, y.2) y
        (fun i hi => Function.update_of_ne (ne_of_gt hi) a y.1) rfl
      focus_rv := fun y hy hl => ((centerStep_inLocus_iff hcrv hy).mp hl).2
      invariant := ?_
      covariant := ?_
      aperture_le := he1
      aperture_radius := ?_
      center_value := unsignedValue_rv O e
      liftPoint_rv := rfl
      kind_spec := ⟨(Valuation.ne_zero_iff O.valuation).mpr he0, fun _ _ => ⟨hαv, hρv⟩,
        hprop, hdb⟩ }
  · intro u _
    refine IsInvariant.mono ((isInvariant_const_iff hρv).mpr ?_) (fun i => ?_)
    · rintro a ⟨ha, hr⟩ b hb
      refine ⟨(isInvariant_const_iff hρv).mp (hinv u.2) a ha hb, hr ▸ funext fun i => ?_⟩
      exact Section4.rv_eq_of_valuation_sub_lt ((hb i).trans_le (hval (a, u.2) ha i))
    · change (if i = k then O.valuation ρ else O.valuation α) ≤ O.valuation ρ
      split_ifs <;> first | exact le_rfl | exact hαρ
  · intro u _ a ha b hb hab _
    refine hcov (a, u.2) ha.1 b hb.1 fun i => ?_
    have hi : SameClass O (if i = k then 0 else O.valuation α) (b i) (a i) :=
      (hab i).symm
    split_ifs at hi with h
    · simpa [(sameClass_zero.mp hi)] using (zero_lt_iff.mpr hαv)
    · exact (sameClass_iff hαv).mp hi
  · rintro u ⟨y, hy, rfl, _, _⟩
    simpa only [centerStep, polydiscRVMap, Function.comp_apply, unsignedValue_rv] using hap y hy

end CenterStepConstruction

section Transport

variable {n r M : ℕ} {T : Centripetal O n r} {k : Fin (n + 1)}
  {ℓ : Fin (n + 1) → Fin r} {d : K}

variable {A B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
  {c : Fin (M + 1) → (Fin (n + 1) → K) × (Fin r → RV0 O) → K}

/-- The old polydisc is read from the regularization coordinates. -/
private def recordedPolydisc (ℓ : Fin (n + 1) → Fin r) (t : Fin (r + 1) → RV0 O) :
    (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) :=
  (Fin.init t ∘ ℓ, Fin.init t)

/-- The coefficient of the eliminated centre in the translation, read from the output labels. -/
private def centerTranslation (T : Centripetal O n r) (ℓ : Fin (n + 1) → Fin r)
    (t : Fin (r + 1) → RV0 O) : K :=
  open Classical in
  if t (Fin.last r) = 1 then (if recordedPolydisc ℓ t ∈ T.locus then 1 else 0)
    else 1 - T.liftPoint

/-- The surviving centres translated by the same offset as the head. -/
private def transportedCenter (T : Centripetal O n r) (ℓ : Fin (n + 1) → Fin r)
    (c : Fin (M + 1) → (Fin (n + 1) → K) × (Fin r → RV0 O) → K) (j : Fin M)
    (z : (Fin (n + 1) → K) × (Fin (r + 1) → RV0 O)) : K :=
  c j.succ (z.1, Fin.init z.2) -
    c 0 (z.1, Fin.init z.2) * centerTranslation T ℓ z.2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The original polydisc can be recovered from the labels of a lifted point. -/
private theorem recordedPolydisc_lift
    (hrec : ∀ y ∈ A, (fun i => y.2 (ℓ i)) = rv O ∘ y.1)
    {y : (Fin (n + 1) → K) × (Fin r → RV0 O)} (hy : y ∈ A) :
    recordedPolydisc ℓ (T.lift y).2 = polydiscRVMap O y := by
  simp only [recordedPolydisc, Centripetal.lift, Fin.init_snoc, polydiscRVMap]
  exact Prod.ext (hrec y hy) rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Translated centres depend on the later field coordinates and the output labels. -/
private theorem transportedCenter_frozen
    (hc : ∀ j, CenterFrozen k (c j))
    (j : Fin M) (z z' : (Fin (n + 1) → K) × (Fin (r + 1) → RV0 O))
    (hv : ∀ i, k < i → z.1 i = z'.1 i) (hr : z.2 = z'.2) :
    transportedCenter T ℓ c j z = transportedCenter T ℓ c j z' := by
  unfold transportedCenter
  have he (i : Fin (M + 1)) : c i (z.1, Fin.init z.2) = c i (z'.1, Fin.init z'.2) :=
    hc i _ _ hv (congrArg Fin.init hr)
  rw [he, he, hr]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Evaluating an old centre on the lifted VF tuple preserves its value. -/
private theorem center_on_lift (hcoord : T.coord = k)
    (hc : ∀ j, CenterFrozen k (c j))
    (j : Fin (M + 1)) (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) :
    c j ((T.lift y).1, Fin.init (T.lift y).2) = c j y := by
  apply hc j
  · intro i hi
    have hin : i ≠ T.coord := ne_of_gt (hcoord.symm ▸ hi)
    simp [Centripetal.lift, Function.update_of_ne hin]
  · simp [Centripetal.lift]

omit hO in
/-- Translated centres are continuous on the VF fibers of the lift image. -/
private theorem continuousOn_transportedCenter
    (hcoord : T.coord = k)
    (hrec : ∀ y ∈ A, (fun i => y.2 (ℓ i)) = rv O ∘ y.1)
    (hA : rvHull O A ⊆ A)
    (hc : ∀ j, CenterFrozen k (c j))
    (hcont : ∀ j t, ContinuousOn (fun a => c j (a, t)) (vfFiber A t))
    (j : Fin M) (t : Fin (r + 1) → RV0 O) :
    ContinuousOn (fun a => transportedCenter T ℓ c j (a, t)) (vfFiber (T.lift '' A) t) := by
  classical
  have : OrderTopology K := ⟨rfl⟩
  by_cases hem : (vfFiber (T.lift '' A) t).Nonempty
  · obtain ⟨a₀, p, hp, hpt⟩ := hem
    let restore (a : Fin (n + 1) → K) := Function.update a k (p.1 k)
    have hmaps : MapsTo restore (vfFiber (T.lift '' A) t) (vfFiber A (Fin.init t)) := by
      rintro a ⟨q, hq, hqt⟩
      obtain ⟨rfl, ht⟩ := Prod.mk.inj hqt
      have hs : Fin.init t = q.2 := by simpa [Centripetal.lift] using congrArg Fin.init ht.symm
      refine hA ⟨q, hq, (Prod.ext (funext fun i => ?_) hs).symm⟩
      by_cases hi : i = k
      · subst i
        have hp₂ := congrArg Fin.init (congrArg Prod.snd hpt)
        simp only [Centripetal.lift, Fin.init_snoc] at hp₂
        simpa [restore, polydiscRVMap] using (congrFun (hrec p hp) k).symm.trans
          ((congrFun (hp₂.trans hs) (ℓ k)).trans (congrFun (hrec q hq) k))
      · simp [restore, hcoord, Function.update_of_ne hi, polydiscRVMap]
    have hrestore : Continuous restore := continuous_id.update k continuous_const
    have hf (i : Fin (M + 1)) :
        ContinuousOn (fun a => c i (a, Fin.init t)) (vfFiber (T.lift '' A) t) := by
      refine ((hcont i (Fin.init t)).comp hrestore.continuousOn hmaps).congr fun a _ => ?_
      exact hc i _ _ (fun i hi => (Function.update_of_ne (ne_of_gt hi) _ _).symm) rfl
    apply (hf j.succ).sub
    exact (hf 0).mul (show ContinuousOn (fun _ => centerTranslation T ℓ t) _ from
      continuousOn_const)
  · simp [Set.not_nonempty_iff_eq_empty.mp hem]

/-- The graph of a translated centre is definable over the base. -/
private theorem mixedPred_transportedCenter (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} (hdef : CentripetalDefinable S T)
    (hc : ∀ j, CenterGraph (S := S) (c j)) (j : Fin M) :
    CenterGraph (S := S) (transportedCenter T ℓ c j) := by
  classical
  let V := (Fin (n + 1) ⊕ Unit) ⊕ Fin 2
  let R := Fin (r + 1)
  let z : V := .inl (.inr ())
  let a : V := .inr 0
  let b : V := .inr 1
  let old (i : Fin 2) : (Fin (n + 1) ⊕ Unit) → V :=
    Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => .inr i)
  have ha := (hc j.succ).comap (old 0) Fin.castSucc
  have hb := (hc 0).comap (old 1) Fin.castSucc
  have hl : MixedPred (O := O) (J := L) (P := P) S (I := V) (R := R)
      (fun _ t => recordedPolydisc ℓ t ∈ T.locus) :=
    (hdef.locus.comap Empty.elim (Sum.elim (Fin.castSucc ∘ ℓ) Fin.castSucc)).congr
      fun _ _ => Iff.rfl
  have ht := mixedPred_rv_eq_param (S := S) (I := V) (Fin.last r) 1 one_mem_base
  let Q : Set K := {T.liftPoint}
  let p : Q := ⟨T.liftPoint, rfl⟩
  let var (i : Fin 3) : (convexLanguage L).Term (Q ⊕ Fin 3) := .var (.inr i)
  let e : Fin 3 → V := ![z, a, b]
  have hsub : MixedPred (O := O) (J := L) (P := P) S (I := V) (R := R)
      (fun v _ => v z = v a - v b) :=
    (mixedPredS_eq_term hF (singleton_subset_iff.mpr hdef.liftPoint)
      (var 0) (cSub F.toFieldTerms (var 1) (var 2)) e).congr fun _ _ => by
      simp [realize_cSub hF.toInterpretsFieldTerms, var, e]
  have hmul : MixedPred (O := O) (J := L) (P := P) S (I := V) (R := R)
      (fun v _ => v z - (v a - v b) = v b * T.liftPoint) :=
    (mixedPredS_eq_term hF (singleton_subset_iff.mpr hdef.liftPoint)
      (cSub F.toFieldTerms (var 0) (cSub F.toFieldTerms (var 1) (var 2)))
      (cMul F.toFieldTerms (var 2) (.var (.inl p))) e).congr fun _ _ => by
      simp [realize_cSub hF.toInterpretsFieldTerms, realize_cMul hF.toInterpretsFieldTerms,
        var, e, p]
  have hbranches := (ht.and ((hl.and hsub).or (hl.not.and (MixedPred.eq_vf z a)))).or
    (ht.not.and hmul)
  refine (ha.and (hb.and hbranches)).exists_vf.congr fun v t => ?_
  let y : (Fin (n + 1) → K) × (Fin r → RV0 O) := (v ∘ Sum.inl, Fin.init t)
  change (∃ w : Fin 2 → K, w 0 = c j.succ y ∧ w 1 = c 0 y ∧ _) ↔ _
  simp [Fin.exists_fin_succ_pi, transportedCenter, z, a, b, y]
  by_cases ht : t (Fin.last r) = 1
  · by_cases hl : recordedPolydisc ℓ t ∈ T.locus <;> simp [centerTranslation, ht, hl]
  · simp [centerTranslation, ht]
    constructor <;> intro h <;> linear_combination h

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The recorded tag and polydisc determine the coefficient used by the lift. -/
private theorem centerTranslation_lift [CharZero K]
    (hrec : ∀ y ∈ A, (fun i => y.2 (ℓ i)) = rv O ∘ y.1) {y} (hy : y ∈ A) :
    centerTranslation T ℓ (T.lift y).2 =
      (open Classical in
        if T.Collapsed y then 1 - T.liftPoint else if T.InLocus y then 1 else 0) := by
  classical
  have hold := recordedPolydisc_lift (T := T) hrec hy
  simp only [centerTranslation, hold]
  by_cases hcol : T.Collapsed y
  · have htwo : rv O 2 ≠ (1 : RV0 O) := (rv O).map_one ▸ Section4.rv_two_ne_rv_one O
    simp only [Centripetal.lift, Fin.snoc_last, hcol, ite_true, htwo, ite_false]
  · simp only [Centripetal.lift, Fin.snoc_last, hcol, ite_false, (rv O).map_one, ite_true]
    unfold Centripetal.InLocus
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Each surviving displacement equals its displacement before the lift. -/
private theorem transportedCenter_sub_lift [CharZero K] (hcoord : T.coord = k)
    (hfocus : T.focus = c 0) (hrec : ∀ y ∈ A, (fun i => y.2 (ℓ i)) = rv O ∘ y.1)
    (hc : ∀ j, CenterFrozen k (c j))
    {y} (hy : y ∈ A) (j : Fin M) :
    (T.lift y).1 k - transportedCenter T ℓ c j (T.lift y) = y.1 k - c j.succ y := by
  classical
  rw [transportedCenter, center_on_lift hcoord hc, center_on_lift hcoord hc,
    centerTranslation_lift hrec hy, ← hcoord]
  by_cases hcol : T.Collapsed y
  · simp only [Centripetal.lift, Function.update_self, hcol, ite_true, hfocus]
    ring
  · by_cases hl : T.InLocus y <;>
      simp [Centripetal.lift, hcol, hl, hfocus, sub_sub_sub_cancel_right]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The translated centres and their pairwise differences have constant labels on polydiscs. -/
private theorem centersRVConst_transportedCenter [CharZero K] (hcoord : T.coord = k)
    (hfocus : T.focus = c 0) (hrec : ∀ y ∈ A, (fun i => y.2 (ℓ i)) = rv O ∘ y.1)
    (hc : ∀ j, CenterFrozen k (c j))
    (hT : T.Valid .proper A) (hcrv : CentersRVConst d c A)
    (hsmall : ∀ y ∈ A, T.collapseRadius y < O.valuation d) :
    CentersRVConst d (transportedCenter T ℓ c) (T.lift '' A) := by
  classical
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hrv i j
  have ht := congrArg Prod.snd hrv
  change (T.lift q).2 = (T.lift p).2 at ht
  have hold : polydiscRVMap O q = polydiscRVMap O p := by
    rw [← recordedPolydisc_lift (T := T) hrec hq, ← recordedPolydisc_lift (T := T) hrec hp, ht]
  refine ⟨?_, ?_⟩
  · simpa only [transportedCenter, sub_sub_sub_cancel_right, center_on_lift hcoord hc] using
      (hcrv p hp q hq hold i.succ j.succ).1
  · have hscale := congrArg (centerTranslation T ℓ) ht
    simp only [transportedCenter, center_on_lift hcoord hc, hscale]
    have hap : O.valuation T.liftPoint = T.aperture := by
      rw [← hT.center_value, ← hT.liftPoint_rv, unsignedValue_rv]
    have hprod {y} (hy : y ∈ A) (hl : T.InLocus y) :
        O.valuation (c 0 y * T.liftPoint) < O.valuation d := by
      have hf := congrArg (unsignedValue O) (hT.focus_rv y hy hl)
      rw [hfocus, unsignedValue_rv, unsignedValue_rv] at hf
      rw [map_mul, hf, hap]
      exact hsmall y hy
    rw [centerTranslation_lift hrec hp]
    have hloc : T.InLocus q ↔ T.InLocus p := by simp only [Centripetal.InLocus, hold]
    by_cases hcol : T.Collapsed p
    · simp only [hcol, ite_true, mul_sub, mul_one, sub_sub_eq_add_sub]
      rw [show c i.succ q + c 0 q * T.liftPoint - c 0 q =
        c i.succ q - c 0 q + c 0 q * T.liftPoint by ring,
        show c i.succ p + c 0 p * T.liftPoint - c 0 p =
          c i.succ p - c 0 p + c 0 p * T.liftPoint by ring,
        truncRV_add_of_lt (hprod hq (hloc.mpr hcol.1)), truncRV_add_of_lt (hprod hp hcol.1)]
      exact (hcrv p hp q hq hold i.succ 0).1
    · by_cases hl : T.InLocus p
      · simpa only [hcol, hl, ite_false, ite_true, mul_one] using (hcrv p hp q hq hold i.succ 0).1
      · simpa only [hcol, hl, ite_false, mul_zero, sub_zero] using
          (hcrv p hp q hq hold i.succ 0).2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The eliminated label is determined by the old and new polydisc labels. -/
private theorem truncRV_center_zero_lift [CharZero K] (hcoord : T.coord = k)
    (hfocus : T.focus = c 0)
    (hcrv : CentersRVConst d c A)
    (hoff : ∀ y ∈ A, ¬ T.InLocus y →
      O.valuation (c 0 y) < O.valuation d ∨ rv O (c 0 y) ≠ rv O (y.1 k))
    (hd0 : d ≠ 0) (hsmall : ∀ y ∈ A, T.collapseRadius y < O.valuation d)
    {p q} (hp : p ∈ A) (hq : q ∈ A) (hold : polydiscRVMap O q = polydiscRVMap O p)
    (hrv : polydiscRVMap O (T.lift q) = polydiscRVMap O (T.lift p)) :
    truncRV O d (q.1 k - c 0 q) = truncRV O d (p.1 k - c 0 p) := by
  classical
  have hloc : T.InLocus q ↔ T.InLocus p := by simp only [Centripetal.InLocus, hold]
  have htag : (T.lift q).2 (Fin.last r) = (T.lift p).2 (Fin.last r) :=
    congrFun (congrArg Prod.snd hrv) _
  have hcol : T.Collapsed q ↔ T.Collapsed p := by
    rw [Centripetal.collapsed_iff_tag, Centripetal.collapsed_iff_tag, htag]
  by_cases hpcol : T.Collapsed p
  · have hclose {y} (hy : y ∈ A) (hc : T.Collapsed y) :
        O.valuation (y.1 k - c 0 y) < O.valuation d := by
      have h := hc.2
      rw [hcoord, hfocus] at h
      rcases h with h | h
      · exact h.trans (hsmall y hy)
      · simpa [h] using (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hd0))
    rw [truncRV_of_lt (hclose hq (hcol.mpr hpcol)), truncRV_of_lt (hclose hp hpcol)]
  · by_cases hpl : T.InLocus p
    · have hql := hloc.mpr hpl
      have hqc : ¬ T.Collapsed q := fun h => hpcol (hcol.mp h)
      apply truncRV_eq_of_rv_eq
      have he : rv O ((T.lift q).1 k) = rv O ((T.lift p).1 k) :=
        congrFun (congrArg Prod.fst hrv) k
      simpa [Centripetal.lift, hpcol, hqc, hpl, hql, hcoord, hfocus] using he
    · exact truncRV_sub_eq_of_off (congrFun (congrArg Prod.fst hold) k)
        (hcrv p hp q hq hold 0 0).2 (hoff q hq (fun h => hpl (hloc.mp h)))

omit hO in
/-- A lifted target is decided by the translated labels of its surviving centres. -/
private theorem isCenterPullback_lift_image [CharZero K] (hcoord : T.coord = k)
    (hfocus : T.focus = c 0) (hrec : ∀ y ∈ A, (fun i => y.2 (ℓ i)) = rv O ∘ y.1)
    (hc : ∀ j, CenterFrozen k (c j))
    (hT : T.Valid .proper A) (hA : rvHull O A ⊆ A)
    (hnz : ∀ y ∈ A, y.1 T.coord ≠ 0) (hcrv : CentersRVConst d c A)
    (hoff : ∀ y ∈ A, ¬ T.InLocus y →
      O.valuation (c 0 y) < O.valuation d ∨ rv O (c 0 y) ≠ rv O (y.1 k))
    (hd0 : d ≠ 0) (hsmall : ∀ y ∈ A, T.collapseRadius y < O.valuation d)
    (hB : B ⊆ A) (hcenter : IsCenterPullback k d c B) :
    IsCenterPullback k d (transportedCenter T ℓ c) (T.lift '' B) := by
  rintro _ ⟨p, hp, rfl⟩ z hz hlabels
  obtain ⟨q, hq, rfl, hold⟩ := Centripetal.exists_preimage_of_polydisc hT hA hnz (hB hp) hz
  refine ⟨q, hcenter p hp q hold (Fin.cases ?_ (fun j => ?_)), rfl⟩
  · exact truncRV_center_zero_lift hcoord hfocus hcrv hoff hd0 hsmall (hB hp) hq hold hz
  · simpa only [transportedCenter_sub_lift hcoord hfocus hrec hc hq,
      transportedCenter_sub_lift hcoord hfocus hrec hc (hB hp)] using hlabels j

end Transport

/-- **The head chain**: preparing the coordinate `k` of a definable, proper invariant, doubly
bounded `RV`-pullback along continuous centres. -/
theorem exists_center_chain (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {n : ℕ} (k : Fin (n + 1)) {d : K} (hd : d ∈ S.carrier .vf)
    (hd0 : d ≠ 0) :
    ∀ (M : ℕ) {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (ρ : K)
      (c : Fin M → (Fin (n + 1) → K) × (Fin r → RV0 O) → K),
      MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A) →
      IsProperInvariant O A → IsDoublyBoundedVF O (Prod.fst '' A) → rvHull O A = A →
      ρ ∈ S.carrier .vf → ρ ≠ 0 → O.valuation ρ ≤ O.valuation d →
      (∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber A t)) →
      (∀ y ∈ A, ∀ i, O.valuation ρ ≤ O.valuation (y.1 i)) →
      (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
        (fun v t => v (Sum.inr ()) = c j (v ∘ Sum.inl, t))) →
      (∀ j (y y' : (Fin (n + 1) → K) × (Fin r → RV0 O)),
        (∀ i : Fin (n + 1), k < i → y.1 i = y'.1 i) → y.2 = y'.2 → c j y = c j y') →
      (∀ j t, ContinuousOn (fun a => c j (a, t)) (vfFiber A t)) →
      CentersRVConst d c A →
      ∃ (r' : ℕ) (g : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O))
        (ρ' : K),
        IsSpecialCovariantFor S .proper (FrozenGood k.val) A (invClass O (O.valuation ρ) A) g ∧
        ρ' ∈ S.carrier .vf ∧ ρ' ≠ 0 ∧ O.valuation ρ' ≤ O.valuation ρ ∧
        (∀ B' ∈ invClass O (O.valuation ρ) A, g '' B' ∈ invClass O (O.valuation ρ') (g '' A)) ∧
        (∀ y ∈ g '' A, ∀ i, O.valuation ρ' ≤ O.valuation (y.1 i)) ∧
        rvHull O (g '' A) = g '' A ∧
        (∀ B ⊆ A, IsCenterPullback k d c B → rvHull O (g '' B) = g '' B) ∧
        (∀ y ∈ A, ∀ i, i ≠ k → (g y).1 i = y.1 i) := by
  have hF := I.section2.terms
  intro M
  induction M with
  | zero =>
    intro r A ρ c _ hAi hAdb hpb hρ hρ0 _ _ hval _ _ _ _
    refine ⟨r, id, ρ, .id _ _ ⟨hAi, hAdb, hAi.doublyBounded⟩, hρ, hρ0, le_rfl,
      ?_, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩
    · simpa only [image_id] using fun B' hB' => hB'
    · simpa only [image_id] using hval
    · simpa only [image_id] using hpb
    · intro B _ hBc
      simpa only [image_id] using
        Subset.antisymm ((isCenterPullback_zero_iff k d c B).mp hBc) (subset_rvHull O B)
  | succ M ih =>
    intro r A ρ c hA hAi hAdb hApb hρ hρ0 hρd hAiρ hval hc hcf hcc hcrv
    -- Record the original VF leading terms before moving the head.
    let A₀ := regularize O '' A
    let c₀ := regularizedCenter c
    have hρv : O.valuation ρ ≠ 0 := by simpa using hρ0
    have hA₀ : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A₀) :=
      mixedPred_image ((hA.comap Sum.inl Sum.inl).and mixedPred_regularize_graph)
    have hA₀i : IsProperInvariant O A₀ := IsProperInvariant.regularize hAi hAdb
    have hA₀db : IsDoublyBoundedVF O (Prod.fst '' A₀) := by
      rwa [Set.image_image]
    have hA₀pb : rvHull O A₀ = A₀ := IntegrationTCVF.Section4.rvHull_regularize hApb
    have hregMap (B' : Set _) (hB' : B' ∈ invClass O (O.valuation ρ) A) :
        regularize O '' B' ∈ invClass O (O.valuation ρ) A₀ :=
      regularize_mem_invClass hρv hval hB'
    have hA₀inv := hregMap A ⟨Subset.rfl, hAiρ⟩
    have hA₀val : ∀ y ∈ A₀, ∀ i, O.valuation ρ ≤ O.valuation (y.1 i) := by
      rintro _ ⟨y, hy, rfl⟩ i
      exact hval y hy i
    have hA₀nz : ∀ y ∈ A₀, y.1 k ≠ 0 := fun y hy =>
      (map_ne_zero O.valuation).mp ((zero_lt_iff.mpr hρv).trans_le (hA₀val y hy k)).ne'
    let ℓ : Fin (n + 1) → Fin (n + 1 + r) := Fin.castAdd r
    have hrec : ∀ y ∈ A₀, (fun i => y.2 (ℓ i)) = rv O ∘ y.1 :=
      by
        rintro _ ⟨y, -, rfl⟩
        exact funext fun i => Fin.append_left _ _ i
    have hc₀ : ∀ j, MixedPred (O := O) (J := L) (P := P) S
        (I := Fin (n + 1) ⊕ Unit) (R := Fin (n + 1 + r))
        (fun v t => v (Sum.inr ()) = c₀ j (v ∘ Sum.inl, t)) :=
      fun j => (hc j).comap id (Fin.natAdd (n + 1))
    have hc₀f : ∀ j (y y' : (Fin (n + 1) → K) × (Fin (n + 1 + r) → RV0 O)),
        (∀ i : Fin (n + 1), k < i → y.1 i = y'.1 i) → y.2 = y'.2 → c₀ j y = c₀ j y' :=
      fun j y y' hv ht => hcf j (y.1, y.2 ∘ Fin.natAdd (n + 1))
        (y'.1, y'.2 ∘ Fin.natAdd (n + 1)) hv (congrArg (fun u => u ∘ Fin.natAdd (n + 1)) ht)
    have hc₀c : ∀ j t, ContinuousOn (fun a => c₀ j (a, t)) (vfFiber A₀ t) :=
      fun j => continuousOn_regularizedCenter (hcc j)
    have hc₀rv : CentersRVConst d c₀ A₀ := centersRVConst_regularize hcrv
    obtain ⟨α, hα, hα0, hαρ, hcov⟩ :=
      exists_center_radius I pts hρ hρ0 hA₀ hA₀i hA₀inv.2 (hc₀ 0) (hc₀c 0)
    obtain ⟨e, he, he0, he1, heval⟩ :=
      exists_center_aperture I pts (k := k) hd hd0 hρ hρ0 hA₀ hA₀i.bounded
    let T := centerStep k (ℓ k) A₀ (c₀ 0) d ρ α e
    have hap (y) (hy : y ∈ A₀) : T.collapseRadius y < O.valuation d := (heval y hy).1
    have hT : T.Valid .proper A₀ :=
      centerStep_valid hA₀i hA₀db hA₀inv.2 hA₀val (fun y hy => congrFun (hrec y hy) k)
        (hc₀f 0) hc₀rv hρ0 hα0 he0 hαρ he1 hcov (fun y hy => (heval y hy).2)
    have hdef : CentripetalDefinable S T := by
      have hl := mixedPred_centerStep_locus (k := k) (lead := ℓ k) (ρ := ρ) (α := α) (e := e)
        hF hd hA₀ (hc₀ 0)
      refine ⟨hl, hc₀ 0, mixedPred_centerStep_radius hl hα, mixedPred_centerStep_radius hl hρ,
        ?_, he⟩
      change rv O e ∈ S.carrier .rv
      rw [← canonicalStructure_rvMap (L := L) O hO.out P]
      exact S.rvMap_mem he
    have hgood : FrozenGood k.val _ A₀ T :=
      ⟨⟨le_rfl, fun y y' _ h hrv => hc₀f 0 y y' (fun i hi => h i hi.le) hrv⟩,
        fun t => (hc₀c 0 t).mono fun _ hy => hy.1⟩
    let A₁ := T.lift '' A₀
    let c₁ := transportedCenter T ℓ c₀
    obtain ⟨b, hb, hb0, hbα, hbc⟩ := exists_center_image_radius pts hF hα hα0 hρ hρ0 he he0
    have hbv : O.valuation b ≠ 0 := by simpa using hb0
    have hbρ := hbα.trans hαρ
    have hres (B' : Set _) (hB' : B' ∈ invClass O (O.valuation ρ) A₀) :
        (T.restrictLocus B').Valid .proper B' :=
      Centripetal.Valid.restrictLocus_of_isInvariant hT hρv
        (fun _ _ => ⟨hαρ, le_rfl⟩) hA₀val hB'.1 hB'.2
    have hmap : ∀ B' ∈ invClass O (O.valuation ρ) A₀,
        T.lift '' B' ∈ invClass O (O.valuation b) A₁ :=
      fun B' hB' => ⟨image_mono hB'.1, Centripetal.isInvariant_lift_image_restrict
        (fun _ _ => ⟨le_rfl, hαρ⟩) hA₀val hB'.1 (hres B' hB') hB'.2 hbv hbρ hbρ hbα hbc⟩
    have hA₁ : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A₁) :=
      mixedPred_image ((hA₀.comap Sum.inl Sum.inl).and
        (Centripetal.mixedPred_lift_graph hF hT hdef))
    obtain ⟨hA₁i, hA₁db⟩ := Centripetal.isProperInvariant_lift_image I hT hdef
    have hTchain : IsSpecialCovariantFor S .proper (FrozenGood k.val) A₀
        (invClass O (O.valuation ρ) A₀) T.lift := by
      refine .centripetal _ _ T hT hdef hgood (fun B' hB' _ => hres B' hB') ?_
      intro B' hB' _
      obtain ⟨hsub, hinv⟩ := hmap B' hB'
      have hi := hA₁i.subset_bounded hsub ⟨_, hbv, hinv⟩
      obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hA₁db
      exact ⟨hi, (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, fun a ha => hbound a (image_mono hsub ha)⟩,
        hi.doublyBounded⟩
    have hA₁pb : rvHull O A₁ = A₁ := Centripetal.isRVPullback_lift hT hA₀pb.le hA₀nz
    have hA₁val : ∀ y ∈ A₁, ∀ i, O.valuation b ≤ O.valuation (y.1 i) := by
      rintro _ ⟨y, hy, rfl⟩ i
      exact hbc.trans (Centripetal.le_valuation_lift hT hρv hA₀val y hy i)
    have hoff : ∀ y ∈ A₀, ¬ T.InLocus y →
        O.valuation (c₀ 0 y) < O.valuation d ∨ rv O (c₀ 0 y) ≠ rv O (y.1 k) := by
      intro y hy hn
      simpa only [T, centerStep_inLocus_iff hc₀rv hy, not_and_or, not_not] using hn
    -- Recurse on the surviving centres, then compose the three maps.
    obtain ⟨r', g, ρ', hg, hρ', hρ'0, hρ'b, hgmap, hgval, hgpb, hgB, hgfixed⟩ :=
      ih A₁ b c₁ hA₁ hA₁i hA₁db hA₁pb hb hb0 (hbρ.trans hρd)
        (hmap A₀ hA₀inv).2 hA₁val
        (fun j => mixedPred_transportedCenter (ℓ := ℓ) hF hdef hc₀ j)
        (transportedCenter_frozen hc₀f)
        (continuousOn_transportedCenter rfl hrec hA₀pb.le hc₀f hc₀c)
        (centersRVConst_transportedCenter rfl rfl hrec hc₀f hT hc₀rv hap)
    refine ⟨r', (g ∘ T.lift) ∘ regularize O, ρ',
      .comp (.regularize _ _ ⟨hAi, hAdb, hAi.doublyBounded⟩)
        (.comp hTchain hg fun B' hB' _ => hmap B' hB')
        (fun B' hB' _ => hregMap B' hB'), hρ', hρ'0, hρ'b.trans hbρ, ?_⟩
    simp only [Set.image_comp]
    refine ⟨fun B' hB' => hgmap _ (hmap _ (hregMap B' hB')), hgval, hgpb, ?_, ?_⟩
    · intro B hBA hBc
      have hsub : regularize O '' B ⊆ A₀ := image_mono hBA
      exact hgB _ (image_mono hsub)
        (isCenterPullback_lift_image rfl rfl hrec hc₀f hT hA₀pb.le hA₀nz hc₀rv hoff hd0 hap hsub
          (isCenterPullback_regularize hBc))
    · intro y hy i hi
      change (g (T.lift (regularize O y))).1 i = y.1 i
      rw [hgfixed _ ⟨_, ⟨_, hy, rfl⟩, rfl⟩ i hi]
      simp only [Centripetal.lift, Function.update_of_ne (show i ≠ T.coord from hi), regularize]

end IntegrationTCVF.Section4
