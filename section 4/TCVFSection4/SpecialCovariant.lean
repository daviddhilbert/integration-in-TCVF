module

public import TCVFSection4.CovariantRestriction

/-!
# Convention 4.7 and Definition 4.8 · Regularization and special covariant bijections

Convention 4.7: the regularization of `A` is `can(A) = {(a, rv(a), t) : (a, t) ∈ A}`
(`regularize`), a bijection onto its image (`regularize_injective`). A proper invariant set with
doubly bounded `A_VF` stays proper invariant (`IsProperInvariant.regularize`): the `RV`-polydiscs
are open polydiscs of radius at least the lower bound of the values.

Definition 4.8. A *centripetal transformation* (`Centripetal`) acts on one `VF`-coordinate
(`coord`, the paper's first coordinate) of a set `A` of points `(y, x)`, `y ∈ VF^{n+1}`,
`x ∈ RV^r`. Its data:

* the *locus*, an `RV`-pullback `C ⊆ RVH(A)` given by its set of `RV`-polydiscs (`locus`);
* the *focus* `λ`, a function of the other coordinates (`focus`, which does not depend on
  `y_coord`), with `λ(x) ∈ pr_1(𝔭)` on each `RV`-polydisc `𝔭 ⊆ C`;
* the radii `α_𝔭` (other coordinates) and `β_𝔭` (the moved coordinate): `𝔭 ∩ A` is
  `(α_𝔭, β_𝔭)`-invariant and `λ_𝔭` is `(α_𝔭, β_𝔭)`-covariant; all radii are `∞` if `A` is pseudo
  and all are in `|Γ|` if `A` is proper (then `A` is doubly bounded);
* the *aperture* `(γ, t)`: `γ ≥ 0` (`γ ≤ 1` in Lean's order), `γ = ∞` exactly in the pseudo
  case, `γ_𝔭 = rad(pr_1(𝔭)) + γ ≥ β_𝔭`, and `t ∈ γ^♯`.

On `𝔭 ∩ A` the transformation sends `(a, x)` to `(a - λ(x), x)` if `π_{γ_𝔭}(a) ≠ π_{γ_𝔭}(λ(x))`
and to `(t_𝔭, x)`, `t_𝔭 = t · rv(pr_1(𝔭))`, otherwise; it is the identity off `C`
(`Centripetal.transform`, whose two kinds of values are the two summands of a disjoint union).
The *lift* (`Centripetal.lift`) replaces the second clause by `a - λ(x)(1 - c)` for a point
`c ∈ t^♯`, and records which clause applies in a new `RV`-coordinate (the paper's "we take their
disjoint union"): `rv(2)` in the second clause, `rv(1)` otherwise.

The definition is read, as the paper does through Convention 4.7, on a regularized set: one
`RV`-coordinate of every point of `A` (`lead`) is `rv` of the moved coordinate
(`Centripetal.Valid.regular`). The polydisc `𝔭` of a point is then visible in its
`RV`-coordinates, and the lift is injective on `A` (`Centripetal.lift_injOn`).

A *special covariant bijection* (`IsSpecialCovariant`) is a finite composition of
regularizations and lifted centripetal transformations, all pseudo or all proper
(`SpecialKind`). Its length counts the centripetal transformations. The definability of the
data over the base `S` is part of the definition (`CentripetalDefinable`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

/-! ### Convention 4.7 -/

section Regularization

variable {K : Type*} [Field K] (O : ValuationSubring K) {n r : ℕ}

/-- Convention 4.7: the regularization `(a, t) ↦ (a, rv(a), t)`. -/
@[expose]
def regularize (x : (Fin n → K) × (Fin r → RV0 O)) : (Fin n → K) × (Fin (n + r) → RV0 O) :=
  (x.1, Fin.append (rv O ∘ x.1) x.2)

variable {O}

theorem regularize_injective : Function.Injective (regularize O (n := n) (r := r)) := by
  rintro ⟨a, t⟩ ⟨a', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext h1 (funext fun j => ?_)
  have := congrFun h2 (Fin.natAdd n j)
  simpa only [Fin.append_right] using this

/-- Convention 4.7: the regularization of a proper invariant set with doubly bounded `A_VF` is
proper invariant. -/
theorem IsProperInvariant.regularize {A : Set ((Fin n → K) × (Fin r → RV0 O))}
    (h : IsProperInvariant O A) (hdb : IsDoublyBoundedVF O (Prod.fst '' A)) :
    IsProperInvariant O (Section4.regularize O '' A) := by
  obtain ⟨δ, hδ, hδb⟩ := (isDoublyBoundedVF_iff _).mp hdb
  obtain ⟨ε, hε, hεb⟩ := (isDoublyBoundedRV_iff _).mp h.doublyBounded
  obtain ⟨γ, hγ, hinv⟩ := h.radius
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp h.bounded
    exact (isBoundedVF_iff _).mpr ⟨β, hβ, fun a ⟨x, ⟨y, hy, hyx⟩, hx⟩ i => by
      rw [← hx, ← hyx]
      exact hb _ ⟨y, hy, rfl⟩ i⟩
  · have hm : min δ ε ≠ 0 := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε)).ne'
    refine (isDoublyBoundedRV_iff _).mpr ⟨min δ ε, hm, ?_⟩
    rintro u ⟨x, ⟨y, hy, rfl⟩, rfl⟩ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Section4.regularize, Fin.append_left, Function.comp_apply, unsignedValue_rv]
      have hb := hδb _ ⟨y, hy, rfl⟩ i
      exact ⟨(min_le_left _ _).trans hb.1,
        hb.2.trans (inv_anti₀ (zero_lt_iff.mpr hm) (min_le_left _ _))⟩
    · simp only [Section4.regularize, Fin.append_right]
      have hb := hεb _ ⟨y, hy, rfl⟩ i
      exact ⟨(min_le_right _ _).trans hb.1,
        hb.2.trans (inv_anti₀ (zero_lt_iff.mpr hm) (min_le_right _ _))⟩
  · refine ⟨min γ δ, (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hδ)).ne', fun u => ?_⟩
    refine (isInvariant_const_iff (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hδ)).ne').mpr ?_
    rintro a ⟨⟨a₀, t⟩, hA, hreg⟩ b hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hreg
    have hbA : (b, t) ∈ A := (isInvariant_const_iff hγ).mp (hinv t) a₀ hA
      (openPolydisc_mono a₀ (min_le_left _ _) hb)
    refine ⟨(b, t), hbA, Prod.ext rfl ?_⟩
    change Fin.append (rv O ∘ b) t = Fin.append (rv O ∘ a₀) t
    congr 1
    funext i
    have ha0 : a₀ i ≠ 0 := by
      intro h0
      have := (hδb a₀ ⟨(a₀, t), hA, rfl⟩ i).1
      rw [h0, map_zero] at this
      exact hδ (le_antisymm this zero_le)
    refine (rv_eq_rv_iff_valuation O ha0).mpr ?_
    exact lt_of_lt_of_le ((hb i).trans_le (min_le_right _ _)) (hδb a₀ ⟨(a₀, t), hA, rfl⟩ i).1

/-- A point with the polydisc of a regularization has an unregularized representative
with the original polydisc. -/
theorem regularize_preimage_of_polydisc
    {y : (Fin n → K) × (Fin r → RV0 O)}
    {z : (Fin n → K) × (Fin (n + r) → RV0 O)}
    (hz : polydiscRVMap O z = polydiscRVMap O (regularize O y)) :
    ∃ y', regularize O y' = z ∧ polydiscRVMap O y' = polydiscRVMap O y := by
  have hv : rv O ∘ z.1 = rv O ∘ y.1 := congrArg Prod.fst hz
  have ht := congrArg Prod.snd hz
  refine ⟨(z.1, y.2), Prod.ext rfl ?_, Prod.ext hv rfl⟩
  exact (congrArg (fun t => Fin.append t y.2) hv).trans ht.symm

/-- Regularization preserves an RV-pullback. -/
theorem rvHull_regularize {A : Set ((Fin n → K) × (Fin r → RV0 O))}
    (hA : rvHull O A = A) :
    rvHull O (regularize O '' A) = regularize O '' A := by
  refine Subset.antisymm ?_ (subset_rvHull O _)
  rintro z ⟨_, ⟨y, hy, rfl⟩, hz⟩
  obtain ⟨y', rfl, hy'⟩ := IntegrationTCVF.Section4.regularize_preimage_of_polydisc hz.symm
  exact ⟨y', hA.le ⟨y, hy, hy'.symm⟩, rfl⟩

end Regularization

/-! ### Definition 4.8 -/

/-- Pseudo and proper special covariant transformations (Definition 4.8). -/
inductive SpecialKind
  | pseudo
  | proper

section Domain

variable {K : Type*} [Field K] {O : ValuationSubring K} {n r : ℕ}

/-- The admissible domains of Definition 4.8. -/
@[expose]
def SpecialKind.Domain (O : ValuationSubring K) (kind : SpecialKind)
    (A : Set ((Fin n → K) × (Fin r → RV0 O))) : Prop :=
  match kind with
  | .pseudo => True
  | .proper =>
      IsProperInvariant O A ∧ IsDoublyBoundedVF O (Prod.fst '' A) ∧
        IsDoublyBoundedRV O (Prod.snd '' A)

/-- Regularization preserves the admissible domain condition. -/
theorem SpecialKind.Domain.regularize {kind : SpecialKind}
    {A : Set ((Fin n → K) × (Fin r → RV0 O))} (hA : kind.Domain O A) :
    kind.Domain O (Section4.regularize O '' A) := by
  cases kind with
  | pseudo => trivial
  | proper =>
    have hInv := hA.1.regularize hA.2.1
    refine ⟨hInv, ?_, hInv.doublyBounded⟩
    rw [Set.image_image]
    exact hA.2.1

end Domain

section Centripetal

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The data of a centripetal transformation on points `(y, x)`, `y ∈ VF^{n+1}`, `x ∈ RV^r`
(Definition 4.8). -/
structure Centripetal (n r : ℕ) where
  /-- The moved `VF`-coordinate. -/
  coord : Fin (n + 1)
  /-- The `RV`-coordinate holding `rv` of the moved coordinate (regularization). -/
  lead : Fin r
  /-- The `RV`-polydiscs of the locus `C`. -/
  locus : Set ((Fin (n + 1) → RV0 O) × (Fin r → RV0 O))
  /-- The focus `λ`, a function of the other coordinates. -/
  focus : (Fin (n + 1) → K) × (Fin r → RV0 O) → K
  /-- The radius `α_𝔭` of the other `VF`-coordinates on the `RV`-polydisc `𝔭`. -/
  radiusOther : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) → O.ValueGroup
  /-- The radius `β_𝔭` of the moved coordinate on the `RV`-polydisc `𝔭`. -/
  radiusFocus : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) → O.ValueGroup
  /-- The aperture `γ`. -/
  aperture : O.ValueGroup
  /-- The point `t ∈ γ^♯` of the aperture. -/
  center : RV0 O
  /-- The point `c ∈ t^♯` of the lift. -/
  liftPoint : K

omit [Field K] in
/-- The two values of the clause coordinate are distinct. -/
theorem rv_two_ne_rv_one {K : Type*} [Field K] [CharZero K] (O : ValuationSubring K) :
    rv O 2 ≠ rv O 1 := by
  rw [Ne, rv_eq_rv_iff_valuation O one_ne_zero]
  norm_num

namespace Centripetal

variable {O} {n r : ℕ} (T : Centripetal O n r)

/-- The point lies in the locus `C`. -/
@[expose]
def InLocus (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) : Prop :=
  polydiscRVMap O y ∈ T.locus

/-- `γ_𝔭 = rad(pr_1(𝔭)) + γ` at a point of `𝔭`: in Lean's multiplicative notation the product
of the value of the moved coordinate with the aperture. -/
@[expose]
def collapseRadius (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) : O.ValueGroup :=
  O.valuation (y.1 T.coord) * T.aperture

/-- The second clause of (CT): `π_{γ_𝔭}(a) = π_{γ_𝔭}(λ(x))` on the locus. -/
@[expose]
def Collapsed (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) : Prop :=
  T.InLocus y ∧ SameClass O (T.collapseRadius y) (y.1 T.coord) (T.focus y)

open Classical in
/-- Definition 4.8: the centripetal transformation `η`. The first summand holds the values of
the first and third clauses of (CT), the second summand those of the second clause, with the
moved coordinate removed and `t_𝔭 = t · rv(pr_1(𝔭))` appended to the `RV`-coordinates. -/
@[expose]
def transform (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) :
    ((Fin (n + 1) → K) × (Fin r → RV0 O)) ⊕ ((Fin n → K) × (Fin (r + 1) → RV0 O)) :=
  if T.Collapsed y then
    .inr (T.coord.removeNth y.1, Fin.snoc y.2 (T.center * rv O (y.1 T.coord)))
  else if T.InLocus y then
    .inl (Function.update y.1 T.coord (y.1 T.coord - T.focus y), y.2)
  else .inl y

open Classical in
/-- Definition 4.8: the lift `η^♭`. On the locus the moved coordinate `a` becomes `a - λ(x)`
(first clause) or `a - λ(x)(1 - c)` (second clause); off the locus nothing moves. The new last
`RV`-coordinate records the clause: `rv(2)` in the second clause and `rv(1)` otherwise (two
distinct nonzero constants, so that images of doubly bounded sets stay doubly bounded). -/
@[expose]
def lift (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) :
    (Fin (n + 1) → K) × (Fin (r + 1) → RV0 O) :=
  (Function.update y.1 T.coord (y.1 T.coord -
      (if T.Collapsed y then T.focus y * (1 - T.liftPoint)
        else if T.InLocus y then T.focus y else 0)),
    Fin.snoc y.2 (if T.Collapsed y then rv O 2 else rv O 1))

variable (kind : SpecialKind)

/-- The conditions of Definition 4.8 for the data `T` on the set `A`, of the given kind. -/
structure Valid (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) : Prop where
  /-- `A` is regularized in the moved coordinate (Convention 4.7). -/
  regular : ∀ y ∈ A, y.2 T.lead = rv O (y.1 T.coord)
  /-- The locus lies in the `RV`-hull of `A`. -/
  locus_subset : T.locus ⊆ polydiscRVMap O '' A
  /-- The focus does not depend on the moved coordinate. -/
  focus_update : ∀ y a, T.focus (Function.update y.1 T.coord a, y.2) = T.focus y
  /-- The focus lies in the `RV`-disc of the moved coordinate. -/
  focus_rv : ∀ y ∈ A, T.InLocus y → rv O (T.focus y) = rv O (y.1 T.coord)
  /-- `𝔭 ∩ A` is `(α_𝔭, β_𝔭)`-invariant. -/
  invariant : ∀ u ∈ T.locus, IsInvariant O
    (fun i => if i = T.coord then T.radiusFocus u else T.radiusOther u)
    {a | (a, u.2) ∈ A ∧ rv O ∘ a = u.1}
  /-- `λ_𝔭` is `(α_𝔭, β_𝔭)`-covariant (it does not see the moved coordinate). -/
  covariant : ∀ u ∈ T.locus, IsCovariant O
    (fun i => if i = T.coord then 0 else T.radiusOther u) (fun _ : Unit => T.radiusFocus u)
    {a | (a, u.2) ∈ A ∧ rv O ∘ a = u.1} (fun a _ => T.focus (a, u.2))
  /-- The aperture is nonnegative. -/
  aperture_le : T.aperture ≤ 1
  /-- `γ_𝔭 ≥ β_𝔭`. -/
  aperture_radius : ∀ u ∈ T.locus, unsignedValue O (u.1 T.coord) * T.aperture ≤ T.radiusFocus u
  /-- `t ∈ γ^♯`. -/
  center_value : unsignedValue O T.center = T.aperture
  /-- `c ∈ t^♯`. -/
  liftPoint_rv : rv O T.liftPoint = T.center
  /-- Pseudo: all radii and the aperture are `∞`. Proper: none is, and `A` is proper invariant
  and doubly bounded. -/
  kind_spec : match kind with
    | .pseudo => T.aperture = 0 ∧ ∀ u ∈ T.locus, T.radiusOther u = 0 ∧ T.radiusFocus u = 0
    | .proper => T.aperture ≠ 0 ∧ (∀ u ∈ T.locus, T.radiusOther u ≠ 0 ∧ T.radiusFocus u ≠ 0) ∧
        IsProperInvariant O A ∧ IsDoublyBoundedVF O (Prod.fst '' A)

variable {kind}

/-- A valid centripetal transformation has an admissible domain. -/
theorem Valid.domain {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hT : T.Valid kind A) : kind.Domain O A := by
  cases kind with
  | pseudo => trivial
  | proper =>
    obtain ⟨_, _, hA, hdb⟩ := hT.kind_spec
    exact ⟨hA, hdb, hA.doublyBounded⟩

/-- **The lift is injective on `A`**: the old leading term and the clause are recorded in the
`RV`-coordinates, so the moved coordinate can be recovered. -/
theorem lift_injOn [CharZero K] {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hT : T.Valid kind A) :
    InjOn T.lift A := by
  classical
  intro y hy y' hy' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hx : y.2 = y'.2 := by
    funext j
    have := congrFun h2 (Fin.castSucc j)
    simp only [Fin.snoc_castSucc] at this
    exact this
  have htag : (if T.Collapsed y then rv O 2 else rv O 1) =
      if T.Collapsed y' then rv O 2 else rv O 1 := by
    have := congrFun h2 (Fin.last r)
    simp only [Fin.snoc_last] at this
    exact this
  have hrv : rv O (y.1 T.coord) = rv O (y'.1 T.coord) := by
    rw [← hT.regular y hy, ← hT.regular y' hy', hx]
  have hoth : ∀ i ≠ T.coord, y.1 i = y'.1 i := fun i hi => by
    simpa [lift, Function.update_of_ne hi] using congrFun h1 i
  -- the two points have the same `RV`-polydisc and the same focus
  have hpoly : polydiscRVMap O y = polydiscRVMap O y' := by
    refine Prod.ext (funext fun i => ?_) hx
    by_cases hi : i = T.coord
    · subst hi
      exact hrv
    · simp [polydiscRVMap, hoth i hi]
  have hy'eq : y' = (Function.update y.1 T.coord (y'.1 T.coord), y.2) := by
    refine Prod.ext (funext fun i => ?_) hx.symm
    by_cases hi : i = T.coord
    · subst hi
      simp
    · simp [Function.update_of_ne hi, hoth i hi]
  have hfoc : T.focus y' = T.focus y := by
    rw [hy'eq, hT.focus_update]
  have hloc : T.InLocus y ↔ T.InLocus y' := by
    simp only [InLocus, hpoly]
  have hcol : T.Collapsed y ↔ T.Collapsed y' := by
    by_cases hc : T.Collapsed y <;> by_cases hc' : T.Collapsed y'
    · exact iff_of_true hc hc'
    · rw [ite_eq_left hc, ite_eq_right hc'] at htag
      exact absurd htag (rv_two_ne_rv_one O)
    · rw [ite_eq_right hc, ite_eq_left hc'] at htag
      exact absurd htag.symm (rv_two_ne_rv_one O)
    · exact iff_of_false hc hc'
  have hcoord := congrFun h1 T.coord
  simp only [Function.update_self] at hcoord
  have hmain : y.1 T.coord = y'.1 T.coord := by
    by_cases hc : T.Collapsed y
    · have hc' := hcol.mp hc
      rw [ite_eq_left hc, ite_eq_left hc', hfoc] at hcoord
      exact sub_left_injective hcoord
    · have hc' : ¬ T.Collapsed y' := fun h => hc (hcol.mpr h)
      rw [ite_eq_right hc, ite_eq_right hc'] at hcoord
      by_cases hl : T.InLocus y
      · rw [ite_eq_left hl, ite_eq_left (hloc.mp hl), hfoc] at hcoord
        exact sub_left_injective hcoord
      · rw [ite_eq_right hl, ite_eq_right (fun h => hl (hloc.mpr h))] at hcoord
        simpa using hcoord
  refine Prod.ext (funext fun i => ?_) hx
  by_cases hi : i = T.coord
  · subst hi
    exact hmain
  · exact hoth i hi

end Centripetal

end Centripetal

/-! ### Definability of the data -/

section Definable

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

variable {n r : ℕ}

/-- The data of a centripetal transformation are definable over `S`: the locus, the graph of the
focus and the graphs of the radii (coded through the `RV`-coordinate `|vrv|`), and the points `t`
and `c` of the aperture and the lift. -/
structure CentripetalDefinable (S : SortedSubstructure M₀) (T : Centripetal O n r) : Prop where
  locus : MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := Fin (n + 1) ⊕ Fin r)
    (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ T.locus)
  focus : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
    (fun v t => v (Sum.inr ()) = T.focus (v ∘ Sum.inl, t))
  radiusOther : MixedPred (O := O) (J := L) (P := P) S
    (I := Empty) (R := (Fin (n + 1) ⊕ Fin r) ⊕ Unit)
    (fun _ t => (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr) ∈ T.locus ∧
      unsignedValue O (t (Sum.inr ())) =
        T.radiusOther (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr))
  radiusFocus : MixedPred (O := O) (J := L) (P := P) S
    (I := Empty) (R := (Fin (n + 1) ⊕ Fin r) ⊕ Unit)
    (fun _ t => (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr) ∈ T.locus ∧
      unsignedValue O (t (Sum.inr ())) =
        T.radiusFocus (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr))
  center : T.center ∈ S.carrier .rv
  liftPoint : T.liftPoint ∈ S.carrier .vf

local notation "Point[" r "]" => (Fin (n + 1) → K) × (Fin r → RV0 O)

/-- **Definition 4.8**: a special covariant bijection on `A` with `ℓ` centripetal steps. -/
inductive IsSpecialCovariantOfLength (S : SortedSubstructure M₀) (kind : SpecialKind) :
    ℕ → {r r' : ℕ} → Set (Point[r]) → (Point[r] → Point[r']) → Prop
  | id {r : ℕ} (A : Set (Point[r])) (hA : kind.Domain O A) :
      IsSpecialCovariantOfLength S kind 0 A id
  | regularize {r : ℕ} (A : Set (Point[r])) (hA : kind.Domain O A) :
      IsSpecialCovariantOfLength S kind 0 A (regularize O)
  | centripetal {r : ℕ} (A : Set (Point[r])) (T : Centripetal O n r)
      (hT : T.Valid kind A) (hdef : CentripetalDefinable S T) (hA : kind.Domain O A) :
      IsSpecialCovariantOfLength S kind 1 A T.lift
  | comp {ℓ m r r' r'' : ℕ} {A : Set (Point[r])} {f : Point[r] → Point[r']}
      {g : Point[r'] → Point[r'']}
      (hf : IsSpecialCovariantOfLength S kind ℓ A f)
      (hg : IsSpecialCovariantOfLength S kind m (f '' A) g) :
      IsSpecialCovariantOfLength S kind (ℓ + m) A (g ∘ f)
  | congr {ℓ r r' : ℕ} {A : Set (Point[r])} {f g : Point[r] → Point[r']}
      (hf : IsSpecialCovariantOfLength S kind ℓ A f) (he : EqOn f g A) :
      IsSpecialCovariantOfLength S kind ℓ A g

/-- A special covariant bijection has an admissible domain. -/
theorem IsSpecialCovariantOfLength.domain {S : SortedSubstructure M₀} {kind : SpecialKind}
    {ℓ r r' : ℕ} {A : Set (Point[r])} {f : Point[r] → Point[r']}
    (h : IsSpecialCovariantOfLength S kind ℓ A f) : kind.Domain O A := by
  induction h with
  | id _ hA | regularize _ hA | centripetal _ _ _ _ hA => exact hA
  | comp _ _ ihf _ => exact ihf
  | congr _ _ ih => exact ih

/-- A special covariant bijection is injective on its domain. -/
theorem IsSpecialCovariantOfLength.injOn {S : SortedSubstructure M₀} {kind : SpecialKind}
    {ℓ r r' : ℕ} {A : Set (Point[r])} {f : Point[r] → Point[r']}
    (h : IsSpecialCovariantOfLength S kind ℓ A f) : InjOn f A := by
  induction h with
  | id A _ => exact injOn_id A
  | regularize _ _ => exact regularize_injective.injOn
  | centripetal _ T hT _ _ => exact T.lift_injOn hT
  | comp _ _ ihf ihg => exact ihg.comp ihf (mapsTo_image _ _)
  | congr _ he ih => exact ih.congr he

/-- A finite composition of regularizations and lifted centripetal transformations of a fixed
kind, with data definable over `S`. -/
abbrev IsSpecialCovariant (S : SortedSubstructure M₀) (kind : SpecialKind)
    {r r' : ℕ} (A : Set (Point[r])) (f : Point[r] → Point[r']) : Prop :=
  ∃ ℓ, IsSpecialCovariantOfLength S kind ℓ A f

namespace IsSpecialCovariant

theorem id {S : SortedSubstructure M₀} {kind : SpecialKind} {r : ℕ}
    (A : Set (Point[r])) (hA : kind.Domain O A) : IsSpecialCovariant S kind A id :=
  ⟨0, .id A hA⟩

theorem regularize {S : SortedSubstructure M₀} {kind : SpecialKind} {r : ℕ}
    (A : Set (Point[r])) (hA : kind.Domain O A) :
    IsSpecialCovariant S kind A (Section4.regularize O) :=
  ⟨0, .regularize A hA⟩

theorem centripetal {S : SortedSubstructure M₀} {kind : SpecialKind} {r : ℕ}
    (A : Set (Point[r])) (T : Centripetal O n r) (hT : T.Valid kind A)
    (hdef : CentripetalDefinable S T) (hA : kind.Domain O A) :
    IsSpecialCovariant S kind A T.lift :=
  ⟨1, .centripetal A T hT hdef hA⟩

theorem comp {S : SortedSubstructure M₀} {kind : SpecialKind} {r r' r'' : ℕ}
    {A : Set (Point[r])} {f : Point[r] → Point[r']} {g : Point[r'] → Point[r'']}
    (hf : IsSpecialCovariant S kind A f) (hg : IsSpecialCovariant S kind (f '' A) g) :
    IsSpecialCovariant S kind A (g ∘ f) :=
  let ⟨ℓ, hf⟩ := hf
  let ⟨m, hg⟩ := hg
  ⟨ℓ + m, hf.comp hg⟩

theorem congr {S : SortedSubstructure M₀} {kind : SpecialKind} {r r' : ℕ}
    {A : Set (Point[r])} {f g : Point[r] → Point[r']}
    (hf : IsSpecialCovariant S kind A f) (he : EqOn f g A) : IsSpecialCovariant S kind A g :=
  let ⟨ℓ, hf⟩ := hf
  ⟨ℓ, hf.congr he⟩

/-- Induct on a special covariant bijection without referring to its length. -/
@[elab_as_elim]
theorem inductionOn {S : SortedSubstructure M₀} {kind : SpecialKind}
    {motive : ∀ {r r' : ℕ} {A : Set (Point[r])} {f : Point[r] → Point[r']},
      IsSpecialCovariant S kind A f → Prop}
    (id : ∀ {r : ℕ} (A : Set (Point[r])) (hA : kind.Domain O A),
      motive (.id A hA))
    (regularize : ∀ {r : ℕ} (A : Set (Point[r])) (hA : kind.Domain O A),
      motive (.regularize A hA))
    (centripetal : ∀ {r : ℕ} (A : Set (Point[r])) (T : Centripetal O n r)
      (hT : T.Valid kind A) (hdef : CentripetalDefinable S T) (hA : kind.Domain O A),
      motive (.centripetal A T hT hdef hA))
    (comp : ∀ {r r' r'' : ℕ} {A : Set (Point[r])}
      {f : Point[r] → Point[r']} {g : Point[r'] → Point[r'']}
      (hf : IsSpecialCovariant S kind A f) (hg : IsSpecialCovariant S kind (f '' A) g),
      motive hf → motive hg → motive (.comp hf hg))
    (congr : ∀ {r r' : ℕ} {A : Set (Point[r])} {f g : Point[r] → Point[r']}
      (hf : IsSpecialCovariant S kind A f) (he : EqOn f g A),
      motive hf → motive (.congr hf he))
    {r r' : ℕ} {A : Set (Point[r])} {f : Point[r] → Point[r']}
    (h : IsSpecialCovariant S kind A f) : motive h := by
  obtain ⟨ℓ, h⟩ := h
  induction h with
  | id A hA => exact id A hA
  | regularize A hA => exact regularize A hA
  | centripetal A T hT hdef hA => exact centripetal A T hT hdef hA
  | comp hf hg ihf ihg => exact comp ⟨_, hf⟩ ⟨_, hg⟩ ihf ihg
  | congr hf he ih => exact congr ⟨_, hf⟩ he ih

/-- A special covariant bijection has an admissible domain. -/
theorem domain {S : SortedSubstructure M₀} {kind : SpecialKind} {r r' : ℕ}
    {A : Set (Point[r])} {f : Point[r] → Point[r']}
    (h : IsSpecialCovariant S kind A f) : kind.Domain O A :=
  h.choose_spec.domain

/-- A special covariant bijection is injective. -/
theorem injOn {S : SortedSubstructure M₀} {kind : SpecialKind} {r r' : ℕ}
    {A : Set (Point[r])} {f : Point[r] → Point[r']}
    (h : IsSpecialCovariant S kind A f) : InjOn f A :=
  h.choose_spec.injOn

end IsSpecialCovariant

end Definable

end IntegrationTCVF.Section4
