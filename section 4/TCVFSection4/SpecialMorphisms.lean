module

public import TCVFSection4.SpecialDefinability
public import TCVFSection3.Remark35Groupoid
public import TCVFSection3.VFProducts
public import TCVFSection4.SpecialCovariant
public import TCVFSection3.MeasurePreserving

/-!
# Special covariant bijections are morphisms of `μVF[k]`

The observation after Remark 4.10: a special covariant bijection on the points of an object of
`μVF[k]` is a morphism of `μVF[k]` onto its image, with Jacobian `1` outside a definable set of
`VF`-dimension less than `k` (`IsSpecialCovariant.toHom`).

* `EssentialBijection.ofInjOn`: an injective map with a definable graph on a definable set, as an
  essential bijection defined everywhere.
* `EssentialBijection.JacobianOne`: Jacobian `1` outside a definable set of `VF`-dimension less
  than `k`, that is, Section 3's preservation of volume forms for the constant forms `1`, with
  the Jacobian read in `K`. It passes to composites by Section 3's `Preserves.comp`
  (`IntegrationTCVF.Section4.EssentialBijection.ofInjOn_comp` identifies the composite).
* At a point where an essential bijection is regular (Section 3's `VFRegularity`), its Jacobian
  is the determinant of the strict partial derivatives (`hasVFJacobian_of_isRegularAt`). For the
  lift of a centripetal transformation, regularity of the lift and of the regularization make the
  clause of (CT) locally constant, and `Centripetal.lift_jacobian_eq_one` gives `1`.
-/

public section

noncomputable section

/-!
## Special covariant bijections have Jacobian `1`

The observation after Remark 4.10: a special covariant bijection has `VF`-Jacobian `1`. Here the
pointwise computation, for the `VF`-part at fixed `RV`-coordinates:

* a shear in one coordinate (`jacobian_eq_one_of_shear`): the matrix of partial derivatives is
  the identity except in the row of the moved coordinate, whose diagonal entry is `1`, and its
  determinant is `1` (by the matrix determinant lemma
  `Matrix.det_one_add_replicateCol_mul_replicateRow`). No differentiability of the shift is
  assumed: if the Jacobian exists, it is `1`.
* the lift of a centripetal transformation (`Centripetal.lift_jacobian_eq_one`): near a point
  where the clause of (CT) does not change, the moved coordinate becomes `a - κ λ(x)` with a
  constant `κ ∈ {0, 1, 1 - c}` and `λ` independent of `a`, a shear.
* the identity and the regularization (`jacobian_eq_one_of_eqOn_id`), whose `VF`-part is the
  identity.

That the Jacobian exists away from a set of `VF`-dimension less than `k` is the generic
regularity of definable essential bijections (Section 3's `VFRegularity`), used in
`SpecialMorphisms`.
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 IntegrationTCVF.Section3 Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

attribute [local instance] Preorder.topology

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A matrix that is the identity except in one row has determinant equal to that row's
diagonal entry. -/
theorem det_eq_diag_of_row {n : ℕ} {D : Matrix (Fin n) (Fin n) K} (c : Fin n)
    (hD : ∀ i j, i ≠ c → D i j = if i = j then 1 else 0) : D.det = D c c := by
  classical
  let w : Fin n → K := fun j => D c j - if c = j then 1 else 0
  have hD' :
      D = 1 + Matrix.replicateCol Unit (Pi.single c (1 : K)) * Matrix.replicateRow Unit w := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    by_cases hi : i = c
    · subst hi
      simp [w]
    · rw [hD i j hi]
      simp [hi]
  conv_lhs => rw [hD', Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [w, dotProduct, Pi.single_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A matrix that is the identity except in one row, whose diagonal entry is `1`, has
determinant `1`. -/
theorem det_eq_one_of_row {n : ℕ} {D : Matrix (Fin n) (Fin n) K} (c : Fin n)
    (hD : ∀ i j, i ≠ c → D i j = if i = j then 1 else 0) (hcc : D c c = 1) : D.det = 1 :=
  (IntegrationTCVF.Section4.det_eq_diag_of_row c hD).trans hcc

/-- The partial derivatives of a coordinate function of the identity. -/
theorem hasOrderDerivativeAt_update_coord {n : ℕ} (a : Fin n → K) (i j : Fin n) :
    HasOrderDerivativeAt (fun r : K => Function.update a j r i) (a j)
      (if i = j then 1 else 0) := by
  by_cases h : i = j
  · subst h
    simpa using hasOrderDerivativeAt_id (a i)
  · simpa [h, Function.update_of_ne h] using hasOrderDerivativeAt_const (a i) (a j)

/-- Adding a constant to the identity leaves its derivative equal to one. -/
private theorem hasOrderDerivativeAt_add_const (x c : K) :
    HasOrderDerivativeAt (fun s => s + c) x 1 := by
  simpa [add_comm c] using
    (hasOrderDerivativeAt_id x).affine_change 1 1 0 c one_ne_zero one_ne_zero

/-- **A translation has Jacobian `1`**: if near `a` the map is `a' ↦ a' + c`. -/
theorem jacobian_eq_one_of_translation {n : ℕ} {g : (Fin n → K) → Fin n → K}
    {U : Set (Fin n → K)} (hU : IsOpen U) {a : Fin n → K} (haU : a ∈ U) (c : Fin n → K)
    (hg : EqOn g (fun a' => a' + c) U) {J : K} (hJ : HasVFJacobianAt g a J) : J = 1 := by
  obtain ⟨D, hD, rfl⟩ := hJ
  have hD1 : D = 1 := by
    ext i j
    refine (hasOrderDerivativeAt_partial_congr hU haU hg (hD i j)).unique ?_
    by_cases h : i = j
    · subst h
      have : (fun s : K => (fun a' : Fin n → K => a' + c) (Function.update a i s) i) =
          fun s => s + c i := by
        funext s
        simp
      simpa [this, Matrix.one_apply] using
        hasOrderDerivativeAt_add_const (a i) (c i)
    · simpa [h, Function.update_of_ne h, Matrix.one_apply] using
        hasOrderDerivativeAt_const (a i + c i) (a j)
  rw [hD1, Matrix.det_one]

/-- **A map that is the identity near `a` has Jacobian `1` at `a`**: the identity and the
regularization, whose `VF`-part is the identity. -/
theorem jacobian_eq_one_of_eqOn_id {n : ℕ} {g : (Fin n → K) → Fin n → K} {U : Set (Fin n → K)}
    (hU : IsOpen U) {a : Fin n → K} (haU : a ∈ U) (hg : EqOn g id U) {J : K}
    (hJ : HasVFJacobianAt g a J) : J = 1 :=
  IntegrationTCVF.Section4.jacobian_eq_one_of_translation hU haU 0
    (fun a' ha' => by simpa using hg ha') hJ

/-- **A shear in one coordinate has Jacobian `1`**: near `a`, the map moves the coordinate `c` by
a function `φ` that does not depend on that coordinate and fixes the other coordinates. No
differentiability of `φ` is assumed: if the Jacobian exists, it is `1`. -/
theorem jacobian_eq_one_of_shear {n : ℕ} {g : (Fin n → K) → Fin n → K} {U : Set (Fin n → K)}
    (hU : IsOpen U) {a : Fin n → K} (haU : a ∈ U) (c : Fin n) (φ : (Fin n → K) → K)
    (hφ : ∀ s, φ (Function.update a c s) = φ a)
    (hg : EqOn g (fun a' => Function.update a' c (a' c - φ a')) U) {J : K}
    (hJ : HasVFJacobianAt g a J) : J = 1 := by
  classical
  obtain ⟨D, hD, rfl⟩ := hJ
  have hDg := fun i j => hasOrderDerivativeAt_partial_congr hU haU hg (hD i j)
  refine det_eq_one_of_row c (fun i j hi => (hDg i j).unique ?_) ((hDg c c).unique ?_)
  · simpa [Function.update_of_ne hi] using hasOrderDerivativeAt_update_coord a i j
  · have : (fun s : K => (fun a' : Fin n → K => Function.update a' c (a' c - φ a'))
        (Function.update a c s) c) = fun s => s - φ a := by
      funext s
      simp [hφ]
    rw [this]
    simpa only [sub_eq_add_neg] using hasOrderDerivativeAt_add_const (a c) (-φ a)


namespace Centripetal

variable {n r : ℕ} {T : Centripetal O n r} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}

/-- **The lift of a centripetal transformation has Jacobian `1`** at every point near which the
clause of (CT) does not change, as soon as the Jacobian of its `VF`-part (at fixed
`RV`-coordinates) exists. -/
theorem lift_jacobian_eq_one {kind : SpecialKind} (hT : T.Valid kind A) (x : Fin r → RV0 O)
    {a : Fin (n + 1) → K} {U : Set (Fin (n + 1) → K)} (hU : IsOpen U) (haU : a ∈ U)
    (hconst : ∀ a' ∈ U, (T.Collapsed (a', x) ↔ T.Collapsed (a, x)) ∧
      (T.InLocus (a', x) ↔ T.InLocus (a, x)))
    {J : K} (hJ : HasVFJacobianAt (fun a' => (T.lift (a', x)).1) a J) : J = 1 := by
  classical
  let κ : K := if T.Collapsed (a, x) then 1 - T.liftPoint else if T.InLocus (a, x) then 1 else 0
  refine jacobian_eq_one_of_shear hU haU T.coord (fun a' => κ * T.focus (a', x))
    (fun s => by simp only [hT.focus_update (a, x) s]) (fun a' ha' => ?_) hJ
  obtain ⟨hc, hl⟩ := hconst a' ha'
  simp only [lift, κ]
  congr 2
  by_cases h1 : T.Collapsed (a, x)
  · rw [ite_eq_left (hc.mpr h1), ite_eq_left h1, mul_comm]
  · rw [ite_eq_right (fun h => h1 (hc.mp h)), ite_eq_right h1]
    by_cases h2 : T.InLocus (a, x)
    · rw [ite_eq_left (hl.mpr h2), ite_eq_left h2, one_mul]
    · rw [ite_eq_right (fun h => h2 (hl.mp h)), ite_eq_right h2, zero_mul]

end Centripetal

end IntegrationTCVF.Section4

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-! ### Sets of pairs and sets of sorted points -/

/-- A set of sorted points as a set of pairs `(a, t)`. -/
abbrev fromSorted {k r : ℕ}
    (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))) :
    Set ((Fin k → K) × (Fin r → RV0 O)) :=
  {y | mixedPoint y.1 y.2 ∈ D}

/-- A set of pairs `(a, t)` as a set of sorted points. -/
abbrev toSorted {k r : ℕ} (A : Set ((Fin k → K) × (Fin r → RV0 O))) :
    Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))) :=
  {x | (x .vf, x .rv) ∈ A}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem mem_fromSorted_iff {k r : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))) :
    x ∈ D ↔ (x .vf, x .rv) ∈ fromSorted D := by
  change x ∈ D ↔ mixedPoint (x .vf) (x .rv) ∈ D
  rw [mixedPoint_eta]

/-- The points of `D` are the points of a set of pairs `A`. -/
@[expose]
def sortedEquiv {k r : ℕ} {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))} (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) :
    D ≃ A where
  toFun x := ⟨(x.1 .vf, x.1 .rv), (hDA _).1 x.2⟩
  invFun y := ⟨mixedPoint y.1.1 y.1.2, (hDA _).2 y.2⟩
  left_inv x := Subtype.ext (mixedPoint_eta x.1)
  right_inv _ := rfl

variable {k r r' r'' : ℕ}

local notation "Pts[" k ", " r "]" =>
  Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
local notation "Pairs[" k ", " r "]" => Set ((Fin k → K) × (Fin r → RV0 O))

/-- A set of pairs whose sorted points form a definable set is definable. -/
theorem mixedPred_of_sorted {S : SortedSubstructure M₀} {D : Pts[k, r]} {A : Pairs[k, r]}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hD : SortedDefinableOver M₀ S.carrier D) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A) :=
  (MixedPred.of_set hD).congr fun v t => hDA (mixedPoint v t)

/-! ### Essential bijections from injective definable maps -/

/-- An injective map `f` of `A` onto `B` with a definable graph, as an essential bijection
between the corresponding definable sets of sorted points, defined everywhere. -/
@[expose]
def EssentialBijection.ofInjOn {S : SortedSubstructure M₀} {A : Pairs[k, r]} {B : Pairs[k, r']}
    {D : Pts[k, r]} {D' : Pts[k, r']}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)} (hinj : InjOn f A)
    (himg : f '' A = B) (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    EssentialBijection (M := M₀) (S := S) k D D' :=
  IntegrationTCVF.Section3.EssentialBijection.ofEquiv hD hD'
    ((sortedEquiv hDA).trans ((Equiv.Set.imageOfInjOn f A hinj).trans
      ((Set.equivOfEq himg).trans (sortedEquiv hDB).symm)))
    (MixedPred.to_relation (hf.congr fun _ _ =>
      ⟨fun ⟨hx, he⟩ => ⟨(hDA _).2 hx,
          congrArg₂ mixedPoint (congrArg Prod.fst he) (congrArg Prod.snd he)⟩,
        fun ⟨hx, he⟩ => ⟨(hDA _).1 hx, Prod.ext (congrFun he .vf) (congrFun he .rv)⟩⟩))

/-- Maps that agree on `A` give the same essential bijection. -/
theorem EssentialBijection.ofInjOn_congr {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    {B : Pairs[k, r']} {D : Pts[k, r]} {D' : Pts[k, r']}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    {f g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (hf : InjOn f A) (hg : InjOn g A) (hfB : f '' A = B) (hgB : g '' A = B)
    (hff : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hgg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g)) (he : EqOn f g A) :
    EssentialBijection.ofInjOn hDA hDB hD hD' hf hfB hff =
      EssentialBijection.ofInjOn hDA hDB hD hD' hg hgB hgg :=
  EssentialBijection.ext' rfl rfl fun x hx _ =>
    congrArg (fun y : (Fin k → K) × (Fin r' → RV0 O) => mixedPoint y.1 y.2) (he ((hDA x).1 hx))

/-- **The composite of two essential bijections from injective definable maps** is the essential
bijection of the composite map. -/
theorem EssentialBijection.ofInjOn_comp {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    {A : Pairs[k, r]} {B : Pairs[k, r']} {C : Pairs[k, r'']}
    {D : Pts[k, r]} {D' : Pts[k, r']} {D'' : Pts[k, r'']}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hDC : ∀ x, x ∈ D'' ↔ (x .vf, x .rv) ∈ C)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    (hD'' : SortedDefinableOver M₀ S.carrier D'')
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    {g : (Fin k → K) × (Fin r' → RV0 O) → (Fin k → K) × (Fin r'' → RV0 O)}
    (hf : InjOn f A) (hg : InjOn g B) (hfB : f '' A = B)
    (hgC : g '' B = C)
    (hff : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hgg : MixedPred (O := O) (J := L) (P := P) S (GraphOn B g)) :
    EssentialBijection.ofInjOn hDA hDC hD hD''
      (hg.comp hf fun _ hx => hfB ▸ mem_image_of_mem f hx)
      ((image_comp g f A).trans (hfB.symm ▸ hgC))
      (IntegrationTCVF.Section4.mixedPred_graph_comp hff (hfB.symm ▸ hgg)) =
      (EssentialBijection.ofInjOn hDA hDB hD hD' hf hfB hff).comp I hD hD' hD''
        (EssentialBijection.ofInjOn hDB hDC hD' hD'' hg hgC hgg) := by
  refine EssentialBijection.ext' (Set.ext fun x => ⟨fun hx => ⟨hx, (hDB _).2 ?_⟩,
    fun ⟨hx, _⟩ => hx⟩) (Set.ext fun z => ⟨fun hz => ⟨hz, ?_⟩, fun ⟨hz, _⟩ => hz⟩)
    fun _ _ _ => rfl
  · exact hfB.subset (mem_image_of_mem f ((hDA x).1 hx))
  · exact ((EssentialBijection.ofInjOn hDB hDC hD' hD'' hg hgC hgg).equiv.symm ⟨z, hz⟩).2

/-! ### Jacobian `1` -/

/-- `F` has Jacobian `1` outside a definable set of `VF`-dimension less than `k`: Section 3's
preservation of volume forms, for the constant forms `1`, with the Jacobian read in `K`. -/
abbrev EssentialBijection.JacobianOne {S : SortedSubstructure M₀} {D : Pts[k, r]}
    {D' : Pts[k, r']} (F : EssentialBijection (M := M₀) (S := S) k D D') : Prop :=
  F.Preserves (W := K) _root_.id (fun _ => 1) (fun _ => 1)

/-- An essential bijection with Jacobian one preserves forms that agree along its map. -/
theorem EssentialBijection.JacobianOne.preserves {S : SortedSubstructure M₀}
    {D : Pts[k, r]} {D' : Pts[k, r']} {F : EssentialBijection (M := M₀) (S := S) k D D'}
    (h : Section4.EssentialBijection.JacobianOne F)
    {W : Type*} [CommGroupWithZero W] (χ : K → W) (hχ : χ 1 = 1) {ω : D → W} {σ : D' → W}
    (hform : ∀ x : F.domain,
      ω ⟨x.val, F.domain_subset x.property⟩ =
        σ ⟨(F.equiv x).val, F.range_subset (F.equiv x).property⟩) :
    F.Preserves χ ω σ := by
  obtain ⟨N, hN, hNk, hJ⟩ := h
  refine ⟨N, hN, hNk, fun x hx => ?_⟩
  obtain ⟨J, hJx, h1⟩ := hJ x hx
  have hJ1 : J = 1 := by simpa using h1.symm
  exact ⟨J, hJx, by rw [hJ1, hχ, mul_one]; exact hform x⟩

/-- At a regular point, the Jacobian is the determinant of the strict partial derivatives. -/
theorem EssentialBijection.hasVFJacobian_of_isRegularAt {S : SortedSubstructure M₀}
    {D : Pts[k, r]} {D' : Pts[k, r']} (H : EssentialBijection (M := M₀) (S := S) k D D')
    {x : H.domain} (hx : H.IsRegularAt x) :
    ∃ Dm : Matrix (Fin k) (Fin k) K, HasStrictPartialsAt (H.vfPart (x.val .rv)) (x.val .vf) Dm ∧
      H.HasVFJacobian x Dm.det := by
  obtain ⟨⟨U, hU, hxU, hval⟩, Dm, hDm⟩ := hx
  refine ⟨Dm, hDm, U, H.vfPart (x.val .rv), hU, hxU, fun a ha => ?_, Dm,
    fun i j => hDm.hasOrderDerivativeAt_partial j i, rfl⟩
  obtain ⟨h, hrv⟩ := hval a ha
  exact ⟨h, hrv, (H.vfPart_of_mem h).symm⟩

/-- **Jacobian `1` from a local computation.** If, outside a definable set `N₀` of
`VF`-dimension less than `k`, every Jacobian of `f(·, t)` at `a` computed on an open set where `f`
is defined with constant `RV`-part is `1`, then `f` has Jacobian `1` almost everywhere. -/
theorem EssentialBijection.ofInjOn_jacobianOne {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S) (reg : VFRegularity S) {A : Pairs[k, r]} {B : Pairs[k, r']}
    {D : Pts[k, r]} {D' : Pts[k, r']}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)} (hinj : InjOn f A)
    (himg : f '' A = B) (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    {N₀ : Pts[k, r]} (hN₀ : SortedDefinableOver M₀ S.carrier N₀) (hN₀k : VFDimLT N₀ k)
    (hloc : ∀ (a : Fin k → K) (t : Fin r → RV0 O), (a, t) ∈ A → mixedPoint a t ∉ N₀ →
      ∀ U : Set (Fin k → K), IsOpen U → a ∈ U →
        (∀ a' ∈ U, (a', t) ∈ A ∧ (f (a', t)).2 = (f (a, t)).2) →
        ∀ J : K, HasVFJacobianAt (fun a' => (f (a', t)).1) a J → J = 1) :
    EssentialBijection.JacobianOne
      (EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf) := by
  obtain ⟨NR, hNR, hNRk, hreg⟩ := reg (EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf)
  refine ⟨NR ∪ N₀, hNR.union hN₀, I.union hNR hN₀ hNRk hN₀k, fun x hx => ?_⟩
  have hx' := hreg x fun h => hx (Or.inl h)
  obtain ⟨Dm, hDm, hJ⟩ := EssentialBijection.hasVFJacobian_of_isRegularAt _ hx'
  refine ⟨Dm.det, hJ, ?_⟩
  obtain ⟨⟨U, hU, hxU, hval⟩, -⟩ := hx'
  have hvf : EqOn ((EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf).vfPart (x.val .rv))
      (fun a' => (f (a', x.val .rv)).1) U := fun a' ha' => by
    obtain ⟨h, -⟩ := hval a' ha'
    rw [EssentialBijection.vfPart_of_mem _ h]
    rfl
  have h1 := hloc (x.val .vf) (x.val .rv) ((hDA _).1 x.2)
    (by rw [mixedPoint_eta]; exact fun h => hx (Or.inr h)) U hU hxU
    (fun a' ha' => by
      obtain ⟨h, hrv⟩ := hval a' ha'
      exact ⟨(hDA _).1 h, hrv⟩)
    Dm.det ⟨Dm, fun i j => hasOrderDerivativeAt_partial_congr hU hxU hvf
      (hDm.hasOrderDerivativeAt_partial j i), rfl⟩
  simp [h1]

/-- The empty set of points is definable. -/
theorem sortedDefinableOver_empty {S : SortedSubstructure M₀} :
    SortedDefinableOver M₀ S.carrier (∅ : Pts[k, r]) := by
  simpa using SortedDefinableOver.iUnion (M := M₀) (A := S.carrier)
    (B := fun i : Empty => (i.elim : Pts[k, r])) (fun i => i.elim)

/-- A map whose `VF`-part is the identity (the identity, the regularization) has Jacobian `1`
almost everywhere. -/
theorem EssentialBijection.ofInjOn_jacobianOne_of_fst {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S) (reg : VFRegularity S) {A : Pairs[k, r]} {B : Pairs[k, r']}
    {D : Pts[k, r]} {D' : Pts[k, r']}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)} (hinj : InjOn f A)
    (himg : f '' A = B) (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hfst : ∀ y ∈ A, (f y).1 = y.1) :
    EssentialBijection.JacobianOne
      (EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf) :=
  EssentialBijection.ofInjOn_jacobianOne I reg hDA hDB hD hD' hinj himg hf
    sortedDefinableOver_empty (vfDimLT_empty k)
    fun _ _ _ _ _ hU haU hUA _ hJ => jacobian_eq_one_of_eqOn_id hU haU
      (fun a' ha' => hfst _ (hUA a' ha').1) hJ

/-- **The lift of a centripetal transformation has Jacobian `1` almost everywhere.** Where the
regularization is regular, the `RV`-polydisc of the point is locally constant, hence so is the
locus; where the lift is regular, so is its clause coordinate. There
`Centripetal.lift_jacobian_eq_one` applies. -/
theorem Centripetal.ofInjOn_lift_jacobianOne {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S) (reg : VFRegularity S) {n r : ℕ} {T : Centripetal O n r}
    {kind : SpecialKind} {A : Pairs[n + 1, r]} {B : Pairs[n + 1, r + 1]} {D : Pts[n + 1, r]}
    {D' : Pts[n + 1, r + 1]} (hT : T.Valid kind A)
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    (hinj : InjOn T.lift A) (himg : T.lift '' A = B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A T.lift)) :
    EssentialBijection.JacobianOne (EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf) := by
  classical
  -- the regularization of `A` and the points where it is not regular
  have hgr : MixedPred (O := O) (J := L) (P := P) S (GraphOn A (regularize O)) :=
    ((mixedPred_of_sorted hDA hD).comap Sum.inl Sum.inl).and mixedPred_regularize_graph
  obtain ⟨N₀, hN₀, hN₀k, hreg⟩ := reg (EssentialBijection.ofInjOn hDA (fun _ => Iff.rfl) hD
    (mixedPred_image hgr).to_set regularize_injective.injOn rfl hgr)
  refine EssentialBijection.ofInjOn_jacobianOne I reg hDA hDB hD hD' hinj himg hf hN₀ hN₀k
    fun a t ha haN U hU haU hUc J hJ => ?_
  obtain ⟨⟨U₂, hU₂, haU₂, hval⟩, -⟩ := hreg ⟨mixedPoint a t, (hDA _).2 ha⟩ haN
  refine T.lift_jacobian_eq_one hT t (hU.inter hU₂) ⟨haU, haU₂⟩ (fun a' ha' => ⟨?_, ?_⟩) hJ
  · -- the clause coordinate of the lift is constant on `U`
    have h := congrFun (hUc a' ha'.1).2 (Fin.last r)
    simp only [lift, Fin.snoc_last] at h
    have h21 := rv_two_ne_rv_one O
    by_cases h1 : T.Collapsed (a', t) <;> by_cases h2 : T.Collapsed (a, t) <;> simp_all
  · -- the `RV`-polydisc of the point is constant on `U₂`
    obtain ⟨_h, hrv⟩ := hval a' ha'.2
    have hrv' : Fin.append (rv O ∘ a') t = Fin.append (rv O ∘ a) t := hrv
    have e : polydiscRVMap O (a', t) = polydiscRVMap O (a, t) :=
      Prod.ext (funext fun i => (by simpa using congrFun hrv' (Fin.castAdd r i) :
        rv O (a' i) = rv O (a i))) rfl
    exact Iff.of_eq (congrArg (· ∈ T.locus) e)

/-! ### Unimodular maps -/

/-- `g` is injective on `A` with a graph definable over the base, and has Jacobian `1` outside a
definable set of `VF`-dimension less than `k` (as an essential bijection of `A` onto `g(A)`). -/
@[expose]
def IsUnimodularOn (S : SortedSubstructure M₀) {k r r' : ℕ} (A : Pairs[k, r])
    (g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)) : Prop :=
  ∃ (hinj : InjOn g A) (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g)),
    EssentialBijection.JacobianOne (EssentialBijection.ofInjOn (A := A) (B := g '' A)
      (D := toSorted A) (D' := toSorted (g '' A)) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      hA.to_set (mixedPred_image hg).to_set hinj rfl hg)

/-- A unimodular map has Jacobian `1` as an essential bijection between any sets of sorted
points that represent its domain and image. -/
theorem IsUnimodularOn.jacobianOne {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    {B : Pairs[k, r']} {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (h : IsUnimodularOn S A g) {D : Pts[k, r]} {D' : Pts[k, r']}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    (hinj : InjOn g A) (himg : g '' A = B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g)) :
    EssentialBijection.JacobianOne (EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf) := by
  obtain rfl : D = toSorted A := Set.ext hDA
  obtain rfl : D' = toSorted B := Set.ext hDB
  subst himg
  obtain ⟨_, _, _, h⟩ := h
  exact h

/-- An injective map with a definable graph whose essential bijection has Jacobian `1` is
unimodular. -/
theorem isUnimodularOn_of_jacobianOne {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    {B : Pairs[k, r']} {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    {D : Pts[k, r]} {D' : Pts[k, r']}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    (hinj : InjOn g A) (himg : g '' A = B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g))
    (h : EssentialBijection.JacobianOne (EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf)) :
    IsUnimodularOn S A g := by
  obtain rfl : D = toSorted A := Set.ext hDA
  obtain rfl : D' = toSorted B := Set.ext hDB
  subst himg
  exact ⟨hinj, mixedPred_of_sorted hDA hD, hf, h⟩

/-- A Jacobian of the `VF`-part of `g` at a point agrees with the Jacobian of its essential
bijection there. -/
theorem EssentialBijection.ofInjOn_jacobian_eq {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    {B : Pairs[k, r']} {D : Pts[k, r]} {D' : Pts[k, r']}
    (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A) (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)} (hinj : InjOn g A)
    (himg : g '' A = B) (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g))
    {x : (EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf).domain} {J₀ J : K}
    (h₀ : (EssentialBijection.ofInjOn hDA hDB hD hD' hinj himg hf).HasVFJacobian x J₀)
    (hJ : HasVFJacobianAt (fun a' => (g (a', x.val .rv)).1) (x.val .vf) J) : J = J₀ := by
  obtain ⟨U, g₀, hU, hxU, hval, D₀, hD₀, rfl⟩ := h₀
  obtain ⟨D₁, hD₁, rfl⟩ := hJ
  have heq : EqOn (fun a' => (g (a', x.val .rv)).1) g₀ U := fun a' ha' => by
    obtain ⟨_, -, hv⟩ := hval a' ha'
    exact hv
  congr 1
  ext i j
  exact (hasOrderDerivativeAt_partial_congr hU hxU heq (hD₁ i j)).unique (hD₀ i j)

theorem IsUnimodularOn.injOn {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (h : IsUnimodularOn S A g) : InjOn g A :=
  h.1

theorem IsUnimodularOn.mixedPred {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (h : IsUnimodularOn S A g) : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A) :=
  h.2.1

theorem IsUnimodularOn.mixedPred_graph {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (h : IsUnimodularOn S A g) : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g) :=
  h.2.2.1

/-- **Composites of unimodular maps are unimodular** (Section 3's `Preserves.comp`). -/
theorem IsUnimodularOn.comp {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {A : Pairs[k, r]}
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    {g : (Fin k → K) × (Fin r' → RV0 O) → (Fin k → K) × (Fin r'' → RV0 O)}
    (hf : IsUnimodularOn S A f) (hg : IsUnimodularOn S (f '' A) g) :
    IsUnimodularOn S A (g ∘ f) := by
  have hgf := mixedPred_graph_comp hf.mixedPred_graph hg.mixedPred_graph
  have hinj : InjOn (g ∘ f) A := hg.injOn.comp hf.injOn (mapsTo_image f A)
  have hD₁ : SortedDefinableOver M₀ S.carrier (toSorted (f '' A)) := hg.mixedPred.to_set
  have hD₂ : SortedDefinableOver M₀ S.carrier (toSorted ((g ∘ f) '' A)) :=
    (mixedPred_image hgf).to_set
  refine isUnimodularOn_of_jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    hf.mixedPred.to_set hD₂ hinj rfl hgf ?_
  rw [IntegrationTCVF.Section4.EssentialBijection.ofInjOn_comp I (B := f '' A)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    hf.mixedPred.to_set hD₁ hD₂ hf.injOn hg.injOn rfl
    (image_comp g f A).symm hf.mixedPred_graph hg.mixedPred_graph]
  exact EssentialBijection.Preserves.comp (W := K) _root_.id (fun _ _ => rfl) I reg
    hf.mixedPred.to_set hD₁ hD₂
    (hf.jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl) _ hD₁ _ rfl _)
    (hg.jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl) hD₁ hD₂ _ (image_comp g f A).symm _)

/-- A map that agrees on `A` with a unimodular map is unimodular. -/
theorem IsUnimodularOn.congr {S : SortedSubstructure M₀} {A : Pairs[k, r]}
    {f g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (hf : IsUnimodularOn S A f) (he : EqOn f g A) : IsUnimodularOn S A g := by
  have hgg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g) :=
    hf.mixedPred_graph.congr fun v t => and_congr_right fun hx => by rw [he hx]
  have himg : f '' A = g '' A := he.image_eq
  refine isUnimodularOn_of_jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    hf.mixedPred.to_set (mixedPred_image hgg).to_set (hf.injOn.congr he) rfl hgg ?_
  rw [← EssentialBijection.ofInjOn_congr (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    hf.mixedPred.to_set (mixedPred_image hgg).to_set hf.injOn _ himg rfl hf.mixedPred_graph _ he]
  exact hf.jacobianOne _ _ _ _ _ _ _

/-- **A unimodular map restricts to a definable subset.** -/
theorem IsUnimodularOn.mono {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {A A' : Pairs[k, r]}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (h : IsUnimodularOn S A g)
    (hA' : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A')) (hsub : A' ⊆ A) :
    IsUnimodularOn S A' g := by
  obtain ⟨hinj, hA, hg, N, hN, hNk, hJ⟩ := h
  have hg' : MixedPred (O := O) (J := L) (P := P) S (GraphOn A' g) :=
    ((hA'.comap Sum.inl Sum.inl).and hg).congr fun v t =>
      ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩⟩
  refine isUnimodularOn_of_jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl) hA'.to_set
    (mixedPred_image hg').to_set (hinj.mono hsub) rfl hg'
    (EssentialBijection.ofInjOn_jacobianOne I reg _ _ _ _ _ _ _ hN hNk
      fun a t ha haN _ _ _ _ J hJt => ?_)
  obtain ⟨J₀, hJ₀, h1⟩ := hJ ⟨mixedPoint a t, hsub ha⟩ haN
  rw [EssentialBijection.ofInjOn_jacobian_eq _ _ _ _ _ _ _ hJ₀ hJt]
  simpa using h1.symm

/-- A map whose `VF`-part is the identity on `A` (the identity, the regularization) is
unimodular on `A`. -/
theorem isUnimodularOn_of_fst {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {A : Pairs[k, r]}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)} (hinj : InjOn g A)
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g)) (hfst : ∀ y ∈ A, (g y).1 = y.1) :
    IsUnimodularOn S A g :=
  ⟨hinj, IntegrationTCVF.Section4.mixedPred_graph_domain hg, hg,
    EssentialBijection.ofInjOn_jacobianOne_of_fst I reg _ _ _ _ _ _ _ hfst⟩

/-- **A unimodular map is a morphism of `μVF[k]`**: a unimodular map `f` from the points of
`(A, ω)` onto those of `(B, σ)` with `σ(f(x)) = ω(x)`. -/
@[expose]
def IsUnimodularOn.toHom {S : SortedSubstructure M₀}
    {𝒜 ℬ : MuVFObject M₀ S k}
    {f : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (Fin ℬ.rvArity → RV0 O)}
    (h : IsUnimodularOn S (fromSorted 𝒜.carrier) f)
    (himg : f '' fromSorted 𝒜.carrier = fromSorted ℬ.carrier)
    (hform : ∀ x (hx : x ∈ 𝒜.carrier) y (hy : y ∈ ℬ.carrier),
      mixedPoint (f (x .vf, x .rv)).1 (f (x .vf, x .rv)).2 = y → 𝒜.form ⟨x, hx⟩ = ℬ.form ⟨y, hy⟩) :
    𝒜.Hom ℬ :=
  ⟨EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff 𝒜.definable ℬ.definable
      h.injOn himg h.mixedPred_graph,
    Section4.EssentialBijection.JacobianOne.preserves
      (h.jacobianOne mem_fromSorted_iff mem_fromSorted_iff 𝒜.definable ℬ.definable
        h.injOn himg h.mixedPred_graph) (rv O) (map_one (rv O)) (fun _ => hform _ _ _ _ rfl)⟩

/-! ### Special covariant bijections -/

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- **Special covariant bijections have Jacobian `1`** outside a definable set of
`VF`-dimension less than `k`. -/
theorem IsSpecialCovariant.jacobianOne {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {kind : SpecialKind} {n r r' : ℕ} {A : Pairs[n + 1, r]}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariant S kind A f) {B : Pairs[n + 1, r']} {D : Pts[n + 1, r]}
    {D' : Pts[n + 1, r']} (hDA : ∀ x, x ∈ D ↔ (x .vf, x .rv) ∈ A)
    (hDB : ∀ x, x ∈ D' ↔ (x .vf, x .rv) ∈ B) (hD : SortedDefinableOver M₀ S.carrier D)
    (hD' : SortedDefinableOver M₀ S.carrier D') (himg : f '' A = B) :
    EssentialBijection.JacobianOne (EssentialBijection.ofInjOn hDA hDB hD hD' h.injOn himg
      (h.mixedPred_graph hF (mixedPred_of_sorted hDA hD))) := by
  induction h using IsSpecialCovariant.inductionOn with
  | id A _ =>
    exact EssentialBijection.ofInjOn_jacobianOne_of_fst I reg _ _ _ _ _ _ _ fun _ _ => rfl
  | regularize A _ =>
    exact EssentialBijection.ofInjOn_jacobianOne_of_fst I reg _ _ _ _ _ _ _ fun _ _ => rfl
  | centripetal A T hT hdef _ =>
    exact Centripetal.ofInjOn_lift_jacobianOne I reg hT _ _ _ _ _ _ _
  | @comp r₁ r₂ r₃ A f g hf hg ihf ihg =>
    have hff := hf.mixedPred_graph hF (mixedPred_of_sorted hDA hD)
    have hD₁ : SortedDefinableOver M₀ S.carrier (toSorted (f '' A)) := (mixedPred_image hff).to_set
    rw [IntegrationTCVF.Section4.EssentialBijection.ofInjOn_comp I (B := f '' A)
      hDA (fun _ => Iff.rfl) hDB hD hD₁ hD'
      hf.injOn hg.injOn rfl (by rw [← himg, image_comp]) hff
      (hg.mixedPred_graph hF (mixedPred_of_sorted (fun _ => Iff.rfl) hD₁))]
    exact EssentialBijection.Preserves.comp (W := K) _root_.id (fun _ _ => rfl) I reg hD hD₁ hD'
      (ihf (B := f '' A) hDA (fun _ => Iff.rfl) hD hD₁ rfl)
      (ihg (D := toSorted (f '' A)) (fun _ => Iff.rfl) hDB hD₁ hD' (by rw [← himg, image_comp]))
  | @congr r₁ r₂ A f g hf he ih =>
    rw [← EssentialBijection.ofInjOn_congr hDA hDB hD hD' hf.injOn _ (he.image_eq.trans himg)
      himg (hf.mixedPred_graph hF (mixedPred_of_sorted hDA hD)) _ he]
    exact ih hDA hDB hD hD' (he.image_eq.trans himg)

/-- Special covariant bijections on definable sets are unimodular. -/
theorem IsSpecialCovariant.isUnimodularOn {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {kind : SpecialKind} {n r r' : ℕ} {A : Pairs[n + 1, r]}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariant S kind A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    IsUnimodularOn S A f :=
  ⟨h.injOn, hA, h.mixedPred_graph hF hA,
    h.jacobianOne hF I reg (fun _ => Iff.rfl) (fun _ => Iff.rfl) _ _ rfl⟩

/-- **Special covariant bijections are morphisms of `μVF[k]`** (the observation after
Remark 4.10): a special covariant bijection `f` from the points of `(A, ω)` onto those of
`(B, σ)` with `σ(f(x)) = ω(x)` is a morphism, with Jacobian `1` outside a definable set of
`VF`-dimension less than `k`. -/
@[expose]
def IsSpecialCovariant.toHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {kind : SpecialKind}
    {n : ℕ} {𝒜 ℬ : MuVFObject M₀ S (n + 1)}
    {f : (Fin (n + 1) → K) × (Fin 𝒜.rvArity → RV0 O) →
      (Fin (n + 1) → K) × (Fin ℬ.rvArity → RV0 O)}
    (h : IsSpecialCovariant S kind (fromSorted 𝒜.carrier) f)
    (himg : f '' fromSorted 𝒜.carrier = fromSorted ℬ.carrier)
    (hform : ∀ x (hx : x ∈ 𝒜.carrier) y (hy : y ∈ ℬ.carrier),
      mixedPoint (f (x .vf, x .rv)).1 (f (x .vf, x .rv)).2 = y → 𝒜.form ⟨x, hx⟩ = ℬ.form ⟨y, hy⟩) :
    𝒜.Hom ℬ :=
  (h.isUnimodularOn hF I.toVFDimensionInputs I.reg
    (mixedPred_of_sorted mem_fromSorted_iff 𝒜.definable)).toHom himg hform

end IntegrationTCVF.Section4
