module

public import TCVFSection3.ValuePieces
public import TCVFSection3.SetObjects
public import TCVFSection3.MonomialJacobians
import all Section4.RVTaggedEquivalence
import all Section4.RectangleFiberFamilies

/-!
# Covers by weighted rectangles

A *cover* of a subset `X'` of an object `X` of `μΓRV[k]` is a finite family of weighted rectangles
with monomial charts whose images partition `X'` (`WCover`). Given an isomorphism `Φ : X → Y` that
carries `X'` onto `Y'` and covers of `X'` and `Y'`, the bijection `Φ` read in the charts is a
bijection between the points of the two families of rectangles with definable graphs
(`coverMap`, `coverMap_graph`): this is the input of the first paper's comparison of families of
rectangles.

The identities of volume forms of `Φ` and of the charts give, at corresponding points `x` and `y`
of the rectangles, the identity of total weights `|σ(x)| = |σ'(y)| · |jcb_Γ(x, y)|`
(`chart_weight_identity`) and, where `Φ` has a normalized Jacobian `J`, the signed identity
`σ(x) = σ'(y) · jcb_Γ(x, y) · sgn det M · sgn det M' · sgn J` (`chart_signed_identity`), with `M`,
`M'` the matrices of exponents of the charts.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `jcb_Γ(a, b) · jcb_Γ(b, c) = jcb_Γ(a, c)`. -/
theorem valueJacobian_mul_valueJacobian {k : ℕ} (a b c : Fin k → SignedValueGroup O) :
    valueJacobian O a b * valueJacobian O b c = valueJacobian O a c := by
  simp only [valueJacobian]
  group

section Covers

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance wcoverAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance wcoverSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

omit [LinearOrder F] in
/-- The coordinates of the points of a weighted rectangle are positive. -/
theorem WRect.point_pos {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    {p : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O} (hp : p ∈ R.rect.points) (i : Fin R.rect.m ⊕ Fin R.rect.r) :
    IsPositiveRV O (p i) := by
  rcases i with i | i
  · exact unitSet_positive O v (Equiv.refl _) R.rect.units _ hp.1 i
  · exact positiveSharp_pos O v R.rect.values _ hp.2 i

/-- The signed values of a point of a weighted rectangle, in the coordinates of a chart. -/
@[expose]
def WChart.sl {k : ℕ} {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    {X : MuGammaRVObject M₀ S k} (_g : WChart R X) (p : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O) :
    Fin k → SignedValueGroup O :=
  fun i => signedLabel O hO.out (p (R.canon.symm i))

/-- **A cover of a subset `X'` of an object of `μΓRV[k]` by weighted rectangles**: finitely many
weighted rectangles with monomial charts whose images partition `X'`. -/
structure WCover {k : ℕ} (X : MuGammaRVObject M₀ S k) (X' : Set (Fin X.arity → RV0 O)) where
  /-- The number of rectangles. -/
  n : ℕ
  rect : Fin n → WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k
  chart : ∀ i, WChart (rect i) X
  disjoint : Pairwise fun i j => Disjoint (chart i).image (chart j).image
  cover : ⋃ i, (chart i).image = X'

variable {k : ℕ} {X Y : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k} {X' : Set (Fin X.arity → RV0 O)}
  {Y' : Set (Fin Y.arity → RV0 O)}

/-- The normal rectangles of a cover. -/
@[expose]
def WCover.family (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X') :
    Fin C.n → NormalRectangle (JG := JG) (G := G) O v hO.out P S k :=
  fun i => (C.rect i).rect

/-- The points of the rectangles of a cover. -/
abbrev WCover.Points (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X') :=
  Σ i, (C.rect i).rect.points

/-- The point of `X` covered by a point of a rectangle. -/
@[expose]
def WCover.point (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (p : C.Points) : X.carrier :=
  (C.chart p.1).toFun p.2

theorem WCover.point_mem (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (p : C.Points) : (C.point p).val ∈ X' := by
  have h : (C.point p).val ∈ ⋃ i, (C.chart i).image := mem_iUnion.mpr ⟨p.1, p.2, rfl⟩
  rwa [C.cover] at h

theorem WCover.point_injective (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X') :
    Function.Injective C.point := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  by_cases hij : i = j
  · subst hij
    have := (C.chart i).injective h
    subst this
    rfl
  · exact absurd (Set.disjoint_left.mp (C.disjoint hij) ⟨p, rfl⟩
      (show (C.point ⟨i, p⟩).val ∈ (C.chart j).image from h ▸ ⟨q, rfl⟩)) not_false

theorem WCover.exists_point (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (x : X.carrier) (hx : x.val ∈ X') : ∃ p, C.point p = x := by
  rw [← C.cover] at hx
  obtain ⟨i, p, hp⟩ := mem_iUnion.mp hx
  exact ⟨⟨i, p⟩, Subtype.ext hp⟩

/-- The points of the rectangles of a cover are the points of `X'`. -/
@[expose]
def WCover.equiv (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X') :
    C.Points ≃ {x : X.carrier // x.val ∈ X'} :=
  Equiv.ofBijective (fun p => ⟨C.point p, C.point_mem p⟩)
    ⟨fun _ _ h => C.point_injective (congrArg Subtype.val h),
      fun x => (C.exists_point x.val x.property).imp fun _ h => Subtype.ext h⟩

/-- **An isomorphism read in two covers**: the bijection between the points of the rectangles. -/
@[expose]
def coverMap (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y') : C.Points ≃ D.Points :=
  C.equiv.trans ((Equiv.subtypeEquiv (p := fun x : X.data.carrier => x.val ∈ X')
    (q := fun y : Y.data.carrier => y.val ∈ Y') Φ.toEquiv (fun x => hΦ x)).trans D.equiv.symm)

theorem coverMap_spec (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y') (p : C.Points)
    (q : D.Points) : coverMap Φ hΦ C D p = q ↔ Φ.toEquiv (C.point p) = D.point q := by
  unfold coverMap
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
  constructor
  · intro h
    exact (congrArg Subtype.val h).trans rfl
  · intro h
    exact Subtype.ext h

variable (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))

/-- **The bijection read in the charts has definable graphs.** -/
theorem coverMap_graph (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y') (i : Fin C.n)
    (j : Fin D.n) :
    isRVSet M₀ S (RVFamily.graphPiece (NormalRectangle.rvFamily C.family pull)
      (NormalRectangle.rvFamily D.family pull)
      (coverMap Φ hΦ C D) i j) := by
  let I := ((Fin (C.rect i).rect.m ⊕ Fin (C.rect i).rect.r) ⊕
    (Fin (D.rect j).rect.m ⊕ Fin (D.rect j).rect.r)) ⊕ (Fin X.arity ⊕ Fin Y.arity)
  let pc : (Fin (C.rect i).rect.m ⊕ Fin (C.rect i).rect.r) ⊕ Fin X.arity → I :=
    Sum.elim (fun a => .inl (.inl a)) fun a => .inr (.inl a)
  let pd : (Fin (D.rect j).rect.m ⊕ Fin (D.rect j).rect.r) ⊕ Fin Y.arity → I :=
    Sum.elim (fun a => .inl (.inr a)) fun a => .inr (.inr a)
  have hΦg : isRVSet M₀ S {w : Fin X.arity ⊕ Fin Y.arity → RV0 O | ∃ x : X.carrier,
      x.val = w ∘ Sum.inl ∧ (Φ.toEquiv x).val = w ∘ Sum.inr} := Φ.definable
  have hD := isRVSet_inter (isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) pc (C.chart i).graph)
      (isRVSet_precomp (M := M₀) (S := S) pd (D.chart j).graph))
    (isRVSet_precomp (M := M₀) (S := S) Sum.inr hΦg)
  have h := isRVSet_project (M := M₀) (S := S) hD
  change isRVSet M₀ S {w : (Fin (C.rect i).rect.m ⊕ Fin (C.rect i).rect.r) ⊕
      (Fin (D.rect j).rect.m ⊕ Fin (D.rect j).rect.r) → RV0 O |
    ∃ (x : (C.rect i).rect.points) (y : (D.rect j).rect.points), x.val = w ∘ Sum.inl ∧
      y.val = w ∘ Sum.inr ∧ coverMap Φ hΦ C D ⟨i, x⟩ = ⟨j, y⟩}
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    have hspec := (coverMap_spec Φ hΦ C D ⟨i, x⟩ ⟨j, y⟩).mp hxy
    refine ⟨Sum.elim ((C.chart i).toFun x).val ((D.chart j).toFun y).val,
      ⟨⟨x, ?_, rfl⟩, ⟨y, ?_, rfl⟩⟩, ⟨(C.chart i).toFun x, rfl, ?_⟩⟩
    · rw [hx]
      rfl
    · rw [hy]
      rfl
    · change (Φ.toEquiv (C.point ⟨i, x⟩)).val = _
      rw [hspec]
      rfl
  · rintro ⟨z, ⟨⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩, ⟨x', hx', hΦx'⟩⟩
    refine ⟨x, y, hx.trans rfl, hy.trans rfl, (coverMap_spec Φ hΦ C D ⟨i, x⟩ ⟨j, y⟩).mpr ?_⟩
    have e1 : C.point ⟨i, x⟩ = x' := Subtype.ext (hxz.trans hx'.symm)
    apply Subtype.ext
    rw [e1]
    exact hΦx'.trans hyz.symm

/-- **The identity of total weights at corresponding points of two charts.** -/
theorem chart_weight_identity (Φ : X.Hom Y)
    {R R' : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    (g : WChart R X) (g' : WChart R' Y) (x : R.rect.points) (y : R'.rect.points)
    (hxy : Φ.toEquiv (g.toFun x) = g'.toFun y) :
    (R.formAt x.val).2 = (R'.formAt y.val).2 * (valueJacobian O (g.sl x.val) (g'.sl y.val)).2 := by
  have hX0 : ∀ i, X.label (g.toFun x) i ≠ 0 := fun i => X.nonzero _ i
  have hY0 : ∀ i, Y.label (g'.toFun y) i ≠ 0 := fun i => Y.nonzero _ i
  have hev := Φ.everywhere (g.toFun x)
  change (((X.form (g.toFun x)).2 : O.ValueGroupˣ) : O.ValueGroup) =
    ((Y.form (Φ.toEquiv (g.toFun x))).2 : O.ValueGroup) *
      absGammaJacobian O (X.label (g.toFun x)) (Y.label (Φ.toEquiv (g.toFun x))) at hev
  rw [hxy] at hev
  rw [absGammaJacobian_eq_valueJacobian hX0 hY0, ← Units.val_mul] at hev
  have hev' := Units.val_injective hev
  have hc := g.form x
  have hd := g'.form y
  rw [hc, hd]
  simp only [Prod.snd_mul, signElement_snd, mul_one]
  rw [hev']
  have := congrArg Prod.snd (valueJacobian_mul_valueJacobian (g.sl x.val)
    (fun i => signedLabel O hO.out (X.label (g.toFun x) i))
    (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i)))
  have h2 := congrArg Prod.snd (valueJacobian_mul_valueJacobian (g.sl x.val) (g'.sl y.val)
    (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i)))
  simp only [Prod.snd_mul] at this h2
  change _ = _ * (valueJacobian O (g'.sl y.val) _).2 * _
  calc (Y.form (g'.toFun y)).2 *
        (valueJacobian O (fun i => signedLabel O hO.out (X.label (g.toFun x) i))
          (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i))).2 *
        (valueJacobian O (g.sl x.val)
          (fun i => signedLabel O hO.out (X.label (g.toFun x) i))).2
      = (Y.form (g'.toFun y)).2 * ((valueJacobian O (g.sl x.val)
          (fun i => signedLabel O hO.out (X.label (g.toFun x) i))).2 *
        (valueJacobian O (fun i => signedLabel O hO.out (X.label (g.toFun x) i))
          (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i))).2) := by
        rw [mul_assoc, mul_comm (valueJacobian O _ _).2]
    _ = (Y.form (g'.toFun y)).2 * ((valueJacobian O (g.sl x.val) (g'.sl y.val)).2 *
        (valueJacobian O (g'.sl y.val)
          (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i))).2) := by rw [this, h2]
    _ = _ := by
        simp only [mul_comm, mul_left_comm]

/-- **The signed identity at corresponding points of two charts**, where `Φ` has the normalized
Jacobian `J`. -/
theorem chart_signed_identity (Φ : X.Hom Y)
    {R R' : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    (g : WChart R X) (g' : WChart R' Y) (x : R.rect.points) (y : R'.rect.points)
    (hxy : Φ.toEquiv (g.toFun x) = g'.toFun y) {Jr : Residue O}
    (hform : (X.form (g.toFun x) : WithZero (SignedValueGroup O)) =
      Y.form (Φ.toEquiv (g.toFun x)) * signedValue O hO.out
        (rvJacobian O (X.label (g.toFun x)) (Y.label (Φ.toEquiv (g.toFun x))) Jr)) :
    R.formAt x.val = R'.formAt y.val * valueJacobian O (g.sl x.val) (g'.sl y.val) *
      signElement O (detSign g.M) * signElement O (detSign g'.M) *
        signedLabel O hO.out (residueRV O Jr) := by
  have hX0 : ∀ i, X.label (g.toFun x) i ≠ 0 := fun i => X.nonzero _ i
  have hY0 : ∀ i, Y.label (g'.toFun y) i ≠ 0 := fun i => Y.nonzero _ i
  rw [hxy] at hform
  have hJ : Jr ≠ 0 := by
    rintro rfl
    rw [signedValue_rvJacobian, residueRV_zero, map_zero, mul_zero, mul_zero] at hform
    exact WithZero.coe_ne_zero hform
  rw [signedValue_rvJacobian, gammaJacobian_eq_valueJacobian hX0 hY0,
    ← signedLabel_coe O hO.out (residueRV_ne_zero hJ), ← WithZero.coe_mul,
    ← WithZero.coe_mul, WithZero.coe_inj] at hform
  rw [g.form x, g'.form y, hform]
  have hgx : (fun i => signedLabel O hO.out (x.val (R.canon.symm i))) = g.sl x.val := rfl
  have hgy : (fun i => signedLabel O hO.out (y.val (R'.canon.symm i))) = g'.sl y.val := rfl
  rw [hgx, hgy]
  have e1 := valueJacobian_mul_valueJacobian (g.sl x.val)
    (fun i => signedLabel O hO.out (X.label (g.toFun x) i))
    (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i))
  have e2 := valueJacobian_mul_valueJacobian (g.sl x.val) (g'.sl y.val)
    (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i))
  have hsq : signElement O (detSign g'.M) * signElement O (detSign g'.M) = 1 :=
    signElement_mul_self O _
  calc _ = Y.form (g'.toFun y) * (valueJacobian O (g.sl x.val)
          (fun i => signedLabel O hO.out (X.label (g.toFun x) i)) *
        valueJacobian O (fun i => signedLabel O hO.out (X.label (g.toFun x) i))
          (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i))) *
        signedLabel O hO.out (residueRV O Jr) * signElement O (detSign g.M) := by
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = Y.form (g'.toFun y) * (valueJacobian O (g.sl x.val) (g'.sl y.val) *
        valueJacobian O (g'.sl y.val) (fun i => signedLabel O hO.out (Y.label (g'.toFun y) i))) *
        signedLabel O hO.out (residueRV O Jr) * signElement O (detSign g.M) *
        (signElement O (detSign g'.M) * signElement O (detSign g'.M)) := by
        rw [e1, e2, hsq, mul_one]
    _ = _ := by simp only [mul_comm, mul_left_comm, mul_assoc]

/-! ### Monomial maps between rectangles and composite charts -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem mul_rearrange {Γ' : Type*} [CommGroup Γ'] (a b c d e : Γ') :
    a * b * c * d * e = a * (d * b) * (c * e) := by
  simp only [mul_comm, mul_left_comm]

/-- **A monomial map between the points of two weighted rectangles**, read in the coordinates of
the labels: injective and definable, monomial with positive constants and an invertible matrix of
exponents, with the identity of volume forms of an isomorphism. -/
structure RChart (R₁ R₂ : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k) where
  toFun : R₁.rect.points → R₂.rect.points
  injective : Function.Injective toFun
  graph : isRVSet M₀ S {w : (Fin R₁.rect.m ⊕ Fin R₁.rect.r) ⊕ (Fin R₂.rect.m ⊕ Fin R₂.rect.r) →
    RV0 O | ∃ p : R₁.rect.points, p.val = w ∘ Sum.inl ∧ (toFun p).val = w ∘ Sum.inr}
  c : Fin k → RV0 O
  c_pos : ∀ i, IsPositiveRV O (c i)
  M : Matrix (Fin k) (Fin k) F
  det_ne : M.det ≠ 0
  coord : ∀ p, (toFun p).val ∘ R₂.canon.symm = scaledMonomial O P c M 1 (p.val ∘ R₁.canon.symm)
  form : ∀ p, R₁.formAt p.val = R₂.formAt (toFun p).val *
    valueJacobian O (fun i => signedLabel O hO.out (p.val (R₁.canon.symm i)))
      (fun i => signedLabel O hO.out ((toFun p).val (R₂.canon.symm i))) * signElement O (detSign M)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem detSign_mul [IsStrictOrderedRing F] {M N : Matrix (Fin k) (Fin k) F} (hM : M.det ≠ 0)
    (hN : N.det ≠ 0) : detSign (M * N) = detSign M * detSign N := by
  unfold detSign
  rw [Matrix.det_mul]
  rcases lt_or_gt_of_ne hM with hm | hm <;> rcases lt_or_gt_of_ne hN with hn | hn
  · simp [mul_pos_of_neg_of_neg hm hn, not_lt.mpr hm.le, not_lt.mpr hn.le]
  · simp [not_lt.mpr (mul_neg_of_neg_of_pos hm hn).le, not_lt.mpr hm.le, hn]
  · simp [not_lt.mpr (mul_neg_of_pos_of_neg hm hn).le, hm, not_lt.mpr hn.le]
  · simp [mul_pos hm hn, hm, hn]

variable (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

/-- **The composite of a monomial map between rectangles with a chart is a chart.** -/
@[expose]
def WChart.comp [IsStrictOrderedRing F]
    {R₁ R₂ : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    (g : WChart R₂ X) (h : RChart R₁ R₂) : WChart R₁ X where
  toFun := g.toFun ∘ h.toFun
  injective := g.injective.comp h.injective
  graph := by
    let I := (Fin R₁.rect.m ⊕ Fin R₁.rect.r) ⊕ Fin X.arity ⊕ (Fin R₂.rect.m ⊕ Fin R₂.rect.r)
    let ph : (Fin R₁.rect.m ⊕ Fin R₁.rect.r) ⊕ (Fin R₂.rect.m ⊕ Fin R₂.rect.r) → I :=
      Sum.elim Sum.inl fun a => .inr (.inr a)
    let pg : (Fin R₂.rect.m ⊕ Fin R₂.rect.r) ⊕ Fin X.arity → I :=
      Sum.elim (fun a => .inr (.inr a)) fun a => .inr (.inl a)
    have hD := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) ph h.graph)
      (isRVSet_precomp (M := M₀) (S := S) pg g.graph)
    have hP := isRVSet_project (M := M₀) (S := S) (isRVSet_precomp (M := M₀) (S := S)
      (Sum.elim (fun a => (Sum.inl (Sum.inl a) : ((Fin R₁.rect.m ⊕ Fin R₁.rect.r) ⊕ Fin X.arity) ⊕
        (Fin R₂.rect.m ⊕ Fin R₂.rect.r)))
        (Sum.elim (fun a => Sum.inl (Sum.inr a)) fun a => Sum.inr a)) hD)
    convert hP using 1
    ext w
    constructor
    · rintro ⟨p, hp, hq⟩
      refine ⟨(h.toFun p).val, ⟨p, ?_, rfl⟩, h.toFun p, rfl, ?_⟩
      · rw [hp]
        rfl
      · exact hq.trans rfl
    · rintro ⟨z, ⟨p, hp, hpz⟩, ⟨q, hq, hqw⟩⟩
      have e : h.toFun p = q := Subtype.ext (hpz.trans hq.symm)
      refine ⟨p, hp.trans rfl, ?_⟩
      change (g.toFun (h.toFun p)).val = _
      rw [e]
      exact hqw.trans rfl
  c i := g.c i * ∏ j, P (g.M i j) (h.c j)
  c_ne i := mul_ne_zero (g.c_ne i) (IsPositiveRV.ne_zero O (isPositiveRV_finsetProd _
    fun j => isPositiveRV_power powers _ (h.c_pos j)))
  M := g.M * h.M
  det_ne := by
    rw [Matrix.det_mul]
    exact mul_ne_zero g.det_ne h.det_ne
  label p := by
    change X.label (g.toFun (h.toFun p)) = _
    rw [g.label, h.coord]
    exact scaledMonomial_comp powers g.c g.M h.c_pos h.M
      (fun j => R₁.point_pos p.property _)
  form p := by
    show R₁.formAt p.val = X.form (g.toFun (h.toFun p)) *
      valueJacobian O (fun i => signedLabel O hO.out (p.val (R₁.canon.symm i)))
        (fun i => signedLabel O hO.out (X.label (g.toFun (h.toFun p)) i)) *
      signElement O (detSign (g.M * h.M))
    rw [h.form p, g.form (h.toFun p), detSign_mul g.det_ne h.det_ne, map_mul]
    have e := valueJacobian_mul_valueJacobian
      (fun i => signedLabel O hO.out (p.val (R₁.canon.symm i)))
      (fun i => signedLabel O hO.out ((h.toFun p).val (R₂.canon.symm i)))
      (fun i => signedLabel O hO.out (X.label (g.toFun (h.toFun p)) i))
    rw [← e]
    exact mul_rearrange _ _ _ _ _

end Covers

end IntegrationTCVF.Section3
