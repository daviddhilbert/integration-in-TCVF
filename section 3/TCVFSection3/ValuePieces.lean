module

public import TCVFSection3.ResidueOrientation
public import TCVFSection3.Surjectivity
public import Section4.NormalRectangles
public import Section4.ConcreteMatchingSlices
import all Section4.ResidueWeights
import all Section4.DefinableResidueMatrices
import all Section4.SignedValueGeneration
import all Section4.AffineLifts
import all Section4.PiecewiseValueLift

/-!
# Weighted rectangles and their monomial charts

A *weighted rectangle* of degree `k` is one of the first paper's normal rectangles `U × D^♯`
(`NormalRectangle`: a set `U` of positive residue tuples and a set `D ⊆ |Γ|^r` of values, with
`m + r = k`) together with a volume form `σ` on the signed values of `D` (`WRect`). It stands for
the object `(U, 1) × (D, σ)^♯` of `μΓRV[k]`; its *tensor* is `[(U, 1)] ⊗ [(D, σ)]`, computed in any
semiring receiving the residue and the value semirings (`WRect.tens`).

A *chart* of a weighted rectangle in an object `X` of `μΓRV[k]` is an injective definable map onto
a piece of `X` that is monomial in the labels, `x ↦ (c_i Π_j P(M_ij)(x_j))_i` with nonzero constants
and an invertible matrix of exponents, and that satisfies the identity of volume forms of an
isomorphism (`WChart`). The charts of Lemma 3.17, of the changes of sign and of the reductions of
height are of this form, so the comparison of two decompositions never composes a morphism with
anything but explicit monomial maps.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Rectangles

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance wrectAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance wrectSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The positive signed values of a set of values of `|Γ|`. -/
@[expose]
def signedSet {r : ℕ} (D : Set (Fin r → Additive O.ValueGroupˣ)) :
    Set (Fin r → SignedValueGroup O) :=
  (fun γ => positiveValueLabel O ∘ γ) '' D

/-- **A weighted rectangle of degree `k`**: a normal rectangle `U × D^♯` and a volume form on the
signed values of `D`. -/
structure WRect (k : ℕ) where
  /-- The normal rectangle `U × D^♯`. -/
  rect : NormalRectangle (JG := JG) (G := G) O v hO.out P S k
  /-- The volume form on the values. -/
  form : (Fin rect.r → SignedValueGroup O) → SignedValueGroup O
  form_def : A.Definable JS {w : Fin (rect.r + 1) → SignedValueGroup O |
    ∃ x : signedSet rect.values, x.val = Fin.init w ∧ w (Fin.last rect.r) = form x.val}

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)

omit hO [Module F (Additive (PositiveRV O))] [LinearOrder K] [IsStrictOrderedRing K] in
include interpret in
theorem signedSet_definable {r : ℕ} {D : Set (Fin r → Additive O.ValueGroupˣ)}
    (hD : (G : Set (Additive O.ValueGroupˣ)).Definable JG D) : A.Definable JS (signedSet D) :=
  signed_stratum_definable (V := Additive O.ValueGroupˣ) (Z := SignTypeˣ) (J := JG) (H := JS)
    (G : Set (Additive O.ValueGroupˣ)) A @interpret (fun _ => 1) D hD

/-- The value factor `(D, σ)` of a weighted rectangle, an object of `μΓ[r]`. -/
@[expose]
def WRect.valueObj {k : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k) :
    MuValueObject (J := JS) A R.rect.r :=
  MuValueObject.single (signedSet R.rect.values) (signedSet_definable interpret R.rect.valuesDef)
    (fun x => R.form x.val) R.form_def

variable (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)

include hv hs in
/-- The points of the residue factor are positive residues. -/
theorem unitSet_mem_positiveResidues {m : ℕ} {U : Set (Fin m → v.ker)} {x : Fin m → RV0 O}
    (hx : x ∈ unitSet O v (Equiv.refl _) U) (i : Fin m) : x i ∈ positiveResidues := by
  obtain ⟨u, -, rfl⟩ := hx
  refine ⟨kernelResidue v (u i), ?_, ?_⟩
  · refine isPositiveRV_residueRV_iff.mp ?_
    rw [NormalRectangle.residueRV_kernel (hv := hv) (s := s) (hs := hs) (z := u i)]
    exact positiveRVToRV0_pos O _
  · exact NormalRectangle.residueRV_kernel (hv := hv) (s := s) (hs := hs) (z := u i)

/-- The residue factor `(U, 1)` of a weighted rectangle, an object of `μΓRES[m]`. -/
@[expose]
def WRect.unitObj {k : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k) :
    (muGammaRES M₀ S).Obj R.rect.m :=
  posResObj (unitSet O v (Equiv.refl _) R.rect.units) R.rect.unitsDef
    (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i) (fun _ => 1)
    (isRVSet_unitForm R.rect.unitsDef)

variable [LinearOrder F]

/-- **The tensor `[(U, 1)] ⊗ [(D, σ)]` of a weighted rectangle**, in a semiring `T`
receiving the residue semiring by `res` and the value semiring by `val`. -/
@[expose]
def WRect.tens {T : Type*} [Semiring T] (res : (muGammaRES M₀ S).Semiring →+* T)
    (val : (muGamma (J := JS) A F).Semiring →+* T) {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k) : T :=
  res ((muGammaRES M₀ S).cls (R.unitObj hv hs)) *
    val ((muGamma (J := JS) A F).cls (R.valueObj interpret))

/-- The volume form of a weighted rectangle at a point: `σ` of the signed values of its value
coordinates. -/
@[expose]
def WRect.formAt {k : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (p : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O) : SignedValueGroup O :=
  R.form (fun i => signedLabel O hO.out (p (Sum.inr i)))

/-- The coordinates of a weighted rectangle in the order of the labels: the residue coordinates
first, then the value coordinates, as in the products of `μΓRV`. -/
@[expose]
def WRect.canon {k : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k) :
    Fin R.rect.m ⊕ Fin R.rect.r ≃ Fin k :=
  finSumFinEquiv.trans (finCongr R.rect.degree)

/-- The sign of the determinant of a matrix of exponents. -/
@[expose]
def detSign {k : ℕ} (M : Matrix (Fin k) (Fin k) F) : ℤˣ := if 0 < M.det then 1 else -1

/-- **A monomial chart of a weighted rectangle in an object of `μΓRV[k]`**: an injective definable
map from the points of the rectangle onto a piece of the object, monomial in the labels, with the
identity of volume forms of an isomorphism. -/
structure WChart {k : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (X : MuGammaRVObject M₀ S k) where
  /-- The map. -/
  toFun : R.rect.points → X.carrier
  injective : Function.Injective toFun
  graph : isRVSet M₀ S {w : (Fin R.rect.m ⊕ Fin R.rect.r) ⊕ Fin X.arity → RV0 O |
    ∃ p : R.rect.points, p.val = w ∘ Sum.inl ∧ (toFun p).val = w ∘ Sum.inr}
  /-- The constants of the monomial map. -/
  c : Fin k → RV0 O
  c_ne : ∀ i, c i ≠ 0
  /-- The matrix of exponents. -/
  M : Matrix (Fin k) (Fin k) F
  det_ne : M.det ≠ 0
  label : ∀ p, (X.label (toFun p) : Fin k → RV0 O) =
    scaledMonomial O P c M 1 (p.val ∘ R.canon.symm)
  form : ∀ p, R.formAt p.val = X.form (toFun p) *
    valueJacobian O (fun i => signedLabel O hO.out (p.val (R.canon.symm i)))
      (fun i => signedLabel O hO.out (X.label (toFun p) i)) * signElement O (detSign M)

/-- The image of a chart. -/
@[expose]
def WChart.image {k : ℕ} {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    {X : MuGammaRVObject M₀ S k} (g : WChart R X) : Set (Fin X.arity → RV0 O) :=
  Set.range fun p => (g.toFun p).val

end Rectangles

end IntegrationTCVF.Section3

/-!
# Classes of value sets with volume forms under piecewise affine bijections

An object of `μΓ[h]` with one piece `D` and a volume form `σ` is the sum of its restrictions to a
finite definable partition of `D` (`cls_single_iUnion`). An affine bijection `γ ↦ Mγ + δ` between
sets of positive values, which multiplies the volume forms as the definition of a morphism asks,
`σ = τ ∘ η · jcb_Γ η · sgn det M`, is an isomorphism of `μΓ[h]`
(`single_isomorphic_of_affine`): on a single affine piece its linear part exists at every point,
so no exceptional set is needed.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Pieces

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The graph of a volume form stays definable on a definable subset. -/
theorem form_def_restrict {h : ℕ} {D B : Set (Fin h → SignedValueGroup O)}
    {σ : D → SignedValueGroup O}
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hB : A.Definable JS B) (hBD : B ⊆ D) :
    A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : B, x.val = Fin.init w ∧ w (Fin.last h) = σ ⟨x.val, hBD x.property⟩} := by
  have hpre : A.Definable JS ((fun v : Fin (h + 1) → SignedValueGroup O => v ∘ Fin.castSucc) ⁻¹'
      B) := hB.preimage_comp Fin.castSucc
  convert hσ.inter hpre using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨⟨⟨x.val, hBD x.property⟩, hx, hw⟩, ?_⟩
    change w ∘ Fin.castSucc ∈ B
    exact (show Fin.init w = w ∘ Fin.castSucc from rfl) ▸ hx ▸ x.property
  · rintro ⟨⟨x, hx, hw⟩, hB'⟩
    exact ⟨⟨x.val, hx ▸ hB'⟩, hx, hw⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **A finite definable partition of the piece of a one-piece object of `μΓ[h]` cuts its class.** -/
theorem cls_single_iUnion {h : ℕ} : ∀ (m : ℕ) {D : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (σ : D → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (B : Fin m → Set (Fin h → SignedValueGroup O)) (hB : ∀ i, A.Definable JS (B i))
    (hsub : ∀ i, B i ⊆ D) (_hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (_hcover : ⋃ i, B i = D),
    (muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ) =
      ∑ i, (muGamma (J := JS) A F).cls (MuValueObject.single (B i) (hB i)
        (fun x => σ ⟨x.val, hsub i x.property⟩) (form_def_restrict hσ (hB i) (hsub i)))
  | 0, D, hD, σ, hσ, B, hB, hsub, hdisj, hcover => by
    have hD0 : D = ∅ := by
      rw [← hcover]
      exact iUnion_of_empty _
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    apply GradedScissors.cls_eq_zero (C := muGamma (J := JS) A F)
    change IsEmpty (Σ _ : Fin 1, D)
    rw [hD0]
    exact ⟨fun p => p.2.property.elim⟩
  | m + 1, D, hD, σ, hσ, B, hB, hsub, hdisj, hcover => by
    let D' := ⋃ i : Fin m, B i.succ
    have hD' : A.Definable JS D' := Set.definable_iUnion_of_finite fun i => hB i.succ
    have hD'D : D' ⊆ D := iUnion_subset fun i => hsub i.succ
    have hdisj' : Disjoint (B 0) D' := by
      refine Set.disjoint_iUnion_right.mpr fun i => hdisj ?_
      exact (Fin.succ_ne_zero i).symm
    have hcover' : B 0 ∪ D' = D := by
      rw [← hcover]
      ext x
      simp only [mem_union, mem_iUnion, D']
      constructor
      · rintro (h | ⟨i, h⟩)
        · exact ⟨0, h⟩
        · exact ⟨i.succ, h⟩
      · rintro ⟨i, h⟩
        refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i h
    have hcut : (muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ) =
        (muGamma (J := JS) A F).cls (MuValueObject.single (B 0) (hB 0)
          (fun x => σ ⟨x.val, hsub 0 x.property⟩) (form_def_restrict hσ (hB 0) (hsub 0))) +
        (muGamma (J := JS) A F).cls (MuValueObject.single D' hD'
          (fun x => σ ⟨x.val, hD'D x.property⟩) (form_def_restrict hσ hD' hD'D)) := by
      apply GradedScissors.cls_eq_add (C := muGamma (J := JS) A F)
      refine ⟨fun _ => B 0, fun _ => D', fun _ => hB 0, fun _ => hD', fun _ => hsub 0,
        fun _ => hD'D, fun _ => hdisj', fun _ => hcover', ?_, ?_⟩
      · exact MuValueObject.isomorphic_refl F _
      · exact MuValueObject.isomorphic_refl F _
    have ih := cls_single_iUnion m hD' (fun x => σ ⟨x.val, hD'D x.property⟩)
      (form_def_restrict hσ hD' hD'D) (fun i => B i.succ) (fun i => hB i.succ)
      (fun i => subset_iUnion (fun i : Fin m => B i.succ) i)
      (fun i j hij => hdisj (fun h => hij (Fin.succ_injective _ h))) rfl
    rw [hcut, ih, Fin.sum_univ_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] in
/-- **An affine bijection of sets of positive values that multiplies the volume forms as a
morphism must is an isomorphism of `μΓ[h]`.** The linear part of `η` is `M` at every point. -/
theorem single_isomorphic_of_affine {h : ℕ} {D E : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hEpos : ∀ y ∈ E, ∀ i, (y i).1 = 1)
    (M : Matrix (Fin h) (Fin h) F) (δ : Fin h → Additive O.ValueGroupˣ)
    (haff : ∀ (x : D) i, Additive.ofMul ((η x).val i).2 =
      ∑ j, M i j • Additive.ofMul (x.val j).2 + δ i)
    (s : SignTypeˣ) (hs : (s : SignType) = SignType.sign M.det)
    (hform : ∀ x : D, σ x = τ (η x) * valueJacobian O x.val (η x).val * (s, 1)) :
    (MuValueObject.single D hD σ hσ).Isomorphic F (MuValueObject.single E hE τ hτ) := by
  let Φ : (MuValueObject.single D hD σ hσ).data.points ≃
      (MuValueObject.single E hE τ hτ).data.points := Equiv.sigmaCongrRight fun _ => η
  refine ⟨⟨Φ, fun i j => ?_, fun p => ?_, ⟨fun _ => ∅, fun _ => definable_empty,
    fun _ => gammaDimLT_empty h, fun p _ => ?_⟩⟩⟩
  · convert hgraph using 1
    ext w
    constructor
    · rintro ⟨x, hx, y, hy, hΦ⟩
      refine ⟨x, hx, ?_⟩
      have := congrArg (fun q => (q.2 : Fin h → SignedValueGroup O)) hΦ
      exact this.trans hy
    · rintro ⟨x, hx, hy⟩
      refine ⟨x, hx, η x, hy, ?_⟩
      exact Sigma.ext (Fin.subsingleton_one.elim _ _) HEq.rfl
  · change (σ p.2).2 = (τ (η p.2)).2 * (valueJacobian O p.2.val (η p.2).val).2
    rw [hform p.2, Prod.snd_mul, Prod.snd_mul, mul_one]
  · refine ⟨M, s, ⟨univ, @isOpen_univ _ (@Pi.topologicalSpace (Fin h) _ fun _ => gammaTopology O),
      mem_univ _, δ, fun q _ _ _ => ⟨Fin.subsingleton_one.elim _ _, fun i => ?_, fun i => haff q.2 i⟩⟩,
      hs, hform p.2⟩
    change ((η q.2).val i).1 = ((η p.2).val i).1
    rw [hEpos _ (η q.2).property i, hEpos _ (η p.2).property i]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **A definable bijection splits a one-piece object into two.** -/
theorem cls_single_union {h : ℕ} {D B₁ B₂ : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (σ : D → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (h₁ : A.Definable JS B₁) (h₂ : A.Definable JS B₂) (s₁ : B₁ ⊆ D) (s₂ : B₂ ⊆ D)
    (hdisj : Disjoint B₁ B₂) (hcover : B₁ ∪ B₂ = D) :
    (muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ) =
      (muGamma (J := JS) A F).cls (MuValueObject.single B₁ h₁
        (fun x => σ ⟨x.val, s₁ x.property⟩) (form_def_restrict hσ h₁ s₁)) +
      (muGamma (J := JS) A F).cls (MuValueObject.single B₂ h₂
        (fun x => σ ⟨x.val, s₂ x.property⟩) (form_def_restrict hσ h₂ s₂)) := by
  apply GradedScissors.cls_eq_add (C := muGamma (J := JS) A F)
  refine ⟨fun _ => B₁, fun _ => B₂, fun _ => h₁, fun _ => h₂, fun _ => s₁,
    fun _ => s₂, fun _ => hdisj, fun _ => hcover, ?_, ?_⟩
  · exact MuValueObject.isomorphic_refl F _
  · exact MuValueObject.isomorphic_refl F _

/-- The image of a subset under a bijection between subsets. -/
@[expose]
def imageSet {α : Type*} {D E : Set α} (η : D ≃ E) (P : Set α) : Set α :=
  {y | ∃ x : D, x.val ∈ P ∧ (η x).val = y}

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)] in
theorem imageSet_subset {α : Type*} {D E : Set α} (η : D ≃ E) (P : Set α) :
    imageSet η P ⊆ E := by
  rintro _ ⟨x, -, rfl⟩
  exact (η x).property

/-- A bijection between subsets restricted to a subset `P ⊆ D` and its image. -/
@[expose]
def restrictEquiv {α : Type*} {D E : Set α} (η : D ≃ E) {P : Set α} (hP : P ⊆ D) :
    P ≃ imageSet η P where
  toFun x := ⟨(η ⟨x.val, hP x.property⟩).val, ⟨_, x.property, rfl⟩⟩
  invFun y := ⟨(η.symm ⟨y.val, imageSet_subset η P y.property⟩).val, by
    obtain ⟨x, hx, hxy⟩ := y.property
    have : η.symm ⟨y.val, imageSet_subset η P y.property⟩ = x := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hxy.symm
    rw [this]
    exact hx⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)] in
theorem restrictEquiv_apply {α : Type*} {D E : Set α} (η : D ≃ E) {P : Set α} (hP : P ⊆ D)
    (x : P) : (restrictEquiv η hP x).val = (η ⟨x.val, hP x.property⟩).val := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem imageSet_definable {h : ℕ} {D E P : Set (Fin h → SignedValueGroup O)} (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hP : A.Definable JS P) : A.Definable JS (imageSet η P) := by
  have h := (hgraph.inter (hP.preimage_comp Sum.inl)).image_comp (Sum.inr : Fin h → Fin h ⊕ Fin h)
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Sum.elim x.val (η x).val, ⟨⟨x, rfl, rfl⟩, ?_⟩, rfl⟩
    exact hx
  · rintro ⟨w, ⟨⟨x, hx, hy⟩, hw⟩, rfl⟩
    refine ⟨x, ?_, hy⟩
    rw [hx]
    exact hw

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem restrictEquiv_graph {h : ℕ} {D E P : Set (Fin h → SignedValueGroup O)} (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hP : A.Definable JS P) (hPD : P ⊆ D) :
    A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : P, x.val = w ∘ Sum.inl ∧ (restrictEquiv η hPD x).val = w ∘ Sum.inr} := by
  convert hgraph.inter (hP.preimage_comp Sum.inl) using 1
  ext w
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨⟨⟨x.val, hPD x.property⟩, hx, hy⟩, ?_⟩
    change w ∘ Sum.inl ∈ P
    rw [← hx]
    exact x.property
  · rintro ⟨⟨x, hx, hy⟩, hw⟩
    have hxP : x.val ∈ P := by
      rw [hx]
      exact hw
    exact ⟨⟨x.val, hxP⟩, hx, hy⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A set in `Γ^k` with empty interior has `Γ`-dimension less than `k`. -/
theorem gammaDimLT_of_interior_eq_empty {k : ℕ} {X : Set (Fin k → SignedValueGroup O)}
    (h : @interior _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O) X = ∅) :
    GammaDimLT O X k :=
  (@GeneralizedEuler.Section3.dimensionWithBot_lt_arity_iff _ (gammaTopology O) _ X).mpr h

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] in
/-- **`single_isomorphic_of_affine` with an exceptional set**: the identity of volume forms is
only required off a definable set of `Γ`-dimension less than `h`. -/
theorem single_isomorphic_of_affine_off {h : ℕ} {D E : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hEpos : ∀ y ∈ E, ∀ i, (y i).1 = 1)
    (M : Matrix (Fin h) (Fin h) F) (δ : Fin h → Additive O.ValueGroupˣ)
    (haff : ∀ (x : D) i, Additive.ofMul ((η x).val i).2 =
      ∑ j, M i j • Additive.ofMul (x.val j).2 + δ i)
    (s : SignTypeˣ) (hs : (s : SignType) = SignType.sign M.det)
    (hweight : ∀ x : D, (σ x).2 = (τ (η x)).2 * (valueJacobian O x.val (η x).val).2)
    {N : Set (Fin h → SignedValueGroup O)} (hNdef : A.Definable JS N) (hN : GammaDimLT O N h)
    (hform : ∀ x : D, x.val ∉ N → σ x = τ (η x) * valueJacobian O x.val (η x).val * (s, 1)) :
    (MuValueObject.single D hD σ hσ).Isomorphic F (MuValueObject.single E hE τ hτ) := by
  let Φ : (MuValueObject.single D hD σ hσ).data.points ≃
      (MuValueObject.single E hE τ hτ).data.points := Equiv.sigmaCongrRight fun _ => η
  refine ⟨⟨Φ, fun i j => ?_, fun p => ?_, ⟨fun _ => N, fun _ => hNdef,
    fun _ => hN, fun p hp => ?_⟩⟩⟩
  · convert hgraph using 1
    ext w
    constructor
    · rintro ⟨x, hx, y, hy, hΦ⟩
      refine ⟨x, hx, ?_⟩
      have := congrArg (fun q => (q.2 : Fin h → SignedValueGroup O)) hΦ
      exact this.trans hy
    · rintro ⟨x, hx, hy⟩
      refine ⟨x, hx, η x, hy, ?_⟩
      exact Sigma.ext (Fin.subsingleton_one.elim _ _) HEq.rfl
  · exact hweight p.2
  · refine ⟨M, s, ⟨univ, @isOpen_univ _ (@Pi.topologicalSpace (Fin h) _ fun _ => gammaTopology O),
      mem_univ _, δ, fun q _ _ _ => ⟨Fin.subsingleton_one.elim _ _, fun i => ?_, fun i => haff q.2 i⟩⟩,
      hs, hform p.2 hp⟩
    change ((η q.2).val i).1 = ((η p.2).val i).1
    rw [hEpos _ (η q.2).property i, hEpos _ (η p.2).property i]

end Pieces

section Transfer

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance valuePiecesAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance valuePiecesSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive O.ValueGroupˣ)] in
/-- A volume form multiplied by a definable constant is definable. -/
theorem form_def_const_mul {h : ℕ} {E : Set (Fin h → SignedValueGroup O)}
    {τ : E → SignedValueGroup O}
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    {c : SignedValueGroup O} (hc : A.Definable JS {v : Fin 1 → SignedValueGroup O | v 0 = c}) :
    A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = c * τ x} := by
  let f : Fin (h + 1) → Fin (h + 1) ⊕ Fin 2 :=
    Fin.lastCases (Sum.inr 1) (fun i => Sum.inl i.castSucc)
  have h1 := hτ.preimage_comp f
  have h2 := hc.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin (h + 1) ⊕ Fin 2))
  have h3 := gdef_mul hmul (Sum.inr 0 : Fin (h + 1) ⊕ Fin 2) (Sum.inr 1) (Sum.inl (Fin.last h))
  have hinit (w : Fin (h + 1) → SignedValueGroup O) (u : Fin 2 → SignedValueGroup O) :
      Fin.init (Sum.elim w u ∘ f) = Fin.init w := by
    funext i
    simp [Fin.init, f]
  have hlast (w : Fin (h + 1) → SignedValueGroup O) (u : Fin 2 → SignedValueGroup O) :
      (Sum.elim w u ∘ f) (Fin.last h) = u 1 := by
    simp [f]
  convert Definable.exists_of_finite (β := Fin 2) (h1.inter (h2.inter h3)) using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨![c, τ x], ⟨x, ?_, ?_⟩, ?_, ?_⟩
    · rw [hinit]
      exact hx
    · exact (hlast w _).trans rfl
    · rfl
    · exact hw
  · rintro ⟨u, ⟨x, hx, hux⟩, hu0, hw⟩
    rw [hinit] at hx
    have hux' : u 1 = τ x := (hlast w u).symm.trans hux
    refine ⟨x, hx, ?_⟩
    change w (Fin.last h) = u 0 * u 1 at hw
    change u 0 = c at hu0
    rw [hw, hu0, hux']

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **Multiplying the volume form by a constant multiplies the class by a point.** -/
theorem cls_single_const_mul {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)}
    (hZ : A.Definable JS Z) (τ : Z → SignedValueGroup O)
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    {c : SignedValueGroup O} (hc : A.Definable JS {v : Fin 1 → SignedValueGroup O | v 0 = c}) :
    (muGamma (J := JS) A F).cls (MuValueObject.single Z hZ (fun z => c * τ z)
        (form_def_const_mul hmul hτ hc)) =
      (muGamma (J := JS) A F).cls (MuValueObject.point c hc) *
        (muGamma (J := JS) A F).cls (MuValueObject.single Z hZ τ hτ) := by
  rw [← cls_prod_gamma F hmul, ← cls_relabel_cast_gamma F (Nat.zero_add h)
    ((MuValueObject.point c hc).prod hmul (MuValueObject.single Z hZ τ hτ))]
  apply GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
  have hcoord (x : Fin h → SignedValueGroup O) :
      (x ∘ finCongr (Nat.zero_add h)) ∘ finSumFinEquiv ∘ Sum.inr = x := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp
  refine MuValueObject.isomorphic_of_perm F _ _ (finCongr (by rfl)) 1 (fun t x => ?_)
    (fun t x => ?_)
  · change x ∈ Z ↔ (x ∘ finCongr (Nat.zero_add h)) ∘ finSumFinEquiv ∘ Sum.inl ∈ univ ∧
      (x ∘ finCongr (Nat.zero_add h)) ∘ finSumFinEquiv ∘ Sum.inr ∈ Z
    rw [hcoord]
    exact ⟨fun hx => ⟨mem_univ _, hx⟩, fun hx => hx.2⟩
  · obtain ⟨y, hy⟩ := x
    change c * τ ⟨y, hy⟩ = c * τ ⟨(y ∘ finCongr (Nat.zero_add h)) ∘ finSumFinEquiv ∘ Sum.inr, _⟩ *
      signElement O (Equiv.Perm.sign (1 : Equiv.Perm (Fin h)))
    rw [Equiv.Perm.sign_one, map_one, mul_one]
    congr 2
    exact Subtype.ext (hcoord y).symm

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] in
/-- The sign of the determinant of an invertible matrix, as a unit. -/
theorem sign_det_unit (M : (Matrix (Fin h) (Fin h) F)ˣ) :
    (((if 0 < M.val.det then 1 else -1 : SignTypeˣ)) : SignType) = SignType.sign M.val.det := by
  have hd : M.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse M.inv_val
  rcases lt_or_gt_of_ne hd with hlt | hlt
  · have hnd : ¬ (0 < M.val.det) := not_lt.mpr hlt.le
    simp only [hnd, ↓reduceIte, sign_neg hlt]
    rfl
  · simp only [hlt, ↓reduceIte, sign_pos hlt]
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Two elements of `Γ` with the same absolute value are equal or opposite. -/
theorem eq_or_eq_neg_of_snd {a b : SignedValueGroup O} (h : a.2 = b.2) :
    a = b ∨ a = signElement O (-1) * b := by
  rcases eq_one_or_signElement_of_snd (s := a * b⁻¹)
      (by rw [Prod.snd_mul, Prod.snd_inv, h, mul_inv_cancel]) with h1 | h1
  · exact Or.inl (mul_inv_eq_one.mp h1)
  · exact Or.inr (mul_inv_eq_iff_eq_mul.mp h1)

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)

include hmul interpret affine in
omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **Transfer of a class along a bijection of value sets that preserves the total weights.**
If `η : D → E` is a definable bijection of sets of positive values with
`|σ| = |τ ∘ η| · |jcb_Γ η|`, then any additive function of `K₊ μΓ[h]` that does not see the sign of
the volume forms on subsets of `E` takes the same value at `[(D, σ)]` and `[(E, τ)]`. The
bijection is split into its affine pieces (Lemma 4.11 of the first paper), and each piece into the
points where `σ = τ ∘ η · jcb_Γ η · sgn det` and those where `σ = -τ ∘ η · jcb_Γ η · sgn det`. -/
theorem transfer_of_weights {h : ℕ} {D E : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hEpos : ∀ y ∈ E, ∀ i, (y i).1 = 1)
    (hweight : ∀ x : D, (σ x).2 = (τ (η x)).2 * (valueJacobian O x.val (η x).val).2)
    {T' : Type*} [AddCommMonoid T'] (φ : (muGamma (J := JS) A F).Semiring →+ T')
    (hneg : ∀ (Z : Set (Fin h → SignedValueGroup O)) (hZ : A.Definable JS Z) (hZE : Z ⊆ E),
      φ ((muGamma (J := JS) A F).cls (MuValueObject.single Z hZ
        (fun z => signElement O (-1) * τ ⟨z.val, hZE z.property⟩)
        (form_def_const_mul hmul (form_def_restrict hτ hZ hZE) (gdef_neg_one hmul)))) =
      φ ((muGamma (J := JS) A F).cls (MuValueObject.single Z hZ
        (fun z => τ ⟨z.val, hZE z.property⟩) (form_def_restrict hτ hZ hZE)))) :
    φ ((muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ)) =
      φ ((muGamma (J := JS) A F).cls (MuValueObject.single E hE τ hτ)) := by
  classical
  obtain ⟨p⟩ := affine D E hD hE η hgraph
  let Q (i : Fin p.count) : Set (Fin h → SignedValueGroup O) :=
    signInsert (p.inputSign i) '' p.domain i
  have hQ (i : Fin p.count) : A.Definable JS (Q i) :=
    signed_stratum_definable (V := Additive O.ValueGroupˣ) (Z := SignTypeˣ) (J := JG) (H := JS)
      (G : Set (Additive O.ValueGroupˣ)) A @interpret (p.inputSign i) (p.domain i) (p.definable i)
  have hQD (i : Fin p.count) : Q i ⊆ D := fun x hx => p.cover.subset (mem_iUnion.mpr ⟨i, hx⟩)
  let sgn (i : Fin p.count) : SignTypeˣ := if 0 < (p.matrix i).val.det then 1 else -1
  let c (i : Fin p.count) : SignedValueGroup O := (sgn i, 1)
  have hc (i : Fin p.count) : A.Definable JS {v : Fin 1 → SignedValueGroup O | v 0 = c i} := by
    have h := gdef_signElement hmul (signTypeUnitToInt (sgn i))
    rw [signElement_signTypeUnitToInt] at h
    exact h
  let good (i : Fin p.count) : Set (Fin h → SignedValueGroup O) :=
    {α | ∃ x : D, x.val = α ∧ σ x = τ (η x) * valueJacobian O x.val (η x).val * c i}
  have hgood (i : Fin p.count) : A.Definable JS (good i) :=
    definable_jacobian_identity hmul η hgraph σ hσ τ hτ (hc i)
  let P₁ (i : Fin p.count) := Q i ∩ good i
  let P₂ (i : Fin p.count) := Q i ∩ (good i)ᶜ
  have hP₁ (i : Fin p.count) : A.Definable JS (P₁ i) := (hQ i).inter (hgood i)
  have hP₂ (i : Fin p.count) : A.Definable JS (P₂ i) := (hQ i).inter (hgood i).compl
  have sP₁ (i : Fin p.count) : P₁ i ⊆ D := fun x hx => hQD i hx.1
  have sP₂ (i : Fin p.count) : P₂ i ⊆ D := fun x hx => hQD i hx.1
  -- the affine law on a piece
  have haff (i : Fin p.count) (P : Set (Fin h → SignedValueGroup O)) (hPQ : P ⊆ Q i)
      (hPD : P ⊆ D) (x : P) (r : Fin h) :
      Additive.ofMul ((restrictEquiv η hPD x).val r).2 =
        ∑ j, (p.matrix i).val r j • Additive.ofMul (x.val j).2 + (Subtype.val ∘ p.intercept i) r := by
    obtain ⟨a, ha, hax⟩ := hPQ x.property
    have hact := p.action i a ha ⟨x.val, hPD x.property⟩ hax
    rw [restrictEquiv_apply, hact]
    have hxa : ∀ j, Additive.ofMul (x.val j).2 = a j := fun j => by
      rw [← hax]
      rfl
    simp only [hxa]
    rfl
  -- the forms on the two kinds of pieces
  have hform₁ (i : Fin p.count) (x : P₁ i) :
      σ ⟨x.val, sP₁ i x.property⟩ = τ ⟨(restrictEquiv η (sP₁ i) x).val,
          imageSet_subset η _ (restrictEquiv η (sP₁ i) x).property⟩ *
        valueJacobian O x.val (restrictEquiv η (sP₁ i) x).val * (sgn i, 1) := by
    obtain ⟨y, hy, hyform⟩ := x.property.2
    have hyx : y = ⟨x.val, sP₁ i x.property⟩ := Subtype.ext hy
    subst hyx
    exact hyform
  have hform₂ (i : Fin p.count) (x : P₂ i) :
      σ ⟨x.val, sP₂ i x.property⟩ = signElement O (-1) * τ ⟨(restrictEquiv η (sP₂ i) x).val,
          imageSet_subset η _ (restrictEquiv η (sP₂ i) x).property⟩ *
        valueJacobian O x.val (restrictEquiv η (sP₂ i) x).val * (sgn i, 1) := by
    have hne : ¬ (σ ⟨x.val, sP₂ i x.property⟩ =
        τ (η ⟨x.val, sP₂ i x.property⟩) *
          valueJacobian O x.val (η ⟨x.val, sP₂ i x.property⟩).val * c i) :=
      fun heq => x.property.2 ⟨_, rfl, heq⟩
    have hsnd : (σ ⟨x.val, sP₂ i x.property⟩).2 = (τ (η ⟨x.val, sP₂ i x.property⟩) *
        valueJacobian O x.val (η ⟨x.val, sP₂ i x.property⟩).val * c i).2 := by
      rw [hweight, Prod.snd_mul, Prod.snd_mul]
      change _ = _ * _ * 1
      rw [mul_one]
    rcases eq_or_eq_neg_of_snd hsnd with heq | heq
    · exact absurd heq hne
    · rw [heq]
      simp only [mul_assoc]
      rfl
  -- the classes on the source side
  have hsrc : (muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ) =
      ∑ i, ((muGamma (J := JS) A F).cls (MuValueObject.single (P₁ i) (hP₁ i)
          (fun x => σ ⟨x.val, sP₁ i x.property⟩) (form_def_restrict hσ (hP₁ i) (sP₁ i))) +
        (muGamma (J := JS) A F).cls (MuValueObject.single (P₂ i) (hP₂ i)
          (fun x => σ ⟨x.val, sP₂ i x.property⟩) (form_def_restrict hσ (hP₂ i) (sP₂ i)))) := by
    rw [cls_single_iUnion p.count hD σ hσ Q hQ hQD
      (fun i j hij => p.disjoint hij) p.cover]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact cls_single_union (hQ i) _ _ (hP₁ i) (hP₂ i) inter_subset_left inter_subset_left
      (disjoint_compl_right.mono inter_subset_right inter_subset_right) (inter_union_compl _ _)
  -- the classes on the target side
  let R₁ (i : Fin p.count) := imageSet η (P₁ i)
  let R₂ (i : Fin p.count) := imageSet η (P₂ i)
  let RQ (i : Fin p.count) := imageSet η (Q i)
  have hR₁ (i : Fin p.count) : A.Definable JS (R₁ i) := imageSet_definable η hgraph (hP₁ i)
  have hR₂ (i : Fin p.count) : A.Definable JS (R₂ i) := imageSet_definable η hgraph (hP₂ i)
  have hRQ (i : Fin p.count) : A.Definable JS (RQ i) := imageSet_definable η hgraph (hQ i)
  have himg_mono {P P' : Set (Fin h → SignedValueGroup O)} (hPP : P ⊆ P') :
      imageSet η P ⊆ imageSet η P' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hPP hx, rfl⟩
  have himg_disj {P P' : Set (Fin h → SignedValueGroup O)} (hPP : Disjoint P P') :
      Disjoint (imageSet η P) (imageSet η P') := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
    have : x' = x := η.injective (Subtype.ext hxx)
    subst this
    exact Set.disjoint_left.mp hPP hx hx'
  have himg_union (P P' : Set (Fin h → SignedValueGroup O)) :
      imageSet η P ∪ imageSet η P' = imageSet η (P ∪ P') := by
    ext y
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
  have himg_cover : ⋃ i, RQ i = E := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact imageSet_subset η _ hi
    · intro hy
      let x := η.symm ⟨y, hy⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (p.cover.symm.subset x.property)
      refine mem_iUnion.mpr ⟨i, x, hi, ?_⟩
      simp [x]
  have htgt : (muGamma (J := JS) A F).cls (MuValueObject.single E hE τ hτ) =
      ∑ i, ((muGamma (J := JS) A F).cls (MuValueObject.single (R₁ i) (hR₁ i)
          (fun y => τ ⟨y.val, imageSet_subset η _ y.property⟩)
          (form_def_restrict hτ (hR₁ i) (imageSet_subset η _))) +
        (muGamma (J := JS) A F).cls (MuValueObject.single (R₂ i) (hR₂ i)
          (fun y => τ ⟨y.val, imageSet_subset η _ y.property⟩)
          (form_def_restrict hτ (hR₂ i) (imageSet_subset η _)))) := by
    rw [cls_single_iUnion p.count hE τ hτ RQ hRQ (fun i => imageSet_subset η _)
      (fun i j hij => himg_disj (p.disjoint hij)) himg_cover]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact cls_single_union (hRQ i) _ _ (hR₁ i) (hR₂ i) (himg_mono inter_subset_left)
      (himg_mono inter_subset_left)
      (himg_disj (disjoint_compl_right.mono inter_subset_right inter_subset_right))
      ((himg_union _ _).trans (congrArg (imageSet η) (inter_union_compl _ _)))
  rw [hsrc, htgt, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_add]
  congr 1
  · -- the pieces where the signed identity holds
    congr 1
    apply GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
    exact single_isomorphic_of_affine (hP₁ i) (hR₁ i) _ _ _ _ (restrictEquiv η (sP₁ i))
      (restrictEquiv_graph η hgraph (hP₁ i) (sP₁ i))
      (fun y hy => hEpos y (imageSet_subset η _ hy)) (p.matrix i).val (Subtype.val ∘ p.intercept i)
      (haff i (P₁ i) inter_subset_left (sP₁ i)) (sgn i) (sign_det_unit (p.matrix i))
      (hform₁ i)
  · -- the pieces where it holds up to the sign `-1`
    rw [← hneg (R₂ i) (hR₂ i) (imageSet_subset η _)]
    congr 1
    apply GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
    exact single_isomorphic_of_affine (hP₂ i) (hR₂ i) _ _ _ _ (restrictEquiv η (sP₂ i))
      (restrictEquiv_graph η hgraph (hP₂ i) (sP₂ i))
      (fun y hy => hEpos y (imageSet_subset η _ hy)) (p.matrix i).val (Subtype.val ∘ p.intercept i)
      (haff i (P₂ i) inter_subset_left (sP₂ i)) (sgn i) (sign_det_unit (p.matrix i))
      (hform₂ i)

include hmul interpret affine in
omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `transfer_of_weights` for value sets given in two degrees that are equal. -/
theorem transfer_of_weights_cast {h h' : ℕ} (hh : h = h') {D : Set (Fin h → SignedValueGroup O)}
    {E : Set (Fin h' → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h' + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h') = τ x})
    (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h' → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hEpos : ∀ y ∈ E, ∀ i, (y i).1 = 1)
    (hweight : ∀ x : D, (σ x).2 = (τ (η x)).2 * ((∏ i, x.val i)⁻¹ * ∏ i, (η x).val i).2)
    {T' : Type*} [AddCommMonoid T'] (φ : (muGamma (J := JS) A F).Semiring →+ T')
    (hneg : ∀ (Z : Set (Fin h' → SignedValueGroup O)) (hZ : A.Definable JS Z) (hZE : Z ⊆ E),
      φ ((muGamma (J := JS) A F).cls (MuValueObject.single Z hZ
        (fun z => signElement O (-1) * τ ⟨z.val, hZE z.property⟩)
        (form_def_const_mul hmul (form_def_restrict hτ hZ hZE) (gdef_neg_one hmul)))) =
      φ ((muGamma (J := JS) A F).cls (MuValueObject.single Z hZ
        (fun z => τ ⟨z.val, hZE z.property⟩) (form_def_restrict hτ hZ hZE)))) :
    φ ((muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ)) =
      φ ((muGamma (J := JS) A F).cls (MuValueObject.single E hE τ hτ)) := by
  subst hh
  exact transfer_of_weights hmul interpret affine hD hE σ τ hσ hτ η hgraph hEpos hweight φ hneg

include hmul interpret affine in
omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **Transfer of a class along a bijection of value sets with the generic signed identity.** If
`η : D → E` preserves the total weights and, on every definable piece where it is affine with an
intercept over the base, the points where `σ ≠ τ ∘ η · jcb_Γ η · sgn det` have empty interior, then
`[(D, σ)] = [(E, τ)]`. -/
theorem transfer_generic {h : ℕ} {D E : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hEpos : ∀ y ∈ E, ∀ i, (y i).1 = 1)
    (hweight : ∀ x : D, (σ x).2 = (τ (η x)).2 * (valueJacobian O x.val (η x).val).2)
    (hsign : ∀ Q : Set (Fin h → SignedValueGroup O), A.Definable JS Q → Q ⊆ D →
      ∀ (M : (Matrix (Fin h) (Fin h) F)ˣ) (δ : Fin h → G),
      (∀ x : D, x.val ∈ Q → ∀ r, Additive.ofMul ((η x).val r).2 =
        ∑ c, M.val r c • Additive.ofMul (x.val c).2 + (δ r).val) →
      A.Definable JS (Q ∩ {α | ∃ x : D, x.val = α ∧ σ x ≠ τ (η x) * valueJacobian O x.val (η x).val *
          ((if 0 < M.val.det then 1 else -1 : SignTypeˣ), 1)}) →
      @interior _ (@Pi.topologicalSpace (Fin h) _ fun _ => gammaTopology O)
        (Q ∩ {α | ∃ x : D, x.val = α ∧ σ x ≠ τ (η x) * valueJacobian O x.val (η x).val *
          ((if 0 < M.val.det then 1 else -1 : SignTypeˣ), 1)}) = ∅) :
    (muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ) =
      (muGamma (J := JS) A F).cls (MuValueObject.single E hE τ hτ) := by
  classical
  obtain ⟨p⟩ := affine D E hD hE η hgraph
  let Q (i : Fin p.count) : Set (Fin h → SignedValueGroup O) :=
    signInsert (p.inputSign i) '' p.domain i
  have hQ (i : Fin p.count) : A.Definable JS (Q i) :=
    signed_stratum_definable (V := Additive O.ValueGroupˣ) (Z := SignTypeˣ) (J := JG) (H := JS)
      (G : Set (Additive O.ValueGroupˣ)) A @interpret (p.inputSign i) (p.domain i) (p.definable i)
  have hQD (i : Fin p.count) : Q i ⊆ D := fun x hx => p.cover.subset (mem_iUnion.mpr ⟨i, hx⟩)
  let sgn (i : Fin p.count) : SignTypeˣ := if 0 < (p.matrix i).val.det then 1 else -1
  let c (i : Fin p.count) : SignedValueGroup O := (sgn i, 1)
  have hc (i : Fin p.count) : A.Definable JS {v : Fin 1 → SignedValueGroup O | v 0 = c i} := by
    have h := gdef_signElement hmul (signTypeUnitToInt (sgn i))
    rw [signElement_signTypeUnitToInt] at h
    exact h
  let bad (i : Fin p.count) : Set (Fin h → SignedValueGroup O) :=
    Q i ∩ {α | ∃ x : D, x.val = α ∧ σ x ≠ τ (η x) * valueJacobian O x.val (η x).val * c i}
  have hbad (i : Fin p.count) : A.Definable JS (bad i) := by
    have hg := definable_jacobian_identity hmul η hgraph σ hσ τ hτ (hc i)
    convert (hQ i).inter (hg.compl.inter hD) using 1
    ext α
    constructor
    · rintro ⟨hα, x, rfl, hx⟩
      exact ⟨hα, fun ⟨y, hy, hy'⟩ => hx ((Subtype.ext hy : y = x) ▸ hy'), x.property⟩
    · rintro ⟨hα, hng, hαD⟩
      exact ⟨hα, ⟨α, hαD⟩, rfl, fun heq => hng ⟨⟨α, hαD⟩, rfl, heq⟩⟩
  have haff (i : Fin p.count) (x : D) (hx : x.val ∈ Q i) (r : Fin h) :
      Additive.ofMul ((η x).val r).2 =
        ∑ j, (p.matrix i).val r j • Additive.ofMul (x.val j).2 + (p.intercept i r).val := by
    obtain ⟨a, ha, hax⟩ := hx
    have hact := p.action i a ha x hax
    rw [hact]
    have hxa : ∀ j, Additive.ofMul (x.val j).2 = a j := fun j => by
      rw [← hax]
      rfl
    simp only [hxa]
    rfl
  have hN (i : Fin p.count) : GammaDimLT O (bad i) h :=
    gammaDimLT_of_interior_eq_empty (hsign (Q i) (hQ i) (hQD i) (p.matrix i) (p.intercept i)
      (haff i) (hbad i))
  rw [cls_single_iUnion p.count hD σ hσ Q hQ hQD (fun i j hij => p.disjoint hij) p.cover]
  let RQ (i : Fin p.count) := imageSet η (Q i)
  have hRQ (i : Fin p.count) : A.Definable JS (RQ i) := imageSet_definable η hgraph (hQ i)
  have himg_disj {P P' : Set (Fin h → SignedValueGroup O)} (hPP : Disjoint P P') :
      Disjoint (imageSet η P) (imageSet η P') := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
    have : x' = x := η.injective (Subtype.ext hxx)
    subst this
    exact Set.disjoint_left.mp hPP hx hx'
  have himg_cover : ⋃ i, RQ i = E := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact imageSet_subset η _ hi
    · intro hy
      let x := η.symm ⟨y, hy⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (p.cover.symm.subset x.property)
      refine mem_iUnion.mpr ⟨i, x, hi, ?_⟩
      simp [x]
  rw [cls_single_iUnion p.count hE τ hτ RQ hRQ (fun i => imageSet_subset η _)
    (fun i j hij => himg_disj (p.disjoint hij)) himg_cover]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
  refine single_isomorphic_of_affine_off (hQ i) (hRQ i) _ _ _ _ (restrictEquiv η (hQD i))
    (restrictEquiv_graph η hgraph (hQ i) (hQD i))
    (fun y hy => hEpos y (imageSet_subset η _ hy)) (p.matrix i).val (Subtype.val ∘ p.intercept i)
    (fun x r => haff i ⟨x.val, hQD i x.property⟩ x.property r) (sgn i) (sign_det_unit (p.matrix i))
    (fun x => hweight ⟨x.val, hQD i x.property⟩) (hbad i) (hN i) (fun x hx => ?_)
  by_contra hne
  exact hx ⟨x.property, ⟨x.val, hQD i x.property⟩, rfl, hne⟩

include hmul interpret affine in
omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `transfer_generic` for value sets given in two degrees that are equal. -/
theorem transfer_generic_cast {h h' : ℕ} (hh : h = h') {D : Set (Fin h → SignedValueGroup O)}
    {E : Set (Fin h' → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h' + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h') = τ x})
    (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h' → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hEpos : ∀ y ∈ E, ∀ i, (y i).1 = 1)
    (hweight : ∀ x : D, (σ x).2 = (τ (η x)).2 * ((∏ i, x.val i)⁻¹ * ∏ i, (η x).val i).2)
    (hsign : ∀ Q : Set (Fin h → SignedValueGroup O), A.Definable JS Q → Q ⊆ D →
      ∀ (M : (Matrix (Fin h) (Fin h) F)ˣ) (δ : Fin h → G),
      (∀ x : D, x.val ∈ Q → ∀ r, Additive.ofMul ((η x).val (finCongr hh r)).2 =
        ∑ c, M.val r c • Additive.ofMul (x.val c).2 + (δ r).val) →
      A.Definable JS (Q ∩ {α | ∃ x : D, x.val = α ∧ σ x ≠ τ (η x) *
          ((∏ i, x.val i)⁻¹ * ∏ i, (η x).val i) *
          ((if 0 < M.val.det then 1 else -1 : SignTypeˣ), 1)}) →
      @interior _ (@Pi.topologicalSpace (Fin h) _ fun _ => gammaTopology O)
        (Q ∩ {α | ∃ x : D, x.val = α ∧ σ x ≠ τ (η x) * ((∏ i, x.val i)⁻¹ * ∏ i, (η x).val i) *
          ((if 0 < M.val.det then 1 else -1 : SignTypeˣ), 1)}) = ∅) :
    (muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ) =
      (muGamma (J := JS) A F).cls (MuValueObject.single E hE τ hτ) := by
  subst hh
  exact transfer_generic hmul interpret affine hD hE σ τ hσ hτ η hgraph hEpos hweight
    (fun Q hQ hQD M δ haff hbad => hsign Q hQ hQD M δ (by simpa using haff) hbad)

end Transfer

end IntegrationTCVF.Section3
