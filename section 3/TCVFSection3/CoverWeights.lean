module

public import TCVFSection3.CoverExistence
import all Section4.NormalRectangles
import all Section4.ResidueWeights
import all Section4.DefinableResidueMatrices
import all Section4.RectangleClasses

/-!
# The weight of an object

The *weight* of an object `X` of `μΓRV[k]` is the sum of the tensors of the rectangles of a
cover of `X` (`coverWeight`). It does not depend on the cover (`coverWeight_eq`), and isomorphic
objects have the same weight (`coverWeight_iso`); both follow from `cover_sums_eq_of_hom`, an
instance of the height induction `cover_sums_eq`. The weight vanishes on empty objects
(`coverWeight_empty`), is `1` on the unit (`coverWeight_unit`), and is additive on cuts
(`coverWeight_cut`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Weight

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance cwAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance cwSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (Tsec : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => Tsec.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (omin : IsOMinimal (K := Residue O) J)
  (constRank : HasConstantRankFibers J (Residue O))
  {Tg : Type*} [Semiring Tg]
  (res : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+* Tg)
  (val : (muGamma (J := JS) A F).Semiring →+* Tg)
  (balNeg : res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
      ⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩) =
    val ((muGamma (J := JS) A F).cls (minusOnePointGamma hmul)))
  (avoid : RealizesAffineAvoidance G
    (fun _ D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D))
  (lang : ValueLanguage (J := JG) G)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (base : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).1 ∈ G)
  (qe : ∀ {N : Type} [Finite N] (φ : SortedFormula J F (FullRVVariables S N)),
    ∃ q : SortedFormula J F (FullRVVariables S N), q.IsQF ∧ ∀ x,
      q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)
  (pd : PowerDerivatives O P)
  {JH : Language} [JH.Structure (Residue O)] (B : Set (Residue O))
  (prim : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
  (baseRes : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
  (rep : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
  (balPt : ∀ l, res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
    (unitsObj hv hs l)) = val ((muGamma (J := JS) A F).cls (onesObj hmul l)))
  (reflect : ∀ {k} {D : Set (Fin k → SignedValueGroup O)},
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) →
    A.Definable JS D)
  (decomp : ∀ {n : ℕ} (V : Set (Fin n → RV0 O)) (ω : (Fin n → RV0 O) → SignedValueGroup O),
    isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)} →
    (∀ x ∈ V, ∀ i, x i ≠ 0) → HasFiberedDecompositionWith S (formGraph V ω) (MonomialOn S))


local notation "M₀" => canonicalStructure (L := J) O hO.out P

include interpret hv powers reflect neg sat decomp in
/-- **The weight of an object**: the sum of the tensors of the rectangles of a chosen cover. -/
@[expose]
def coverWeight {k : ℕ} (X : MuGammaRVObject M₀ S k) : Tg :=
  ∑ i, ((Classical.choice (exists_cover (v := v) (G := G) (JG := JG) (A := A) interpret hv powers
    reflect neg sat decomp X X.definable subset_rfl)).rect i).tens interpret hv hs res val

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt in
/-- **Covers of the carriers of two isomorphic objects have the same sum of tensors.** -/
theorem cover_sums_eq_of_hom {k : ℕ} {X Y : MuGammaRVObject M₀ S k} (Φ : X.Hom Y)
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X.carrier)
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y.carrier) :
    ∑ i, (C.rect i).tens interpret hv hs res val = ∑ j, (D.rect j).tens interpret hv hs res val :=
  cover_sums_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate witness
    omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd B
    prim baseRes rep balPt Φ (k + 1)
    (fun x => ⟨fun _ => (Φ.toEquiv x).property, fun _ => x.property⟩)
    C D (fun i => by have := (C.rect i).rect.degree; omega)
    (fun j => by have := (D.rect j).rect.degree; omega)

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp in
/-- **The weight is the sum over any cover.** -/
theorem coverWeight_eq {k : ℕ} {X : MuGammaRVObject M₀ S k}
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X.carrier) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp X =
      ∑ i, (C.rect i).tens interpret hv hs res val :=
  cover_sums_eq_of_hom interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
    witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe
    pd B prim baseRes rep balPt (Classical.choice (MuGammaRVObject.isomorphic_refl laws sat X)) _ C

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp in
/-- **Isomorphic objects have the same weight.** -/
theorem coverWeight_iso {k : ℕ} {X Y : MuGammaRVObject M₀ S k} (h : X.Isomorphic Y) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp X =
      coverWeight interpret sat neg res val hv hs powers reflect decomp Y :=
  cover_sums_eq_of_hom interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
    witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe
    pd B prim baseRes rep balPt (Classical.choice h) _ _

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp in
/-- **An empty object has the weight `0`.** -/
theorem coverWeight_empty {k : ℕ} {X : MuGammaRVObject M₀ S k} (h : X.carrier = ∅) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp X = 0 := by
  rw [coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
    witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe
    pd B prim baseRes rep balPt reflect decomp ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      by rw [h]; exact iUnion_of_empty _⟩]
  rfl

/-- **The union of covers of two disjoint parts.** -/
@[expose]
def WCover.union {k : ℕ} {X : MuGammaRVObject M₀ S k} {A₁ A₂ : Set (Fin X.arity → RV0 O)}
    (C₁ : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X A₁)
    (C₂ : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X A₂) (hdisj : Disjoint A₁ A₂) :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X (A₁ ∪ A₂) :=
  (WCover.ofFamily (Sum.elim C₁.rect C₂.rect)
    (fun a => Sum.rec (motive := fun a => WChart (Sum.elim C₁.rect C₂.rect a) X) C₁.chart
      C₂.chart a) (by
      rintro (i | i) (j | j) ne
      · exact C₁.disjoint fun e => ne (congrArg Sum.inl e)
      · exact hdisj.mono (C₁.chart_image_subset i) (C₂.chart_image_subset j)
      · exact hdisj.symm.mono (C₂.chart_image_subset i) (C₁.chart_image_subset j)
      · exact C₂.disjoint fun e => ne (congrArg Sum.inr e))).congrSet (by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i | i, h⟩
      · exact Or.inl (C₁.chart_image_subset i h)
      · exact Or.inr (C₂.chart_image_subset i h)
    · rintro (h | h)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ((Set.ext_iff.mp C₁.cover x).mpr h)
        exact ⟨.inl i, hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ((Set.ext_iff.mp C₂.cover x).mpr h)
        exact ⟨.inr i, hi⟩)

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
theorem WCover.union_sum {k : ℕ} {X : MuGammaRVObject M₀ S k} {A₁ A₂ : Set (Fin X.arity → RV0 O)}
    (C₁ : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X A₁)
    (C₂ : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X A₂) (hdisj : Disjoint A₁ A₂) :
    ∑ t, ((C₁.union C₂ hdisj).rect t).tens interpret hv hs res val =
      ∑ i, (C₁.rect i).tens interpret hv hs res val + ∑ j, (C₂.rect j).tens interpret hv hs res val := by
  change ∑ t, (Sum.elim C₁.rect C₂.rect ((Fintype.equivFin (Fin C₁.n ⊕ Fin C₂.n)).symm t)).tens
    interpret hv hs res val = _
  rw [Fintype.sum_equiv (Fintype.equivFin (Fin C₁.n ⊕ Fin C₂.n)).symm
    (fun t => (Sum.elim C₁.rect C₂.rect ((Fintype.equivFin _).symm t)).tens interpret hv hs res val)
    (fun a => (Sum.elim C₁.rect C₂.rect a).tens interpret hv hs res val) (fun _ => rfl),
    Fintype.sum_sum_type]
  rfl

/-- **A cover of a restriction, read in the object.** -/
@[expose]
def WCover.ofRestrict {k : ℕ} {X : MuGammaRVObject M₀ S k} {A' : Set (Fin X.arity → RV0 O)}
    (hA : isRVSet M₀ S A') (hAX : A' ⊆ X.carrier)
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) (X.restrict A' hA hAX)
      (X.restrict A' hA hAX).carrier) :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X A' :=
  (WCover.transport (X := X) C (fun y => ⟨y.val, hAX y.property⟩)
    (fun _ _ h => Subtype.ext (congrArg Subtype.val h :))
    (definable_identity_label M₀ S hA)
    (fun _ => rfl) (fun _ => rfl)).congrSet (by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, hx, rfl⟩)

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp in
/-- **The weight is additive on cuts.** -/
theorem coverWeight_cut {k : ℕ} {U V W : MuGammaRVObject M₀ S k}
    (h : (muGammaRV M₀ S).IsCut U V W) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp U =
      coverWeight interpret sat neg res val hv hs powers reflect decomp V +
        coverWeight interpret sat neg res val hv hs powers reflect decomp W := by
  obtain ⟨A₁, A₂, h₁, h₂, h₁U, h₂U, hdisj, hcov, hV, hW⟩ := h
  rw [← coverWeight_iso interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp hV,
    ← coverWeight_iso interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp hW]
  let C₁ := Classical.choice (exists_cover (v := v) (G := G) (JG := JG) (A := A) interpret hv powers
    reflect neg sat decomp (U.restrict A₁ h₁ h₁U) (U.restrict A₁ h₁ h₁U).definable subset_rfl)
  let C₂ := Classical.choice (exists_cover (v := v) (G := G) (JG := JG) (A := A) interpret hv powers
    reflect neg sat decomp (U.restrict A₂ h₂ h₂U) (U.restrict A₂ h₂ h₂U).definable subset_rfl)
  rw [coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp
      (((WCover.ofRestrict h₁ h₁U C₁).union (WCover.ofRestrict h₂ h₂U C₂) hdisj).congrSet hcov),
    coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp C₁,
    coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp C₂]
  exact WCover.union_sum interpret res val hv hs (WCover.ofRestrict h₁ h₁U C₁)
    (WCover.ofRestrict h₂ h₂U C₂) hdisj

/-- **The weighted rectangle of degree `0`**: one point, with the volume form `1`. -/
@[expose]
def unitWRect : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) 0 where
  rect := ⟨0, 0, rfl, univ, univ, unit_univ_definable O v hv hO.out P S (Equiv.refl (Fin 0)),
    Set.definable_univ⟩
  form := fun _ => 1
  form_def := by
    convert gdef_one (J := JS) (A := A) hmul using 1
    ext w
    constructor
    · rintro ⟨x, -, hw⟩
      exact hw
    · intro hw
      exact ⟨⟨Fin.elim0, Fin.elim0, mem_univ _, funext fun i => i.elim0⟩,
        funext fun i => i.elim0, hw⟩

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [LinearOrder F] in
theorem unitWRect_mem_points (p : Fin 0 ⊕ Fin 0 → RV0 O) :
    p ∈ (unitWRect (S := S) (G := G) (JG := JG) (JS := JS) hmul hv).rect.points := by
  refine ⟨⟨Fin.elim0, mem_univ _, funext fun i => i.elim0⟩,
    ⟨Fin.elim0, mem_univ _, funext fun i => i.elim0⟩⟩

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
/-- The tensor of the weighted rectangle of degree `0` is `1`. -/
theorem unitWRect_tens :
    (unitWRect (S := S) (G := G) (JG := JG) (JS := JS) hmul hv).tens interpret hv hs res val = 1 := by
  unfold WRect.tens
  rw [GradedScissors.cls_eq_one (C := muGammaRES M₀ S) ?_,
    GradedScissors.cls_eq_one (C := muGamma (J := JS) A F) ?_, map_one, map_one, one_mul]
  · refine ⟨⟨Fin.mk 0 (by show 0 < 1; omega), ⟨Fin.elim0, Fin.elim0, mem_univ _,
      funext fun i => i.elim0⟩⟩, fun q => ?_, rfl⟩
    refine Sigma.subtype_ext (Fin.subsingleton_one.elim _ _) (funext fun i => i.elim0)
  · refine ⟨Fin.elim0, ?_, fun _ => rfl⟩
    ext x
    constructor
    · intro _
      exact funext fun i => i.elim0
    · intro hx
      rw [hx]
      exact ⟨Fin.elim0, mem_univ _, funext fun i => i.elim0⟩

/-- The chart of the weighted rectangle of degree `0` in a one-point object. -/
@[expose]
def unitChart (X : MuGammaRVObject M₀ S 0) (x₀ : X.carrier) (hX : X.carrier = {x₀.val})
    (hform : ∀ y, X.form y = 1) :
    WChart (unitWRect (S := S) (G := G) (JG := JG) (JS := JS) (A := A) hmul hv) X where
  toFun _ := x₀
  injective p q _ := Subtype.ext (funext fun i => by rcases i with i | i <;> exact i.elim0)
  graph := by
    refine (congrArg (isRVSet M₀ S) (Set.ext fun w => ?_)).mpr (isRVSet_precomp (M := M₀) (S := S)
      (Sum.inr : Fin X.arity → (Fin 0 ⊕ Fin 0) ⊕ Fin X.arity) X.definable)
    constructor
    · rintro ⟨p, -, hp⟩
      change w ∘ Sum.inr ∈ X.carrier
      rw [← hp]
      exact x₀.property
    · intro h
      change w ∘ Sum.inr ∈ X.carrier at h
      rw [hX] at h
      exact ⟨⟨w ∘ Sum.inl, unitWRect_mem_points hmul hv _⟩, rfl, h.symm⟩
  c := Fin.elim0
  c_ne i := i.elim0
  M := 1
  det_ne := by simp
  label _ := funext fun i => i.elim0
  form _ := by
    rw [hform]
    simp [valueJacobian, detSign, WRect.formAt, unitWRect]

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp in
/-- **The unit has the weight `1`.** -/
theorem coverWeight_unit {X : MuGammaRVObject M₀ S 0} (h : (muGammaRV M₀ S).IsUnit X) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp X = 1 := by
  obtain ⟨x, hx, hform⟩ := h
  let x₀ : X.carrier := ⟨x, by rw [hx]; rfl⟩
  have hX : X.carrier = {x₀.val} := hx
  rw [coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
    witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe
    pd B prim baseRes rep balPt reflect decomp ⟨1, fun _ => unitWRect hmul hv,
      fun _ => unitChart hmul hv X x₀ hX hform, fun i j h => (h (Subsingleton.elim i j)).elim, ?_⟩,
    Fin.sum_univ_one, unitWRect_tens interpret hmul res val hv hs]
  rw [iUnion_const, hX]
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · intro hy
    exact ⟨⟨fun i => by rcases i with i | i <;> exact i.elim0, unitWRect_mem_points hmul hv _⟩,
      hy.symm⟩

end Weight

end IntegrationTCVF.Section3
