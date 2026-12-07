module

public import TCVFSection3.RemainderTensors
public import Section4.GlobalRectangleMatches
import all Section4.RectanglePairCuts
import all Section4.GlobalRectangleMatches
import all Section4.HomogeneousMatchedPieces
import all Section4.ConcreteMatchingSlices
import all Section4.RectangleLabelMatching
import all Section4.RectangleFiberFamilies
import all Section4.Subrectangles
import all Section4.NormalRectangles
import all Section4.IndependentRectangleMatches
import all Section4.RectangleRemainderGrid
import all Section4.CommonValueRefinement

/-!
# Weighted pair cuts

For two covers `C`, `D` of corresponding parts of the source and the target of an isomorphism of
`μΓRV[k]`, and a rectangle `i` of `C` and a rectangle `j` of `D`, a *weighted pair cut*
(`WPairCut`) is the first paper's finite list of matched subrectangles (`PairCut`, of which only
the set-level fields are used: it is taken with the trivial semirings) together with the equality
of the tensors of the matched weighted subrectangles. It exists at every height
(`wpair_cut_exists`): the matched slices of the first paper (`concrete_matching_slices`) give
weighted subrectangles with the same tensor (`slice_tens_eq` in positive residue degree,
`slice_tens_eq_zero` in residue degree zero).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

/-- The trivial homomorphism to `PUnit`. -/
@[expose]
def toPUnit (R : Type*) [NonAssocSemiring R] : R →+* PUnit.{1} where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance punitTensorSubsingleton : Subsingleton (TensorProduct PUnit.{1} PUnit.{1} PUnit.{1}) :=
  Module.subsingleton PUnit.{1} _

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance pcAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance pcSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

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
  {k : ℕ} {X Y : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}
  {X' : Set (Fin X.arity → RV0 O)} {Y' : Set (Fin Y.arity → RV0 O)}

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid hv hs pull g agrees units clamp powers base qe pd in
/-- **A matched slice of two covers gives two weighted subrectangles with the same tensor**, in
every residue degree. -/
theorem slice_tens_eq_all (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y')
    (i : Fin C.n) (j : Fin D.n)
    (q : MatchingSlice (Fin (C.family i).r → Additive O.ValueGroupˣ)
      (Fin (D.family j).r → Additive O.ValueGroupˣ) (Fin (C.family i).m → Residue O)
      (Fin (D.family j).m → Residue O))
    (height : (C.family i).r = (D.family j).r)
    (dv : (G : Set (Additive O.ValueGroupˣ)).Definable JG (pairedSet q.values))
    (dr : isRVSet M₀ S (residueGraphCode q.residues))
    (slice : ∀ a b, (a, b) ∈ q.values → ∀ u w, (u, w) ∈ q.residues ↔
      ((a, b), u, w) ∈ labelMatching C.family pull (linearValueSection v hv s hs) D.family
        (coverMap Φ hΦ C D) i j) :
    ∃ (left : Subrectangle (C.family i)) (right : Subrectangle (D.family j)),
      ((C.rect i).sub interpret left).tens interpret hv hs res val =
        ((D.rect j).sub interpret right).tens interpret hv hs res val ∧
      (∀ u a, (u.val, a.val) ∈ left.labels ↔ ∃ w b, withinSlice C.family D.family i j q u a w b) ∧
      (∀ w b, (w.val, b.val) ∈ right.labels ↔ ∃ u a, withinSlice C.family D.family i j q u a w b) := by
  rcases Nat.eq_zero_or_pos (C.family i).m with hm0 | hm
  · exact slice_tens_eq_zero (interpret := interpret) (affine := affine) (hmul := hmul) (laws := laws)
      (sat := avoid) (hv := hv) (hs := hs) (pull := pull) (g := g) (agrees := agrees) (units := units)
      (clamp := clamp) (powers := powers) (base := base) (qe := qe) (pd := pd) (res := res) (val := val)
      Φ hΦ C D i j hm0 q height dv dr slice
  · exact slice_tens_eq (interpret := interpret) (affine := affine) (hmul := hmul) (laws := laws)
      (sat := sat) (neg := neg) (hres := hres) (trace := trace) (cells := cells) (smooth := smooth)
      (Tsec := Tsec) (separate := separate) (witness := witness) (omin := omin) (constRank :=
      constRank) (res := res) (val := val) (balNeg := balNeg) (hv := hv) (hs := hs) (pull := pull)
      Φ hΦ C D i j hm q height dv dr slice

variable (s) in
/-- **A weighted pair cut** of the rectangles `i` of `C` and `j` of `D` at a height: the first
paper's pair cut, with the equality of the tensors of the matched weighted subrectangles. -/
structure WPairCut (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y')
    (i : Fin C.n) (j : Fin D.n) (height : ℕ) where
  /-- The set-level pair cut. -/
  cut : PairCut (C := PUnit.{1}) (R := PUnit.{1}) (W := PUnit.{1}) C.family pull hv s hs D.family
    (coverMap Φ hΦ C D) (toPUnit _) (toPUnit _) i j height
  /-- The matched weighted subrectangles have the same tensor. -/
  weights : ∀ t, ((C.rect i).sub interpret (cut.left t)).tens interpret hv hs res val =
    ((D.rect j).sub interpret (cut.right t)).tens interpret hv hs res val

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid hv hs pull g agrees units clamp powers base qe pd prim baseRes rep in
/-- **Weighted pair cuts exist at every height.** -/
theorem wpair_cut_exists (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y')
    (i : Fin C.n) (j : Fin D.n) (height : ℕ) :
    Nonempty (WPairCut interpret res val hv s hs pull Φ hΦ C D i j height) := by
  classical
  by_cases top : (C.family i).r = height ∧ (D.family j).r = height
  · obtain ⟨n, q, defs, dj, cover, slice⟩ := concrete_matching_slices C.family pull hv s hs
      D.family (coverMap Φ hΦ C D) (coverMap_graph pull Φ hΦ C D) g agrees units clamp powers
      base qe B prim baseRes rep witness i j
    have each (t : Fin n) := slice_tens_eq_all interpret affine hmul laws sat neg hres trace cells
      smooth Tsec separate witness omin constRank res val balNeg avoid hv hs pull g agrees units
      clamp powers base qe pd Φ hΦ C D i j (q t) (top.1.trans top.2.symm) (defs t).1 (defs t).2.2
      (slice t)
    choose left right eq dom ran using each
    refine ⟨⟨⟨n, left, right, fun t => withinSlice C.family D.family i j (q t),
      fun _ => Subsingleton.elim _ _, dom, ran, ?_, ?_⟩, eq⟩⟩
    · intro t t' u a w b h h'
      exact Classical.byContradiction fun ne => Set.disjoint_left.mp (dj ne) h.1 h'.1
    · intro u a w b
      constructor
      · rintro ⟨t, r, hr⟩
        exact ⟨top.1, top.2, (slice t _ _ r _ _).mp hr⟩
      · rintro ⟨_, _, h⟩
        have hx : ((a.val, b.val), kernelResidue v ∘ u.val, kernelResidue v ∘ w.val) ∈
            ⋃ t, (q t).values ×ˢ (q t).residues := (congrArg (_ ∈ ·) cover).mp h
        exact Set.mem_iUnion.mp hx
  · refine ⟨⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0, (fun t => t.elim0), (fun t => t.elim0),
      (fun t => t.elim0), (fun t => t.elim0), ?_⟩, fun t => t.elim0⟩⟩
    exact fun _ _ _ _ => ⟨fun ⟨t, _⟩ => t.elim0, fun h => (top ⟨h.1, h.2.1⟩).elim⟩

end IntegrationTCVF.Section3

/-!
# The lower pieces of a rectangle

Let `C` be a cover of a part of an object of `μΓRV[k]` and let pair cuts at a height `h` be given
for the rectangles of `C` against a family of normal rectangles. A rectangle of `C` of height
`h` is cut into its matched subrectangles (the first paper's `leftCut`) and finitely many
remainders (the first paper's `rectangle_remainder_grid`); every remainder is the image of a
weighted rectangle of height less than `h` under an explicit monomial map (`remChart`), with the
same tensor (`remainder_tens`). A rectangle of height less than `h` is its own lower piece. In
both cases the lower pieces cover the unmatched points of the rectangle, and the tensor of the
rectangle is the sum of the tensors of the matched subrectangles and of the lower pieces
(`lower_pieces_exist`).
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

/-! ### Restricting a chart to a subrectangle -/

section Restrict

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance lpAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance lpSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  {k : ℕ} {X : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}

omit [LinearOrder F] in
theorem WRect.mem_sub_points {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    {q : Subrectangle R.rect} {p : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O} :
    p ∈ (R.sub interpret q).rect.points ↔ p ∈ q.points := by
  unfold WRect.sub NormalRectangle.points Subrectangle.points
  exact Iff.rfl

include pull in
/-- **The restriction of a chart to a weighted subrectangle.** -/
def WChart.restrict {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    (g : WChart R X) (q : Subrectangle R.rect) : WChart (R.sub interpret q) X where
  toFun p := g.toFun ⟨p.val, q.points_sub ((WRect.mem_sub_points interpret).mp p.property)⟩
  injective p p' h := Subtype.ext (by have e := congrArg Subtype.val (g.injective h); exact e)
  graph := by
    have h := isRVSet_inter g.graph (isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin R.rect.m ⊕ Fin R.rect.r → (Fin R.rect.m ⊕ Fin R.rect.r) ⊕ Fin X.arity)
      (q.definable_points pull))
    refine (congrArg (isRVSet M₀ S) (Set.ext fun w => ?_)).mpr h
    constructor
    · rintro ⟨p, hp, hq⟩
      refine ⟨⟨⟨p.val, q.points_sub ((WRect.mem_sub_points interpret).mp p.property)⟩, hp, hq⟩, ?_⟩
      change w ∘ Sum.inl ∈ q.points
      rw [← hp]
      exact (WRect.mem_sub_points interpret).mp p.property
    · rintro ⟨⟨p, hp, hq⟩, hw⟩
      have hw' : p.val ∈ (R.sub interpret q).rect.points := by
        rw [WRect.mem_sub_points, hp]
        exact hw
      exact ⟨⟨p.val, hw'⟩, hp, hq⟩
  c := g.c
  c_ne := g.c_ne
  M := g.M
  det_ne := g.det_ne
  label p := g.label ⟨p.val, q.points_sub ((WRect.mem_sub_points interpret).mp p.property)⟩
  form p := by
    have e := g.form ⟨p.val, q.points_sub ((WRect.mem_sub_points interpret).mp p.property)⟩
    exact e

theorem WChart.restrict_image {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    (g : WChart R X) (q : Subrectangle R.rect) :
    (g.restrict interpret pull q).image =
      (fun p => (g.toFun p).val) '' {p | p.val ∈ q.points} := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p.val, q.points_sub ((WRect.mem_sub_points interpret).mp p.property)⟩,
      (WRect.mem_sub_points interpret).mp p.property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p.val, (WRect.mem_sub_points interpret).mpr hp⟩, rfl⟩

variable [IsStrictOrderedRing F]
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

theorem WChart.comp_image_of_surjective
    {R₁ R₂ : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    (g : WChart R₂ X) (h : RChart R₁ R₂) (hsurj : Function.Surjective h.toFun) :
    (g.comp powers h).image = g.image :=
  hsurj.range_comp fun q => (g.toFun q).val

end Restrict

/-! ### Points of normal rectangles and their labels -/

section Labels

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JG : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  {P : F → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)}

local instance lbAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

/-- Every point of a normal rectangle has unit and value labels. -/
theorem NormalRectangle.exists_labels {k : ℕ}
    {c : NormalRectangle (JG := JG) (G := G) O v hO.out P S k} {y : Fin c.m ⊕ Fin c.r → RV0 O}
    (hy : y ∈ c.points) : ∃ u ∈ c.units, ∃ z : Fin c.r → Additive (PositiveRV O),
      v ∘ z ∈ c.values ∧ y = Sum.elim (unitTuple O v (Equiv.refl _) u) (codeTuple O z) := by
  obtain ⟨⟨u, hu, eu⟩, ⟨z, hz, ez⟩⟩ := hy
  exact ⟨u, hu, z, hz, funext (Sum.rec (fun a => (congrFun eu a).symm)
    (fun b => (congrFun ez b).symm))⟩

end Labels

/-! ### Lower pieces -/

section Lower

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance lwAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance lwSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  {Tg : Type*} [Semiring Tg]
  (res : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+* Tg)
  (val : (muGamma (J := JS) A F).Semiring →+* Tg)
  (avoid : RealizesAffineAvoidance G
    (fun _ D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D))
  (lang : ValueLanguage (J := JG) G)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
  (balPt : ∀ l, res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls (unitsObj hv hs l)) =
    val ((muGamma (J := JS) A F).cls (onesObj hmul l)))
  {k : ℕ} {X : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}
  {X' : Set (Fin X.arity → RV0 O)}
  (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
  {H : Type} [Fintype H] (d : H → NormalRectangle (JG := JG) (G := G) O v hO.out P S k)
  (f : (rvFamily C.family pull).Points ≃ (rvFamily d pull).Points) {height : ℕ}
  (cuts : ∀ i j, PairCut (C := PUnit.{1}) (R := PUnit.{1}) (W := PUnit.{1}) C.family pull hv s hs
    d f (toPUnit _) (toPUnit _) i j height)

/-- The matched subrectangles of a rectangle of a cover. -/
abbrev matchedCut (i : Fin C.n) :=
  leftCut C.family pull hv s hs d f (toPUnit _) (toPUnit _) cuts i

/-- The matched points of a rectangle of a cover. -/
@[expose]
def matchedPts (i : Fin C.n) : Set (Fin (C.family i).m ⊕ Fin (C.family i).r → RV0 O) :=
  {y | ∃ t, y ∈ (matchedCut hv hs pull C d f cuts i t).points}

variable (s) in
/-- **The lower pieces of a rectangle `i` of a cover**: weighted rectangles of height less than
the height of the cut, with charts covering the unmatched points of the rectangle, such that the
tensor of the rectangle is the sum of the tensors of its matched subrectangles and of its lower
pieces. -/
structure LowerPieces (i : Fin C.n) where
  /-- The number of lower pieces. -/
  l : ℕ
  rect : Fin l → WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k
  chart : ∀ t, WChart (rect t) X
  low : ∀ t, (rect t).rect.r < height
  disjoint : Pairwise fun t t' => Disjoint (chart t).image (chart t').image
  image : ⋃ t, (chart t).image =
    (fun p => ((C.chart i).toFun p).val) '' {p | p.val ∉ matchedPts hv hs pull C d f cuts i}
  tens : (C.rect i).tens interpret hv hs res val =
    (∑ t, ((C.rect i).sub interpret (matchedCut hv hs pull C d f cuts i t)).tens interpret hv hs
      res val) + ∑ t, (rect t).tens interpret hv hs res val

include laws sat in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- A weighted subrectangle without labels has the tensor `0`. -/
theorem WRect.tens_sub_eq_zero (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (q : Subrectangle R.rect) (h : q.labels = ∅) :
    (R.sub interpret q).tens interpret hv hs res val = 0 := by
  rw [(R.sub interpret q).tens_eq_sum_sub interpret hv hs laws sat res val
    (Fin.elim0 : Fin 0 → Subrectangle (R.sub interpret q).rect) (fun a => a.elim0)
    (by rw [iUnion_of_empty]; exact h.symm)]
  simp

include laws sat in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- `WRect.tens_eq_sum_sub` for a partition indexed by any finite type. -/
theorem WRect.tens_eq_sum_sub' (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    {ι : Type*} [Fintype ι] (p : ι → Subrectangle R.rect)
    (hdisj : Pairwise fun a b => Disjoint (p a).labels (p b).labels)
    (hcover : ⋃ a, (p a).labels = R.rect.units ×ˢ R.rect.values) :
    R.tens interpret hv hs res val = ∑ a, (R.sub interpret (p a)).tens interpret hv hs res val := by
  classical
  let e := Fintype.equivFin ι
  have h := R.tens_eq_sum_sub interpret hv hs laws sat res val (p ∘ e.symm)
    (fun a b hab => hdisj (fun h => hab (e.symm.injective h)))
    (by rw [← hcover]; exact (e.symm.surjective.iUnion_comp (fun a => (p a).labels)))
  rw [h]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

variable (graph : ∀ i j, isRVSet (canonicalStructure (L := J) O hO.out P) S
    (RVFamily.graphPiece _ _ f i j))
  (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (base : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).1 ∈ G)
  (qe : ∀ {N : Type} [Finite N] (φ : SortedFormula J F (FullRVVariables S N)),
    ∃ q : SortedFormula J F (FullRVVariables S N), q.IsQF ∧ ∀ x,
      q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
/-- Below the height of the cut, a rectangle has no matched labels. -/
theorem matchedCut_labels_empty (i : Fin C.n) (top : (C.family i).r ≠ height) (t) :
    (matchedCut hv hs pull C d f cuts i t).labels = ∅ := by
  obtain ⟨j, t'⟩ := t
  apply eq_empty_of_forall_notMem
  rintro ⟨u, x⟩ hux
  have hu : u ∈ (C.family i).units := ((cuts i j).left t').unitsSub hux.1
  have hx : x ∈ (C.family i).values := ((cuts i j).left t').valuesSub hux.2
  obtain ⟨w, b, hm⟩ := ((cuts i j).dom t' ⟨u, hu⟩ ⟨x, hx⟩).mp hux
  exact top (((cuts i j).full ⟨u, hu⟩ ⟨x, hx⟩ w b).mp ⟨t', hm⟩).1

include interpret hmul laws sat avoid lang powers reps balPt graph g agrees units clamp base qe in
/-- **Every rectangle of a cover has lower pieces** at a height bounding the heights of both
families. -/
theorem lower_pieces_exist (bound : ∀ i, (C.family i).r ≤ height) (other : ∀ j, (d j).r ≤ height)
    (i : Fin C.n) : Nonempty (LowerPieces interpret res val hv s hs pull C d f cuts i) := by
  classical
  by_cases top : (C.family i).r = height
  · let c := C.family i
    let a := matchedCut hv hs pull C d f cuts i
    have dj := leftCut_disjoint C.family pull hv s hs d f (toPUnit _) (toPUnit _) cuts i
    have indep : ∀ a' : (fiberFamily C.family).Label, a'.1.1 = i →
        LinearIndependent F (G.mkQ ∘ a'.2.val) → ∃ b : (fiberFamily d).Label,
          (d b.1.1).r = height ∧ keyMatch C.family pull hv s hs d f a' b := by
      intro a' tag ind
      have ha : (C.family a'.1.1).r = height := tag ▸ top
      obtain ⟨b, hb, h⟩ := independent_label_match C.family pull hv s hs d f graph g agrees units
        clamp powers base qe a' ind (fun j => ha.symm ▸ other j)
      exact ⟨b, hb.trans ha, h⟩
    have covered : c.r = height → ∀ u ∈ c.units, ∀ x ∈ c.values,
        LinearIndependent F (G.mkQ ∘ x) → ∃ t, u ∈ (a t).units ∧ x ∈ (a t).values := by
      intro htop u hu x hx hi
      obtain ⟨t, ht⟩ := leftCut_coverage C.family pull hv s hs d f (toPUnit _) (toPUnit _) cuts i htop
        indep u hu x hx hi
      exact ⟨t, ht.1, ht.2⟩
    obtain ⟨l, p, Rs, prop, distinct, rem⟩ := rectangle_remainder_grid
      (P := fun U => isRVSet M₀ S (unitSet O v (Equiv.refl _) U)) lang avoid c.units c.values
      c.valuesDef (fun t => (a t).units) (fun t => (a t).values) (fun t => (a t).valuesDef)
      (residue_remainder_definable c a) height (bound i) covered
    have contains (t : Fin l) : Rs t ×ˢ (p t).support ⊆ c.units ×ˢ c.values :=
      fun z hz => ((congrArg (z ∈ ·) rem).mpr (Set.mem_iUnion.mpr ⟨t, hz⟩)).1
    have nz (t : Fin l) : (p t).support.Nonempty := by
      obtain ⟨x, h, _⟩ := (p t).independent
      exact ⟨_, x, h, rfl⟩
    let rest (t : Fin l) : Subrectangle c := ⟨Rs t, (p t).support, (prop t).1,
      support_definable lang _,
      fun u h => (@contains t (u, (nz t).choose) ⟨h, (nz t).choose_spec⟩).1,
      fun x h => (@contains t ((prop t).2.1.choose, x) ⟨(prop t).2.1.choose_spec, h⟩).2⟩
    let Rt (t : Fin l) := (C.rect i).sub interpret (rest t)
    have hrank (t : Fin l) : (p t).rank < (Rt t).rect.r := by
      have h1 := (prop t).2.2
      have h2 : c.r = height := top
      change (p t).rank < c.r
      omega
    let N (t : Fin l) := remWRect (Rt t) (p t) hv interpret hmul lang rfl
    let ch (t : Fin l) : WChart (N t) X :=
      ((C.chart i).restrict interpret pull (rest t)).comp powers
        (remChart (Rt t) (p t) hv hs interpret hmul lang powers reps pull rfl)
    have himage (t : Fin l) : (ch t).image =
        (fun p' => ((C.chart i).toFun p').val) '' {p' | p'.val ∈ (rest t).points} := by
      rw [WChart.comp_image_of_surjective powers _ _ (remChart_surjective (Rt t) (p t) hv hs
        interpret hmul lang powers reps pull rfl), WChart.restrict_image]
    -- labels of the points of the rectangle
    have hlab (p' : (C.rect i).rect.points) : ∃ u z, p'.val =
        Sum.elim (unitTuple O v (Equiv.refl _) u) (codeTuple O z) ∧ u ∈ c.units ∧ v ∘ z ∈ c.values := by
      obtain ⟨u, hu, z, hz, e⟩ := NormalRectangle.exists_labels p'.property
      exact ⟨u, z, e, hu, hz⟩
    have bdj : Pairwise (fun t t' => Disjoint (rest t).labels (rest t').labels) :=
      fun t t' ne => Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp (distinct ne) h.2 h'.2
    have cross (s' t) : Disjoint (a s').labels (rest t).labels := by
      apply Set.disjoint_left.mpr
      intro x h h'
      exact ((congrArg (x ∈ ·) rem).mpr (Set.mem_iUnion.mpr ⟨t, h'⟩)).2 (Set.mem_iUnion.mpr ⟨s', h⟩)
    refine ⟨⟨l, N, ch, fun t => (prop t).2.2, ?_, ?_, ?_⟩⟩
    · intro t t' ne
      rw [himage, himage]
      apply Set.disjoint_left.mpr
      rintro _ ⟨p1, h1, rfl⟩ ⟨p2, h2, e⟩
      have e' : p2 = p1 := (C.chart i).injective (Subtype.ext e)
      subst e'
      change p2.val ∈ (rest t).points at h1
      change p2.val ∈ (rest t').points at h2
      obtain ⟨u, z, hp, -, -⟩ := hlab p2
      rw [hp] at h1 h2
      exact Set.disjoint_left.mp (bdj ne) ((Subrectangle.mem_points _).mp h1)
        ((Subrectangle.mem_points _).mp h2)
    · simp_rw [himage, ← Set.image_iUnion]
      congr 1
      ext p'
      obtain ⟨u, z, hp, hu, hz⟩ := hlab p'
      have hrest (t : Fin l) : p'.val ∈ (rest t).points ↔ (u, v ∘ z) ∈ (rest t).labels := by
        rw [hp]
        exact Subrectangle.mem_points _
      have hmatch : p'.val ∈ matchedPts hv hs pull C d f cuts i ↔
          ∃ t', (u, v ∘ z) ∈ (a t').labels := by
        unfold matchedPts
        rw [hp]
        exact exists_congr fun t' => Subrectangle.mem_points _
      rw [mem_iUnion]
      change (∃ t, p'.val ∈ (rest t).points) ↔ p'.val ∉ matchedPts hv hs pull C d f cuts i
      rw [hmatch]
      constructor
      · rintro ⟨t, ht⟩ ⟨t', h⟩
        exact Set.disjoint_left.mp (cross t' t) h ((hrest t).mp ht)
      · intro h
        have hmem := (Set.ext_iff.mp rem (u, v ∘ z)).mp ⟨⟨hu, hz⟩, fun hm => h (by
          obtain ⟨t', ht'⟩ := mem_iUnion.mp hm
          exact ⟨t', ht'⟩)⟩
        obtain ⟨t, ht⟩ := mem_iUnion.mp hmem
        exact ⟨t, (hrest t).mpr ht⟩
    · have hz := WRect.tens_eq_sum_sub' interpret laws sat res val hv hs (C.rect i)
        (Sum.elim a rest) (by
          rintro (s₁ | s₁) (s₂ | s₂) ne
          · exact dj (fun eq => ne (congrArg Sum.inl eq))
          · exact cross s₁ s₂
          · exact (cross s₂ s₁).symm
          · exact bdj (fun eq => ne (congrArg Sum.inr eq))) (by
          rw [Set.iUnion_sum]
          change (⋃ t, (a t).labels) ∪ (⋃ t, (rest t).labels) = _
          rw [show (⋃ t, (rest t).labels) = _ from rem.symm]
          exact Set.union_sdiff_cancel (Set.iUnion_subset fun t x h =>
            ⟨(a t).unitsSub h.1, (a t).valuesSub h.2⟩))
      rw [hz, Fintype.sum_sum_type]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => ?_)
      exact remainder_tens hv hs (Rt t) (p t) interpret hmul lang laws sat avoid rfl (hrank t)
        res val balPt
  · refine ⟨⟨1, fun _ => C.rect i, fun _ => C.chart i, fun _ => lt_of_le_of_ne (bound i) top,
      fun t t' h => (h (Subsingleton.elim t t')).elim, ?_, ?_⟩⟩
    · have hm : matchedPts hv hs pull C d f cuts i = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro y ⟨t, ⟨u, hu, -⟩, ⟨z, hz, -⟩⟩
        have hl := matchedCut_labels_empty hv hs pull C d f cuts i top t
        exact (Set.eq_empty_iff_forall_notMem.mp hl) (u, v ∘ z) ⟨hu, hz⟩
      rw [hm, iUnion_const]
      ext y
      constructor
      · rintro ⟨p', rfl⟩
        exact ⟨p', notMem_empty _, rfl⟩
      · rintro ⟨p', -, rfl⟩
        exact ⟨p', rfl⟩
    · rw [Finset.sum_eq_zero fun t _ => WRect.tens_sub_eq_zero interpret laws sat res val hv hs
        (C.rect i) _ (matchedCut_labels_empty hv hs pull C d f cuts i top t), zero_add,
        Fin.sum_univ_one]

end Lower

end IntegrationTCVF.Section3
