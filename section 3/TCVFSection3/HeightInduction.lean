module

public import TCVFSection3.LowerPieces
import all Section4.RectanglePairCuts
import all Section4.GlobalRectangleMatches
import all Section4.HomogeneousMatchedPieces
import all Section4.RectangleLabelMatching
import all Section4.RectangleFiberFamilies
import all Section4.Subrectangles
import all Section4.NormalRectangles
import all Section4.RVTaggedEquivalence

/-!
# The height induction

Let `Φ : X → Y` be an isomorphism of `μΓRV[k]`. For covers `C` of a part `X'` of `X` and `D` of
`Φ(X')`, the sums of the tensors of the rectangles of `C` and of `D` are equal
(`cover_sums_eq`). The proof is the first paper's induction on the maximal height of the
rectangles: at the maximal height `h`, weighted pair cuts (`wpair_cut_exists`) match
subrectangles of the two covers with equal tensors; what is not matched is covered by the lower
pieces of the rectangles (`lower_pieces_exist`), of height less than `h`; the isomorphism carries
the matched points of `C` onto the matched points of `D` (the first paper's
`matched_membership_preserved`), so the lower pieces form covers of corresponding parts, to which
the induction hypothesis applies.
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

/-! ### Covers from finite families of charts -/

section Families

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  {k : ℕ} {X : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}

/-- **The cover given by a finite family of charts with disjoint images.** -/
@[expose]
def WCover.ofFamily {ι : Type*} [Fintype ι]
    (rect : ι → WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (chart : ∀ i, WChart (rect i) X)
    (disjoint : Pairwise fun i j => Disjoint (chart i).image (chart j).image) :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X (⋃ i, (chart i).image) where
  n := Fintype.card ι
  rect t := rect ((Fintype.equivFin ι).symm t)
  chart t := chart ((Fintype.equivFin ι).symm t)
  disjoint _ _ h := disjoint fun e => h ((Fintype.equivFin ι).symm.injective e)
  cover := (Fintype.equivFin ι).symm.surjective.iUnion_comp fun i => (chart i).image

end Families

/-! ### The induction -/

section Induction

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance hiAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance hiSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  {Tg : Type*} [Semiring Tg]
  (res : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+* Tg)
  (val : (muGamma (J := JS) A F).Semiring →+* Tg)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  {k : ℕ} {X Y : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}
  {X' : Set (Fin X.arity → RV0 O)} {Y' : Set (Fin Y.arity → RV0 O)}

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
theorem WCover.ofFamily_sum {ι : Type*} [Fintype ι]
    (rect : ι → WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (chart : ∀ i, WChart (rect i) X)
    (disjoint : Pairwise fun i j => Disjoint (chart i).image (chart j).image) :
    ∑ t, ((WCover.ofFamily rect chart disjoint).rect t).tens interpret hv hs res val =
      ∑ i, (rect i).tens interpret hv hs res val :=
  Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ => rfl

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
/-- Membership of a packed point in the matched points, by its labels. -/
theorem matched_pack (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    {H : Type} [Fintype H] (d : H → NormalRectangle (JG := JG) (G := G) O v hO.out P S k)
    (f : (rvFamily C.family pull).Points ≃ (rvFamily d pull).Points) {height : ℕ}
    (cuts : ∀ i j, PairCut (C := PUnit.{1}) (R := PUnit.{1}) (W := PUnit.{1}) C.family pull hv s hs
      d f (toPUnit _) (toPUnit _) i j height)
    (x : (fiberFamily C.family).Lift (T := Additive (PositiveRV O)) v) :
    (pack C.family pull x).2.val ∈ matchedPts hv hs pull C d f cuts (pack C.family pull x).1 ↔
      ∃ t, (x.1.2.val, v ∘ x.2.val) ∈ (leftCut C.family pull hv s hs d f (toPUnit _) (toPUnit _)
        cuts x.1.1 t).labels :=
  exists_congr fun _ => Subrectangle.mem_points _

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
/-- **An isomorphism read in two covers carries the matched points onto the matched points.** -/
theorem matched_coverMap (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y') {height : ℕ}
    (cuts : ∀ i j, PairCut (C := PUnit.{1}) (R := PUnit.{1}) (W := PUnit.{1}) C.family pull hv s hs
      D.family (coverMap Φ hΦ C D) (toPUnit _) (toPUnit _) i j height) (p : C.Points) :
    p.2.val ∈ matchedPts hv hs pull C D.family (coverMap Φ hΦ C D) cuts p.1 ↔
      (coverMap Φ hΦ C D p).2.val ∈ matchedPts hv hs pull D C.family (coverMap Φ hΦ C D).symm
        (flippedCuts C.family pull hv s hs D.family (coverMap Φ hΦ C D) (toPUnit _) (toPUnit _) cuts)
        (coverMap Φ hΦ C D p).1 := by
  let f := coverMap Φ hΦ C D
  let x := (fiberEquiv C.family pull).symm p
  have hx : pack C.family pull x = p := (fiberEquiv C.family pull).apply_symm_apply p
  have hy : pack D.family pull (onFibers C.family pull D.family f x) = f p := by
    change fiberEquiv D.family pull ((fiberEquiv D.family pull).symm
      (f (fiberEquiv C.family pull x))) = f p
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h1 := matched_pack hv hs pull C D.family f cuts x
  have h2 := matched_pack hv hs pull D C.family f.symm
    (flippedCuts C.family pull hv s hs D.family f (toPUnit _) (toPUnit _) cuts)
    (onFibers C.family pull D.family f x)
  rw [hx] at h1
  rw [hy] at h2
  exact h1.trans ((matched_membership_preserved C.family pull hv s hs D.family f (toPUnit _)
    (toPUnit _) cuts x).trans h2.symm)

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
/-- The points covered by the lower pieces of all the rectangles of a cover are the points of the
cover that are not matched. -/
theorem mem_lower_iff (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    {H : Type} [Fintype H] (d : H → NormalRectangle (JG := JG) (G := G) O v hO.out P S k)
    (f : (rvFamily C.family pull).Points ≃ (rvFamily d pull).Points) {height : ℕ}
    (cuts : ∀ i j, PairCut (C := PUnit.{1}) (R := PUnit.{1}) (W := PUnit.{1}) C.family pull hv s hs
      d f (toPUnit _) (toPUnit _) i j height)
    (L : ∀ i, LowerPieces interpret res val hv s hs pull C d f cuts i) (x : X.carrier) :
    x.val ∈ ⋃ a : Σ i, Fin (L i).l, ((L a.1).chart a.2).image ↔
      ∃ p : C.Points, C.point p = x ∧ p.2.val ∉ matchedPts hv hs pull C d f cuts p.1 := by
  constructor
  · intro hx
    obtain ⟨⟨i, t⟩, ht⟩ := mem_iUnion.mp hx
    have h : x.val ∈ ⋃ t, ((L i).chart t).image := mem_iUnion.mpr ⟨t, ht⟩
    rw [(L i).image] at h
    obtain ⟨p, hp, hpx⟩ := h
    exact ⟨⟨i, p⟩, Subtype.ext hpx, hp⟩
  · rintro ⟨⟨i, p⟩, hpx, hp⟩
    have h : x.val ∈ ⋃ t, ((L i).chart t).image := by
      rw [(L i).image]
      exact ⟨p, hp, congrArg Subtype.val hpx⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i, t⟩, ht⟩

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
/-- The images of the lower pieces of a rectangle lie in the image of its chart. -/
theorem lower_image_subset (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    {H : Type} [Fintype H] (d : H → NormalRectangle (JG := JG) (G := G) O v hO.out P S k)
    (f : (rvFamily C.family pull).Points ≃ (rvFamily d pull).Points) {height : ℕ}
    (cuts : ∀ i j, PairCut (C := PUnit.{1}) (R := PUnit.{1}) (W := PUnit.{1}) C.family pull hv s hs
      d f (toPUnit _) (toPUnit _) i j height)
    {i : Fin C.n} (L : LowerPieces interpret res val hv s hs pull C d f cuts i) (t : Fin L.l) :
    (L.chart t).image ⊆ (C.chart i).image := by
  intro y hy
  have h : y ∈ ⋃ t, (L.chart t).image := mem_iUnion.mpr ⟨t, hy⟩
  rw [L.image] at h
  obtain ⟨p, -, rfl⟩ := h
  exact ⟨p, rfl⟩

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] in
/-- The lower pieces of the rectangles of a cover have disjoint images. -/
theorem lower_disjoint (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    {H : Type} [Fintype H] (d : H → NormalRectangle (JG := JG) (G := G) O v hO.out P S k)
    (f : (rvFamily C.family pull).Points ≃ (rvFamily d pull).Points) {height : ℕ}
    (cuts : ∀ i j, PairCut (C := PUnit.{1}) (R := PUnit.{1}) (W := PUnit.{1}) C.family pull hv s hs
      d f (toPUnit _) (toPUnit _) i j height)
    (L : ∀ i, LowerPieces interpret res val hv s hs pull C d f cuts i) :
    Pairwise fun a b : Σ i, Fin (L i).l =>
      Disjoint ((L a.1).chart a.2).image ((L b.1).chart b.2).image := by
  rintro ⟨i, t⟩ ⟨i', t'⟩ ne
  by_cases hi : i = i'
  · subst hi
    have ht : t ≠ t' := fun e => ne (by rw [e])
    exact (L i).disjoint ht
  · exact (C.disjoint hi).mono (lower_image_subset interpret res val hv hs pull C d f cuts (L i) t)
      (lower_image_subset interpret res val hv hs pull C d f cuts (L i') t')

end Induction

section Core

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance coreAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance coreSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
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
  (orient : HasPeterzilStarchenkoOrientation (k := Residue O) J)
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
  {k : ℕ} {X Y : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin orient
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt in
/-- **The height induction**: for an isomorphism `Φ : X → Y` of `μΓRV[k]`, covers of a part of
`X` and of its image by `Φ` have the same sum of tensors. -/
theorem cover_sums_eq (Φ : X.Hom Y) : ∀ (n : ℕ) {X' : Set (Fin X.arity → RV0 O)}
    {Y' : Set (Fin Y.arity → RV0 O)} (_ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y'),
    (∀ i, (C.rect i).rect.r < n) → (∀ j, (D.rect j).rect.r < n) →
    ∑ i, (C.rect i).tens interpret hv hs res val = ∑ j, (D.rect j).tens interpret hv hs res val
  | 0, _, _, _, C, D, hC, hD => by
    have : IsEmpty (Fin C.n) := ⟨fun i => Nat.not_lt_zero _ (hC i)⟩
    have : IsEmpty (Fin D.n) := ⟨fun j => Nat.not_lt_zero _ (hD j)⟩
    simp
  | h + 1, X', Y', hΦ, C, D, hC, hD => by
    classical
    let f := coverMap Φ hΦ C D
    have graph := coverMap_graph pull Φ hΦ C D
    let wc (i : Fin C.n) (j : Fin D.n) := Classical.choice (wpair_cut_exists interpret affine hmul
      laws sat neg hres trace cells smooth Tsec separate witness omin orient res val balNeg avoid hv
      hs pull g agrees units clamp powers base qe pd B prim baseRes rep Φ hΦ C D i j h)
    let cuts (i : Fin C.n) (j : Fin D.n) := (wc i j).cut
    let flip := flippedCuts C.family pull hv s hs D.family f (toPUnit _) (toPUnit _) cuts
    have bound : ∀ i, (C.family i).r ≤ h := fun i => Nat.le_of_lt_succ (hC i)
    have other : ∀ j, (D.family j).r ≤ h := fun j => Nat.le_of_lt_succ (hD j)
    let L (i : Fin C.n) := Classical.choice (lower_pieces_exist (interpret := interpret)
      (hmul := hmul) (laws := laws) (sat := sat) (res := res) (val := val) (avoid := avoid)
      (lang := lang) (hv := hv) (hs := hs) (pull := pull) (powers := powers) (reps := rep)
      (balPt := balPt) C D.family f cuts graph g agrees units clamp base qe bound other i)
    let L' (j : Fin D.n) := Classical.choice (lower_pieces_exist (interpret := interpret)
      (hmul := hmul) (laws := laws) (sat := sat) (res := res) (val := val) (avoid := avoid)
      (lang := lang) (hv := hv) (hs := hs) (pull := pull) (powers := powers) (reps := rep)
      (balPt := balPt) D C.family f.symm flip (RVFamily.inverse_graph (rvFamily C.family pull) (rvFamily D.family pull) f graph) g agrees units
      clamp base qe other bound j)
    have dL := lower_disjoint interpret res val hv hs pull C D.family f cuts L
    have dL' := lower_disjoint interpret res val hv hs pull D C.family f.symm flip L'
    have hΦ'' : ∀ x : X.carrier, x.val ∈ ⋃ a : Σ i, Fin (L i).l, ((L a.1).chart a.2).image ↔
        (Φ.toEquiv x).val ∈ ⋃ b : Σ j, Fin (L' j).l, ((L' b.1).chart b.2).image := by
      intro x
      rw [mem_lower_iff interpret res val hv hs pull C D.family f cuts L,
        mem_lower_iff interpret res val hv hs pull D C.family f.symm flip L']
      constructor
      · rintro ⟨p, hpx, hp⟩
        refine ⟨f p, ?_, ?_⟩
        · rw [← hpx]
          exact ((coverMap_spec Φ hΦ C D p (f p)).mp rfl).symm
        · exact fun hq => hp ((matched_coverMap hv hs pull Φ hΦ C D cuts p).mpr hq)
      · rintro ⟨q, hqx, hq⟩
        have hxX : x.val ∈ X' := (hΦ x).mpr (by rw [← hqx]; exact D.point_mem q)
        obtain ⟨p, hpx⟩ := C.exists_point x hxX
        have hpq : f p = q := (coverMap_spec Φ hΦ C D p q).mpr (by rw [hpx, hqx])
        refine ⟨p, hpx, fun hp => hq ?_⟩
        rw [← hpq]
        exact (matched_coverMap hv hs pull Φ hΦ C D cuts p).mp hp
    have ih := cover_sums_eq Φ h hΦ'' (WCover.ofFamily _ _ dL) (WCover.ofFamily _ _ dL')
      (fun t => (L _).low _) (fun t => (L' _).low _)
    rw [WCover.ofFamily_sum, WCover.ofFamily_sum, Fintype.sum_sigma, Fintype.sum_sigma] at ih
    rw [Finset.sum_congr rfl fun i _ => (L i).tens, Finset.sum_congr rfl fun j _ => (L' j).tens,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ih
    simp only [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun t _ => (wc i j).weights t

end Core

end IntegrationTCVF.Section3
