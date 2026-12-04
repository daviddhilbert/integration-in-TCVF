module

public import TCVFSection3.MeasurePreserving
public import TCVFSection3.GenericVFRegularity
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Remark 3.5 · The quotients of `μVF[k]` and `μΓVF[k]` are groupoids

Under the inputs `MuVFInputs S` (those of the finite union law of `VF`-dimension, and the generic
regularity of essential bijections `VFRegularity`):

* `μVF[k]` is a category (`MuVFObject.instCategory`): the identities, composites and the category
  laws are those of the essential bijections (module `EssentialBijections`), and identities and
  composites preserve the volume forms (`EssentialBijection.Preserves.refl`,
  `EssentialBijection.Preserves.comp`, from the Jacobians of module `MeasurePreserving`);
* the congruence of Remark 3.5 is a congruence of this category in Mathlib's sense
  (`muVFRel`, `MuVFObject.instCongruence`), so the quotient category `μVF[k]/∼` is Mathlib's
  `CategoryTheory.Quotient muVFRel`, whose morphisms are the classes `[F]`, with `[F] = [G]` exactly
  when `F ∼ G` (`MuVFObject.quotient_map_eq_iff`);
* every morphism of the quotient is an isomorphism, with inverse the class of the inverse
  essential bijection (`EssentialBijection.Preserves.symm`), so the quotient is a groupoid
  (`MuVFObject.isGroupoid`); two objects are isomorphic in the quotient exactly when they are
  isomorphic in the sense of Definition 3.4 (`MuVFObject.isIsomorphic_quotient_iff`).

The same holds for `μΓVF[k]` (`MuGammaVFObject.instCategory`, `muGammaVFRel`,
`MuGammaVFObject.isGroupoid`, `MuGammaVFObject.isIsomorphic_quotient_iff`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open CategoryTheory

section General

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The inputs of Remark 3.5: those of the finite union law of `VF`-dimension, and the generic
regularity of essential bijections. -/
structure MuVFInputs (S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)) : Prop
    extends VFDimensionInputs S where
  reg : VFRegularity S

variable {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)} {k : ℕ}

/-! ### `μVF[k]` -/

section MuVF

theorem MuVFObject.Hom.ext' {A B : MuVFObject M₀ S k} {F G : A.Hom B}
    (h : F.toEssential = G.toEssential) : F = G := by
  cases F
  cases G
  cases h
  rfl

theorem MuVFObject.Hom.preserves {A B : MuVFObject M₀ S k} (F : A.Hom B) :
    F.toEssential.Preserves (W := RV0 O) (rv O) A.form B.form :=
  F.generic

/-- The identity morphism of `μVF[k]`. -/
@[expose]
def MuVFObject.Hom.refl (I : MuVFInputs S) (A : MuVFObject M₀ S k) : A.Hom A :=
  ⟨EssentialBijection.refl A.definable,
    EssentialBijection.Preserves.refl (W := RV0 O) (rv O) (rv O).map_one I.reg A.definable A.form⟩

/-- The composite `F ≫ G` of morphisms of `μVF[k]`. -/
@[expose]
def MuVFObject.Hom.comp (I : MuVFInputs S) {A B C : MuVFObject M₀ S k} (F : A.Hom B)
    (G : B.Hom C) : A.Hom C :=
  ⟨F.toEssential.comp I.toVFDimensionInputs A.definable B.definable C.definable G.toEssential,
    EssentialBijection.Preserves.comp (W := RV0 O) (rv O) (rv O).map_mul I.toVFDimensionInputs I.reg A.definable
      B.definable C.definable F.preserves G.preserves⟩

/-- The inverse of a morphism of `μVF[k]`. -/
@[expose]
def MuVFObject.Hom.symm (I : MuVFInputs S) {A B : MuVFObject M₀ S k} (F : A.Hom B) : B.Hom A :=
  ⟨F.toEssential.symm, EssentialBijection.Preserves.symm (W := RV0 O) (rv O)
    (map_inv₀ _) (fun _ h => (map_ne_zero _).mpr h) I.toVFDimensionInputs I.reg F.preserves⟩

variable [hI : Fact (MuVFInputs S)]

/-- **`μVF[k]` is a category** (Definition 3.4), with the essential bijections that preserve the
volume forms as morphisms. -/
instance MuVFObject.instCategory : Category (MuVFObject M₀ S k) where
  Hom A B := A.Hom B
  id A := MuVFObject.Hom.refl hI.out A
  comp F G := F.comp hI.out G
  id_comp {X Y} _ := MuVFObject.Hom.ext' (EssentialBijection.refl_comp hI.out.toVFDimensionInputs X.definable Y.definable _)
  comp_id {X Y} _ := MuVFObject.Hom.ext' (EssentialBijection.comp_refl hI.out.toVFDimensionInputs X.definable Y.definable _)
  assoc {W X Y Z} _ _ _ := MuVFObject.Hom.ext' (EssentialBijection.comp_assoc hI.out.toVFDimensionInputs W.definable X.definable
    Y.definable Z.definable _ _ _)

/-- The congruence of Remark 3.5 on `μVF[k]`: agreement outside a definable set of `VF`-dimension
less than `k`. -/
@[expose]
def muVFRel : HomRel (MuVFObject M₀ S k) :=
  fun _ _ F G => EssentialBijection.Congruent F.toEssential G.toEssential

/-- **Remark 3.5: `∼` is a congruence of `μVF[k]`.** -/
instance MuVFObject.instCongruence : Congruence (muVFRel (S := S) (k := k)) where
  equivalence := (EssentialBijection.congruent_equivalence hI.out.toVFDimensionInputs.recovery
    hI.out.toVFDimensionInputs.rank hI.out.toVFDimensionInputs.sat _ _).comap _
  comp_left {X Y Z} F _ _ h := EssentialBijection.Congruent.comp_left hI.out.toVFDimensionInputs
    X.definable Y.definable Z.definable F.toEssential h
  comp_right {X Y Z} _ _ G h := EssentialBijection.Congruent.comp_right hI.out.toVFDimensionInputs
    X.definable Y.definable Z.definable G.toEssential h

/-- The classes of two morphisms in `μVF[k]/∼` agree exactly when the morphisms are congruent. -/
theorem MuVFObject.quotient_map_eq_iff {A B : MuVFObject M₀ S k} (F G : A ⟶ B) :
    (CategoryTheory.Quotient.functor muVFRel).map F =
        (CategoryTheory.Quotient.functor muVFRel).map G ↔
      EssentialBijection.Congruent F.toEssential G.toEssential :=
  CategoryTheory.Quotient.functor_map_eq_iff _ F G

/-- **Remark 3.5: `μVF[k]/∼` is a groupoid**: the class of a morphism `F` has the class of the
inverse essential bijection as inverse. -/
instance MuVFObject.isGroupoid : IsGroupoid (CategoryTheory.Quotient (muVFRel (S := S) (k := k))) where
  all_isIso := CategoryTheory.Quotient.induction _ fun {A B} F =>
    ⟨⟨(CategoryTheory.Quotient.functor _).map (F.symm hI.out),
      by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact CategoryTheory.Quotient.sound _ (EssentialBijection.comp_symm
          hI.out.toVFDimensionInputs A.definable B.definable F.toEssential),
      by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact CategoryTheory.Quotient.sound _ (EssentialBijection.symm_comp
          hI.out.toVFDimensionInputs A.definable B.definable F.toEssential)⟩⟩

/-- Two objects are isomorphic in `μVF[k]/∼` exactly when they are isomorphic in `μVF[k]`. -/
theorem MuVFObject.isIsomorphic_quotient_iff (A B : MuVFObject M₀ S k) :
    IsIsomorphic (C := CategoryTheory.Quotient (muVFRel (S := S) (k := k))) ⟨A⟩ ⟨B⟩ ↔
      A.Isomorphic B := by
  let _ := Groupoid.ofIsGroupoid (C := CategoryTheory.Quotient (muVFRel (S := S) (k := k)))
  rw [Groupoid.isIsomorphic_iff_nonempty_hom]
  exact ⟨fun ⟨f⟩ => ⟨(CategoryTheory.Quotient.functor _).preimage f⟩,
    fun ⟨f⟩ => ⟨(CategoryTheory.Quotient.functor _).map f⟩⟩

end MuVF

/-! ### `μΓVF[k]` -/

section MuGammaVF

theorem MuGammaVFObject.Hom.ext' {A B : MuGammaVFObject M₀ S k} {F G : A.Hom B}
    (h : F.toEssential = G.toEssential) : F = G := by
  cases F
  cases G
  cases h
  rfl

theorem MuGammaVFObject.Hom.preserves {A B : MuGammaVFObject M₀ S k} (F : A.Hom B) :
    F.toEssential.Preserves (W := WithZero (SignedValueGroup O)) (signedValuation O hO.out)
      (fun x => (A.form x : WithZero _)) (fun y => (B.form y : WithZero _)) :=
  F.generic

/-- The identity morphism of `μΓVF[k]`. -/
@[expose]
def MuGammaVFObject.Hom.refl (I : MuVFInputs S) (A : MuGammaVFObject M₀ S k) : A.Hom A :=
  ⟨EssentialBijection.refl A.definable, EssentialBijection.Preserves.refl
    (W := WithZero (SignedValueGroup O)) (signedValuation O hO.out) (signedValuation O hO.out).map_one I.reg A.definable
    fun x => (A.form x : WithZero (SignedValueGroup O))⟩

/-- The composite `F ≫ G` of morphisms of `μΓVF[k]`. -/
@[expose]
def MuGammaVFObject.Hom.comp (I : MuVFInputs S) {A B C : MuGammaVFObject M₀ S k} (F : A.Hom B)
    (G : B.Hom C) : A.Hom C :=
  ⟨F.toEssential.comp I.toVFDimensionInputs A.definable B.definable C.definable G.toEssential,
    EssentialBijection.Preserves.comp (W := WithZero (SignedValueGroup O)) (signedValuation O hO.out)
      (signedValuation O hO.out).map_mul I.toVFDimensionInputs I.reg A.definable B.definable C.definable F.preserves G.preserves⟩

/-- The inverse of a morphism of `μΓVF[k]`. -/
@[expose]
def MuGammaVFObject.Hom.symm (I : MuVFInputs S) {A B : MuGammaVFObject M₀ S k} (F : A.Hom B) :
    B.Hom A :=
  ⟨F.toEssential.symm, EssentialBijection.Preserves.symm (W := WithZero (SignedValueGroup O))
    (signedValuation O hO.out) (map_inv₀ _) (fun _ h => (map_ne_zero _).mpr h) I.toVFDimensionInputs
    I.reg F.preserves⟩

variable [hI : Fact (MuVFInputs S)]

/-- **`μΓVF[k]` is a category** (Definition 3.4). -/
instance MuGammaVFObject.instCategory : Category (MuGammaVFObject M₀ S k) where
  Hom A B := A.Hom B
  id A := MuGammaVFObject.Hom.refl hI.out A
  comp F G := F.comp hI.out G
  id_comp {X Y} _ := MuGammaVFObject.Hom.ext' (EssentialBijection.refl_comp hI.out.toVFDimensionInputs X.definable Y.definable _)
  comp_id {X Y} _ := MuGammaVFObject.Hom.ext' (EssentialBijection.comp_refl hI.out.toVFDimensionInputs X.definable Y.definable _)
  assoc {W X Y Z} _ _ _ := MuGammaVFObject.Hom.ext' (EssentialBijection.comp_assoc hI.out.toVFDimensionInputs W.definable X.definable
    Y.definable Z.definable _ _ _)

/-- The congruence of Remark 3.5 on `μΓVF[k]`. -/
@[expose]
def muGammaVFRel : HomRel (MuGammaVFObject M₀ S k) :=
  fun _ _ F G => EssentialBijection.Congruent F.toEssential G.toEssential

/-- **Remark 3.5: `∼` is a congruence of `μΓVF[k]`.** -/
instance MuGammaVFObject.instCongruence : Congruence (muGammaVFRel (S := S) (k := k)) where
  equivalence := (EssentialBijection.congruent_equivalence hI.out.toVFDimensionInputs.recovery
    hI.out.toVFDimensionInputs.rank hI.out.toVFDimensionInputs.sat _ _).comap _
  comp_left {X Y Z} F _ _ h := EssentialBijection.Congruent.comp_left hI.out.toVFDimensionInputs
    X.definable Y.definable Z.definable F.toEssential h
  comp_right {X Y Z} _ _ G h := EssentialBijection.Congruent.comp_right hI.out.toVFDimensionInputs
    X.definable Y.definable Z.definable G.toEssential h

/-- The classes of two morphisms in `μΓVF[k]/∼` agree exactly when the morphisms are congruent. -/
theorem MuGammaVFObject.quotient_map_eq_iff {A B : MuGammaVFObject M₀ S k} (F G : A ⟶ B) :
    (CategoryTheory.Quotient.functor muGammaVFRel).map F =
        (CategoryTheory.Quotient.functor muGammaVFRel).map G ↔
      EssentialBijection.Congruent F.toEssential G.toEssential :=
  CategoryTheory.Quotient.functor_map_eq_iff _ F G

/-- **Remark 3.5: `μΓVF[k]/∼` is a groupoid.** -/
instance MuGammaVFObject.isGroupoid :
    IsGroupoid (CategoryTheory.Quotient (muGammaVFRel (S := S) (k := k))) where
  all_isIso := CategoryTheory.Quotient.induction _ fun {A B} F =>
    ⟨⟨(CategoryTheory.Quotient.functor _).map (F.symm hI.out),
      by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact CategoryTheory.Quotient.sound _ (EssentialBijection.comp_symm
          hI.out.toVFDimensionInputs A.definable B.definable F.toEssential),
      by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact CategoryTheory.Quotient.sound _ (EssentialBijection.symm_comp
          hI.out.toVFDimensionInputs A.definable B.definable F.toEssential)⟩⟩

/-- Two objects are isomorphic in `μΓVF[k]/∼` exactly when they are isomorphic in `μΓVF[k]`. -/
theorem MuGammaVFObject.isIsomorphic_quotient_iff (A B : MuGammaVFObject M₀ S k) :
    IsIsomorphic (C := CategoryTheory.Quotient (muGammaVFRel (S := S) (k := k))) ⟨A⟩ ⟨B⟩ ↔
      A.Isomorphic B := by
  let _ := Groupoid.ofIsGroupoid (C := CategoryTheory.Quotient (muGammaVFRel (S := S) (k := k)))
  rw [Groupoid.isIsomorphic_iff_nonempty_hom]
  exact ⟨fun ⟨f⟩ => ⟨(CategoryTheory.Quotient.functor _).preimage f⟩,
    fun ⟨f⟩ => ⟨(CategoryTheory.Quotient.functor _).map f⟩⟩

end MuGammaVF

end General

/-! ### From the inputs of the first paper -/

section Inputs

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

/-- The inputs of Remark 3.5 follow from those of the finite union law of `VF`-dimension, the
ordered field terms of the language and the generic smoothness of definable maps of `VF`
(`vfRegularity`), which holds in the first paper's canonical models
(`CanonicalQEModel.vfGenericSmoothness`). -/
theorem MuVFInputs.of_smoothness (I : VFDimensionInputs S) {F : OrderedFieldTerms J}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (smooth : VFGenericSmoothness O (canonicalStructure (L := J) O hO.out P)) : MuVFInputs S :=
  ⟨I, vfRegularity I hF smooth⟩

/-- **Remark 3.5.** Under the inputs of the finite union law of `VF`-dimension, the ordered field
terms of the language and the generic smoothness of definable maps of `VF`, the quotients
`μVF[k]/∼` and `μΓVF[k]/∼` of the categories of Definition 3.4 by the congruence are groupoids,
and two morphisms have the same class exactly when they are congruent. -/
theorem remark_3_5 (I : VFDimensionInputs S) {F : OrderedFieldTerms J}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (smooth : VFGenericSmoothness O (canonicalStructure (L := J) O hO.out P)) (k : ℕ) :
    letI : Fact (MuVFInputs S) := ⟨MuVFInputs.of_smoothness I hF smooth⟩
    (IsGroupoid (CategoryTheory.Quotient (muVFRel (S := S) (k := k))) ∧
      ∀ {A B : MuVFObject (canonicalStructure (L := J) O hO.out P) S k} (G H : A ⟶ B),
        (CategoryTheory.Quotient.functor muVFRel).map G =
            (CategoryTheory.Quotient.functor muVFRel).map H ↔
          EssentialBijection.Congruent G.toEssential H.toEssential) ∧
    (IsGroupoid (CategoryTheory.Quotient (muGammaVFRel (S := S) (k := k))) ∧
      ∀ {A B : MuGammaVFObject (canonicalStructure (L := J) O hO.out P) S k} (G H : A ⟶ B),
        (CategoryTheory.Quotient.functor muGammaVFRel).map G =
            (CategoryTheory.Quotient.functor muGammaVFRel).map H ↔
          EssentialBijection.Congruent G.toEssential H.toEssential) :=
  letI : Fact (MuVFInputs S) := ⟨MuVFInputs.of_smoothness I hF smooth⟩
  ⟨⟨inferInstance, MuVFObject.quotient_map_eq_iff⟩,
    ⟨inferInstance, MuGammaVFObject.quotient_map_eq_iff⟩⟩

end Inputs

end IntegrationTCVF.Section3
