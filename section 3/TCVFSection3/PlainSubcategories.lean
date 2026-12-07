module

public import TCVFSection3.DegreeZeroCategories
public import TCVFSection3.DoublyBoundedRV

/-!
# Definitions 3.8 and 3.26 · The groupoids `RES[k]` and `RV^db[k]`

`RES[k]` (Definition 3.8) is the full subcategory of the groupoid `RV[k]` (`RVCat`) of the objects
whose set has finitely many signed values (`RVObject.IsResidue`), and `RV^db[k]` (Definition 3.26)
the full subcategory of the doubly bounded objects (`RVObject.IsDoublyBounded`). Both are
groupoids with the morphisms of `RV[k]` (`RESCat`, `RVdbCat`), and two objects are isomorphic in
them exactly when they are in the sense of the first paper (`RESCat.nonempty_iso_iff`,
`RVdbCat.nonempty_iso_iff`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set CategoryTheory

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
variable {L : Language} {E : Type*} (M : SortedStructure L E (CanonicalSort O))
  (S : SortedSubstructure M)

/-- The objects of `RES[k]` among those of `RV[k]`: finitely many signed values. -/
def RVCat.residue (k : ℕ) : ObjectProperty (RVCat M S k) :=
  fun U => U.obj.IsResidue M S (signedLabel O hO.out)

/-- **Definition 3.8**, the category `RES[k]`: the full subcategory of `RV[k]` of the objects
whose set has finitely many signed values. -/
abbrev RESCat (k : ℕ) := (RVCat.residue M S k).FullSubcategory

/-- **`RES[k]` is a groupoid**, as a full subcategory of the groupoid `RV[k]`. -/
instance RESCat.instGroupoid {k : ℕ} : Groupoid (RESCat M S k) :=
  inferInstanceAs (Groupoid (InducedCategory (RVCat M S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `RES[k]` exactly when they are in the sense of the first paper. -/
theorem RESCat.nonempty_iso_iff {k : ℕ} (U V : RESCat M S k) :
    Nonempty (U ≅ V) ↔ U.obj.obj.Isomorphic M S V.obj.obj :=
  ((RVCat.residue M S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (RVCat.nonempty_iso_iff M S _ _)

/-- The objects of `RV^db[k]` among those of `RV[k]`: the doubly bounded ones. -/
def RVCat.doublyBounded (k : ℕ) : ObjectProperty (RVCat M S k) :=
  fun U => IntegrationTCVF.Section3.RVObject.IsDoublyBounded U.obj

/-- **Definition 3.26**, the category `RV^db[k]`: the full subcategory of `RV[k]` of the doubly
bounded objects. -/
abbrev RVdbCat (k : ℕ) := (RVCat.doublyBounded M S k).FullSubcategory

/-- **`RV^db[k]` is a groupoid**, as a full subcategory of the groupoid `RV[k]`. -/
instance RVdbCat.instGroupoid {k : ℕ} : Groupoid (RVdbCat M S k) :=
  inferInstanceAs (Groupoid (InducedCategory (RVCat M S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `RV^db[k]` exactly when they are in the sense of the first
paper. -/
theorem RVdbCat.nonempty_iso_iff {k : ℕ} (U V : RVdbCat M S k) :
    Nonempty (U ≅ V) ↔ U.obj.obj.Isomorphic M S V.obj.obj :=
  ((RVCat.doublyBounded M S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (RVCat.nonempty_iso_iff M S _ _)

end IntegrationTCVF.Section3
