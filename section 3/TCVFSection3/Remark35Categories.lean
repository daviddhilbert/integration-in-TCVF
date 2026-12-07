module

public import TCVFSection3.MuGammaGroupoid
public import TCVFSection3.LambdaDoublyBounded
public import TCVFSection3.Remark35RVGroupoid
public import Mathlib.CategoryTheory.Sigma.Basic

/-!
# Remark 3.5 · The remaining groupoids

* `μΓ^db[k]` (Definition 3.26), the full subcategory of `μΓ[k]` of the doubly bounded objects, is
  a groupoid (`MuGammaCatDB`).
* **Graded sums.** The paper sets `C[≤k] = ⊕_{i ≤ k} C[i]` and `C[*] = ⊕_k C[k]` for each of the
  categories. As categories these are the disjoint unions `Σ i, C[i]` (Mathlib's
  `CategoryTheory.Sigma`), whose morphisms are those of the summands; a disjoint union of groupoids
  is a groupoid (`isGroupoid_sigma`), so `C[≤k]` (`Σ i : Fin (k + 1), C[i]`) and `C[*]`
  (`Σ k : ℕ, C[k]`) are groupoids whenever each `C[k]` is.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set CategoryTheory

/-! ### Disjoint unions of groupoids -/

/-- **A disjoint union of groupoids is a groupoid**: every morphism of `Σ i, C i` is the image of
a morphism of one summand under its inclusion, which preserves isomorphisms. -/
instance isGroupoid_sigma {I : Type*} (C : I → Type*) [∀ i, Category (C i)]
    [∀ i, IsGroupoid (C i)] : IsGroupoid (Σ i, C i) where
  all_isIso {X Y} f := by
    obtain ⟨i, X⟩ := X
    obtain ⟨j, Y⟩ := Y
    cases f with
    | mk g => exact Functor.map_isIso (Sigma.incl i) g

/-! ### `μΓ^db[k]` -/

section DoublyBounded

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {J : Language} [J.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [Module 𝕂 (Additive O.ValueGroupˣ)]
  [Fact (MuGammaInputs (J := J) A 𝕂)]

variable (A 𝕂) in
/-- The objects of `μΓ^db[k]` among those of `μΓ[k]`: the doubly bounded ones. -/
def MuGammaCat.doublyBounded (k : ℕ) : ObjectProperty (MuGammaCat (J := J) A 𝕂 k) :=
  fun U => U.obj.IsDoublyBounded

variable (A 𝕂) in
/-- **Definition 3.26**, the category `μΓ^db[k]`: the full subcategory of `μΓ[k]` of the doubly
bounded objects. -/
abbrev MuGammaCatDB (k : ℕ) := (MuGammaCat.doublyBounded (J := J) A 𝕂 k).FullSubcategory

/-- **Remark 3.5 for `μΓ^db[k]`: it is a groupoid**, as a full subcategory of the groupoid
`μΓ[k]`. -/
instance MuGammaCatDB.instGroupoid {k : ℕ} : Groupoid (MuGammaCatDB (J := J) A 𝕂 k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuGammaCat (J := J) A 𝕂 k)
    ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `μΓ^db[k]` exactly when they are in the sense of
Definition 3.14. -/
theorem MuGammaCatDB.nonempty_iso_iff {k : ℕ} (U V : MuGammaCatDB (J := J) A 𝕂 k) :
    Nonempty (U ≅ V) ↔ MuValueObject.Isomorphic 𝕂 U.obj.obj V.obj.obj :=
  ((MuGammaCat.doublyBounded (J := J) A 𝕂 k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuGammaCat.nonempty_iso_iff _ _)

end DoublyBounded

end IntegrationTCVF.Section3
