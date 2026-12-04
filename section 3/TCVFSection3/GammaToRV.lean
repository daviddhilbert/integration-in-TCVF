module

public import TCVFSection3.GammaLift
public import TCVFSection3.GammaSlices
import all Section4.ResidueGrading
import all Section4.Scissors
import all Section4.ValuePullback
import all Section4.SignedValueGeneration

/-!
# Remark 3.18: the homomorphism `K₊ μΓ[*] → K₊ μΓRV[*]`

The assignment `(I, ω) ↦ (I^♯, id, ω^♯)` determines a homomorphism of graded semirings
`K₊ μΓ[*] → K₊ μΓRV[*]` (`muGammaToRV`). An object of `μΓ[k]` is a finite tagged family of
definable sets `I_t ⊆ Γ^k` with volume forms; its image is the sum of the classes of the pullbacks
`I_t^♯` with the volume forms `ω_t ∘ vrv`. The relations are checked one by one:

* an isomorphism `F` is cut by the tags into slice bijections `I_t ⊇ D_{tt'} → C_{tt'} ⊆ J_{t'}`
  (`TCVFSection3.GammaSlices`), each of which lifts to an isomorphism of `μΓRV[k]`
  (`sharp_isomorphic_of_value_iso`);
* cuts, empty objects and the unit go to cuts, empty objects and the unit;
* the pullback of a product of pieces is the product of the pullbacks.

The homomorphism of semirings is defined from the values on objects (`GradedScissors.semiringLift`),
since an object with several tags goes to a sum of classes.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section4.Polyhedral ValueObject FirstOrder Set

set_option backward.isDefEq.respectTransparency false

namespace GradedScissors

universe u

variable (C : GradedScissors.{u}) {R : Type*} [_root_.Semiring R]

/-- Values on objects in a semiring that respect the relations define a homomorphism of
semirings on `K₊ C[*]`. -/
@[expose]
def semiringLift (val : ∀ {k}, C.Obj k → R)
    (hiso : ∀ {k} {U V : C.Obj k}, C.Iso U V → val U = val V)
    (hempty : ∀ {k} {U : C.Obj k}, C.IsEmpty U → val U = 0)
    (hunit : ∀ {U : C.Obj 0}, C.IsUnit U → val U = 1)
    (hcut : ∀ {k} {U V W : C.Obj k}, C.IsCut U V W → val U = val V + val W)
    (hprod : ∀ {k l} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)},
      C.IsProduct U V W → val W = val U * val V) :
    C.Semiring →+* R :=
  (ringConGen (C.Rel ℕ)).lift
    (FreeAlgebra.lift ℕ (fun g : C.Generator => val g.2)).toRingHom
    (RingCon.ringConGen_le.mpr fun a b h => by
      change FreeAlgebra.lift ℕ (fun g : C.Generator => val g.2) a =
        FreeAlgebra.lift ℕ (fun g : C.Generator => val g.2) b
      cases h with
      | iso U V h => simpa using hiso h
      | empty U h => simpa using hempty h
      | unit U h => simpa using hunit h
      | cut U V W h => simpa using hcut h
      | prod U V W h => simpa using hprod h)

theorem semiringLift_cls (val : ∀ {k}, C.Obj k → R)
    (hiso : ∀ {k} {U V : C.Obj k}, C.Iso U V → val U = val V)
    (hempty : ∀ {k} {U : C.Obj k}, C.IsEmpty U → val U = 0)
    (hunit : ∀ {U : C.Obj 0}, C.IsUnit U → val U = 1)
    (hcut : ∀ {k} {U V W : C.Obj k}, C.IsCut U V W → val U = val V + val W)
    (hprod : ∀ {k l} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)},
      C.IsProduct U V W → val W = val U * val V) {k : ℕ} (U : C.Obj k) :
    C.semiringLift val hiso hempty hunit hcut hprod (C.cls U) = val U := by
  simp [semiringLift, GradedScissors.cls]

end GradedScissors

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Classes of objects with the identity label -/

section Classes

variable {E : Type*} {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat

/-- Objects with the identity label, the same set and volume forms that agree on it have the same
class. -/
theorem cls_ofSet_congr_on {n : ℕ} {A : Set (Fin n → RV0 O)}
    (hA : isRVSet (canonicalStructure (L := J) O hO.out P) S A) (hnz : ∀ x ∈ A, ∀ i, x i ≠ 0)
    {ω ω' : (Fin n → RV0 O) → SignedValueGroup O}
    (hω : isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ A ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hω' : isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ A ∧ signedValue O hO.out (w (.inr 0)) = ω' (w ∘ Sum.inl)})
    (h : ∀ x ∈ A, ω x = ω' x) :
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (MuGammaRVObject.ofSet A hA hnz ω hω) =
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (MuGammaRVObject.ofSet A hA hnz ω' hω') := by
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun _ => rfl) (fun x => ?_)
  rw [Equiv.Perm.sign_one, map_one, mul_one]
  exact h x.val x.property

omit laws sat in
/-- The volume form of an object with the identity label stays definable on a definable subset. -/
theorem isRVSet_form_sub {n : ℕ} {A B : Set (Fin n → RV0 O)} {ω : (Fin n → RV0 O) → SignedValueGroup O}
    (hω : isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ A ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hB : isRVSet (canonicalStructure (L := J) O hO.out P) S B) (hBA : B ⊆ A) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ B ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)} := by
  convert isRVSet_inter hω (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P)
    (S := S) Sum.inl hB) using 1
  ext w
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨⟨hBA hw, h⟩, hw⟩
  · rintro ⟨⟨_, h⟩, hw⟩
    exact ⟨hw, h⟩

/-- A finite definable partition of the set of an object with the identity label cuts its class
into the classes of the parts. -/
theorem cls_ofSet_iUnion {n : ℕ} : ∀ (m : ℕ) {A : Set (Fin n → RV0 O)}
    (hA : isRVSet (canonicalStructure (L := J) O hO.out P) S A) (hnz : ∀ x ∈ A, ∀ i, x i ≠ 0)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ A ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (B : Fin m → Set (Fin n → RV0 O))
    (hB : ∀ i, isRVSet (canonicalStructure (L := J) O hO.out P) S (B i))
    (hsub : ∀ i, B i ⊆ A) (_hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (_hcover : ⋃ i, B i = A),
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (MuGammaRVObject.ofSet A hA hnz ω hω) =
      ∑ i, (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (MuGammaRVObject.ofSet (B i) (hB i) (fun x hx => hnz x (hsub i hx)) ω
          (isRVSet_form_sub hω (hB i) (hsub i)))
  | 0, A, hA, hnz, ω, hω, B, hB, hsub, hdisj, hcover => by
    have hA0 : A = ∅ := by
      rw [← hcover]
      exact iUnion_of_empty _
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact GradedScissors.cls_eq_zero (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
      hA0
  | m + 1, A, hA, hnz, ω, hω, B, hB, hsub, hdisj, hcover => by
    let A' := ⋃ i : Fin m, B i.succ
    have hA' : isRVSet (canonicalStructure (L := J) O hO.out P) S A' :=
      isRVSet_iUnion fun i => hB i.succ
    have hA'A : A' ⊆ A := iUnion_subset fun i => hsub i.succ
    have hdisj' : Disjoint (B 0) A' := by
      refine Set.disjoint_iUnion_right.mpr fun i => hdisj ?_
      exact (Fin.succ_ne_zero i).symm
    have hcover' : B 0 ∪ A' = A := by
      rw [← hcover]
      ext x
      simp only [mem_union, mem_iUnion, A']
      constructor
      · rintro (h | ⟨i, h⟩)
        · exact ⟨0, h⟩
        · exact ⟨i.succ, h⟩
      · rintro ⟨i, h⟩
        refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i h
    have hunion := cls_ofSet_union laws sat hA (hB 0) hA' hnz hdisj' hcover' ω hω
      (isRVSet_form_sub hω (hB 0) (hsub 0)) (isRVSet_form_sub hω hA' hA'A)
    have ih := cls_ofSet_iUnion m hA' (fun x hx => hnz x (hA'A hx)) ω
      (isRVSet_form_sub hω hA' hA'A) (fun i => B i.succ) (fun i => hB i.succ)
      (fun i => subset_iUnion (fun i : Fin m => B i.succ) i)
      (fun i j hij => hdisj (fun h => hij (Fin.succ_injective _ h))) rfl
    rw [hunion, ih, Fin.sum_univ_succ]

end Classes

/-! ### Pullbacks of tagged families -/

section Pullbacks

variable [Field F] {J JS : Language} [J.Structure K] [J.Structure (Residue O)]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)} {A : Set (SignedValueGroup O)}
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))

/-- The object `(D^♯, id, ω ∘ vrv)` of `μΓRV[k]`. -/
@[expose]
def sharpObject {k : ℕ} {D : Set (Fin k → SignedValueGroup O)} (hD : A.Definable JS D)
    (ω : D → SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x}) :
    MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k :=
  MuGammaRVObject.ofSet _ (defSharp hD) sharp_nonzero (sharpForm ω)
    (isRVSet_sharpForm defSharp ω hω)

omit [Field F] in
theorem sharpObject_form {k : ℕ} {D : Set (Fin k → SignedValueGroup O)} (hD : A.Definable JS D)
    (ω : D → SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x})
    (y : (sharpObject (J := J) (P := P) (S := S) defSharp hD ω hω).carrier) :
    (sharpObject defSharp hD ω hω).form y = sharpForm ω y.val := rfl

omit [Field F] in
theorem sharp_subset {k : ℕ} {B D : Set (Fin k → SignedValueGroup O)} (h : B ⊆ D) :
    sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) B ⊆
      sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D :=
  fun _ hx => ⟨hx.1, h hx.2⟩

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

omit [Field F] in
include laws sat in
/-- A finite definable partition of a set in `Γ^k` cuts the class of its pullback. -/
theorem cls_sharpObject_iUnion {k m : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (ω : D → SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x})
    (B : Fin m → Set (Fin k → SignedValueGroup O)) (hB : ∀ i, A.Definable JS (B i))
    (hsub : ∀ i, B i ⊆ D) (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hcover : ⋃ i, B i = D)
    (hωB : ∀ i, A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : B i, x.val = Fin.init v ∧ v (Fin.last k) = ω ⟨x.val, hsub i x.property⟩}) :
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls (sharpObject defSharp hD ω hω) =
      ∑ i, (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (sharpObject defSharp (hB i) (fun x => ω ⟨x.val, hsub i x.property⟩) (hωB i)) := by
  have h1 := cls_ofSet_iUnion laws sat m (defSharp hD) sharp_nonzero (sharpForm ω)
    (isRVSet_sharpForm defSharp ω hω)
    (fun i => sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) (B i))
    (fun i => defSharp (hB i)) (fun i => sharp_subset (hsub i))
    (fun i j hij => Set.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (hdisj hij) hi.2 hj.2)
    (by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        exact sharp_subset (hsub i) hx
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx.2)
        exact ⟨i, hx.1, hi⟩)
  rw [sharpObject, h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine cls_ofSet_congr_on laws sat _ _ _ _ fun x hx => ?_
  rw [sharpForm_of_mem ω (hsub i hx.2), sharpForm_of_mem _ hx.2]

omit [Field F] in
/-- The class of a pullback with empty set is `0`. -/
theorem cls_sharpObject_empty {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (ω : D → SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x}) (h : D = ∅) :
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls (sharpObject defSharp hD ω hω) =
      0 := by
  apply GradedScissors.cls_eq_zero (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
  change sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D = ∅
  subst h
  ext x
  simp only [mem_empty_iff_false, iff_false]
  exact fun hx => hx.2

omit [Field F] in
include laws sat in
/-- A definable cut of a set in `Γ^k` into two parts cuts the class of its pullback. -/
theorem cls_sharpObject_union {k : ℕ} {D B C : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (ω : D → SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x})
    (hB : A.Definable JS B) (hC : A.Definable JS C) (hBD : B ⊆ D) (hCD : C ⊆ D)
    (hdisj : Disjoint B C) (hcover : B ∪ C = D)
    (hωB : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : B, x.val = Fin.init v ∧ v (Fin.last k) = ω ⟨x.val, hBD x.property⟩})
    (hωC : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : C, x.val = Fin.init v ∧ v (Fin.last k) = ω ⟨x.val, hCD x.property⟩}) :
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls (sharpObject defSharp hD ω hω) =
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (sharpObject defSharp hB (fun x => ω ⟨x.val, hBD x.property⟩) hωB) +
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (sharpObject defSharp hC (fun x => ω ⟨x.val, hCD x.property⟩) hωC) := by
  have h1 := cls_ofSet_union laws sat (defSharp hD) (defSharp hB) (defSharp hC) sharp_nonzero
    (Set.disjoint_left.mpr fun x hb hc => Set.disjoint_left.mp hdisj hb.2 hc.2)
    (by
      ext x
      constructor
      · rintro (hx | hx)
        · exact sharp_subset hBD hx
        · exact sharp_subset hCD hx
      · intro hx
        rcases (hcover.symm.subset hx.2) with h | h
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨hx.1, h⟩)
    (sharpForm ω) (isRVSet_sharpForm defSharp ω hω)
    (isRVSet_form_sub (isRVSet_sharpForm defSharp ω hω) (defSharp hB) (sharp_subset hBD))
    (isRVSet_form_sub (isRVSet_sharpForm defSharp ω hω) (defSharp hC) (sharp_subset hCD))
  rw [sharpObject, h1]
  congr 1
  · refine cls_ofSet_congr_on laws sat _ _ _ _ fun x hx => ?_
    rw [sharpForm_of_mem ω (hBD hx.2), sharpForm_of_mem _ hx.2]
  · refine cls_ofSet_congr_on laws sat _ _ _ _ fun x hx => ?_
    rw [sharpForm_of_mem ω (hCD hx.2), sharpForm_of_mem _ hx.2]

omit hO in
/-- A tuple indexed by `Fin (k + l)` is recovered from its two blocks. -/
theorem sumElim_comp_finSumFinEquiv {α : Type*} {k l : ℕ} (v : Fin (k + l) → α) :
    Sum.elim (v ∘ finSumFinEquiv ∘ Sum.inl) (v ∘ finSumFinEquiv ∘ Sum.inr) ∘
      finSumFinEquiv.symm = v := by
  rw [show v ∘ finSumFinEquiv ∘ Sum.inl = (v ∘ finSumFinEquiv) ∘ Sum.inl from rfl,
    show v ∘ finSumFinEquiv ∘ Sum.inr = (v ∘ finSumFinEquiv) ∘ Sum.inr from rfl,
    Sum.elim_comp_inl_inr, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

omit [Field F] in
include laws sat in
/-- The pullback of a product of sets in `Γ^k`, `Γ^l` is the product of the pullbacks. -/
theorem cls_sharpObject_prod {k l : ℕ} {D₁ : Set (Fin k → SignedValueGroup O)}
    {D₂ : Set (Fin l → SignedValueGroup O)} (hD₁ : A.Definable JS D₁) (hD₂ : A.Definable JS D₂)
    (ω₁ : D₁ → SignedValueGroup O) (ω₂ : D₂ → SignedValueGroup O)
    (hω₁ : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D₁, x.val = Fin.init v ∧ v (Fin.last k) = ω₁ x})
    (hω₂ : A.Definable JS {v : Fin (l + 1) → SignedValueGroup O |
      ∃ x : D₂, x.val = Fin.init v ∧ v (Fin.last l) = ω₂ x})
    (hD : A.Definable JS {w : Fin (k + l) → SignedValueGroup O |
      w ∘ finSumFinEquiv ∘ Sum.inl ∈ D₁ ∧ w ∘ finSumFinEquiv ∘ Sum.inr ∈ D₂})
    (hω : A.Definable JS {v : Fin (k + l + 1) → SignedValueGroup O |
      ∃ x : {w : Fin (k + l) → SignedValueGroup O |
        w ∘ finSumFinEquiv ∘ Sum.inl ∈ D₁ ∧ w ∘ finSumFinEquiv ∘ Sum.inr ∈ D₂},
        x.val = Fin.init v ∧ v (Fin.last (k + l)) =
          ω₁ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
            ω₂ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩}) :
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (sharpObject defSharp hD₁ ω₁ hω₁) *
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (sharpObject defSharp hD₂ ω₂ hω₂) =
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (sharpObject defSharp hD (fun x => ω₁ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
          ω₂ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩) hω) := by
  rw [← cls_prod laws sat]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
  have hsplit (j : Fin (k + l)) :
      (∃ i, j = finSumFinEquiv (Sum.inl i)) ∨ ∃ i, j = finSumFinEquiv (Sum.inr i) := by
    rcases h : finSumFinEquiv.symm j with i | i
    · exact Or.inl ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
    · exact Or.inr ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · constructor
    · rintro ⟨⟨hnz1, hd1⟩, ⟨hnz2, hd2⟩⟩
      refine ⟨fun j => ?_, hd1, hd2⟩
      rcases hsplit j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hnz1 i
      · exact hnz2 i
    · rintro ⟨hnz, hd1, hd2⟩
      exact ⟨⟨fun i => hnz _, hd1⟩, ⟨fun i => hnz _, hd2⟩⟩
  · exact (sumElim_comp_finSumFinEquiv (α := RV0 O) (k := k) (l := l) x.val).symm
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    have hx := x.property
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hx
    have e1 : ((sharpObject defSharp hD₁ ω₁ hω₁).prod (sharpObject defSharp hD₂ ω₂ hω₂)).form x =
        sharpForm ω₁ (x.val ∘ finSumFinEquiv ∘ Sum.inl) *
          sharpForm ω₂ (x.val ∘ finSumFinEquiv ∘ Sum.inr) := rfl
    rw [e1, sharpForm_of_mem ω₁ h1, sharpForm_of_mem ω₂ h2, sharpObject_form]
    erw [sharpForm_of_mem _ (show _ ∈ {w : Fin (k + l) → SignedValueGroup O |
        w ∘ finSumFinEquiv ∘ Sum.inl ∈ D₁ ∧ w ∘ finSumFinEquiv ∘ Sum.inr ∈ D₂} from ⟨h1, h2⟩)]
    rfl

end Pullbacks

/-! ### The values of objects of `μΓ` -/

section Values

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

local instance gammaToRVAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance gammaToRVSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (lang : ValueLanguage (J := JG) G)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (pd : PowerDerivatives O P)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The multiplication of `Γ` is definable: on each sign stratum it is the addition of the value
group, definable in the value language. -/
theorem hmul_of_interpret
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (lang : ValueLanguage (J := JG) G) :
    A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1} := by
  classical
  refine (interpret {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1}).mpr fun b => ?_
  by_cases hb : b 2 = b 0 * b 1
  · have hadd := (Set.DefinableFun.proj (A := (G : Set (Additive O.ValueGroupˣ))) JG
      (i := (2 : Fin 3))).ofPred_eq (lang.addFun (Set.DefinableFun.proj JG (i := (0 : Fin 3)))
        (Set.DefinableFun.proj JG (i := (1 : Fin 3))))
    convert hadd using 1
    ext x
    simp only [mem_preimage, mem_ofPred_eq]
    constructor
    · intro h
      exact congrArg Prod.snd h
    · intro h
      exact Prod.ext hb h
  · convert (Set.definable_empty : (G : Set (Additive O.ValueGroupˣ)).Definable JG ∅) using 1
    ext x
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro h
    exact hb (congrArg Prod.fst h)

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] [JG.Structure O.ValueGroupˣ] in
/-- Remark 3.18: the image of an object `(I, ω)` of `μΓ[k]` in `K₊ μΓRV[k]`, the sum over its
tags of the classes of the pullbacks `(I_t^♯, ω_t ∘ vrv)`. -/
@[expose]
def gammaValue {k : ℕ} (U : MuValueObject (J := JS) A k) :
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  ∑ t, (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
    (sharpObject defSharp (U.isDefinable t) (U.form t) (U.form_definable t))

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd in
/-- Isomorphic objects of `μΓ` have the same image: an isomorphism is cut by the tags into
slice bijections, each of which lifts to `μΓRV`. -/
theorem gammaValue_iso {k : ℕ} {U V : MuValueObject (J := JS) A k}
    (h : U.Isomorphic F V) : gammaValue defSharp U = gammaValue defSharp V := by
  obtain ⟨Fh⟩ := h
  obtain ⟨N, hNdef, hNdim, hN⟩ := Fh.generic
  have hsrc (t : Fin U.tags) := cls_sharpObject_iUnion defSharp laws sat (U.isDefinable t)
    (U.form t) (U.form_definable t) (sliceSource Fh t) (sliceSource_definable Fh t)
    (fun t' _ hx => hx.1) (sliceSource_disjoint Fh t) (sliceSource_cover Fh t)
    (sliceSourceForm_definable Fh t)
  have htgt (t' : Fin V.tags) := cls_sharpObject_iUnion defSharp laws sat (V.isDefinable t')
    (V.form t') (V.form_definable t') (fun t => sliceTarget Fh t t')
    (fun t => sliceTarget_definable Fh t t') (fun t _ hx => hx.1)
    (sliceTarget_disjoint Fh t') (sliceTarget_cover Fh t')
    (fun t => sliceTargetForm_definable Fh t t')
  unfold gammaValue
  rw [Finset.sum_congr rfl fun t _ => hsrc t, Finset.sum_congr rfl fun t' _ => htgt t',
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ => ?_
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
  exact sharp_isomorphic_of_value_iso hv hs powers reps interpret defSharp witness lang semi
    affine (hmul_of_interpret interpret lang) laws sat pd (sliceSource_definable Fh t t') (sliceTarget_definable Fh t t')
    (sliceEquiv Fh t t') (sliceEquiv_graph Fh t t') (sliceSourceForm Fh t t')
    (sliceSourceForm_definable Fh t t') (sliceTargetForm Fh t t')
    (sliceTargetForm_definable Fh t t') (sliceEquiv_everywhere Fh t t') (hNdef t) (hNdim t)
    (sliceEquiv_generic Fh hN t t')

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] [JG.Structure O.ValueGroupˣ] in
theorem gammaValue_empty {k : ℕ} {U : MuValueObject (J := JS) A k}
    (h : IsEmpty U.data.points) : gammaValue defSharp U = 0 :=
  Finset.sum_eq_zero fun t _ => cls_sharpObject_empty defSharp _ _ _
    (eq_empty_iff_forall_notMem.mpr fun α hα => h.false ⟨t, α, hα⟩)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] [JG.Structure O.ValueGroupˣ] in
theorem gammaValue_unit {U : MuValueObject (J := JS) A 0}
    (h : ∃ p : U.data.points, (∀ q, q = p) ∧ U.data.formAt p = 1) :
    gammaValue defSharp U = 1 := by
  obtain ⟨p, hp, h1⟩ := h
  have hempty (t : Fin U.tags) (ht : t ≠ p.1) : U.piece t = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun α hα => ht (congrArg Sigma.fst (hp ⟨t, α, hα⟩))
  unfold gammaValue
  refine (Finset.sum_eq_single p.1 (fun t _ ht => cls_sharpObject_empty defSharp _ _ _
    (hempty t ht)) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  apply GradedScissors.cls_eq_one (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
  refine ⟨fun i => i.elim0, ?_, fun y => ?_⟩
  · ext y
    simp only [mem_singleton_iff]
    constructor
    · intro _
      funext i
      exact i.elim0
    · rintro rfl
      refine ⟨fun i => i.elim0, ?_⟩
      have : (signedLabel O hO.out ∘ fun i : Fin 0 => i.elim0) = p.2.val := funext fun i => i.elim0
      change (signedLabel O hO.out ∘ fun i : Fin 0 => i.elim0) ∈ U.piece p.1
      rw [this]
      exact p.2.property
  · change sharpForm (U.form p.1) y.val = 1
    rw [sharpForm_of_mem (U.form p.1) y.property.2]
    have hq := hp ⟨p.1, ⟨_, y.property.2⟩⟩
    have := congrArg U.data.formAt hq
    exact this.trans h1

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd in
theorem gammaValue_cut {k : ℕ} {U V W : MuValueObject (J := JS) A k}
    (h : (muGamma (J := JS) A F).IsCut U V W) :
    gammaValue defSharp U = gammaValue defSharp V + gammaValue defSharp W := by
  obtain ⟨B, C, hB, hC, hBU, hCU, hdisj, hcov, hV, hW⟩ := h
  rw [← gammaValue_iso hv hs powers reps interpret defSharp witness lang semi affine laws
    sat pd hV, ← gammaValue_iso hv hs powers reps interpret defSharp witness lang semi affine
    laws sat pd hW]
  unfold gammaValue
  refine (Finset.sum_congr rfl fun t _ => ?_).trans Finset.sum_add_distrib
  exact cls_sharpObject_union defSharp laws sat (U.isDefinable t) (U.form t) (U.form_definable t)
    (hB t) (hC t) (hBU t) (hCU t) (hdisj t) (hcov t) ((U.restrict B hB hBU).form_definable t)
    ((U.restrict C hC hCU).form_definable t)

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd in
theorem gammaValue_prod {k l : ℕ} {U : MuValueObject (J := JS) A k}
    {V : MuValueObject (J := JS) A l} {W : MuValueObject (J := JS) A (k + l)}
    (h : (muGamma (J := JS) A F).IsProduct U V W) :
    gammaValue defSharp W = gammaValue defSharp U * gammaValue defSharp V := by
  have hUV : (U.prod (hmul_of_interpret interpret lang) V).Isomorphic F W := h
  rw [← gammaValue_iso hv hs powers reps interpret defSharp witness lang semi affine laws
    sat pd hUV]
  let C := muGammaRV (canonicalStructure (L := J) O hO.out P) S
  let a : Fin U.tags → C.Semiring := fun t =>
    C.cls (sharpObject defSharp (U.isDefinable t) (U.form t) (U.form_definable t))
  let b : Fin V.tags → C.Semiring := fun t =>
    C.cls (sharpObject defSharp (V.isDefinable t) (V.form t) (V.form_definable t))
  have hU : gammaValue defSharp U = ∑ t, a t := rfl
  have hV : gammaValue defSharp V = ∑ t, b t := rfl
  rw [hU, hV, Finset.sum_mul_sum]
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun q : Fin U.tags × Fin V.tags => a q.1 * b q.2))
  refine Eq.trans ?_ ((finProdFinEquiv.symm).sum_comp (fun q : Fin U.tags × Fin V.tags => a q.1 * b q.2))
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (cls_sharpObject_prod defSharp laws sat _ _ _ _ _ _ _ _).symm

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd in
/-- Remark 3.18: the homomorphism of graded semirings `K₊ μΓ[*] → K₊ μΓRV[*]` induced by
`(I, ω) ↦ (I^♯, id, ω ∘ vrv)`. -/
@[expose]
def muGammaToRV : (muGamma (J := JS) A F).Semiring →+*
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  (muGamma (J := JS) A F).semiringLift (fun U => gammaValue defSharp U)
    (fun h => gammaValue_iso hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd h)
    (fun h => gammaValue_empty defSharp h)
    (fun h => gammaValue_unit defSharp h)
    (fun h => gammaValue_cut hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd h)
    (fun h => gammaValue_prod hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd h)

theorem muGammaToRV_cls {k : ℕ} (U : MuValueObject (J := JS) A k) :
    muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
      ((muGamma (J := JS) A F).cls U) = gammaValue defSharp U := by
  simp [muGammaToRV, GradedScissors.semiringLift, GradedScissors.cls]

end Values

end IntegrationTCVF.Section3
