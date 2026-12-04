module

public import TCVFSection3.Grothendieck
public import TCVFSection3.RVCategories
public import TCVFSection3.ValueCategories
public import TCVFSection3.VFCategories

/-!
# The Grothendieck semirings of the categories with volume forms

The presentations of `GradedScissors` for the categories of Definitions 3.10, 3.11 and 3.14, and
their full subcategories. The product of two objects is the product of the sets, of the labels
and of the volume forms (the paragraph after Definition 3.14); the relation `IsProduct U V W`
asks for an isomorphism from these data onto `W`.

* `muRV`, `muGammaRV`: `μRV[*]`, `μΓRV[*]`;
* `muRES`, `muGammaRES`, `volGammaRES`, ... : full subcategories (`GradedScissors.full`);
* `muGamma`, `muGammaFinite`: `μΓ[*]`, `μΓ^c[*]`.

`K₊ μΓRV[*]` is `muGammaRV.Semiring`, its groupification `K μΓRV[*]` is `muGammaRV.Ring`, and
so on.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

namespace GradedScissors

universe u

/-- The full subcategory of the objects with the property `P`. -/
@[expose]
def full (C : GradedScissors.{u}) (P : ∀ {k}, C.Obj k → Prop) : GradedScissors.{u} where
  Obj k := {U : C.Obj k // P U}
  Iso U V := C.Iso U.1 V.1
  IsEmpty U := C.IsEmpty U.1
  IsUnit U := C.IsUnit U.1
  IsCut U V W := C.IsCut U.1 V.1 W.1
  IsProduct U V W := C.IsProduct U.1 V.1 W.1

/-- A map of objects that preserves the relations induces a homomorphism of Grothendieck
semirings. -/
@[expose]
def semiringMap (C D : GradedScissors.{u}) (f : ∀ {k}, C.Obj k → D.Obj k)
    (hiso : ∀ {k} {U V : C.Obj k}, C.Iso U V → D.Iso (f U) (f V))
    (hempty : ∀ {k} {U : C.Obj k}, C.IsEmpty U → D.IsEmpty (f U))
    (hunit : ∀ {U : C.Obj 0}, C.IsUnit U → D.IsUnit (f U))
    (hcut : ∀ {k} {U V W : C.Obj k}, C.IsCut U V W → D.IsCut (f U) (f V) (f W))
    (hprod : ∀ {k l} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)},
      C.IsProduct U V W → D.IsProduct (f U) (f V) (f W)) :
    C.Semiring →+* D.Semiring :=
  (ringConGen (C.Rel ℕ)).lift
    (((ringConGen (D.Rel ℕ)).mk').comp
      (FreeAlgebra.lift ℕ
        (fun g : C.Generator => FreeAlgebra.ι ℕ (⟨g.1, f g.2⟩ : D.Generator))).toRingHom)
    (RingCon.ringConGen_le.mpr fun a b h => by
      change (ringConGen (D.Rel ℕ)).mk' (FreeAlgebra.lift ℕ _ a) =
        (ringConGen (D.Rel ℕ)).mk' (FreeAlgebra.lift ℕ _ b)
      cases h with
      | iso U V h => simpa using mk_eq_of_rel ℕ (.iso _ _ (hiso h))
      | empty U h => simpa using mk_eq_of_rel ℕ (.empty _ (hempty h))
      | unit U h => simpa using mk_eq_of_rel ℕ (.unit _ (hunit h))
      | cut U V W h => simpa using mk_eq_of_rel ℕ (.cut _ _ _ (hcut h))
      | prod U V W h => simpa using mk_eq_of_rel ℕ (.prod _ _ _ (hprod h)))

/-- The inclusion of a full subcategory induces a homomorphism of Grothendieck semirings. -/
@[expose]
def fullInclusion (C : GradedScissors.{u}) (P : ∀ {k}, C.Obj k → Prop) :
    (C.full P).Semiring →+* C.Semiring :=
  semiringMap (C.full P) C (fun U => U.1) id id id id id

end GradedScissors

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section RV

variable {L : Language} {E : Type*} (M : SortedStructure L E (CanonicalSort O))
  (S : SortedSubstructure M)

/-- The presentation of `K₊ μRV[*]` (Definition 3.10). -/
@[expose]
def muRV : GradedScissors where
  Obj k := MuRVObject M S k
  Iso U V := U.Isomorphic V
  IsEmpty U := U.carrier = ∅
  IsUnit U := ∃ x, U.carrier = {x} ∧ ∀ y, U.form y = 1
  IsCut U V W := ∃ (A B : Set (Fin U.arity → RV0 O)) (hA : isRVSet M S A) (hB : isRVSet M S B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier), Disjoint A B ∧ A ∪ B = U.carrier ∧
      (U.restrict A hA hAU).Isomorphic V ∧ (U.restrict B hB hBU).Isomorphic W
  IsProduct U V W := Nonempty (FormedSet.RVHom M S (U.data.prod V.data) W.data)

/-- The presentation of `K₊ μΓRV[*]` (Definition 3.10). -/
@[expose]
def muGammaRV : GradedScissors where
  Obj k := MuGammaRVObject M S k
  Iso U V := U.Isomorphic V
  IsEmpty U := U.carrier = ∅
  IsUnit U := ∃ x, U.carrier = {x} ∧ ∀ y, U.form y = 1
  IsCut U V W := ∃ (A B : Set (Fin U.arity → RV0 O)) (hA : isRVSet M S A) (hB : isRVSet M S B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier), Disjoint A B ∧ A ∪ B = U.carrier ∧
      (U.restrict A hA hAU).Isomorphic V ∧ (U.restrict B hB hBU).Isomorphic W
  IsProduct U V W := Nonempty (FormedSet.GammaHom M S (U.data.prod V.data) W.data)

/-- The presentation of `K₊ μRES[*]` (Definition 3.10). -/
@[expose]
def muRES : GradedScissors := (muRV M S).full fun U => MuRVObject.IsResidue U

/-- The presentation of `K₊ μΓRES[*]` (Definition 3.10). -/
@[expose]
def muGammaRES : GradedScissors := (muGammaRV M S).full fun U => MuGammaRVObject.IsResidue U

/-- The presentation of `K₊ volRV[*]` (Definition 3.11). -/
@[expose]
def volRV : GradedScissors := (muRV M S).full fun U => MuRVObject.HasUnitForm U

/-- The presentation of `K₊ volΓRV[*]` (Definition 3.11). -/
@[expose]
def volGammaRV : GradedScissors :=
  (muGammaRV M S).full fun U => MuGammaRVObject.HasUnitForm U

/-- The presentation of `K₊ volRES[*]` (Definition 3.11). -/
@[expose]
def volRES : GradedScissors :=
  (muRV M S).full fun U => MuRVObject.IsResidue U ∧ MuRVObject.HasUnitForm U

/-- The presentation of `K₊ volΓRES[*]` (Definition 3.11). -/
@[expose]
def volGammaRES : GradedScissors :=
  (muGammaRV M S).full fun U => MuGammaRVObject.IsResidue U ∧ MuGammaRVObject.HasUnitForm U

end RV

section Value

variable {J : Language} [J.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}

/-- An object of `μΓ[k]` restricted to definable subsets of its pieces. -/
@[expose]
def MuValueObject.restrict {k : ℕ} (U : MuValueObject (J := J) A k)
    (B : Fin U.tags → Set (Fin k → SignedValueGroup O)) (hB : ∀ t, A.Definable J (B t))
    (hBU : ∀ t, B t ⊆ U.piece t) : MuValueObject (J := J) A k where
  tags := U.tags
  piece := B
  isDefinable := hB
  form t x := U.form t ⟨x.val, hBU t x.property⟩
  form_definable t := by
    have hpre : A.Definable J ((fun v : Fin (k + 1) → SignedValueGroup O => v ∘ Fin.castSucc) ⁻¹'
        B t) := (hB t).preimage_comp Fin.castSucc
    convert (U.form_definable t).inter hpre using 1
    ext v
    constructor
    · rintro ⟨x, hx, hv⟩
      refine ⟨⟨⟨x.val, hBU t x.property⟩, hx, hv⟩, ?_⟩
      change v ∘ Fin.castSucc ∈ B t
      exact (show Fin.init v = v ∘ Fin.castSucc from rfl) ▸ hx ▸ x.property
    · rintro ⟨⟨x, hx, hv⟩, hB⟩
      exact ⟨⟨x.val, hx ▸ hB⟩, hx, hv⟩

variable (A) (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [Module 𝕂 (Additive O.ValueGroupˣ)]

/-- The presentation of `K₊ μΓ[*]` (Definition 3.14). -/
@[expose]
def muGamma : GradedScissors where
  Obj k := MuValueObject (J := J) A k
  Iso U V := U.Isomorphic 𝕂 V
  IsEmpty U := IsEmpty U.data.points
  IsUnit U := ∃ p : U.data.points, (∀ q, q = p) ∧ U.data.formAt p = 1
  IsCut U V W := ∃ (B C : Fin U.tags → Set (Fin _ → SignedValueGroup O))
    (hB : ∀ t, A.Definable J (B t)) (hC : ∀ t, A.Definable J (C t))
    (hBU : ∀ t, B t ⊆ U.piece t) (hCU : ∀ t, C t ⊆ U.piece t),
    (∀ t, Disjoint (B t) (C t)) ∧ (∀ t, B t ∪ C t = U.piece t) ∧
      (U.restrict B hB hBU).Isomorphic 𝕂 V ∧ (U.restrict C hC hCU).Isomorphic 𝕂 W
  IsProduct U V W := Nonempty (ValueFormedSet.Hom (J := J) A 𝕂 (U.data.prod V.data) W.data)

/-- The presentation of `K₊ μΓ^c[*]` (Definition 3.14). -/
@[expose]
def muGammaFinite : GradedScissors :=
  (muGamma (J := J) A 𝕂).full fun U => MuValueObject.IsFinite U

end Value

end IntegrationTCVF.Section3
