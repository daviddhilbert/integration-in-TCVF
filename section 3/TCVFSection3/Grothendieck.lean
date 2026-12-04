module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.Congruence.Hom

/-!
# Grothendieck semirings of graded categories of definable sets

The Grothendieck semigroup `K₊ C[k]` of a category `C[k]` of definable sets is the set of
isomorphism classes of its objects, with the sum induced by disjoint union; on
`K₊ C[*] = ⊕_k K₊ C[k]` the product is induced by cartesian product (Remark 3.5 and the paragraph
after Definition 3.14, as in the first paper). As in the first paper's formalization, Lean presents
these semirings by generators and relations: one generator for each object, and the relations

* `[U] = [V]` if `U` and `V` are isomorphic,
* `[U] = 0` if `U` is empty, and `[U] = 1` if `U` is the unit object of degree `0`,
* `[U] = [V] + [W]` if `U` is the disjoint union of two definable parts isomorphic to `V` and
  `W` (a *cut*),
* `[W] = [U] [V]` if `W` is isomorphic to the product of `U` and `V`.

Every element of `K₊ C[k]` is then a single class, since cuts add classes, and two classes are
equal exactly when the objects are isomorphic; so the presented semiring is the Grothendieck
semiring of the paper. Unlike the first paper, the presentation uses the free (noncommutative)
algebra: with volume forms the product is not known to be commutative, only
`[A][B] = [-1]^{kl}[B][A]`.

The Grothendieck ring `K C[*]` (the groupification) is presented by the same generators and
relations over `ℤ`; `GradedScissors.toRing` is the natural map.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

universe u

/-- The data from which the Grothendieck semiring of a graded category of definable sets is
formed: the objects in each degree, isomorphism, empty objects, the unit objects of degree `0`,
cuts into two definable parts, and products. -/
structure GradedScissors where
  /-- The objects of degree `k`. -/
  Obj : ℕ → Type u
  /-- Two objects of the same degree are isomorphic. -/
  Iso : ∀ {k}, Obj k → Obj k → Prop
  /-- The object is empty. -/
  IsEmpty : ∀ {k}, Obj k → Prop
  /-- The object is the unit of degree `0`. -/
  IsUnit : Obj 0 → Prop
  /-- `IsCut U V W`: `U` is the disjoint union of two definable parts, isomorphic to `V` and
  `W`. -/
  IsCut : ∀ {k}, Obj k → Obj k → Obj k → Prop
  /-- `IsProduct U V W`: `W` is isomorphic to the product of `U` and `V`. -/
  IsProduct : ∀ {k l}, Obj k → Obj l → Obj (k + l) → Prop

namespace GradedScissors

variable (C : GradedScissors.{u})

/-- The generators: objects of all degrees. -/
abbrev Generator := Σ k, C.Obj k

/-- The relations of the Grothendieck semiring, in the free algebra over `R` on the objects. -/
inductive Rel (R : Type) [CommSemiring R] : FreeAlgebra R C.Generator → FreeAlgebra R C.Generator → Prop
  | iso {k} (U V : C.Obj k) (h : C.Iso U V) :
      Rel R (FreeAlgebra.ι R ⟨k, U⟩) (FreeAlgebra.ι R ⟨k, V⟩)
  | empty {k} (U : C.Obj k) (h : C.IsEmpty U) : Rel R (FreeAlgebra.ι R ⟨k, U⟩) 0
  | unit (U : C.Obj 0) (h : C.IsUnit U) : Rel R (FreeAlgebra.ι R ⟨0, U⟩) 1
  | cut {k} (U V W : C.Obj k) (h : C.IsCut U V W) :
      Rel R (FreeAlgebra.ι R ⟨k, U⟩) (FreeAlgebra.ι R ⟨k, V⟩ + FreeAlgebra.ι R ⟨k, W⟩)
  | prod {k l} (U : C.Obj k) (V : C.Obj l) (W : C.Obj (k + l)) (h : C.IsProduct U V W) :
      Rel R (FreeAlgebra.ι R ⟨k + l, W⟩) (FreeAlgebra.ι R ⟨k, U⟩ * FreeAlgebra.ι R ⟨l, V⟩)

/-- The Grothendieck semiring `K₊ C[*]`. -/
abbrev Semiring := (ringConGen (C.Rel ℕ)).Quotient

/-- The Grothendieck ring `K C[*]`. -/
abbrev Ring := (ringConGen (C.Rel ℤ)).Quotient

/-- The class `[U] ∈ K₊ C[k]` of an object. -/
@[expose]
def cls {k : ℕ} (U : C.Obj k) : C.Semiring := (ringConGen (C.Rel ℕ)).mk' (FreeAlgebra.ι ℕ ⟨k, U⟩)

/-- The class `[U] ∈ K C[k]` of an object. -/
@[expose]
def rcls {k : ℕ} (U : C.Obj k) : C.Ring := (ringConGen (C.Rel ℤ)).mk' (FreeAlgebra.ι ℤ ⟨k, U⟩)

variable {C}

section Relations

variable (R : Type) [CommSemiring R]

theorem mk_eq_of_rel {a b : FreeAlgebra R C.Generator} (h : C.Rel R a b) :
    (ringConGen (C.Rel R)).mk' a = (ringConGen (C.Rel R)).mk' b :=
  Quotient.sound (RingConGen.Rel.of _ _ h)

end Relations

theorem cls_eq_of_iso {k : ℕ} {U V : C.Obj k} (h : C.Iso U V) : C.cls U = C.cls V :=
  mk_eq_of_rel ℕ (.iso U V h)

theorem cls_eq_zero {k : ℕ} {U : C.Obj k} (h : C.IsEmpty U) : C.cls U = 0 := by
  rw [cls, mk_eq_of_rel ℕ (.empty U h), map_zero]

theorem cls_eq_one {U : C.Obj 0} (h : C.IsUnit U) : C.cls U = 1 := by
  rw [cls, mk_eq_of_rel ℕ (.unit U h), map_one]

theorem cls_eq_add {k : ℕ} {U V W : C.Obj k} (h : C.IsCut U V W) :
    C.cls U = C.cls V + C.cls W := by
  rw [cls, mk_eq_of_rel ℕ (.cut U V W h), map_add]
  rfl

theorem cls_eq_mul {k l : ℕ} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)}
    (h : C.IsProduct U V W) : C.cls W = C.cls U * C.cls V := by
  rw [cls, mk_eq_of_rel ℕ (.prod U V W h), map_mul]
  rfl

theorem rcls_eq_of_iso {k : ℕ} {U V : C.Obj k} (h : C.Iso U V) : C.rcls U = C.rcls V :=
  mk_eq_of_rel ℤ (.iso U V h)

theorem rcls_eq_zero {k : ℕ} {U : C.Obj k} (h : C.IsEmpty U) : C.rcls U = 0 := by
  rw [rcls, mk_eq_of_rel ℤ (.empty U h), map_zero]

theorem rcls_eq_one {U : C.Obj 0} (h : C.IsUnit U) : C.rcls U = 1 := by
  rw [rcls, mk_eq_of_rel ℤ (.unit U h), map_one]

theorem rcls_eq_add {k : ℕ} {U V W : C.Obj k} (h : C.IsCut U V W) :
    C.rcls U = C.rcls V + C.rcls W := by
  rw [rcls, mk_eq_of_rel ℤ (.cut U V W h), map_add]
  rfl

theorem rcls_eq_mul {k l : ℕ} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)}
    (h : C.IsProduct U V W) : C.rcls W = C.rcls U * C.rcls V := by
  rw [rcls, mk_eq_of_rel ℤ (.prod U V W h), map_mul]
  rfl

variable (C)

/-- The natural map from the Grothendieck semiring to the Grothendieck ring. -/
@[expose]
def toRing : C.Semiring →+* C.Ring :=
  (ringConGen (C.Rel ℕ)).lift
    (((ringConGen (C.Rel ℤ)).mk').comp
      (FreeAlgebra.lift ℕ (fun g : C.Generator => FreeAlgebra.ι ℤ g)).toRingHom)
    (RingCon.ringConGen_le.mpr fun a b h => by
      change (ringConGen (C.Rel ℤ)).mk' (FreeAlgebra.lift ℕ _ a) =
        (ringConGen (C.Rel ℤ)).mk' (FreeAlgebra.lift ℕ _ b)
      cases h with
      | iso U V h => simpa using mk_eq_of_rel ℤ (.iso U V h)
      | empty U h => simpa using mk_eq_of_rel ℤ (.empty U h)
      | unit U h => simpa using mk_eq_of_rel ℤ (.unit U h)
      | cut U V W h => simpa using mk_eq_of_rel ℤ (.cut U V W h)
      | prod U V W h => simpa using mk_eq_of_rel ℤ (.prod U V W h))

@[simp]
theorem toRing_cls {k : ℕ} (U : C.Obj k) : C.toRing (C.cls U) = C.rcls U := by
  simp [toRing, cls, rcls]

/-- The classes of degree `k` generate the homogeneous part `K₊ C[k]`. -/
@[expose]
def homogeneous (k : ℕ) : AddSubmonoid C.Semiring :=
  AddSubmonoid.closure (Set.range fun U : C.Obj k => C.cls U)

/-- The homogeneous part `K C[k]` of the Grothendieck ring. -/
@[expose]
def ringHomogeneous (k : ℕ) : AddSubgroup C.Ring :=
  AddSubgroup.closure (Set.range fun U : C.Obj k => C.rcls U)

end GradedScissors

end IntegrationTCVF.Section3
