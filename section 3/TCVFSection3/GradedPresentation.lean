module

public import TCVFSection3.Semirings
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Algebra.Basic

/-!
# The Grothendieck group of the category in one degree

For a presentation `C` of graded Grothendieck semirings (`GradedScissors`) and a degree `k`,
`C.Level k` is the Grothendieck group `K C[k]` of the category `C[k]` alone: the free abelian group
on the objects of degree `k` modulo isomorphism, cuts into two definable parts and empty objects.
This is the group of the paper's statements about `K C[k]` for a fixed `k`, such as Remark 3.12.
Its elements are sums of classes `C.lcls U` (`Level.addHom_ext`), and additive maps out of it are
given by functions on the objects that respect the three relations (`Level.lift`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

namespace GradedScissors

universe u

variable (C : GradedScissors.{u})

/-- The relations of `K C[k]`: isomorphism, cuts and empty objects. -/
@[expose]
def levelRelations (k : ℕ) : Set (FreeAbelianGroup (C.Obj k)) :=
  ({x | ∃ U V, C.Iso U V ∧ x = FreeAbelianGroup.of U - FreeAbelianGroup.of V} ∪
    {x | ∃ U V W, C.IsCut U V W ∧
      x = FreeAbelianGroup.of U - FreeAbelianGroup.of V - FreeAbelianGroup.of W}) ∪
    {x | ∃ U, C.IsEmpty U ∧ x = FreeAbelianGroup.of U}

/-- The Grothendieck group `K C[k]` of the category `C[k]`. -/
abbrev Level (k : ℕ) : Type u :=
  FreeAbelianGroup (C.Obj k) ⧸ AddSubgroup.closure (C.levelRelations k)

variable {C}

/-- The class of an object in `K C[k]`. -/
@[expose]
def lcls {k : ℕ} (U : C.Obj k) : C.Level k :=
  QuotientAddGroup.mk (FreeAbelianGroup.of U)

theorem lcls_sub_mem {k : ℕ} {x : FreeAbelianGroup (C.Obj k)} (h : x ∈ C.levelRelations k) :
    (QuotientAddGroup.mk x : C.Level k) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.subset_closure h)

theorem lcls_eq_of_iso {k : ℕ} {U V : C.Obj k} (h : C.Iso U V) : C.lcls U = C.lcls V := by
  have := lcls_sub_mem (C := C) (Or.inl (Or.inl ⟨U, V, h, rfl⟩))
  rw [QuotientAddGroup.mk_sub] at this
  exact sub_eq_zero.mp this

theorem lcls_eq_add {k : ℕ} {U V W : C.Obj k} (h : C.IsCut U V W) :
    C.lcls U = C.lcls V + C.lcls W := by
  have := lcls_sub_mem (C := C) (Or.inl (Or.inr ⟨U, V, W, h, rfl⟩))
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub] at this
  exact sub_eq_zero.mp this

theorem lcls_eq_zero {k : ℕ} {U : C.Obj k} (h : C.IsEmpty U) : C.lcls U = 0 :=
  lcls_sub_mem (C := C) (Or.inr ⟨U, h, rfl⟩)

namespace Level

variable {G : Type*} [AddCommGroup G]

/-- An additive map out of `K C[k]` given by its values on the objects. -/
@[expose]
def lift {k : ℕ} (f : C.Obj k → G) (hiso : ∀ U V, C.Iso U V → f U = f V)
    (hcut : ∀ U V W, C.IsCut U V W → f U = f V + f W) (hempty : ∀ U, C.IsEmpty U → f U = 0) :
    C.Level k →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro x ((⟨U, V, h, rfl⟩ | ⟨U, V, W, h, rfl⟩) | ⟨U, h, rfl⟩)
    · change FreeAbelianGroup.lift f _ = 0
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hiso U V h,
        sub_self]
    · change FreeAbelianGroup.lift f _ = 0
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, hcut U V W h, sub_sub, sub_self]
    · change FreeAbelianGroup.lift f _ = 0
      rw [FreeAbelianGroup.lift_apply_of, hempty U h])

theorem lift_lcls {k : ℕ} (f : C.Obj k → G) (hiso : ∀ U V, C.Iso U V → f U = f V)
    (hcut : ∀ U V W, C.IsCut U V W → f U = f V + f W) (hempty : ∀ U, C.IsEmpty U → f U = 0)
    (U : C.Obj k) : lift f hiso hcut hempty (C.lcls U) = f U := by
  change FreeAbelianGroup.lift f (FreeAbelianGroup.of U) = f U
  exact FreeAbelianGroup.lift_apply_of f U

/-- Two additive maps out of `K C[k]` that agree on the classes of objects are equal. -/
theorem addHom_ext {k : ℕ} {f g : C.Level k →+ G} (h : ∀ U, f (C.lcls U) = g (C.lcls U)) :
    f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

end Level

/-- The map `K C[k] → K D[k]` induced by a map of objects that preserves the relations. -/
@[expose]
def levelMap (D : GradedScissors.{u}) {k : ℕ} (f : C.Obj k → D.Obj k)
    (hiso : ∀ U V, C.Iso U V → D.Iso (f U) (f V))
    (hcut : ∀ U V W, C.IsCut U V W → D.IsCut (f U) (f V) (f W))
    (hempty : ∀ U, C.IsEmpty U → D.IsEmpty (f U)) : C.Level k →+ D.Level k :=
  Level.lift (fun U => D.lcls (f U)) (fun U V h => lcls_eq_of_iso (hiso U V h))
    (fun U V W h => lcls_eq_add (hcut U V W h)) (fun U h => lcls_eq_zero (hempty U h))

theorem levelMap_lcls (D : GradedScissors.{u}) {k : ℕ} (f : C.Obj k → D.Obj k)
    (hiso : ∀ U V, C.Iso U V → D.Iso (f U) (f V))
    (hcut : ∀ U V W, C.IsCut U V W → D.IsCut (f U) (f V) (f W))
    (hempty : ∀ U, C.IsEmpty U → D.IsEmpty (f U)) (U : C.Obj k) :
    levelMap D f hiso hcut hempty (C.lcls U) = D.lcls (f U) :=
  Level.lift_lcls _ _ _ _ U

end GradedScissors

end IntegrationTCVF.Section3

/-!
# The homogeneous parts of a presented Grothendieck ring

The Grothendieck ring `K C[*]` of `GradedScissors` is presented by generators and relations
(`GradedScissors.Ring`), while the paper's statements about a fixed degree concern the
Grothendieck group `K C[k]` of the category `C[k]` alone (`GradedScissors.Level`). This module
shows that the two agree: if the objects have products that are compatible, up to classes in the
groups `K C[k]`, with isomorphisms, cuts, empty objects, the unit and the product relation
(`GradedScissors.LevelProducts`), then

* `K C[*]` is the direct sum of the groups `K C[k]` (`LevelProducts.ringEquiv`),
* the natural map `K C[k] → K C[*]` is injective (`LevelProducts.levelToRing_injective`), and its
  image is the subgroup generated by the classes of degree `k`, the homogeneous part of degree `k`
  (`LevelProducts.levelEquivHomogeneous`),
* a ring homomorphism between two such rings that is given in degree `k` by a bijection of the
  groups `K C[k]` is a bijection between the homogeneous parts of degree `k`
  (`LevelProducts.ringHom_bijOn_homogeneous`).

The proof lets `K C[*]` act on `⊕_k K C[k]` by left multiplication with objects and evaluates the
action at the class of the unit object.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

namespace GradedScissors

universe u

variable {C : GradedScissors.{u}}

/-- An object of degree `k` seen in degree `k'` for `k = k'`. -/
@[expose]
def objCast {k k' : ℕ} (h : k = k') (U : C.Obj k) : C.Obj k' := h ▸ U

theorem of_lcls_objCast {k k' : ℕ} (h : k = k') (U : C.Obj k) :
    DirectSum.of (fun m => C.Level m) k' (C.lcls (objCast h U)) =
      DirectSum.of (fun m => C.Level m) k (C.lcls U) := by
  subst h
  rfl

theorem iso_objCast {k k' : ℕ} (h : k = k') {U V : C.Obj k} (hUV : C.Iso U V) :
    C.Iso (objCast h U) (objCast h V) := by
  subst h
  exact hUV

/-- A map of objects that preserves the relations induces a homomorphism of Grothendieck
rings. -/
@[expose]
def ringMap (C D : GradedScissors.{u}) (f : ∀ {k}, C.Obj k → D.Obj k)
    (hiso : ∀ {k} {U V : C.Obj k}, C.Iso U V → D.Iso (f U) (f V))
    (hempty : ∀ {k} {U : C.Obj k}, C.IsEmpty U → D.IsEmpty (f U))
    (hunit : ∀ {U : C.Obj 0}, C.IsUnit U → D.IsUnit (f U))
    (hcut : ∀ {k} {U V W : C.Obj k}, C.IsCut U V W → D.IsCut (f U) (f V) (f W))
    (hprod : ∀ {k l} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)},
      C.IsProduct U V W → D.IsProduct (f U) (f V) (f W)) :
    C.Ring →+* D.Ring :=
  (ringConGen (C.Rel ℤ)).lift
    (((ringConGen (D.Rel ℤ)).mk').comp
      (FreeAlgebra.lift ℤ
        (fun g : C.Generator => FreeAlgebra.ι ℤ (⟨g.1, f g.2⟩ : D.Generator))).toRingHom)
    (RingCon.ringConGen_le.mpr fun a b h => by
      change (ringConGen (D.Rel ℤ)).mk' (FreeAlgebra.lift ℤ _ a) =
        (ringConGen (D.Rel ℤ)).mk' (FreeAlgebra.lift ℤ _ b)
      cases h with
      | iso U V h => simpa using mk_eq_of_rel ℤ (.iso _ _ (hiso h))
      | empty U h => simpa using mk_eq_of_rel ℤ (.empty _ (hempty h))
      | unit U h => simpa using mk_eq_of_rel ℤ (.unit _ (hunit h))
      | cut U V W h => simpa using mk_eq_of_rel ℤ (.cut _ _ _ (hcut h))
      | prod U V W h => simpa using mk_eq_of_rel ℤ (.prod _ _ _ (hprod h)))

theorem ringMap_rcls (C D : GradedScissors.{u}) (f : ∀ {k}, C.Obj k → D.Obj k)
    (hiso : ∀ {k} {U V : C.Obj k}, C.Iso U V → D.Iso (f U) (f V))
    (hempty : ∀ {k} {U : C.Obj k}, C.IsEmpty U → D.IsEmpty (f U))
    (hunit : ∀ {U : C.Obj 0}, C.IsUnit U → D.IsUnit (f U))
    (hcut : ∀ {k} {U V W : C.Obj k}, C.IsCut U V W → D.IsCut (f U) (f V) (f W))
    (hprod : ∀ {k l} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)},
      C.IsProduct U V W → D.IsProduct (f U) (f V) (f W)) {k : ℕ} (U : C.Obj k) :
    ringMap C D f hiso hempty hunit hcut hprod (C.rcls U) = D.rcls (f U) := by
  simp [ringMap, rcls]

variable (C)

/-- The natural map `K C[k] → K C[*]`. -/
@[expose]
def levelToRing (k : ℕ) : C.Level k →+ C.Ring :=
  Level.lift (fun U => C.rcls U) (fun _ _ h => rcls_eq_of_iso h) (fun _ _ _ h => rcls_eq_add h)
    (fun _ h => rcls_eq_zero h)

theorem levelToRing_lcls {k : ℕ} (U : C.Obj k) : C.levelToRing k (C.lcls U) = C.rcls U :=
  Level.lift_lcls _ _ _ _ U

/-- Products of objects that are compatible with the relations of the groups `K C[k]`: with
isomorphisms, cuts and empty objects in each factor, with units on both sides, and with the
product relation. -/
structure LevelProducts where
  /-- The product of two objects. -/
  prod : ∀ {k l : ℕ}, C.Obj k → C.Obj l → C.Obj (k + l)
  isProduct : ∀ {k l : ℕ} (U : C.Obj k) (V : C.Obj l), C.IsProduct U V (prod U V)
  /-- A unit object. -/
  unit : C.Obj 0
  isUnit : C.IsUnit unit
  iso_left : ∀ {k l : ℕ} {U U' : C.Obj k} (V : C.Obj l), C.Iso U U' →
    C.lcls (prod U V) = C.lcls (prod U' V)
  iso_right : ∀ {k l : ℕ} (U : C.Obj k) {V V' : C.Obj l}, C.Iso V V' →
    C.lcls (prod U V) = C.lcls (prod U V')
  cut_left : ∀ {k l : ℕ} {U U₁ U₂ : C.Obj k} (V : C.Obj l), C.IsCut U U₁ U₂ →
    C.lcls (prod U V) = C.lcls (prod U₁ V) + C.lcls (prod U₂ V)
  cut_right : ∀ {k l : ℕ} (U : C.Obj k) {V V₁ V₂ : C.Obj l}, C.IsCut V V₁ V₂ →
    C.lcls (prod U V) = C.lcls (prod U V₁) + C.lcls (prod U V₂)
  empty_left : ∀ {k l : ℕ} {U : C.Obj k} (V : C.Obj l), C.IsEmpty U → C.lcls (prod U V) = 0
  empty_right : ∀ {k l : ℕ} (U : C.Obj k) {V : C.Obj l}, C.IsEmpty V → C.lcls (prod U V) = 0
  unit_left : ∀ {l : ℕ} {E : C.Obj 0} (V : C.Obj l), C.IsUnit E →
    C.lcls (objCast (Nat.zero_add l) (prod E V)) = C.lcls V
  unit_right : ∀ {k : ℕ} (U : C.Obj k), C.lcls (objCast (Nat.add_zero k) (prod U unit)) = C.lcls U
  assoc : ∀ {k l m : ℕ} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)} (X : C.Obj m),
    C.IsProduct U V W →
      C.lcls (objCast (Nat.add_assoc k l m) (prod W X)) = C.lcls (prod U (prod V X))

/-- The direct sum `⊕_k K C[k]`. -/
abbrev Graded : Type u := DirectSum ℕ fun k => C.Level k

/-- The map `⊕_k K C[k] → K C[*]`. -/
@[expose]
def fromGraded : C.Graded →+ C.Ring :=
  DirectSum.toAddMonoid fun k => C.levelToRing k

theorem fromGraded_of {k : ℕ} (U : C.Obj k) :
    C.fromGraded (DirectSum.of (fun m => C.Level m) k (C.lcls U)) = C.rcls U := by
  rw [fromGraded, DirectSum.toAddMonoid_of, levelToRing_lcls]

variable {C}

namespace LevelProducts

variable (P : C.LevelProducts)
include P

/-- Left multiplication by an object, `K C[m] → K C[k + m]`. -/
@[expose]
def lmulLevel {k : ℕ} (U : C.Obj k) (m : ℕ) : C.Level m →+ C.Level (k + m) :=
  Level.lift (fun X => C.lcls (P.prod U X)) (fun _ _ h => P.iso_right U h)
    (fun _ _ _ h => P.cut_right U h) (fun _ h => P.empty_right U h)

/-- Left multiplication by an object on `⊕_m K C[m]`. -/
@[expose]
def lmul {k : ℕ} (U : C.Obj k) : AddMonoid.End C.Graded :=
  DirectSum.toAddMonoid fun m => (DirectSum.of (fun m => C.Level m) (k + m)).comp (P.lmulLevel U m)

theorem lmul_of {k m : ℕ} (U : C.Obj k) (X : C.Obj m) :
    P.lmul U (DirectSum.of (fun m => C.Level m) m (C.lcls X)) =
      DirectSum.of (fun m => C.Level m) (k + m) (C.lcls (P.prod U X)) := by
  change DirectSum.toAddMonoid _ (DirectSum.of _ m (C.lcls X)) = _
  rw [DirectSum.toAddMonoid_of]
  change DirectSum.of _ (k + m) (Level.lift _ _ _ _ (C.lcls X)) = _
  rw [Level.lift_lcls]

omit P in
theorem graded_ext {f g : AddMonoid.End C.Graded}
    (h : ∀ (m : ℕ) (X : C.Obj m), f (DirectSum.of (fun m => C.Level m) m (C.lcls X)) =
      g (DirectSum.of (fun m => C.Level m) m (C.lcls X))) : f = g :=
  DirectSum.addHom_ext' fun m => Level.addHom_ext fun X => h m X

/-- The action of the free algebra on `⊕_m K C[m]` by left multiplication. -/
@[expose]
def freeAction : FreeAlgebra ℤ C.Generator →ₐ[ℤ] AddMonoid.End C.Graded :=
  FreeAlgebra.lift ℤ fun g => P.lmul g.2

theorem freeAction_ι (g : C.Generator) : P.freeAction (FreeAlgebra.ι ℤ g) = P.lmul g.2 :=
  FreeAlgebra.lift_ι_apply _ _

/-- The action of `K C[*]` on `⊕_m K C[m]` by left multiplication. -/
@[expose]
def action : C.Ring →+* AddMonoid.End C.Graded :=
  (ringConGen (C.Rel ℤ)).lift P.freeAction.toRingHom
    (RingCon.ringConGen_le.mpr fun a b h => by
      change P.freeAction a = P.freeAction b
      cases h with
      | iso U V h =>
        rw [freeAction_ι, freeAction_ι]
        refine graded_ext fun m X => ?_
        rw [lmul_of, lmul_of, P.iso_left X h]
      | empty U h =>
        rw [freeAction_ι, map_zero]
        refine graded_ext fun m X => ?_
        rw [lmul_of, P.empty_left X h, map_zero]
        rfl
      | unit U h =>
        rw [freeAction_ι, map_one]
        refine graded_ext fun m X => ?_
        rw [lmul_of, ← of_lcls_objCast (Nat.zero_add m), P.unit_left X h]
        rfl
      | cut U V W h =>
        rw [map_add, freeAction_ι, freeAction_ι, freeAction_ι]
        refine graded_ext fun m X => ?_
        change _ = P.lmul V (DirectSum.of _ m (C.lcls X)) + P.lmul W (DirectSum.of _ m (C.lcls X))
        rw [lmul_of, lmul_of, lmul_of, P.cut_left X h, map_add]
      | prod U V W h =>
        rw [map_mul, freeAction_ι, freeAction_ι, freeAction_ι]
        refine graded_ext fun m X => ?_
        change P.lmul W (DirectSum.of _ m (C.lcls X)) =
          P.lmul U (P.lmul V (DirectSum.of _ m (C.lcls X)))
        rw [lmul_of, lmul_of, lmul_of, ← of_lcls_objCast (Nat.add_assoc _ _ m), P.assoc X h])

theorem action_rcls {k : ℕ} (U : C.Obj k) : P.action (C.rcls U) = P.lmul U :=
  (RingCon.lift_mk' _ _).trans (P.freeAction_ι ⟨k, U⟩)

/-- The map `K C[*] → ⊕_k K C[k]`: the action evaluated at the class of the unit. -/
@[expose]
def toGraded : C.Ring →+ C.Graded where
  toFun x := P.action x (DirectSum.of (fun m => C.Level m) 0 (C.lcls P.unit))
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

theorem toGraded_rcls {k : ℕ} (U : C.Obj k) :
    P.toGraded (C.rcls U) = DirectSum.of (fun m => C.Level m) k (C.lcls U) := by
  change P.action (C.rcls U) _ = _
  rw [action_rcls, lmul_of, ← of_lcls_objCast (Nat.add_zero k), P.unit_right]

theorem rcls_mul {k l : ℕ} (U : C.Obj k) (V : C.Obj l) :
    C.rcls U * C.rcls V = C.rcls (P.prod U V) :=
  (rcls_eq_mul (P.isProduct U V)).symm

theorem rcls_unit : C.rcls P.unit = 1 :=
  rcls_eq_one P.isUnit

/-- The classes of objects generate `K C[*]` as a group. -/
theorem closure_rcls :
    AddSubgroup.closure (Set.range fun g : C.Generator => C.rcls g.2) = ⊤ := by
  set G := AddSubgroup.closure (Set.range fun g : C.Generator => C.rcls g.2)
  have hgen : ∀ {k : ℕ} (U : C.Obj k), C.rcls U ∈ G :=
    fun {k} U => AddSubgroup.subset_closure ⟨⟨k, U⟩, rfl⟩
  have hmul : ∀ x y, x ∈ G → y ∈ G → x * y ∈ G := by
    intro x y hx hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨k, U⟩, rfl⟩ := hx
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨⟨l, V⟩, rfl⟩ := hy
        rw [P.rcls_mul]
        exact hgen _
      | zero => rw [mul_zero]; exact G.zero_mem
      | add a b _ _ ha hb => rw [mul_add]; exact G.add_mem ha hb
      | neg a _ ha => convert G.neg_mem ha using 1; exact mul_neg (C.rcls U) a
    | zero => rw [zero_mul]; exact G.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact G.add_mem ha hb
    | neg a _ ha => convert G.neg_mem ha using 1; exact neg_mul a y
  refine (AddSubgroup.eq_top_iff' _).mpr fun x => ?_
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℤ)) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [eq_intCast (algebraMap ℤ (FreeAlgebra ℤ C.Generator)) r, map_intCast, ← zsmul_one,
      ← P.rcls_unit]
    exact G.zsmul_mem (hgen _) r
  | grade1 g => exact hgen g.2
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact G.add_mem ha hb

/-- Two additive maps out of `K C[*]` that agree on the classes of objects are equal. -/
theorem ring_addHom_ext {G : Type*} [AddCommGroup G] {f g : C.Ring →+ G}
    (h : ∀ {k : ℕ} (U : C.Obj k), f (C.rcls U) = g (C.rcls U)) : f = g :=
  AddMonoidHom.eq_of_eqOn_dense P.closure_rcls fun _ ⟨x, hx⟩ => hx ▸ h x.2

/-- `K C[*]` is the direct sum of the groups `K C[k]`. -/
@[expose]
def ringEquiv : C.Ring ≃+ C.Graded where
  toFun := P.toGraded
  invFun := C.fromGraded
  left_inv x := by
    have : C.fromGraded.comp P.toGraded = AddMonoidHom.id _ :=
      P.ring_addHom_ext fun U => by
        rw [AddMonoidHom.comp_apply, toGraded_rcls, fromGraded_of, AddMonoidHom.id_apply]
    exact DFunLike.congr_fun this x
  right_inv v := by
    have : P.toGraded.comp C.fromGraded = AddMonoidHom.id _ :=
      DirectSum.addHom_ext' fun k => Level.addHom_ext fun U => by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, fromGraded_of, toGraded_rcls,
          AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    exact DFunLike.congr_fun this v
  map_add' := P.toGraded.map_add

theorem toGraded_levelToRing (k : ℕ) :
    P.toGraded.comp (C.levelToRing k) = DirectSum.of (fun m => C.Level m) k :=
  Level.addHom_ext fun U => by rw [AddMonoidHom.comp_apply, levelToRing_lcls, toGraded_rcls]

/-- The natural map `K C[k] → K C[*]` is injective. -/
theorem levelToRing_injective (k : ℕ) : Function.Injective (C.levelToRing k) := by
  intro x y h
  have := congrArg P.toGraded h
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, toGraded_levelToRing] at this
  exact DirectSum.of_injective k this

end LevelProducts

theorem Level.closure_lcls (k : ℕ) :
    AddSubgroup.closure (Set.range fun U : C.Obj k => C.lcls U) = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).mpr fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on with
    | zero => exact AddSubgroup.zero_mem _
    | of U => exact AddSubgroup.subset_closure ⟨U, rfl⟩
    | neg a ha =>
      rw [QuotientAddGroup.mk_neg]
      exact AddSubgroup.neg_mem _ ha
    | add a b ha hb =>
      rw [QuotientAddGroup.mk_add]
      exact AddSubgroup.add_mem _ ha hb

theorem levelToRing_range (k : ℕ) : (C.levelToRing k).range = C.ringHomogeneous k := by
  rw [AddMonoidHom.range_eq_map, ← Level.closure_lcls, AddMonoidHom.map_closure, ringHomogeneous,
    ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply, levelToRing_lcls]

namespace LevelProducts

variable (P : C.LevelProducts)
include P

/-- The homogeneous part of degree `k` of `K C[*]`, the subgroup generated by the classes of
degree `k`, is the Grothendieck group `K C[k]` of the category `C[k]`. -/
@[expose]
def levelEquivHomogeneous (k : ℕ) : C.Level k ≃+ C.ringHomogeneous k :=
  (AddMonoidHom.ofInjective (P.levelToRing_injective k)).trans
    (AddEquiv.addSubgroupCongr (levelToRing_range k))

omit P in
/-- A ring homomorphism `K C[*] → K D[*]` that sends the class of every object of degree `k` to
the image of its class under a bijection `K C[k] → K D[k]` is a bijection between the homogeneous
parts of degree `k`. -/
theorem ringHom_bijOn_homogeneous {D : GradedScissors.{u}} (Q : D.LevelProducts) {k : ℕ}
    (f : C.Ring →+* D.Ring) (g : C.Level k →+ D.Level k) (hg : Function.Bijective g)
    (hfg : ∀ U : C.Obj k, f (C.rcls U) = D.levelToRing k (g (C.lcls U))) :
    Set.BijOn f (C.ringHomogeneous k) (D.ringHomogeneous k) := by
  have hcomp : f.toAddMonoidHom.comp (C.levelToRing k) = (D.levelToRing k).comp g :=
    Level.addHom_ext fun U => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, levelToRing_lcls]
      exact hfg U
  have hC : (C.ringHomogeneous k : Set C.Ring) = Set.range (C.levelToRing k) := by
    rw [← levelToRing_range]; rfl
  have hD : (D.ringHomogeneous k : Set D.Ring) = Set.range (D.levelToRing k) := by
    rw [← levelToRing_range]; rfl
  rw [hC, hD]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨g x, (DFunLike.congr_fun hcomp x).symm⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    have hx := DFunLike.congr_fun hcomp x
    have hy := DFunLike.congr_fun hcomp y
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at hx hy
    change f _ = f _ at h
    rw [show f (C.levelToRing k x) = _ from hx, show f (C.levelToRing k y) = _ from hy] at h
    rw [hg.1 (Q.levelToRing_injective k h)]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hg.2 y
    exact ⟨C.levelToRing k x, ⟨x, rfl⟩, DFunLike.congr_fun hcomp x⟩

end LevelProducts

end GradedScissors

end IntegrationTCVF.Section3
