module

public import TCVFSection3.LevelSemigroups
public import TCVFSection3.FiniteInclusion
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The Grothendieck semiring as the direct sum of the semigroups `K₊ C[k]`

This is the analogue for the Grothendieck semirings of module `GradedPresentation`. For a
presentation `C` of graded Grothendieck semirings with products that are compatible with the
relations of the semigroups `K₊ C[k]` (`GradedScissors.PlusProducts`), the semiring `K₊ C[*]` is the
direct sum `⊕_k K₊ C[k]` of the Grothendieck semigroups of the categories `C[k]`
(`GradedScissors.PlusProducts.semiringEquiv`): `K₊ C[*]` acts on `⊕_k K₊ C[k]` by left
multiplication, and evaluating the action at the class of the unit inverts the natural map
`⊕_k K₊ C[k] → K₊ C[*]`. Hence `K₊ C[k] → K₊ C[*]` is injective with image the homogeneous part
of degree `k` (`GradedScissors.PlusProducts.levelPlusEquivHomogeneous`), and `K₊ C[*]` is the
internal direct sum of its homogeneous parts (`GradedScissors.PlusProducts.isInternal_homogeneous`)
and a graded semiring (`GradedScissors.PlusProducts.gradedMonoid_homogeneous`).

When the products of classes are classes and `1` is a class, the homogeneous parts are closed under
products (`GradedScissors.gradedMonoid_homogeneous_of`) and every element is a sum of homogeneous
elements (`GradedScissors.mem_iSup_homogeneous`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

namespace GradedScissors

universe u

variable {C : GradedScissors.{u}}

theorem of_lpcls_objCast {k k' : ℕ} (h : k = k') (U : C.Obj k) :
    DirectSum.of (fun m => C.LevelPlus m) k' (C.lpcls (objCast h U)) =
      DirectSum.of (fun m => C.LevelPlus m) k (C.lpcls U) := by
  subst h
  rfl

variable (C)

/-- Products of objects that are compatible with the relations of the semigroups `K₊ C[k]`: with
isomorphisms, cuts and empty objects in each factor, with units on both sides, and with the
product relation. -/
structure PlusProducts where
  /-- The product of two objects. -/
  prod : ∀ {k l : ℕ}, C.Obj k → C.Obj l → C.Obj (k + l)
  isProduct : ∀ {k l : ℕ} (U : C.Obj k) (V : C.Obj l), C.IsProduct U V (prod U V)
  /-- A unit object. -/
  unit : C.Obj 0
  isUnit : C.IsUnit unit
  iso_left : ∀ {k l : ℕ} {U U' : C.Obj k} (V : C.Obj l), C.Iso U U' →
    C.lpcls (prod U V) = C.lpcls (prod U' V)
  iso_right : ∀ {k l : ℕ} (U : C.Obj k) {V V' : C.Obj l}, C.Iso V V' →
    C.lpcls (prod U V) = C.lpcls (prod U V')
  cut_left : ∀ {k l : ℕ} {U U₁ U₂ : C.Obj k} (V : C.Obj l), C.IsCut U U₁ U₂ →
    C.lpcls (prod U V) = C.lpcls (prod U₁ V) + C.lpcls (prod U₂ V)
  cut_right : ∀ {k l : ℕ} (U : C.Obj k) {V V₁ V₂ : C.Obj l}, C.IsCut V V₁ V₂ →
    C.lpcls (prod U V) = C.lpcls (prod U V₁) + C.lpcls (prod U V₂)
  empty_left : ∀ {k l : ℕ} {U : C.Obj k} (V : C.Obj l), C.IsEmpty U → C.lpcls (prod U V) = 0
  empty_right : ∀ {k l : ℕ} (U : C.Obj k) {V : C.Obj l}, C.IsEmpty V → C.lpcls (prod U V) = 0
  unit_left : ∀ {l : ℕ} {E : C.Obj 0} (V : C.Obj l), C.IsUnit E →
    C.lpcls (objCast (Nat.zero_add l) (prod E V)) = C.lpcls V
  unit_right : ∀ {k : ℕ} (U : C.Obj k),
    C.lpcls (objCast (Nat.add_zero k) (prod U unit)) = C.lpcls U
  assoc : ∀ {k l m : ℕ} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)} (X : C.Obj m),
    C.IsProduct U V W →
      C.lpcls (objCast (Nat.add_assoc k l m) (prod W X)) = C.lpcls (prod U (prod V X))

/-- The direct sum `⊕_k K₊ C[k]`. -/
abbrev PlusGraded : Type u := DirectSum ℕ fun k => C.LevelPlus k

/-- The natural map `K₊ C[k] → K₊ C[*]`. -/
@[expose]
def levelPlusToSemiring (k : ℕ) : C.LevelPlus k →+ C.Semiring :=
  LevelPlus.lift (fun U => C.cls U) (fun _ _ h => cls_eq_of_iso h) (fun _ _ _ h => cls_eq_add h)
    (fun _ h => cls_eq_zero h)

theorem levelPlusToSemiring_lpcls {k : ℕ} (U : C.Obj k) :
    C.levelPlusToSemiring k (C.lpcls U) = C.cls U :=
  LevelPlus.lift_lpcls _ _ _ _ U

/-- The natural map `⊕_k K₊ C[k] → K₊ C[*]`. -/
@[expose]
def fromPlusGraded : C.PlusGraded →+ C.Semiring :=
  DirectSum.toAddMonoid fun k => C.levelPlusToSemiring k

theorem fromPlusGraded_of {k : ℕ} (U : C.Obj k) :
    C.fromPlusGraded (DirectSum.of (fun m => C.LevelPlus m) k (C.lpcls U)) = C.cls U := by
  rw [fromPlusGraded, DirectSum.toAddMonoid_of, levelPlusToSemiring_lpcls]

variable {C}

namespace PlusProducts

variable (P : C.PlusProducts)
include P

/-- Left multiplication by the class of `U`, `K₊ C[m] → K₊ C[k + m]`. -/
@[expose]
def lmulLevel {k : ℕ} (U : C.Obj k) (m : ℕ) : C.LevelPlus m →+ C.LevelPlus (k + m) :=
  LevelPlus.lift (fun X => C.lpcls (P.prod U X)) (fun _ _ h => P.iso_right U h)
    (fun _ _ _ h => P.cut_right U h) (fun _ h => P.empty_right U h)

/-- Left multiplication by the class of `U` on `⊕_k K₊ C[k]`. -/
@[expose]
def lmul {k : ℕ} (U : C.Obj k) : AddMonoid.End C.PlusGraded :=
  DirectSum.toAddMonoid fun m =>
    (DirectSum.of (fun m => C.LevelPlus m) (k + m)).comp (P.lmulLevel U m)

theorem lmul_of {k m : ℕ} (U : C.Obj k) (X : C.Obj m) :
    P.lmul U (DirectSum.of (fun m => C.LevelPlus m) m (C.lpcls X)) =
      DirectSum.of (fun m => C.LevelPlus m) (k + m) (C.lpcls (P.prod U X)) := by
  change DirectSum.toAddMonoid _ (DirectSum.of _ m (C.lpcls X)) = _
  rw [DirectSum.toAddMonoid_of]
  change DirectSum.of _ (k + m) (LevelPlus.lift _ _ _ _ (C.lpcls X)) = _
  rw [LevelPlus.lift_lpcls]

omit P in
theorem graded_ext {f g : AddMonoid.End C.PlusGraded}
    (h : ∀ (m : ℕ) (X : C.Obj m), f (DirectSum.of (fun m => C.LevelPlus m) m (C.lpcls X)) =
      g (DirectSum.of (fun m => C.LevelPlus m) m (C.lpcls X))) : f = g :=
  DirectSum.addHom_ext' fun m => LevelPlus.addHom_ext fun X => h m X

/-- The action of the free algebra on the generators on `⊕_k K₊ C[k]`. -/
@[expose]
def freeAction : FreeAlgebra ℕ C.Generator →ₐ[ℕ] AddMonoid.End C.PlusGraded :=
  FreeAlgebra.lift ℕ fun g => P.lmul g.2

theorem freeAction_ι (g : C.Generator) : P.freeAction (FreeAlgebra.ι ℕ g) = P.lmul g.2 :=
  FreeAlgebra.lift_ι_apply _ _

/-- The action of `K₊ C[*]` on `⊕_k K₊ C[k]` by left multiplication. -/
@[expose]
def action : C.Semiring →+* AddMonoid.End C.PlusGraded :=
  (ringConGen (C.Rel ℕ)).lift P.freeAction.toRingHom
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
        rw [lmul_of, ← of_lpcls_objCast (Nat.zero_add m), P.unit_left X h]
        rfl
      | cut U V W h =>
        rw [map_add, freeAction_ι, freeAction_ι, freeAction_ι]
        refine graded_ext fun m X => ?_
        change _ = P.lmul V (DirectSum.of _ m (C.lpcls X)) + P.lmul W (DirectSum.of _ m (C.lpcls X))
        rw [lmul_of, lmul_of, lmul_of, P.cut_left X h, map_add]
      | prod U V W h =>
        rw [map_mul, freeAction_ι, freeAction_ι, freeAction_ι]
        refine graded_ext fun m X => ?_
        change P.lmul W (DirectSum.of _ m (C.lpcls X)) =
          P.lmul U (P.lmul V (DirectSum.of _ m (C.lpcls X)))
        rw [lmul_of, lmul_of, lmul_of, ← of_lpcls_objCast (Nat.add_assoc _ _ m), P.assoc X h])

theorem action_cls {k : ℕ} (U : C.Obj k) : P.action (C.cls U) = P.lmul U :=
  (RingCon.lift_mk' _ _).trans (P.freeAction_ι ⟨k, U⟩)

/-- The map `K₊ C[*] → ⊕_k K₊ C[k]`: the action evaluated at the class of the unit. -/
@[expose]
def toPlusGraded : C.Semiring →+ C.PlusGraded where
  toFun x := P.action x (DirectSum.of (fun m => C.LevelPlus m) 0 (C.lpcls P.unit))
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

theorem toPlusGraded_cls {k : ℕ} (U : C.Obj k) :
    P.toPlusGraded (C.cls U) = DirectSum.of (fun m => C.LevelPlus m) k (C.lpcls U) := by
  change P.action (C.cls U) _ = _
  rw [action_cls, lmul_of, ← of_lpcls_objCast (Nat.add_zero k), P.unit_right]

/-- The products of classes are classes. -/
theorem exists_mul {k l : ℕ} (U : C.Obj k) (V : C.Obj l) :
    ∃ W : C.Obj (k + l), C.cls U * C.cls V = C.cls W :=
  ⟨P.prod U V, (cls_eq_mul (P.isProduct U V)).symm⟩

theorem cls_unit : C.cls P.unit = 1 :=
  cls_eq_one P.isUnit

/-- The classes of objects generate `K₊ C[*]` as a monoid. -/
theorem closure_cls :
    AddSubmonoid.closure (Set.range fun g : C.Generator => C.cls g.2) = ⊤ := by
  refine (AddSubmonoid.eq_top_iff' _).mpr fun x => ?_
  obtain ⟨n, g, rfl⟩ := exists_sum_cls C (fun U V => P.exists_mul U V) P.unit P.cls_unit x
  exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure ⟨g i, rfl⟩

/-- Two additive maps out of `K₊ C[*]` that agree on the classes of objects are equal. -/
theorem semiring_addHom_ext {G : Type*} [AddCommMonoid G] {f g : C.Semiring →+ G}
    (h : ∀ {k : ℕ} (U : C.Obj k), f (C.cls U) = g (C.cls U)) : f = g :=
  AddMonoidHom.eq_of_eqOn_denseM P.closure_cls fun _ ⟨x, hx⟩ => hx ▸ h x.2

/-- `K₊ C[*]` is the direct sum of the semigroups `K₊ C[k]`. -/
@[expose]
def semiringEquiv : C.Semiring ≃+ C.PlusGraded where
  toFun := P.toPlusGraded
  invFun := C.fromPlusGraded
  left_inv x := by
    have : C.fromPlusGraded.comp P.toPlusGraded = AddMonoidHom.id _ :=
      P.semiring_addHom_ext fun U => by
        rw [AddMonoidHom.comp_apply, toPlusGraded_cls, fromPlusGraded_of, AddMonoidHom.id_apply]
    exact DFunLike.congr_fun this x
  right_inv v := by
    have : P.toPlusGraded.comp C.fromPlusGraded = AddMonoidHom.id _ :=
      DirectSum.addHom_ext' fun k => LevelPlus.addHom_ext fun U => by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, fromPlusGraded_of, toPlusGraded_cls,
          AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    exact DFunLike.congr_fun this v
  map_add' := P.toPlusGraded.map_add

theorem toPlusGraded_levelPlusToSemiring (k : ℕ) :
    P.toPlusGraded.comp (C.levelPlusToSemiring k) = DirectSum.of (fun m => C.LevelPlus m) k :=
  LevelPlus.addHom_ext fun U => by
    rw [AddMonoidHom.comp_apply, levelPlusToSemiring_lpcls, toPlusGraded_cls]

/-- The natural map `K₊ C[k] → K₊ C[*]` is injective. -/
theorem levelPlusToSemiring_injective (k : ℕ) :
    Function.Injective (C.levelPlusToSemiring k) := by
  intro x y h
  have := congrArg P.toPlusGraded h
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    toPlusGraded_levelPlusToSemiring] at this
  exact DirectSum.of_injective k this

end PlusProducts

theorem LevelPlus.closure_lpcls (k : ℕ) :
    AddSubmonoid.closure (Set.range fun U : C.Obj k => C.lpcls U) = ⊤ := by
  refine (AddSubmonoid.eq_top_iff' _).mpr fun x => ?_
  induction x using AddCon.induction_on with
  | H s =>
    induction s using Multiset.induction_on with
    | empty => exact AddSubmonoid.zero_mem _
    | cons U s ih =>
      rw [← Multiset.singleton_add, AddCon.coe_add]
      exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ⟨U, rfl⟩) ih

/-- The image of `K₊ C[k] → K₊ C[*]` is the homogeneous part of degree `k`. -/
theorem levelPlusToSemiring_mrange (k : ℕ) :
    AddMonoidHom.mrange (C.levelPlusToSemiring k) = C.homogeneous k := by
  rw [AddMonoidHom.mrange_eq_map, ← LevelPlus.closure_lpcls, AddMonoidHom.map_mclosure, homogeneous,
    ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply, levelPlusToSemiring_lpcls]

namespace PlusProducts

variable (P : C.PlusProducts)
include P

/-- The homogeneous part of degree `k` of `K₊ C[*]`, the submonoid generated by the classes of
degree `k`, is the Grothendieck semigroup `K₊ C[k]` of the category `C[k]`. -/
@[expose]
def levelPlusEquivHomogeneous (k : ℕ) : C.LevelPlus k ≃+ C.homogeneous k :=
  (AddEquiv.ofBijective (C.levelPlusToSemiring k).mrangeRestrict
    ⟨fun _ _ h => P.levelPlusToSemiring_injective k (congrArg Subtype.val h),
      (C.levelPlusToSemiring k).mrangeRestrict_surjective⟩).trans
    (AddEquiv.addSubmonoidCongr (levelPlusToSemiring_mrange k))

theorem coe_levelPlusEquivHomogeneous {k : ℕ} (x : C.LevelPlus k) :
    ((P.levelPlusEquivHomogeneous k x : C.homogeneous k) : C.Semiring) =
      C.levelPlusToSemiring k x :=
  rfl

theorem levelPlusToSemiring_levelPlusEquivHomogeneous_symm {k : ℕ} (y : C.homogeneous k) :
    C.levelPlusToSemiring k ((P.levelPlusEquivHomogeneous k).symm y) = y := by
  rw [← coe_levelPlusEquivHomogeneous, AddEquiv.apply_symm_apply]

/-- **`K₊ C[*]` is the internal direct sum of its homogeneous parts.** -/
theorem isInternal_homogeneous : DirectSum.IsInternal C.homogeneous := by
  let e := DirectSum.map fun k => (P.levelPlusEquivHomogeneous k).toAddMonoidHom
  let e' := DirectSum.map fun k => (P.levelPlusEquivHomogeneous k).symm.toAddMonoidHom
  have h1 : (DirectSum.coeAddMonoidHom C.homogeneous).comp e = C.fromPlusGraded :=
    DirectSum.addHom_ext' fun k => LevelPlus.addHom_ext fun U => by
      simp only [AddMonoidHom.comp_apply, e, DirectSum.map_of, DirectSum.coeAddMonoidHom_of,
        fromPlusGraded_of]
      exact levelPlusToSemiring_lpcls C U
  have h2 : e.comp e' = AddMonoidHom.id _ :=
    DirectSum.addHom_ext' fun k => AddMonoidHom.ext fun x => by simp [e, e']
  have h3 : e'.comp e = AddMonoidHom.id _ :=
    DirectSum.addHom_ext' fun k => AddMonoidHom.ext fun x => by simp [e, e']
  have he : Function.Bijective e :=
    ⟨Function.LeftInverse.injective (g := e') (DFunLike.congr_fun h3),
      Function.RightInverse.surjective (g := e') (DFunLike.congr_fun h2)⟩
  have hf : Function.Bijective C.fromPlusGraded := P.semiringEquiv.symm.bijective
  rw [← h1, AddMonoidHom.coe_comp] at hf
  exact (Function.Bijective.of_comp_iff _ he).mp hf

end PlusProducts

/-! ### Homogeneous parts -/

variable (C)

theorem cls_mem_homogeneous {k : ℕ} (U : C.Obj k) : C.cls U ∈ C.homogeneous k :=
  AddSubmonoid.subset_closure ⟨U, rfl⟩

variable {C} in
/-- An additive map that sends the classes of degree `k` to elements of degree `k` preserves the
homogeneous parts of degree `k`. -/
theorem mapsTo_homogeneous {D : GradedScissors.{u}} {Fn : Type*} [FunLike Fn C.Semiring D.Semiring]
    [AddMonoidHomClass Fn C.Semiring D.Semiring] (f : Fn) {k : ℕ}
    (h : ∀ U : C.Obj k, f (C.cls U) ∈ D.homogeneous k) :
    Set.MapsTo f (C.homogeneous k) (D.homogeneous k) := by
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨U, rfl⟩ := hx
    exact h U
  | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact AddSubmonoid.add_mem _ hx hy

/-- If the products of classes are classes and `1` is a class, the homogeneous parts make
`K₊ C[*]` a graded monoid. -/
theorem gradedMonoid_homogeneous_of
    (hmul : ∀ {k l : ℕ} (U : C.Obj k) (V : C.Obj l), ∃ W : C.Obj (k + l),
      C.cls U * C.cls V = C.cls W)
    (U1 : C.Obj 0) (h1 : C.cls U1 = 1) : SetLike.GradedMonoid C.homogeneous where
  one_mem := h1 ▸ C.cls_mem_homogeneous U1
  mul_mem := by
    intro i j a b ha hb
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨U, rfl⟩ := hx
      induction hb using AddSubmonoid.closure_induction with
      | mem y hy =>
        obtain ⟨V, rfl⟩ := hy
        obtain ⟨W, hW⟩ := hmul U V
        rw [hW]
        exact C.cls_mem_homogeneous W
      | zero => rw [mul_zero]; exact AddSubmonoid.zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact AddSubmonoid.add_mem _ ha hb
    | zero => rw [zero_mul]; exact AddSubmonoid.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact AddSubmonoid.add_mem _ ha hb

/-- If the products of classes are classes and `1` is a class, every element of `K₊ C[*]` is a sum
of homogeneous elements. -/
theorem mem_iSup_homogeneous
    (hmul : ∀ {k l : ℕ} (U : C.Obj k) (V : C.Obj l), ∃ W : C.Obj (k + l),
      C.cls U * C.cls V = C.cls W)
    (U1 : C.Obj 0) (h1 : C.cls U1 = 1) (x : C.Semiring) : x ∈ ⨆ k, C.homogeneous k := by
  obtain ⟨n, g, rfl⟩ := exists_sum_cls C hmul U1 h1 x
  exact AddSubmonoid.sum_mem _ fun i _ =>
    AddSubmonoid.mem_iSup_of_mem (g i).1 (C.cls_mem_homogeneous (g i).2)

variable {C}

/-- **`K₊ C[*]` with its homogeneous parts is a graded semiring.** -/
theorem PlusProducts.gradedMonoid_homogeneous (P : C.PlusProducts) :
    SetLike.GradedMonoid C.homogeneous :=
  gradedMonoid_homogeneous_of C P.exists_mul P.unit P.cls_unit

end GradedScissors

end IntegrationTCVF.Section3
