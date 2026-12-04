module

public import TCVFSection3.VFProductObjects
public import TCVFSection3.GradedPresentation

/-!
# The graded Grothendieck semirings and rings of `μVF` and `μΓVF`

The presentations `muVF S` and `muGammaVF S` of `K₊ μVF[*]` and `K₊ μΓVF[*]` (Definition 3.4,
Remark 3.5 and the paragraph after Definition 3.14), in the canonical structure: the objects of
degree `k`, their isomorphisms, the empty objects, the units of degree `0` (one point with the
volume form `1`), the cuts into two definable parts, and the products `(A × B, ω σ)` of module
`VFProductObjects`.

* Under the inputs of Remark 3.5, isomorphism is an equivalence relation
  (`MuVFObject.isomorphic_equivalence`), and two objects are isomorphic exactly when they are
  isomorphic in the groupoid `μVF[k]/∼` of Remark 3.5 (`muVF_iso_iff_quotient`); so the relation
  `Iso` of the presentation is isomorphism in that groupoid, from which the Grothendieck semigroup
  is formed.
* The products are compatible, up to classes in the groups `K μVF[k]`, with isomorphisms, cuts,
  empty objects, the unit and the product relation (`muVFProducts`, a
  `GradedScissors.LevelProducts`): a cut of a factor cuts the product
  (`MuVFObject.isCut_prod_left`, `MuVFObject.isCut_prod_right`), a unit object is isomorphic to
  the point `onePointVF` with the volume form `1` (`MuVFObject.isomorphic_onePointVF`), which is a
  unit on both sides, and `(U × V) × X ≅ U × (V × X)` (`MuVFObject.isomorphic_prod_assoc`), all by
  reindexings of the coordinates.
* Hence `K μVF[*]` is the direct sum of the groups `K μVF[k]` (`muVFRingEquiv`), and `K μVF[k]` is
  the homogeneous part of degree `k` of `K μVF[*]` (`muVFLevelEquiv`): these are the graded rings
  of the paragraph after Definition 3.14.

The same holds for `μΓVF` (`muGammaVFProducts`, `muGammaVFRingEquiv`, `muGammaVFLevelEquiv`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open CategoryTheory

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-! ### The presentations -/

variable (S) in
/-- The presentation of `K₊ μVF[*]` (Definition 3.4 and the paragraph after Definition 3.14). -/
@[expose]
def muVF : GradedScissors where
  Obj k := MuVFObject M₀ S k
  Iso U V := U.Isomorphic V
  IsEmpty U := U.carrier = ∅
  IsUnit U := ∃ x, U.carrier = {x} ∧ ∀ y, U.form y = 1
  IsCut U V W := ∃ (A B : MixedSet O _ U.rvArity) (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier),
    Disjoint A B ∧ A ∪ B = U.carrier ∧ (U.restrict A hA hAU).Isomorphic V ∧
      (U.restrict B hB hBU).Isomorphic W
  IsProduct U V W := (U.prod V).Isomorphic W

variable (S) in
/-- The presentation of `K₊ μΓVF[*]` (Definition 3.4 and the paragraph after Definition 3.14). -/
@[expose]
def muGammaVF : GradedScissors where
  Obj k := MuGammaVFObject M₀ S k
  Iso U V := U.Isomorphic V
  IsEmpty U := U.carrier = ∅
  IsUnit U := ∃ x, U.carrier = {x} ∧ ∀ y, U.form y = 1
  IsCut U V W := ∃ (A B : MixedSet O _ U.rvArity) (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier),
    Disjoint A B ∧ A ∪ B = U.carrier ∧ (U.restrict A hA hAU).Isomorphic V ∧
      (U.restrict B hB hBU).Isomorphic W
  IsProduct U V W := (U.prod V).Isomorphic W

/-! ### Isomorphism -/

/-- Isomorphism of `μVF[k]` is an equivalence relation (Remark 3.5). -/
theorem MuVFObject.isomorphic_equivalence (I : MuVFInputs S) {k : ℕ} :
    Equivalence (fun U V : MuVFObject M₀ S k => U.Isomorphic V) :=
  ⟨fun U => ⟨MuVFObject.Hom.refl I U⟩, fun ⟨F⟩ => ⟨F.symm I⟩, fun ⟨F⟩ ⟨G⟩ => ⟨F.comp I G⟩⟩

/-- Isomorphism of `μΓVF[k]` is an equivalence relation (Remark 3.5). -/
theorem MuGammaVFObject.isomorphic_equivalence (I : MuVFInputs S) {k : ℕ} :
    Equivalence (fun U V : MuGammaVFObject M₀ S k => U.Isomorphic V) :=
  ⟨fun U => ⟨MuGammaVFObject.Hom.refl I U⟩, fun ⟨F⟩ => ⟨F.symm I⟩, fun ⟨F⟩ ⟨G⟩ => ⟨F.comp I G⟩⟩

/-- The isomorphisms of the presentation `muVF S` are the isomorphisms of the groupoid
`μVF[k]/∼` of Remark 3.5. -/
theorem muVF_iso_iff_quotient [Fact (MuVFInputs S)] {k : ℕ} (U V : MuVFObject M₀ S k) :
    (muVF S).Iso U V ↔
      IsIsomorphic (C := CategoryTheory.Quotient (muVFRel (S := S) (k := k))) ⟨U⟩ ⟨V⟩ :=
  (MuVFObject.isIsomorphic_quotient_iff U V).symm

/-- The isomorphisms of the presentation `muGammaVF S` are the isomorphisms of the groupoid
`μΓVF[k]/∼` of Remark 3.5. -/
theorem muGammaVF_iso_iff_quotient [Fact (MuVFInputs S)] {k : ℕ} (U V : MuGammaVFObject M₀ S k) :
    (muGammaVF S).Iso U V ↔
      IsIsomorphic (C := CategoryTheory.Quotient (muGammaVFRel (S := S) (k := k))) ⟨U⟩ ⟨V⟩ :=
  (MuGammaVFObject.isIsomorphic_quotient_iff U V).symm

/-! ### Units -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `VF^0 × RV₀^0` is a single point. -/
theorem mixedSet_univ_zero_eq :
    (univ : MixedSet O 0 0) = {mixedPoint Fin.elim0 Fin.elim0} :=
  eq_singleton_iff_unique_mem.mpr
    ⟨mem_univ _, fun _ _ => funext fun s => funext fun i => by cases s <;> exact i.elim0⟩

/-- A point of degree `0` with the volume form `1` is a unit of `K₊ μVF[*]`. -/
theorem MuVFObject.point_isUnit {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (h1 : t = 1) :
    (muVF S).IsUnit (MuVFObject.point t ht ht0) :=
  ⟨_, mixedSet_univ_zero_eq, fun _ => h1⟩

/-- A point of degree `0` with the volume form `vrv(t) = 1` is a unit of `K₊ μΓVF[*]`. -/
theorem MuGammaVFObject.point_isUnit {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (h1 : signedLabel O hO.out t = 1) : (muGammaVF S).IsUnit (MuGammaVFObject.point t ht ht0) :=
  ⟨_, mixedSet_univ_zero_eq, fun _ => h1⟩

/-- The point with the volume form `1`, the unit of `K₊ μVF[*]`. -/
@[expose]
def onePointVF : MuVFObject M₀ S 0 :=
  MuVFObject.point 1 one_mem_base (WithZero.coe_ne_zero : (1 : RV0 O) ≠ 0)

/-- The point with the volume form `vrv(1) = 1`, the unit of `K₊ μΓVF[*]`. -/
@[expose]
def onePointGammaVF : MuGammaVFObject M₀ S 0 :=
  MuGammaVFObject.point 1 one_mem_base (WithZero.coe_ne_zero : (1 : RV0 O) ≠ 0)

theorem onePointVF_isUnit : (muVF S).IsUnit (onePointVF (S := S)) :=
  MuVFObject.point_isUnit _ _ rfl

theorem onePointGammaVF_isUnit : (muGammaVF S).IsUnit (onePointGammaVF (S := S)) :=
  MuGammaVFObject.point_isUnit _ _ signedLabel_one

/-- The graph of the map from a one-point set of degree `0` onto the point of `VF^0 × RV₀^0`. -/
theorem definable_toPoint {r : ℕ} {A : MixedSet O 0 r} (hA : SortedDefinableOver M₀ S.carrier A)
    (F : A → (univ : MixedSet O 0 0)) :
    DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ A, (F ⟨a, h⟩).val = b) := by
  unfold DefinableRelation
  convert hA.pullback_relabel (fun _ => Sum.inl) using 1
  ext a
  exact ⟨fun ⟨h, _⟩ => h,
    fun h => ⟨h, funext fun s => funext fun i => by cases s <;> exact i.elim0⟩⟩

/-- The equivalence of a one-point set with the point of `VF^0 × RV₀^0`. -/
@[expose]
def singletonEquivPoint {r : ℕ} {A : MixedSet O 0 r} {x} (hx : A = {x}) :
    A ≃ (univ : MixedSet O 0 0) where
  toFun _ := ⟨mixedPoint Fin.elim0 Fin.elim0, mem_univ _⟩
  invFun _ := ⟨x, hx ▸ rfl⟩
  left_inv y := Subtype.ext (hx ▸ y.2 : y.1 ∈ ({x} : Set _)).symm
  right_inv _ := Subtype.ext (funext fun s => funext fun i => by cases s <;> exact i.elim0)

/-- Every unit object of `μVF[0]` is isomorphic to the point with the volume form `1`. -/
theorem MuVFObject.isomorphic_onePointVF {E : MuVFObject M₀ S 0} (hE : (muVF S).IsUnit E) :
    E.Isomorphic (onePointVF (S := S)) := by
  obtain ⟨x, hx, hform⟩ := hE
  exact MuVFObject.isomorphic_of_degree_zero E _ (singletonEquivPoint hx)
    (definable_toPoint E.definable _) fun y => hform y

/-- Every unit object of `μΓVF[0]` is isomorphic to the point with the volume form `1`. -/
theorem MuGammaVFObject.isomorphic_onePointGammaVF {E : MuGammaVFObject M₀ S 0}
    (hE : (muGammaVF S).IsUnit E) : E.Isomorphic (onePointGammaVF (S := S)) := by
  obtain ⟨x, hx, hform⟩ := hE
  exact MuGammaVFObject.isomorphic_of_degree_zero E _ (singletonEquivPoint hx)
    (definable_toPoint E.definable _) fun y => (hform y).trans signedLabel_one.symm

/-! ### Reindexing by the identity permutation

Identities of volume forms for the reindexing isomorphisms (`MuVFObject.isomorphic_of_reindex`). -/

namespace VFReindex

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `rv(sgn 1) = 1`. -/
theorem rv_sign_one {n : ℕ} :
    rv O (((Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) : ℤˣ) : ℤ) : K) = 1 := by
  simp

/-- `vv(sgn 1) = 1`. -/
theorem signedValuation_sign_one {n : ℕ} :
    signedValuation O hO.out (((Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) : ℤˣ) : ℤ) : K) = 1 := by
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The identity of volume forms of a reindexing with `σ = 1`. -/
theorem rv_form_aux {a b c : RV0 O} (h : a = b) (hc : c = 1) : a = b * c := by
  rw [hc, h]
  exact (mul_one (M := RV0 O) _).symm

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The identity of `Γ`-volume forms of a reindexing with `σ = 1`. -/
theorem gamma_form_aux {a b : SignedValueGroup O} {c : WithZero (SignedValueGroup O)} (h : a = b)
    (hc : c = 1) : (a : WithZero (SignedValueGroup O)) = b * c := by
  rw [hc, h, mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The identity of volume forms of a reindexing with `σ = 1` and three factors. -/
theorem rv_form_assoc_aux {u v w u' v' w' c : RV0 O} (hu : u = u') (hv : v = v') (hw : w = w')
    (hc : c = 1) : u * v * w = u' * (v' * w') * c := by
  subst hu hv hw hc
  rw [mul_one (M := RV0 O), mul_assoc (G := RV0 O)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The identity of `Γ`-volume forms of a reindexing with `σ = 1` and three factors. -/
theorem gamma_form_assoc_aux {u v w u' v' w' : SignedValueGroup O}
    {c : WithZero (SignedValueGroup O)} (hu : u = u') (hv : v = v') (hw : w = w') (hc : c = 1) :
    ((u * v * w : SignedValueGroup O) : WithZero (SignedValueGroup O)) =
      ((u' * (v' * w') : SignedValueGroup O) : WithZero (SignedValueGroup O)) * c := by
  subst hu hv hw hc
  rw [mul_one, mul_assoc]

end VFReindex

open VFReindex

/-! ### Empty products and cuts of products -/

theorem MuVFObject.prod_carrier_eq_empty_left {k l : ℕ} {U : MuVFObject M₀ S k}
    (V : MuVFObject M₀ S l) (h : U.carrier = ∅) : (U.prod V).carrier = ∅ :=
  eq_empty_of_forall_notMem fun _ hw => notMem_empty _ (h.subset hw.1)

theorem MuVFObject.prod_carrier_eq_empty_right {k l : ℕ} (U : MuVFObject M₀ S k)
    {V : MuVFObject M₀ S l} (h : V.carrier = ∅) : (U.prod V).carrier = ∅ :=
  eq_empty_of_forall_notMem fun _ hw => notMem_empty _ (h.subset hw.2)

theorem MuGammaVFObject.prod_carrier_eq_empty_left {k l : ℕ} {U : MuGammaVFObject M₀ S k}
    (V : MuGammaVFObject M₀ S l) (h : U.carrier = ∅) : (U.prod V).carrier = ∅ :=
  eq_empty_of_forall_notMem fun _ hw => notMem_empty _ (h.subset hw.1)

theorem MuGammaVFObject.prod_carrier_eq_empty_right {k l : ℕ} (U : MuGammaVFObject M₀ S k)
    {V : MuGammaVFObject M₀ S l} (h : V.carrier = ∅) : (U.prod V).carrier = ∅ :=
  eq_empty_of_forall_notMem fun _ hw => notMem_empty _ (h.subset hw.2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The cylinders over a cut of the first factor cut the product. -/
theorem mixedProd_cut_left {k l r s : ℕ} {U A B : MixedSet O k r} (V : MixedSet O l s)
    (hAB : Disjoint A B) (hcover : A ∪ B = U) :
    Disjoint (mixedProd A V) (mixedProd B V) ∧ mixedProd A V ∪ mixedProd B V = mixedProd U V := by
  refine ⟨Set.disjoint_left.mpr fun w hA hB => Set.disjoint_left.mp hAB hA.1 hB.1, ?_⟩
  ext w
  have := congrArg (mixedLeft w ∈ ·) hcover
  simp only [mem_union, mixedProd, mem_ofPred_eq, eq_iff_iff] at this ⊢
  tauto

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The cylinders over a cut of the second factor cut the product. -/
theorem mixedProd_cut_right {k l r s : ℕ} (U : MixedSet O k r) {V A B : MixedSet O l s}
    (hAB : Disjoint A B) (hcover : A ∪ B = V) :
    Disjoint (mixedProd U A) (mixedProd U B) ∧ mixedProd U A ∪ mixedProd U B = mixedProd U V := by
  refine ⟨Set.disjoint_left.mpr fun w hA hB => Set.disjoint_left.mp hAB hA.2 hB.2, ?_⟩
  ext w
  have := congrArg (mixedRight w ∈ ·) hcover
  simp only [mem_union, mixedProd, mem_ofPred_eq, eq_iff_iff] at this ⊢
  tauto

/-- A cut of the first factor cuts the product. -/
theorem MuVFObject.isCut_prod_left (I : MuVFInputs S) {k l : ℕ} (U : MuVFObject M₀ S k)
    (V : MuVFObject M₀ S l) (A B : MixedSet O k U.rvArity)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hAB : Disjoint A B)
    (hcover : A ∪ B = U.carrier) :
    (muVF S).IsCut (U.prod V) ((U.restrict A hA hAU).prod V) ((U.restrict B hB hBU).prod V) :=
  ⟨_, _, mixedProd_definable hA V.definable, mixedProd_definable hB V.definable,
    fun _ hw => ⟨hAU hw.1, hw.2⟩, fun _ hw => ⟨hBU hw.1, hw.2⟩,
    (mixedProd_cut_left V.carrier hAB hcover).1, (mixedProd_cut_left V.carrier hAB hcover).2,
    ⟨MuVFObject.Hom.refl I _⟩, ⟨MuVFObject.Hom.refl I _⟩⟩

/-- A cut of the second factor cuts the product. -/
theorem MuVFObject.isCut_prod_right (I : MuVFInputs S) {k l : ℕ} (U : MuVFObject M₀ S k)
    (V : MuVFObject M₀ S l) (A B : MixedSet O l V.rvArity)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hAV : A ⊆ V.carrier) (hBV : B ⊆ V.carrier) (hAB : Disjoint A B)
    (hcover : A ∪ B = V.carrier) :
    (muVF S).IsCut (U.prod V) (U.prod (V.restrict A hA hAV)) (U.prod (V.restrict B hB hBV)) :=
  ⟨_, _, mixedProd_definable U.definable hA, mixedProd_definable U.definable hB,
    fun _ hw => ⟨hw.1, hAV hw.2⟩, fun _ hw => ⟨hw.1, hBV hw.2⟩,
    (mixedProd_cut_right U.carrier hAB hcover).1, (mixedProd_cut_right U.carrier hAB hcover).2,
    ⟨MuVFObject.Hom.refl I _⟩, ⟨MuVFObject.Hom.refl I _⟩⟩

/-- A cut of the first factor cuts the product. -/
theorem MuGammaVFObject.isCut_prod_left (I : MuVFInputs S) {k l : ℕ} (U : MuGammaVFObject M₀ S k)
    (V : MuGammaVFObject M₀ S l) (A B : MixedSet O k U.rvArity)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hAB : Disjoint A B)
    (hcover : A ∪ B = U.carrier) :
    (muGammaVF S).IsCut (U.prod V) ((U.restrict A hA hAU).prod V)
      ((U.restrict B hB hBU).prod V) :=
  ⟨_, _, mixedProd_definable hA V.definable, mixedProd_definable hB V.definable,
    fun _ hw => ⟨hAU hw.1, hw.2⟩, fun _ hw => ⟨hBU hw.1, hw.2⟩,
    (mixedProd_cut_left V.carrier hAB hcover).1, (mixedProd_cut_left V.carrier hAB hcover).2,
    ⟨MuGammaVFObject.Hom.refl I _⟩, ⟨MuGammaVFObject.Hom.refl I _⟩⟩

/-- A cut of the second factor cuts the product. -/
theorem MuGammaVFObject.isCut_prod_right (I : MuVFInputs S) {k l : ℕ}
    (U : MuGammaVFObject M₀ S k) (V : MuGammaVFObject M₀ S l) (A B : MixedSet O l V.rvArity)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hAV : A ⊆ V.carrier) (hBV : B ⊆ V.carrier) (hAB : Disjoint A B)
    (hcover : A ∪ B = V.carrier) :
    (muGammaVF S).IsCut (U.prod V) (U.prod (V.restrict A hA hAV))
      (U.prod (V.restrict B hB hBV)) :=
  ⟨_, _, mixedProd_definable U.definable hA, mixedProd_definable U.definable hB,
    fun _ hw => ⟨hw.1, hAV hw.2⟩, fun _ hw => ⟨hw.1, hBV hw.2⟩,
    (mixedProd_cut_right U.carrier hAB hcover).1, (mixedProd_cut_right U.carrier hAB hcover).2,
    ⟨MuGammaVFObject.Hom.refl I _⟩, ⟨MuGammaVFObject.Hom.refl I _⟩⟩

/-! ### The unit on both sides, and associativity -/

/-- `E × V ≅ V` for the point `E` with the volume form `1`, the degrees identified. -/
theorem MuVFObject.isomorphic_onePointVF_prod (I : MuVFInputs S) {l : ℕ} (V : MuVFObject M₀ S l) :
    ((onePointVF.prod V).relabel (finCongr (Nat.zero_add l))).Isomorphic V := by
  let τ : Fin V.rvArity ≃ Fin (0 + V.rvArity) := finCongr (Nat.zero_add _).symm
  have h (x : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin (0 + V.rvArity)))) :
      mixedRight (fun s => x s ∘ relabelVars (finCongr (Nat.zero_add l)) s) =
        reindexPoint 1 τ x := by
    funext s i
    cases s <;> simp only [mixedRight, rightVars, reindexPoint, reindexVars, relabelVars,
      Function.comp_apply] <;> congr 1 <;> ext <;> simp [τ]
  refine MuVFObject.isomorphic_of_reindex I _ V 1 τ (fun x => ?_) (fun x => ?_)
  · exact ⟨fun hx => h x ▸ hx.2, fun hx => ⟨mem_univ _, (h x).symm ▸ hx⟩⟩
  · exact rv_form_aux ((one_mul (M := RV0 O) _).trans (congrArg V.form (Subtype.ext (h x.1))))
      rv_sign_one

/-- `E × V ≅ V` for the point `E` with the volume form `1`, the degrees identified. -/
theorem MuGammaVFObject.isomorphic_onePointGammaVF_prod (I : MuVFInputs S) {l : ℕ}
    (V : MuGammaVFObject M₀ S l) :
    ((onePointGammaVF.prod V).relabel (finCongr (Nat.zero_add l))).Isomorphic V := by
  let τ : Fin V.rvArity ≃ Fin (0 + V.rvArity) := finCongr (Nat.zero_add _).symm
  have h (x : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin (0 + V.rvArity)))) :
      mixedRight (fun s => x s ∘ relabelVars (finCongr (Nat.zero_add l)) s) =
        reindexPoint 1 τ x := by
    funext s i
    cases s <;> simp only [mixedRight, rightVars, reindexPoint, reindexVars, relabelVars,
      Function.comp_apply] <;> congr 1 <;> ext <;> simp [τ]
  refine MuGammaVFObject.isomorphic_of_reindex I _ V 1 τ (fun x => ?_) (fun x => ?_)
  · exact ⟨fun hx => h x ▸ hx.2, fun hx => ⟨mem_univ _, (h x).symm ▸ hx⟩⟩
  · refine gamma_form_aux ?_ signedValuation_sign_one
    change signedLabel O hO.out 1 * _ = _
    rw [signedLabel_one, one_mul]
    exact congrArg V.form (Subtype.ext (h x.1))

/-- `U × E ≅ U` for the point `E` with the volume form `1`, the degrees identified. -/
theorem MuVFObject.isomorphic_prod_onePointVF (I : MuVFInputs S) {k : ℕ} (U : MuVFObject M₀ S k) :
    ((U.prod onePointVF).relabel (finCongr (Nat.add_zero k))).Isomorphic U := by
  let τ : Fin U.rvArity ≃ Fin (U.rvArity + 0) := finCongr (Nat.add_zero _).symm
  have h (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin (U.rvArity + 0)))) :
      mixedLeft (fun s => x s ∘ relabelVars (finCongr (Nat.add_zero k)) s) =
        reindexPoint 1 τ x := by
    funext s i
    cases s <;> rfl
  refine MuVFObject.isomorphic_of_reindex I _ U 1 τ (fun x => ?_) (fun x => ?_)
  · exact ⟨fun hx => h x ▸ hx.1, fun hx => ⟨(h x).symm ▸ hx, mem_univ _⟩⟩
  · exact rv_form_aux ((mul_one (M := RV0 O) _).trans (congrArg U.form (Subtype.ext (h x.1))))
      rv_sign_one

/-- `U × E ≅ U` for the point `E` with the volume form `1`, the degrees identified. -/
theorem MuGammaVFObject.isomorphic_prod_onePointGammaVF (I : MuVFInputs S) {k : ℕ}
    (U : MuGammaVFObject M₀ S k) :
    ((U.prod onePointGammaVF).relabel (finCongr (Nat.add_zero k))).Isomorphic U := by
  let τ : Fin U.rvArity ≃ Fin (U.rvArity + 0) := finCongr (Nat.add_zero _).symm
  have h (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin (U.rvArity + 0)))) :
      mixedLeft (fun s => x s ∘ relabelVars (finCongr (Nat.add_zero k)) s) =
        reindexPoint 1 τ x := by
    funext s i
    cases s <;> rfl
  refine MuGammaVFObject.isomorphic_of_reindex I _ U 1 τ (fun x => ?_) (fun x => ?_)
  · exact ⟨fun hx => h x ▸ hx.1, fun hx => ⟨(h x).symm ▸ hx, mem_univ _⟩⟩
  · refine gamma_form_aux ?_ signedValuation_sign_one
    change _ * signedLabel O hO.out 1 = _
    rw [signedLabel_one, mul_one]
    exact congrArg U.form (Subtype.ext (h x.1))

section Assoc

variable {k l m r₁ r₂ r₃ : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The coordinates of the three factors of `(U × V) × X` and of `U × (V × X)`. -/
private theorem assoc_coords
    (x : SortedAssignment (CanonicalSort O) (MixedVariables (k + (l + m)) (Fin (r₁ + r₂ + r₃)))) :
    let y := fun s => x s ∘ relabelVars (finCongr (Nat.add_assoc k l m)) s
    let z := reindexPoint 1 (finCongr (Nat.add_assoc r₁ r₂ r₃).symm) x
    mixedLeft (mixedLeft y) = mixedLeft z ∧ mixedRight (mixedLeft y) = mixedLeft (mixedRight z) ∧
      mixedRight y = mixedRight (mixedRight z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext s i
    cases s <;> simp only [mixedLeft, mixedRight, leftVars, rightVars, reindexPoint, reindexVars,
      relabelVars, Function.comp_apply] <;> congr 1 <;> ext <;> simp [Nat.add_assoc]

/-- `(U × V) × X ≅ U × (V × X)`, the degrees identified. -/
theorem MuVFObject.isomorphic_prod_assoc (I : MuVFInputs S) (U : MuVFObject M₀ S k)
    (V : MuVFObject M₀ S l) (X : MuVFObject M₀ S m) :
    (((U.prod V).prod X).relabel (finCongr (Nat.add_assoc k l m))).Isomorphic
      (U.prod (V.prod X)) := by
  refine MuVFObject.isomorphic_of_reindex I _ _ 1 (finCongr (Nat.add_assoc _ _ _).symm)
    (fun x => ?_) (fun x => ?_)
  · obtain ⟨h1, h2, h3⟩ := assoc_coords (O := O) x
    exact ⟨fun ⟨⟨hU, hV⟩, hX⟩ => ⟨h1 ▸ hU, h2 ▸ hV, h3 ▸ hX⟩,
      fun ⟨hU, hV, hX⟩ => ⟨⟨h1.symm ▸ hU, h2.symm ▸ hV⟩, h3.symm ▸ hX⟩⟩
  · obtain ⟨h1, h2, h3⟩ := assoc_coords (O := O) x.1
    exact rv_form_assoc_aux (congrArg U.form (Subtype.ext h1)) (congrArg V.form (Subtype.ext h2))
      (congrArg X.form (Subtype.ext h3)) rv_sign_one

/-- `(U × V) × X ≅ U × (V × X)`, the degrees identified. -/
theorem MuGammaVFObject.isomorphic_prod_assoc (I : MuVFInputs S) (U : MuGammaVFObject M₀ S k)
    (V : MuGammaVFObject M₀ S l) (X : MuGammaVFObject M₀ S m) :
    (((U.prod V).prod X).relabel (finCongr (Nat.add_assoc k l m))).Isomorphic
      (U.prod (V.prod X)) := by
  refine MuGammaVFObject.isomorphic_of_reindex I _ _ 1 (finCongr (Nat.add_assoc _ _ _).symm)
    (fun x => ?_) (fun x => ?_)
  · obtain ⟨h1, h2, h3⟩ := assoc_coords (O := O) x
    exact ⟨fun ⟨⟨hU, hV⟩, hX⟩ => ⟨h1 ▸ hU, h2 ▸ hV, h3 ▸ hX⟩,
      fun ⟨hU, hV, hX⟩ => ⟨⟨h1.symm ▸ hU, h2.symm ▸ hV⟩, h3.symm ▸ hX⟩⟩
  · obtain ⟨h1, h2, h3⟩ := assoc_coords (O := O) x.1
    exact gamma_form_assoc_aux (congrArg U.form (Subtype.ext h1))
      (congrArg V.form (Subtype.ext h2)) (congrArg X.form (Subtype.ext h3)) signedValuation_sign_one

end Assoc

/-! ### Products in the Grothendieck groups of the degrees -/

/-- An object moved to an equal degree has the class of its relabelling by the cast. -/
theorem lcls_objCast_vf (I : MuVFInputs S) {m n : ℕ} (h : m = n) (U : MuVFObject M₀ S m) :
    (muVF S).lcls (GradedScissors.objCast (C := muVF S) h U) =
      (muVF S).lcls (U.relabel (finCongr h)) := by
  subst h
  exact (GradedScissors.lcls_eq_of_iso (C := muVF S) (MuVFObject.relabel_cast_isomorphic I U)).symm

/-- An object moved to an equal degree has the class of its relabelling by the cast. -/
theorem lcls_objCast_gammaVF (I : MuVFInputs S) {m n : ℕ} (h : m = n)
    (U : MuGammaVFObject M₀ S m) :
    (muGammaVF S).lcls (GradedScissors.objCast (C := muGammaVF S) h U) =
      (muGammaVF S).lcls (U.relabel (finCongr h)) := by
  subst h
  exact (GradedScissors.lcls_eq_of_iso (C := muGammaVF S)
    (MuGammaVFObject.relabel_cast_isomorphic I U)).symm

/-- **The products of `μVF`** are compatible with isomorphisms, cuts, empty objects, the unit and
the product relation, in the Grothendieck groups `K μVF[k]`. -/
@[expose]
def muVFProducts (I : MuVFInputs S) : (muVF S).LevelProducts where
  prod U V := MuVFObject.prod U V
  isProduct U V := ⟨MuVFObject.Hom.refl I _⟩
  unit := onePointVF
  isUnit := onePointVF_isUnit
  iso_left V h := GradedScissors.lcls_eq_of_iso (C := muVF S)
    (h.prod I ((MuVFObject.isomorphic_equivalence I).refl V))
  iso_right U _ _ h := GradedScissors.lcls_eq_of_iso (C := muVF S)
    (((MuVFObject.isomorphic_equivalence I).refl U).prod I h)
  cut_left V h := by
    obtain ⟨A, B, hA, hB, hAU, hBU, hAB, hcover, h₁, h₂⟩ := h
    have e := (MuVFObject.isomorphic_equivalence I).refl V
    rw [GradedScissors.lcls_eq_add (MuVFObject.isCut_prod_left I _ V A B hA hB hAU hBU hAB hcover),
      GradedScissors.lcls_eq_of_iso (C := muVF S) (h₁.prod I e),
      GradedScissors.lcls_eq_of_iso (C := muVF S) (h₂.prod I e)]
  cut_right U _ _ _ h := by
    obtain ⟨A, B, hA, hB, hAV, hBV, hAB, hcover, h₁, h₂⟩ := h
    have e := (MuVFObject.isomorphic_equivalence I).refl U
    rw [GradedScissors.lcls_eq_add (MuVFObject.isCut_prod_right I U _ A B hA hB hAV hBV hAB hcover),
      GradedScissors.lcls_eq_of_iso (C := muVF S) (e.prod I h₁),
      GradedScissors.lcls_eq_of_iso (C := muVF S) (e.prod I h₂)]
  empty_left V h := GradedScissors.lcls_eq_zero (C := muVF S)
    (MuVFObject.prod_carrier_eq_empty_left V h)
  empty_right U _ h := GradedScissors.lcls_eq_zero (C := muVF S)
    (MuVFObject.prod_carrier_eq_empty_right U h)
  unit_left {l} E V hE := by
    rw [GradedScissors.lcls_eq_of_iso (C := muVF S) (GradedScissors.iso_objCast (C := muVF S) _
        ((MuVFObject.isomorphic_onePointVF hE).prod I
          ((MuVFObject.isomorphic_equivalence I).refl V))),
      lcls_objCast_vf I]
    exact GradedScissors.lcls_eq_of_iso (C := muVF S) (MuVFObject.isomorphic_onePointVF_prod I V)
  unit_right U := by
    rw [lcls_objCast_vf I]
    exact GradedScissors.lcls_eq_of_iso (C := muVF S) (MuVFObject.isomorphic_prod_onePointVF I U)
  assoc {k l m U V W} X h := by
    rw [← GradedScissors.lcls_eq_of_iso (C := muVF S) (GradedScissors.iso_objCast (C := muVF S) _
        (h.prod I ((MuVFObject.isomorphic_equivalence I).refl X))),
      lcls_objCast_vf I]
    exact GradedScissors.lcls_eq_of_iso (C := muVF S) (MuVFObject.isomorphic_prod_assoc I U V X)

/-- **The products of `μΓVF`** are compatible with isomorphisms, cuts, empty objects, the unit and
the product relation, in the Grothendieck groups `K μΓVF[k]`. -/
@[expose]
def muGammaVFProducts (I : MuVFInputs S) : (muGammaVF S).LevelProducts where
  prod U V := MuGammaVFObject.prod U V
  isProduct U V := ⟨MuGammaVFObject.Hom.refl I _⟩
  unit := onePointGammaVF
  isUnit := onePointGammaVF_isUnit
  iso_left V h := GradedScissors.lcls_eq_of_iso (C := muGammaVF S)
    (h.prod I ((MuGammaVFObject.isomorphic_equivalence I).refl V))
  iso_right U _ _ h := GradedScissors.lcls_eq_of_iso (C := muGammaVF S)
    (((MuGammaVFObject.isomorphic_equivalence I).refl U).prod I h)
  cut_left V h := by
    obtain ⟨A, B, hA, hB, hAU, hBU, hAB, hcover, h₁, h₂⟩ := h
    have e := (MuGammaVFObject.isomorphic_equivalence I).refl V
    rw [GradedScissors.lcls_eq_add
        (MuGammaVFObject.isCut_prod_left I _ V A B hA hB hAU hBU hAB hcover),
      GradedScissors.lcls_eq_of_iso (C := muGammaVF S) (h₁.prod I e),
      GradedScissors.lcls_eq_of_iso (C := muGammaVF S) (h₂.prod I e)]
  cut_right U _ _ _ h := by
    obtain ⟨A, B, hA, hB, hAV, hBV, hAB, hcover, h₁, h₂⟩ := h
    have e := (MuGammaVFObject.isomorphic_equivalence I).refl U
    rw [GradedScissors.lcls_eq_add
        (MuGammaVFObject.isCut_prod_right I U _ A B hA hB hAV hBV hAB hcover),
      GradedScissors.lcls_eq_of_iso (C := muGammaVF S) (e.prod I h₁),
      GradedScissors.lcls_eq_of_iso (C := muGammaVF S) (e.prod I h₂)]
  empty_left V h := GradedScissors.lcls_eq_zero (C := muGammaVF S)
    (MuGammaVFObject.prod_carrier_eq_empty_left V h)
  empty_right U _ h := GradedScissors.lcls_eq_zero (C := muGammaVF S)
    (MuGammaVFObject.prod_carrier_eq_empty_right U h)
  unit_left {l} E V hE := by
    rw [GradedScissors.lcls_eq_of_iso (C := muGammaVF S)
        (GradedScissors.iso_objCast (C := muGammaVF S) _
          ((MuGammaVFObject.isomorphic_onePointGammaVF hE).prod I
            ((MuGammaVFObject.isomorphic_equivalence I).refl V))),
      lcls_objCast_gammaVF I]
    exact GradedScissors.lcls_eq_of_iso (C := muGammaVF S)
      (MuGammaVFObject.isomorphic_onePointGammaVF_prod I V)
  unit_right U := by
    rw [lcls_objCast_gammaVF I]
    exact GradedScissors.lcls_eq_of_iso (C := muGammaVF S)
      (MuGammaVFObject.isomorphic_prod_onePointGammaVF I U)
  assoc {k l m U V W} X h := by
    rw [← GradedScissors.lcls_eq_of_iso (C := muGammaVF S)
        (GradedScissors.iso_objCast (C := muGammaVF S) _
          (h.prod I ((MuGammaVFObject.isomorphic_equivalence I).refl X))),
      lcls_objCast_gammaVF I]
    exact GradedScissors.lcls_eq_of_iso (C := muGammaVF S)
      (MuGammaVFObject.isomorphic_prod_assoc I U V X)

/-! ### The graded rings -/

/-- **`K μVF[*]` is graded**: it is the direct sum of the Grothendieck groups `K μVF[k]`. -/
@[expose]
def muVFRingEquiv (I : MuVFInputs S) : (muVF S).Ring ≃+ (muVF S).Graded :=
  (muVFProducts I).ringEquiv

/-- The Grothendieck group `K μVF[k]` is the homogeneous part of degree `k` of `K μVF[*]`. -/
@[expose]
def muVFLevelEquiv (I : MuVFInputs S) (k : ℕ) : (muVF S).Level k ≃+ (muVF S).ringHomogeneous k :=
  (muVFProducts I).levelEquivHomogeneous k

/-- **`K μΓVF[*]` is graded**: it is the direct sum of the Grothendieck groups `K μΓVF[k]`. -/
@[expose]
def muGammaVFRingEquiv (I : MuVFInputs S) : (muGammaVF S).Ring ≃+ (muGammaVF S).Graded :=
  (muGammaVFProducts I).ringEquiv

/-- The Grothendieck group `K μΓVF[k]` is the homogeneous part of degree `k` of `K μΓVF[*]`. -/
@[expose]
def muGammaVFLevelEquiv (I : MuVFInputs S) (k : ℕ) :
    (muGammaVF S).Level k ≃+ (muGammaVF S).ringHomogeneous k :=
  (muGammaVFProducts I).levelEquivHomogeneous k

end IntegrationTCVF.Section3
