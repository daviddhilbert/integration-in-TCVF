module

public import TCVFSection3.ValueClassTransfer
public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.Remark324
public import TCVFSection3.Remark324Forcing
public import TCVFSection3.LevelSemigroups
public import TCVFSection3.Proposition323
import all Section4.ValuePullback

/-!
# Remark 3.12 · The pairs `volΓRV[1] ⊆ μΓRV[1]` and `volRV[1] ⊆ μRV[1]`

For the `Γ`-forms on residue objects, the inclusion `vΓRES[k] ⊆ μΓRES[k]` induces an isomorphism
of the Grothendieck semigroups for `k > 0` (`remark_3_12_semigroup`). This module shows that the
analogous map is not surjective, hence not bijective, for the `Γ`-forms and for the `RV`-forms on
`RV`-objects, in degree `1`:

* `remark_3_12_gammaRV_not_surjective`: `K₊ volΓRV[1] → K₊ μΓRV[1]`;
* `remark_3_12_rv_not_surjective`: `K₊ volRV[1] → K₊ μRV[1]`.

The separating invariant is the weight-one part `N(U) = {x ∈ U : |ω(x)| · |f(x)| = 1}` of an
object `(U, f, ω)` of `μΓRV[1]` (`MuGammaRVObject.weightOne`), through the set of value classes
`|vrv|` of its points (`valueClasses`). A morphism preserves the total weight `|ω(x)| · |f(x)|`
at every point (the `everywhere` condition of Definition 3.10), so it maps weight-one parts onto
each other (`MuGammaRVObject.mem_weightOne_iff`). By the orthogonality of the residue field and
the value group along the graph of the morphism (`finite_valueClasses_inr`), the weight-one parts
of isomorphic objects have both finitely or both infinitely many value classes
(`MuGammaRVObject.finite_weightOne_iff`). The function equal to `0` when there are finitely many
and to `⊤` otherwise is thus an invariant with values in `ℕ∞` (`weightOneInvariant`), additive on
cuts. On an object with the volume form `1`, the labels of the points of `N(U)` are residue units
and the label is finite-to-one, so by orthogonality again `N(U)` has finitely many value classes
(`MuGammaRVObject.finite_weightOne_of_unitForm`): the invariant vanishes on the image of
`K₊ volΓRV[1]`. The object `gh = (RV°°, id, 1/vrv)` has `N(gh) = RV°°`, which has infinitely many
value classes when `Γ` is nontrivial (`lpcls_ghGammaObj_not_mem_range`; for the object `ghObj` of
Proposition 3.23, `lpcls_ghObj_not_mem_range`). For the `RV`-forms the invariant is pulled back
along `(U, f, ω) ↦ (U, f, vrv ∘ ω)` (`weightOneRVInvariant`), with the object
`(RV°°, id, x ↦ x⁻¹)` (`lpcls_ghRVObj_not_mem_range`).

The objects `gh` need `rv(-1)` in the base to define `RV°°`. The non-surjectivity statements use
instead `RV^×` with the same volume forms (`invFormGammaObj`, `invFormRVObj`), so that they only
take the orthogonality hypotheses `T` and `separate` of Lemma 3.16 and the nontriviality of `Γ`.
-/

public section

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder
open FirstOrder.Language Set

namespace IntegrationTCVF.Section3

/-! ### An invariant separating a class from the image -/

namespace GradedScissors

universe u

/-- If an invariant of `D[k]` vanishes on the images of the objects of `C[k]` but not on `X`, the
class of `X` is not in the image of the induced map `K₊ C[k] → K₊ D[k]`. -/
private theorem lpcls_not_mem_range_of_invariant {C D : GradedScissors.{u}} {k : ℕ} {G : Type*}
    [AddCommMonoid G] (c : D.LevelInvariant k G) (f : C.Obj k → D.Obj k)
    (hiso : ∀ U V, C.Iso U V → D.Iso (f U) (f V))
    (hcut : ∀ U V W, C.IsCut U V W → D.IsCut (f U) (f V) (f W))
    (hempty : ∀ U, C.IsEmpty U → D.IsEmpty (f U)) (hf : ∀ U, c.val (f U) = 0) {X : D.Obj k}
    (hX : c.val X ≠ 0) : D.lpcls X ∉ Set.range (levelPlusMap D f hiso hcut hempty) := by
  rintro ⟨y, hy⟩
  let I := LevelPlus.lift c.val (fun _ _ h => c.iso h) (fun _ _ _ h => c.cut h)
    (fun _ h => c.empty h)
  have hzero : I.comp (levelPlusMap D f hiso hcut hempty) = 0 :=
    LevelPlus.addHom_ext fun U => by
      rw [AddMonoidHom.comp_apply, levelPlusMap_lpcls, LevelPlus.lift_lpcls, hf,
        AddMonoidHom.zero_apply]
  apply hX
  rw [← LevelPlus.lift_lpcls c.val (fun _ _ h => c.iso h) (fun _ _ _ h => c.cut h)
    (fun _ h => c.empty h) X, ← hy]
  exact DFunLike.congr_fun hzero y

end GradedScissors

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "vc" => RVValueSection.valueCoordinate

/-! ### The weight-one part of an object of degree `1` -/

namespace MuGammaRVObject

/-- The weight-one part `N(U)` of an object `(U, f, ω)` of `μΓRV[1]`: the points of total weight
`|ω(x)| · |f(x)| = 1` in `|Γ|`. -/
@[expose]
def weightOne (U : MuGammaRVObject M₀ S 1) : Set (Fin U.arity → RV0 O) :=
  {x | ∃ h : x ∈ U.carrier, (((U.form ⟨x, h⟩).2 : O.ValueGroupˣ) : O.ValueGroup) *
    unsignedValue O (U.label ⟨x, h⟩ 0) = 1}

/-- The weight-one part is definable. -/
theorem isRVSet_weightOne (U : MuGammaRVObject M₀ S 1) : isRVSet M₀ S U.weightOne := by
  have hF : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) = U.form x} := U.form_graph
  have hg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
  -- coordinates `(x, s, y, z)` with `vrv(s) = ω(x)`, `y = f(x)` and `z = s y` a residue unit
  let p (j : Fin 3) : Fin U.arity ⊕ Fin 1 → Fin U.arity ⊕ Fin 3 :=
    Sum.elim Sum.inl fun _ => .inr j
  have h := isRVSet_project (M := M₀) (S := S)
    (isRVSet_inter (isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) (p 0) hF)
      (isRVSet_precomp (M := M₀) (S := S) (p 1) hg))
      (isRVSet_inter (isRVSet_mul (S := S) (I := Fin U.arity ⊕ Fin 3) (.inr 0) (.inr 1) (.inr 2))
        (isRVSet_unit (S := S) (I := Fin U.arity ⊕ Fin 3) (.inr 2))))
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    obtain ⟨s, hs⟩ := exists_signedValue_eq (O := O) (U.form ⟨x, hx⟩)
    have hs0 : s ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hs
      exact WithZero.zero_ne_coe hs
    have hsl : signedLabel O hO.out s = U.form ⟨x, hx⟩ :=
      WithZero.coe_injective ((signedLabel_coe O hO.out hs0).trans hs)
    refine ⟨![s, U.label ⟨x, hx⟩ 0, s * U.label ⟨x, hx⟩ 0],
      ⟨⟨⟨x, hx⟩, rfl, hs⟩, ⟨x, hx⟩, rfl, funext fun j => ?_⟩, rfl, ?_⟩
    · rw [Fin.fin_one_eq_zero j]
      rfl
    · change unsignedValue O (s * U.label ⟨x, hx⟩ 0) = 1
      rw [map_mul, ← signedLabel_snd hs0, hsl]
      exact hw
  · rintro ⟨y, ⟨⟨x₁, hx₁, hs⟩, x₂, hx₂, hl⟩, hz, hu⟩
    change x₁.val = x at hx₁
    change x₂.val = x at hx₂
    change signedValue O hO.out (y 0) = (U.form x₁ : WithZero (SignedValueGroup O)) at hs
    change U.label x₂ = fun _ => y 1 at hl
    change y 2 = y 0 * y 1 at hz
    change unsignedValue O (y 2) = 1 at hu
    have e : x₂ = x₁ := Subtype.ext (hx₂.trans hx₁.symm)
    subst e hx₁
    have hs0 : y 0 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hs
      exact WithZero.zero_ne_coe hs
    have hsl : signedLabel O hO.out (y 0) = U.form x₂ :=
      WithZero.coe_injective ((signedLabel_coe O hO.out hs0).trans hs)
    refine ⟨x₂.property, ?_⟩
    change (((U.form x₂).2 : O.ValueGroupˣ) : O.ValueGroup) * unsignedValue O (U.label x₂ 0) = 1
    rw [← hsl, signedLabel_snd hs0, hl, ← map_mul, ← hz, hu]

theorem weightOne_subset (U : MuGammaRVObject M₀ S 1) : U.weightOne ⊆ U.carrier :=
  fun _ ⟨h, _⟩ => h

theorem weightOne_restrict (U : MuGammaRVObject M₀ S 1) (A : Set (Fin U.arity → RV0 O))
    (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    (U.restrict A hA hAU).weightOne = U.weightOne ∩ A := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hAU hx, h⟩, hx⟩
  · rintro ⟨⟨_, h⟩, hx⟩
    exact ⟨hx, h⟩

/-- A morphism of `μΓRV[1]` preserves the total weights, hence the weight-one parts. -/
theorem mem_weightOne_iff {U V : MuGammaRVObject M₀ S 1} (F : U.Hom V) (x : U.carrier) :
    x.val ∈ U.weightOne ↔ (F.toEquiv x).val ∈ V.weightOne := by
  have e := F.everywhere x
  change (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
    ((V.form (F.toEquiv x)).2 : O.ValueGroupˣ) *
      ((∏ i, unsignedValue O (U.label x i))⁻¹ *
        ∏ i, unsignedValue O (V.label (F.toEquiv x) i)) at e
  simp only [Fin.prod_univ_one] at e
  have hu : unsignedValue O (U.label x 0) ≠ 0 := unsignedValue_ne_zero O (U.nonzero x 0)
  have key : (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) * unsignedValue O (U.label x 0) =
      ((V.form (F.toEquiv x)).2 : O.ValueGroupˣ) * unsignedValue O (V.label (F.toEquiv x) 0) := by
    rw [e]
    field_simp
  constructor
  · rintro ⟨_, h⟩
    exact ⟨(F.toEquiv x).property, key ▸ h⟩
  · rintro ⟨_, h⟩
    exact ⟨x.property, key.symm ▸ h⟩

end MuGammaRVObject

/-! ### Finiteness of the values of the weight-one part -/

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include separate in
/-- Finiteness of value classes is carried along a definable functional relation `G` from `A`
onto a set covering `B`. -/
theorem finite_valueClasses_of_functional {n m : ℕ} {A : Set (Fin n → RV0 O)}
    {B : Set (Fin m → RV0 O)} {G : Set (Fin n ⊕ Fin m → RV0 O)} (hG : isRVSet M₀ S G)
    (hA : isRVSet M₀ S A) (hfun : ∀ u v v', Sum.elim u v ∈ G → Sum.elim u v' ∈ G → v = v')
    (hcov : ∀ y ∈ B, ∃ x ∈ A, Sum.elim x y ∈ G) (hfin : (valueClasses A).Finite) :
    (valueClasses B).Finite := by
  let D := G ∩ {w | w ∘ Sum.inl ∈ A}
  have hD : isRVSet M₀ S D := isRVSet_inter hG (isRVSet_precomp (M := M₀) (S := S) Sum.inl hA)
  have hfib (u : Fin n → RV0 O) : {v : Fin m → RV0 O | Sum.elim u v ∈ D}.Finite :=
    Set.Subsingleton.finite fun v hv v' hv' => hfun u v v' hv.1 hv'.1
  have hsrc : (valueClasses ((fun w => w ∘ Sum.inl) '' D)).Finite := by
    refine hfin.subset (Set.image_mono ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hw.2
  refine (finite_valueClasses_inr T separate hD hfib hsrc).subset (Set.image_mono ?_)
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hcov y hy
  exact ⟨Sum.elim x y, ⟨hxy, by simpa using hx⟩, by simp⟩

namespace MuGammaRVObject

include separate in
/-- The values of the weight-one parts of isomorphic objects are both finite or both infinite. -/
theorem finite_weightOne_iff {U V : MuGammaRVObject M₀ S 1} (F : U.Hom V) :
    (valueClasses U.weightOne).Finite ↔ (valueClasses V.weightOne).Finite := by
  have hFg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (F.toEquiv x).val = w ∘ Sum.inr} := F.definable
  constructor
  · refine finite_valueClasses_of_functional T separate hFg U.isRVSet_weightOne ?_ ?_
    · rintro u v v' ⟨x, hx, hv⟩ ⟨x', hx', hv'⟩
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hx hv hx' hv'
      have : x = x' := Subtype.ext (hx.trans hx'.symm)
      rw [← hv, ← hv', this]
    · intro y hy
      let x := F.toEquiv.symm ⟨y, V.weightOne_subset hy⟩
      have hFx : F.toEquiv x = ⟨y, V.weightOne_subset hy⟩ := F.toEquiv.apply_symm_apply _
      refine ⟨x.val, (mem_weightOne_iff F x).mpr (by rw [hFx]; exact hy), x, ?_, ?_⟩
      · exact (Sum.elim_comp_inl _ _).symm
      · change (F.toEquiv x).val = y
        rw [hFx]
  · have hSw := isRVSet_precomp (M := M₀) (S := S) (I := Fin U.arity ⊕ Fin V.arity)
      (Sum.swap : Fin U.arity ⊕ Fin V.arity → Fin V.arity ⊕ Fin U.arity) hFg
    refine finite_valueClasses_of_functional T separate hSw V.isRVSet_weightOne ?_ ?_
    · rintro u v v' ⟨x, hx, hv⟩ ⟨x', hx', hv'⟩
      simp only [Sum.elim_swap, Sum.elim_comp_inl, Sum.elim_comp_inr] at hx hv hx' hv'
      have : x = x' := F.toEquiv.injective (Subtype.ext (hv.trans hv'.symm))
      rw [← hx, ← hx', this]
    · intro y hy
      let x : U.carrier := ⟨y, U.weightOne_subset hy⟩
      exact ⟨(F.toEquiv x).val, (mem_weightOne_iff F x).mp hy, x, rfl, rfl⟩

include separate in
/-- For an object with the volume form `1`, the labels of the weight-one part are residue units
and the label is finite-to-one, so the weight-one part has finitely many values. -/
theorem finite_weightOne_of_unitForm (U : MuGammaRVObject M₀ S 1) (h1 : ∀ x, U.form x = 1) :
    (valueClasses U.weightOne).Finite := by
  have hg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
  let D := {w : Fin 1 ⊕ Fin U.arity → RV0 O | w ∘ Sum.swap ∈
      {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧
        U.label x = w ∘ Sum.inr}} ∩ {w | w ∘ Sum.inr ∈ U.weightOne}
  have hD : isRVSet M₀ S D := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.swap hg)
    (isRVSet_precomp (M := M₀) (S := S) Sum.inr U.isRVSet_weightOne)
  have hfib (y : Fin 1 → RV0 O) : {v : Fin U.arity → RV0 O | Sum.elim y v ∈ D}.Finite := by
    refine ((U.finiteFibers y).image Subtype.val).subset ?_
    rintro v ⟨⟨x, hx, hl⟩, -⟩
    simp only [Sum.elim_swap, Sum.elim_comp_inl, Sum.elim_comp_inr] at hx hl
    exact ⟨x, hl, hx⟩
  have hsrc : (valueClasses ((fun w => w ∘ Sum.inl) '' D)).Finite := by
    refine (Set.finite_singleton (fun _ : Fin 1 => (1 : O.ValueGroupˣ))).subset ?_
    rintro _ ⟨_, ⟨w, ⟨⟨x, hx, hl⟩, ⟨hxU, hw⟩⟩, rfl⟩, rfl⟩
    change x.val = w ∘ Sum.inr at hx
    change U.label x = w ∘ Sum.inl at hl
    have e : (⟨w ∘ Sum.inr, hxU⟩ : U.carrier) = x := Subtype.ext hx.symm
    change (((U.form ⟨w ∘ Sum.inr, hxU⟩).2 : O.ValueGroupˣ) : O.ValueGroup) *
      unsignedValue O (U.label ⟨w ∘ Sum.inr, hxU⟩ 0) = 1 at hw
    rw [e, h1 x] at hw
    simp only [Prod.snd_one, Units.val_one, one_mul] at hw
    funext i
    rw [Fin.fin_one_eq_zero i]
    have hl0 : U.label x 0 = w (Sum.inl 0) := congrFun hl 0
    change vc (w (Sum.inl 0)) = 1
    rw [← hl0]
    exact Units.ext ((RVValueSection.coe_valueCoordinate (U.nonzero x 0)).trans hw)
  refine (finite_valueClasses_inr T separate hD hfib hsrc).subset (Set.image_mono ?_)
  intro y hy
  refine ⟨Sum.elim (U.label ⟨y, U.weightOne_subset hy⟩) y,
    ⟨⟨⟨y, U.weightOne_subset hy⟩, ?_, ?_⟩, by simpa using hy⟩, by simp⟩ <;> simp [Sum.elim_swap]

open Classical in
/-- `0` when the weight-one part has finitely many values, `⊤` otherwise. -/
@[expose]
def weightOneVal (U : MuGammaRVObject M₀ S 1) : ℕ∞ :=
  if (valueClasses U.weightOne).Finite then 0 else ⊤

theorem weightOneVal_of_finite {U : MuGammaRVObject M₀ S 1}
    (h : (valueClasses U.weightOne).Finite) : U.weightOneVal = 0 := by
  simp [weightOneVal, h]

theorem weightOneVal_of_not_finite {U : MuGammaRVObject M₀ S 1}
    (h : ¬ (valueClasses U.weightOne).Finite) : U.weightOneVal = ⊤ := by
  simp [weightOneVal, h]

include separate in
theorem weightOneVal_iso {U V : MuGammaRVObject M₀ S 1} (h : U.Isomorphic V) :
    U.weightOneVal = V.weightOneVal := by
  obtain ⟨F⟩ := h
  unfold weightOneVal
  rw [finite_weightOne_iff T separate F]

private theorem ite_top_add {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : r ↔ p ∧ q) :
    (if r then (0 : ℕ∞) else ⊤) = (if p then 0 else ⊤) + (if q then 0 else ⊤) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, h]

theorem weightOneVal_cut (U : MuGammaRVObject M₀ S 1) {A B : Set (Fin U.arity → RV0 O)}
    (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B) (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier)
    (hcov : A ∪ B = U.carrier) :
    U.weightOneVal = (U.restrict A hA hAU).weightOneVal + (U.restrict B hB hBU).weightOneVal := by
  unfold weightOneVal
  rw [weightOne_restrict, weightOne_restrict]
  have hsplit : U.weightOne = (U.weightOne ∩ A) ∪ (U.weightOne ∩ B) := by
    rw [← Set.inter_union_distrib_left, hcov]
    exact (Set.inter_eq_left.mpr U.weightOne_subset).symm
  have key : (valueClasses U.weightOne).Finite ↔ (valueClasses (U.weightOne ∩ A)).Finite ∧
      (valueClasses (U.weightOne ∩ B)).Finite := by
    conv_lhs => rw [hsplit, valueClasses, Set.image_union]
    exact Set.finite_union
  classical
  exact ite_top_add key

end MuGammaRVObject

include separate in
/-- The weight-one invariant of `μΓRV[1]`: `0` when the weight-one part has finitely many values,
`⊤` otherwise. -/
@[expose]
def weightOneInvariant : (muGammaRV M₀ S).LevelInvariant 1 ℕ∞ where
  val U := MuGammaRVObject.weightOneVal U
  iso := MuGammaRVObject.weightOneVal_iso T separate
  cut := by
    rintro U V W ⟨A, B, hA, hB, hAU, hBU, -, hcov, hV, hW⟩
    rw [← MuGammaRVObject.weightOneVal_iso T separate hV,
      ← MuGammaRVObject.weightOneVal_iso T separate hW]
    exact MuGammaRVObject.weightOneVal_cut U hA hB hAU hBU hcov
  empty := by
    intro U hU
    unfold MuGammaRVObject.weightOneVal
    have : MuGammaRVObject.weightOne U = ∅ :=
      Set.eq_empty_of_subset_empty (hU ▸ MuGammaRVObject.weightOne_subset U)
    simp [this, valueClasses]

include separate in
/-- The weight-one invariant of `μRV[1]`, through `(U, f, ω) ↦ (U, f, vrv ∘ ω)`. -/
@[expose]
def weightOneRVInvariant : (muRV M₀ S).LevelInvariant 1 ℕ∞ where
  val U := MuGammaRVObject.weightOneVal (MuRVObject.toGamma U)
  iso h := MuGammaRVObject.weightOneVal_iso T separate (MuRVObject.isomorphic_toGamma h)
  cut := by
    rintro U V W ⟨A, B, hA, hB, hAU, hBU, -, hcov, hV, hW⟩
    rw [← MuGammaRVObject.weightOneVal_iso T separate (MuRVObject.isomorphic_toGamma hV),
      ← MuGammaRVObject.weightOneVal_iso T separate (MuRVObject.isomorphic_toGamma hW)]
    exact MuGammaRVObject.weightOneVal_cut (MuRVObject.toGamma U) hA hB hAU hBU hcov
  empty := fun {U} hU => (weightOneInvariant T separate).empty (U := MuRVObject.toGamma U) hU

/-! ### The maps induced by the inclusions -/

/-- The map `K₊ volΓRV[k] → K₊ μΓRV[k]` induced by the inclusion. -/
@[expose]
def volGammaRVToMuGammaRVLevelPlus (k : ℕ) :
    (volGammaRV M₀ S).LevelPlus k →+ (muGammaRV M₀ S).LevelPlus k :=
  GradedScissors.levelPlusMap (muGammaRV M₀ S) (fun U => U.1) (fun _ _ h => h)
    (fun _ _ _ h => h) (fun _ h => h)

theorem volGammaRVToMuGammaRVLevelPlus_lpcls {k : ℕ} (V : (volGammaRV M₀ S).Obj k) :
    volGammaRVToMuGammaRVLevelPlus k (GradedScissors.lpcls V) =
      GradedScissors.lpcls (C := muGammaRV M₀ S) V.1 :=
  GradedScissors.levelPlusMap_lpcls _ _ _ _ _ V

/-- The map `K₊ volRV[k] → K₊ μRV[k]` induced by the inclusion. -/
@[expose]
def volRVToMuRVLevelPlus (k : ℕ) : (volRV M₀ S).LevelPlus k →+ (muRV M₀ S).LevelPlus k :=
  GradedScissors.levelPlusMap (muRV M₀ S) (fun U => U.1) (fun _ _ h => h)
    (fun _ _ _ h => h) (fun _ h => h)

theorem volRVToMuRVLevelPlus_lpcls {k : ℕ} (V : (volRV M₀ S).Obj k) :
    volRVToMuRVLevelPlus k (GradedScissors.lpcls V) =
      GradedScissors.lpcls (C := muRV M₀ S) V.1 :=
  GradedScissors.levelPlusMap_lpcls _ _ _ _ _ V

include separate in
/-- An object of `μΓRV[1]` whose weight-one part has infinitely many values is not in the image
of `K₊ volΓRV[1]`. -/
theorem lpcls_not_mem_range_volGammaRV {X : MuGammaRVObject M₀ S 1}
    (hX : ¬ (valueClasses X.weightOne).Finite) :
    GradedScissors.lpcls (C := muGammaRV M₀ S) X ∉
      Set.range (volGammaRVToMuGammaRVLevelPlus (S := S) 1) :=
  GradedScissors.lpcls_not_mem_range_of_invariant (weightOneInvariant T separate) _ _ _ _
    (fun V : (volGammaRV M₀ S).Obj 1 => MuGammaRVObject.weightOneVal_of_finite
      (MuGammaRVObject.finite_weightOne_of_unitForm T separate V.1 V.2))
    (by
      change MuGammaRVObject.weightOneVal X ≠ 0
      rw [MuGammaRVObject.weightOneVal_of_not_finite hX]
      exact ENat.top_ne_zero)

include separate in
/-- An object of `μRV[1]` whose weight-one part (for `vrv ∘ ω`) has infinitely many values is not
in the image of `K₊ volRV[1]`. -/
theorem lpcls_not_mem_range_volRV {X : MuRVObject M₀ S 1}
    (hX : ¬ (valueClasses X.toGamma.weightOne).Finite) :
    GradedScissors.lpcls (C := muRV M₀ S) X ∉ Set.range (volRVToMuRVLevelPlus (S := S) 1) :=
  GradedScissors.lpcls_not_mem_range_of_invariant (weightOneRVInvariant T separate) _ _ _ _
    (fun V : (volRV M₀ S).Obj 1 => by
      have h1 : ∀ x, V.1.toGamma.form x = 1 := fun x => by
        change signedLabel O hO.out (V.1.form x) = 1
        rw [V.2 x, signedLabel_one]
      exact MuGammaRVObject.weightOneVal_of_finite
        (MuGammaRVObject.finite_weightOne_of_unitForm T separate V.1.toGamma h1))
    (by
      change MuGammaRVObject.weightOneVal X.toGamma ≠ 0
      rw [MuGammaRVObject.weightOneVal_of_not_finite hX]
      exact ENat.top_ne_zero)

/-! ### The objects with the volume form `1/vrv` -/

/-- The volume form `vrv(x)⁻¹` on a definable set of nonzero leading terms is definable. -/
theorem isRVSet_invSignedForm {A : Set (Fin 1 → RV0 O)} (hA : isRVSet M₀ S A)
    (hA0 : ∀ x ∈ A, x 0 ≠ 0) :
    isRVSet M₀ S {w : Fin 1 ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ((fun x : Fin 1 → RV0 O =>
        (signedLabel O hO.out (x 0))⁻¹) (w ∘ Sum.inl) : WithZero (SignedValueGroup O))} := by
  -- the extra coordinate is the product `z x`
  have hD : isRVSet M₀ S ({w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∘ Sum.inl ∈ A} ∩
      ({w | w (.inr 0) = w (.inl (.inr 0)) * w (.inl (.inl 0))} ∩
        {w | signedValue O hO.out (w (.inr 0)) = signedValue O hO.out 1})) :=
    isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) (Sum.inl ∘ Sum.inl) hA)
      (isRVSet_inter (isRVSet_mul _ _ _)
        (isRVSet_signedValue_eq_param (S := S) _ 1 (one_mem_base (S := S))))
  convert isRVSet_project (M := M₀) (S := S) hD using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨fun _ => w (.inr 0) * w (.inl 0), hw, rfl,
      (signedValue_eq_inv_iff (hA0 _ hw)).mp h⟩
  · rintro ⟨y, hw, hy, h⟩
    refine ⟨hw, (signedValue_eq_inv_iff (hA0 _ hw)).mpr ?_⟩
    have hy' : y 0 = w (.inr 0) * w (.inl 0) := hy
    change signedValue O hO.out (y 0) = _ at h
    rwa [hy'] at h

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rv_inv_mul_self {a : RV0 O} (h : a ≠ 0) : a⁻¹ * a = 1 :=
  inv_mul_cancel₀ (G₀ := RV0 O) h

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rv_eq_inv_of_mul_eq_one {a b : RV0 O} (h : b * a = 1) : b = a⁻¹ :=
  eq_inv_of_mul_eq_one_left (G := RV0 O) h

/-- The graph of `x ↦ x⁻¹` on a definable set of nonzero leading terms is definable. -/
theorem isRVSet_invRVForm {A : Set (Fin 1 → RV0 O)} (hA : isRVSet M₀ S A)
    (hA0 : ∀ x ∈ A, x 0 ≠ 0) :
    isRVSet M₀ S {w : Fin 1 ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧ w (.inr 0) = (w (.inl 0))⁻¹} := by
  have hD : isRVSet M₀ S ({w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∘ Sum.inl ∈ A} ∩
      ({w | w (.inr 0) = w (.inl (.inr 0)) * w (.inl (.inl 0))} ∩ {w | w (.inr 0) = 1})) :=
    isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) (Sum.inl ∘ Sum.inl) hA)
      (isRVSet_inter (isRVSet_mul _ _ _) (isRVSet_eq_param (S := S) _ 1 (one_mem_base (S := S))))
  convert isRVSet_project (M := M₀) (S := S) hD using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨fun _ => 1, hw, ?_, rfl⟩
    change 1 = w (.inr 0) * w (.inl 0)
    rw [h]
    exact (rv_inv_mul_self (hA0 _ hw)).symm
  · rintro ⟨y, hw, hy, h⟩
    refine ⟨hw, ?_⟩
    have hy' : y 0 = w (.inr 0) * w (.inl 0) := hy
    have h1 : y 0 = 1 := h
    rw [hy'] at h1
    exact rv_eq_inv_of_mul_eq_one h1

/-- The `RV`-volume form `x ↦ x⁻¹` on a definable set of nonzero leading terms is definable. -/
theorem definable_invRVForm {A : Set (Fin 1 → RV0 O)} (hA : isRVSet M₀ S A)
    (hA0 : ∀ x ∈ A, x 0 ≠ 0) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) (D := A) fun x (_ : Fin 1) => ((x.val 0)⁻¹ : RV0 O)) := by
  have h := isRVSet_invRVForm hA hA0
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : A, x.val = a .rv ∘ Sum.inl ∧
    (fun _ : Fin 1 => (x.val 0)⁻¹) = a .rv ∘ Sum.inr) ↔
    a .rv ∘ Sum.inl ∈ A ∧ a .rv (.inr 0) = (a .rv (.inl 0))⁻¹
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨hx ▸ x.property, (congrFun he 0).symm.trans (congrArg Inv.inv (congrFun hx 0))⟩
  · rintro ⟨hw, he⟩
    refine ⟨⟨_, hw⟩, rfl, funext fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact he.symm

/-- A definable set `A ⊆ RV^×` with the identity label and the volume form `1/vrv`, an object of
`μΓRV[1]`. -/
@[expose]
def invFormGammaObj (A : Set (Fin 1 → RV0 O)) (hA : isRVSet M₀ S A) (hA0 : ∀ x ∈ A, x 0 ≠ 0) :
    MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet A hA (fun x hx i => by rw [Fin.fin_one_eq_zero i]; exact hA0 x hx)
    (fun x => (signedLabel O hO.out (x 0))⁻¹) (isRVSet_invSignedForm hA hA0)

/-- A definable set `A ⊆ RV^×` with the identity label and the volume form `x ↦ x⁻¹`, an object
of `μRV[1]`. -/
@[expose]
def invFormRVObj (A : Set (Fin 1 → RV0 O)) (hA : isRVSet M₀ S A) (hA0 : ∀ x ∈ A, x 0 ≠ 0) :
    MuRVObject M₀ S 1 :=
  ⟨setRVObject A hA fun x hx i => by rw [Fin.fin_one_eq_zero i]; exact hA0 x hx,
    fun x => (x.val (0 : Fin 1))⁻¹, fun x => inv_ne_zero (G₀ := RV0 O) (hA0 x.val x.property),
    definable_invRVForm hA hA0⟩

theorem weightOne_invFormGammaObj (A : Set (Fin 1 → RV0 O)) (hA : isRVSet M₀ S A)
    (hA0 : ∀ x ∈ A, x 0 ≠ 0) : (invFormGammaObj A hA hA0).weightOne = A := by
  ext (x : Fin 1 → RV0 O)
  refine ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ?_⟩⟩
  change ((((signedLabel O hO.out (x 0))⁻¹).2 : O.ValueGroupˣ) : O.ValueGroup) *
    unsignedValue O (x 0) = 1
  rw [Prod.snd_inv, Units.val_inv_eq_inv_val, signedLabel_snd (hA0 x h)]
  exact inv_mul_cancel₀ (unsignedValue_ne_zero O (hA0 x h))

theorem weightOne_toGamma_invFormRVObj (A : Set (Fin 1 → RV0 O)) (hA : isRVSet M₀ S A)
    (hA0 : ∀ x ∈ A, x 0 ≠ 0) : (invFormRVObj A hA hA0).toGamma.weightOne = A := by
  ext (x : Fin 1 → RV0 O)
  refine ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ?_⟩⟩
  change (((signedLabel O hO.out (x 0)⁻¹).2 : O.ValueGroupˣ) : O.ValueGroup) *
    unsignedValue O (x 0) = 1
  rw [signedLabel_snd (inv_ne_zero (G₀ := RV0 O) (hA0 x h)), ← map_mul, inv_mul_cancel₀ (hA0 x h),
    map_one]

omit hO in
/-- Over a nontrivial value group, a set containing the representatives of all values less than
`1` has infinitely many values. -/
theorem not_finite_valueClasses_of_representatives [Nontrivial O.ValueGroupˣ]
    {A : Set (Fin 1 → RV0 O)}
    (hA : ∀ γ : O.ValueGroupˣ, γ < 1 → (fun _ => T.representative γ) ∈ A) :
    ¬ (valueClasses A).Finite := by
  obtain ⟨γ, hγ⟩ : ∃ γ : O.ValueGroupˣ, γ < 1 := by
    obtain ⟨δ, hδ⟩ := exists_ne (1 : O.ValueGroupˣ)
    rcases hδ.lt_or_gt with h | h
    · exact ⟨δ, h⟩
    · exact ⟨δ⁻¹, inv_lt_one'.mpr h⟩
  have hanti : StrictAnti fun n : ℕ => γ ^ n :=
    strictAnti_nat_of_succ_lt fun n => by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right' _ hγ
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => fun _ : Fin 1 => γ ^ (n + 1))
    (fun a b hab => Nat.succ_injective (hanti.injective (congrFun hab 0))) fun n => ?_
  refine ⟨fun _ => T.representative (γ ^ (n + 1)),
    hA _ (pow_lt_one' hγ (Nat.succ_ne_zero n)), funext fun _ => ?_⟩
  exact Units.ext ((RVValueSection.coe_valueCoordinate (T.representative_ne_zero _)).trans
    (T.unsignedValue_representative _))

/-! ### Remark 3.12 for the pairs `volΓRV[1] ⊆ μΓRV[1]` and `volRV[1] ⊆ μRV[1]` -/

private theorem isRVSet_nonzero : isRVSet M₀ S {x : Fin 1 → RV0 O | x 0 ≠ 0} :=
  isRVSet_compl (isRVSet_eq_param (S := S) (0 : Fin 1) 0 zero_mem_base)

omit hO in
include T in
private theorem not_finite_valueClasses_nonzero [Nontrivial O.ValueGroupˣ] :
    ¬ (valueClasses {x : Fin 1 → RV0 O | x 0 ≠ 0}).Finite :=
  not_finite_valueClasses_of_representatives T fun γ _ => T.representative_ne_zero γ

include separate in
/-- **Remark 3.12, the pair `volΓRV[1] ⊆ μΓRV[1]`.** When `Γ` is nontrivial, the map
`K₊ volΓRV[1] → K₊ μΓRV[1]` induced by the inclusion is not surjective: the class of
`(RV^×, id, 1/vrv)` is not in its image. -/
theorem remark_3_12_gammaRV_not_surjective [Nontrivial O.ValueGroupˣ] :
    ¬ Function.Surjective (volGammaRVToMuGammaRVLevelPlus (S := S) 1) := fun h =>
  lpcls_not_mem_range_volGammaRV T separate
    (by rw [weightOne_invFormGammaObj]; exact not_finite_valueClasses_nonzero T)
    (h (GradedScissors.lpcls (C := muGammaRV M₀ S)
      (invFormGammaObj _ isRVSet_nonzero fun _ h => h)))

include separate in
theorem remark_3_12_gammaRV_not_bijective [Nontrivial O.ValueGroupˣ] :
    ¬ Function.Bijective (volGammaRVToMuGammaRVLevelPlus (S := S) 1) := fun h =>
  remark_3_12_gammaRV_not_surjective T separate h.2

include separate in
/-- **Remark 3.12, the pair `volRV[1] ⊆ μRV[1]`.** When `Γ` is nontrivial, the map
`K₊ volRV[1] → K₊ μRV[1]` induced by the inclusion is not surjective: the class of
`(RV^×, id, x ↦ x⁻¹)` is not in its image. -/
theorem remark_3_12_rv_not_surjective [Nontrivial O.ValueGroupˣ] :
    ¬ Function.Surjective (volRVToMuRVLevelPlus (S := S) 1) := fun h =>
  lpcls_not_mem_range_volRV T separate
    (by rw [weightOne_toGamma_invFormRVObj]; exact not_finite_valueClasses_nonzero T)
    (h (GradedScissors.lpcls (C := muRV M₀ S)
      (invFormRVObj _ isRVSet_nonzero fun _ h => h)))

include separate in
theorem remark_3_12_rv_not_bijective [Nontrivial O.ValueGroupˣ] :
    ¬ Function.Bijective (volRVToMuRVLevelPlus (S := S) 1) := fun h =>
  remark_3_12_rv_not_surjective T separate h.2

/-! ### The objects `gh` on `RV°°` -/

section GH

variable (neg : rv O (-1) ∈ S.carrier .rv)

/-- `gh = (RV°°, id, 1/vrv)`, an object of `μΓRV[1]`. -/
@[expose]
def ghGammaObj : MuGammaRVObject M₀ S 1 :=
  invFormGammaObj (RVoo O) (isRVSet_RVoo neg) fun _ h => h.1

/-- `(RV°°, id, x ↦ x⁻¹)`, an object of `μRV[1]` with `vrv ∘ ω = 1/vrv`. -/
@[expose]
def ghRVObj : MuRVObject M₀ S 1 := invFormRVObj (RVoo O) (isRVSet_RVoo neg) fun _ h => h.1

omit hO neg in
include T in
theorem not_finite_valueClasses_RVoo [Nontrivial O.ValueGroupˣ] :
    ¬ (valueClasses (RVoo O)).Finite :=
  not_finite_valueClasses_of_representatives T fun γ hγ =>
    ⟨T.representative_ne_zero γ, by
      rw [T.unsignedValue_representative]
      exact_mod_cast hγ⟩

include separate in
/-- **Remark 3.12 for `gh`.** The class of `gh = (RV°°, id, 1/vrv)` is not in the image of
`K₊ volΓRV[1] → K₊ μΓRV[1]`. -/
theorem lpcls_ghGammaObj_not_mem_range [Nontrivial O.ValueGroupˣ] :
    GradedScissors.lpcls (C := muGammaRV M₀ S) (ghGammaObj neg) ∉
      Set.range (volGammaRVToMuGammaRVLevelPlus (S := S) 1) :=
  lpcls_not_mem_range_volGammaRV T separate (by
    rw [ghGammaObj, weightOne_invFormGammaObj]
    exact not_finite_valueClasses_RVoo T)

include separate in
/-- The class of `(RV°°, id, x ↦ x⁻¹)` is not in the image of `K₊ volRV[1] → K₊ μRV[1]`. -/
theorem lpcls_ghRVObj_not_mem_range [Nontrivial O.ValueGroupˣ] :
    GradedScissors.lpcls (C := muRV M₀ S) (ghRVObj neg) ∉
      Set.range (volRVToMuRVLevelPlus (S := S) 1) :=
  lpcls_not_mem_range_volRV T separate (by
    rw [ghRVObj, weightOne_toGamma_invFormRVObj]
    exact not_finite_valueClasses_RVoo T)

end GH

/-! ### The object `gh` of Proposition 3.23 -/

section Proposition323

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable [Field E] [Module E (Additive O.ValueGroupˣ)] {JG JS : Language}
  [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {G : Submodule E (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (interpret : ValueObject.SignedInterpretation (J := JG) (H := JS)
    (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := L) O hO.out P) S
      (sharp (canonicalStructure (L := L) O hO.out P) (signedLabel O hO.out) D))
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (hV : OrderedValueData JG G.toAddSubgroup)

/-- Every point of the object `gh` of Proposition 3.23 has weight `1`. -/
theorem weightOne_ghObj : (ghObj interpret defSharp hmul hV).weightOne = RVoo O := by
  refine (Set.Subset.antisymm (MuGammaRVObject.weightOne_subset _) fun x h => ⟨h, ?_⟩).trans
    (ghObj_carrier interpret defSharp hmul hV)
  change Fin 1 → RV0 O at x
  have h0 : x 0 ≠ 0 := h.1 0
  change ((sharpForm (fun y : rvooSet O => (y.val 0)⁻¹) x).2 : O.ValueGroup) *
    unsignedValue O (x 0) = 1
  rw [sharpForm_of_mem _ h.2]
  change ((((signedLabel O hO.out (x 0))⁻¹).2 : O.ValueGroupˣ) : O.ValueGroup) *
    unsignedValue O (x 0) = 1
  rw [Prod.snd_inv, Units.val_inv_eq_inv_val, signedLabel_snd h0]
  exact inv_mul_cancel₀ (unsignedValue_ne_zero O h0)

include separate in
/-- **Remark 3.12 for the object `gh` of Proposition 3.23.** Its class is not in the image of
`K₊ volΓRV[1] → K₊ μΓRV[1]`. -/
theorem lpcls_ghObj_not_mem_range [Nontrivial O.ValueGroupˣ] :
    GradedScissors.lpcls (C := muGammaRV M₀ S) (ghObj interpret defSharp hmul hV) ∉
      Set.range (volGammaRVToMuGammaRVLevelPlus (S := S) 1) :=
  lpcls_not_mem_range_volGammaRV T separate (by
    rw [weightOne_ghObj]
    exact not_finite_valueClasses_RVoo T)

end Proposition323

end IntegrationTCVF.Section3
