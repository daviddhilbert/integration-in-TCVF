module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.SetNotation
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import HilbertMathlib.Foundation.FiniteSets.RectanglePartitionAdditivity
public import TCVFSection3.ValueSlices
import all Section4.Subrectangles
import all Section4.NormalRectangles
import all Section4.ResidueWeights
import all Section4.DefinableResidueMatrices

/-!
# Cutting a weighted rectangle

The tensor of a weighted rectangle is the sum of the tensors of the pieces of any partition of its
labels into subrectangles (`WRect.tens_eq_sum_sub`): the residue factor and the value factor are
finitely additive on definable sets, so `grid_additive` applies.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Cuts

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance cutAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance cutSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  {Tg : Type*} [Semiring Tg]
  (res : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+* Tg)
  (val : (muGamma (J := JS) A F).Semiring →+* Tg)

omit hO [LinearOrder F] in
theorem unitTuple_image_inter {m : ℕ} (X Y : Set (Fin m → v.ker)) :
    unitSet O v (Equiv.refl _) (X ∩ Y) = unitSet O v (Equiv.refl _) X ∩ unitSet O v (Equiv.refl _) Y :=
  Set.image_inter (unitTuple_injective O v (Equiv.refl _))

omit hO [LinearOrder F] in
theorem unitTuple_image_diff {m : ℕ} (X Y : Set (Fin m → v.ker)) :
    unitSet O v (Equiv.refl _) (X \ Y) = unitSet O v (Equiv.refl _) X \ unitSet O v (Equiv.refl _) Y :=
  Set.image_sdiff (unitTuple_injective O v (Equiv.refl _)) X Y

omit hO [LinearOrder F] in
theorem unitTuple_image_union {m : ℕ} (X Y : Set (Fin m → v.ker)) :
    unitSet O v (Equiv.refl _) (X ∪ Y) = unitSet O v (Equiv.refl _) X ∪ unitSet O v (Equiv.refl _) Y :=
  Set.image_union _ X Y

/-- The residue factor of a set of unit tuples, `0` if it is not definable. -/
@[expose]
def resMeasure {m : ℕ} (X : Set (Fin m → v.ker)) : Tg := by
  classical
  exact if h : isRVSet M₀ S (unitSet O v (Equiv.refl _) X) then
    res ((muGammaRES M₀ S).cls (posResObj (unitSet O v (Equiv.refl _) X) h
      (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i) (fun _ => 1) (isRVSet_unitForm h)))
  else 0

omit [Field F] [LinearOrder F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem isRVSet_empty' {I : Type} : isRVSet M₀ S (∅ : Set (I → RV0 O)) := by
  simpa using isRVSet_iUnion (M := M₀) (S := S) (D := fun i : Fin 0 => i.elim0)

include laws sat in
omit [LinearOrder F] in
theorem resMeasure_union {m : ℕ} {X Y : Set (Fin m → v.ker)}
    (hX : isRVSet M₀ S (unitSet O v (Equiv.refl _) X))
    (hY : isRVSet M₀ S (unitSet O v (Equiv.refl _) Y)) (hXY : Disjoint X Y) :
    resMeasure hv hs res (X ∪ Y) = resMeasure hv hs res X + resMeasure hv hs res Y := by
  classical
  have hU : isRVSet M₀ S (unitSet O v (Equiv.refl _) (X ∪ Y)) := by
    rw [unitTuple_image_union]
    exact SortedDefinableOver.union hX hY
  unfold resMeasure
  rw [dite_eq_left hU, dite_eq_left hX, dite_eq_left hY, ← map_add]
  congr 1
  have h := cls_res_posResObj_iUnion laws sat 2 hU
    (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i) (fun _ => 1) (isRVSet_unitForm hU)
    ![unitSet O v (Equiv.refl _) X, unitSet O v (Equiv.refl _) Y]
    (fun i => by fin_cases i <;> simpa) (fun i => by
      fin_cases i
      · exact (unitTuple_image_union X Y).symm ▸ subset_union_left
      · exact (unitTuple_image_union X Y).symm ▸ subset_union_right)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact (Set.disjoint_image_iff (unitTuple_injective O v (Equiv.refl _))).mpr hXY
      · exact (Set.disjoint_image_iff (unitTuple_injective O v (Equiv.refl _))).mpr hXY.symm
      · exact absurd rfl hij)
    (by
      rw [unitTuple_image_union]
      ext x
      simp [Fin.exists_fin_two])
  rw [h, Fin.sum_univ_two]
  rfl

include laws sat in
omit [LinearOrder F] in
theorem resMeasure_empty {m : ℕ} : resMeasure hv hs res (∅ : Set (Fin m → v.ker)) = 0 := by
  classical
  have hU : isRVSet M₀ S (unitSet O v (Equiv.refl _) (∅ : Set (Fin m → v.ker))) := by
    rw [show unitSet O v (Equiv.refl _) (∅ : Set (Fin m → v.ker)) = ∅ from Set.image_empty _]
    exact isRVSet_empty'
  unfold resMeasure
  rw [dite_eq_left hU]
  have h := cls_res_posResObj_iUnion laws sat 0 hU
    (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i) (fun _ => 1) (isRVSet_unitForm hU)
    Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (by rw [show unitSet O v (Equiv.refl _) (∅ : Set (Fin m → v.ker)) = ∅ from Set.image_empty _]
        exact iUnion_of_empty _)
  rw [h, Finset.univ_eq_empty, Finset.sum_empty, map_zero]

include interpret in
omit [LinearOrder F] in
/-- The graph of the volume form of a weighted rectangle over a definable subset of its values. -/
theorem WRect.form_def_sub {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    {Q : Set (Fin R.rect.r → Additive O.ValueGroupˣ)}
    (hQ : (G : Set (Additive O.ValueGroupˣ)).Definable JG Q) (hQR : Q ⊆ R.rect.values) :
    A.Definable JS {w : Fin (R.rect.r + 1) → SignedValueGroup O |
      ∃ x : signedSet Q, x.val = Fin.init w ∧ w (Fin.last R.rect.r) = R.form x.val} :=
  form_def_restrict (σ := fun x => R.form x.val) R.form_def (signedSet_definable interpret hQ)
    (signedSet_mono hQR)

/-- The value factor of a weighted rectangle restricted to a set of values, `0` if it is not a
definable subset. -/
@[expose]
def WRect.valMeasure {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (Q : Set (Fin R.rect.r → Additive O.ValueGroupˣ)) : Tg := by
  classical
  exact if h : (G : Set (Additive O.ValueGroupˣ)).Definable JG Q ∧ Q ⊆ R.rect.values then
    val ((muGamma (J := JS) A F).cls (MuValueObject.single (signedSet Q)
      (signedSet_definable interpret h.1) (fun x => R.form x.val) (WRect.form_def_sub interpret R h.1 h.2)))
  else 0

theorem WRect.valMeasure_union {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    {X Y : Set (Fin R.rect.r → Additive O.ValueGroupˣ)}
    (hX : (G : Set (Additive O.ValueGroupˣ)).Definable JG X ∧ X ⊆ R.rect.values)
    (hY : (G : Set (Additive O.ValueGroupˣ)).Definable JG Y ∧ Y ⊆ R.rect.values)
    (hXY : Disjoint X Y) :
    R.valMeasure interpret val (X ∪ Y) = R.valMeasure interpret val X + R.valMeasure interpret val Y := by
  classical
  have hU : (G : Set (Additive O.ValueGroupˣ)).Definable JG (X ∪ Y) ∧ X ∪ Y ⊆ R.rect.values :=
    ⟨hX.1.union hY.1, union_subset hX.2 hY.2⟩
  unfold WRect.valMeasure
  rw [dite_eq_left hU, dite_eq_left hX, dite_eq_left hY, ← map_add]
  congr 1
  have himg : signedSet (X ∪ Y) = signedSet X ∪ signedSet Y := Set.image_union _ X Y
  exact cls_single_union (signedSet_definable interpret hU.1) _ _
    (signedSet_definable interpret hX.1) (signedSet_definable interpret hY.1)
    (himg ▸ subset_union_left) (himg ▸ subset_union_right)
    ((Set.disjoint_image_iff comp_positiveValueLabel_injective).mpr hXY) himg.symm

theorem WRect.valMeasure_empty {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k) :
    R.valMeasure interpret val ∅ = 0 := by
  classical
  have hU : (G : Set (Additive O.ValueGroupˣ)).Definable JG (∅ : Set (Fin R.rect.r → _)) ∧
      (∅ : Set (Fin R.rect.r → Additive O.ValueGroupˣ)) ⊆ R.rect.values :=
    ⟨definable_empty, empty_subset _⟩
  unfold WRect.valMeasure
  rw [dite_eq_left hU]
  have himg : signedSet (∅ : Set (Fin R.rect.r → Additive O.ValueGroupˣ)) = ∅ := Set.image_empty _
  rw [cls_single_iUnion 0 _ _ _ Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (by rw [himg]; exact iUnion_of_empty _), Finset.univ_eq_empty, Finset.sum_empty, map_zero]

include laws sat in
/-- **The tensor of a weighted rectangle is the sum of the tensors of the pieces of a partition of
its labels into subrectangles.** -/
theorem WRect.tens_eq_sum_sub {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k) {n : ℕ}
    (p : Fin n → Subrectangle R.rect)
    (hdisj : Pairwise fun a b => Disjoint (p a).labels (p b).labels)
    (hcover : ⋃ a, (p a).labels = R.rect.units ×ˢ R.rect.values) :
    R.tens interpret hv hs res val = ∑ a, (R.sub interpret (p a)).tens interpret hv hs res val := by
  classical
  have hR : R.tens interpret hv hs res val =
      resMeasure hv hs res R.rect.units * R.valMeasure interpret val R.rect.values := by
    unfold WRect.tens resMeasure WRect.valMeasure
    rw [dite_eq_left R.rect.unitsDef, dite_eq_left ⟨R.rect.valuesDef, subset_rfl⟩]
    rfl
  have hRp (a : Fin n) : (R.sub interpret (p a)).tens interpret hv hs res val =
      resMeasure hv hs res (p a).units * R.valMeasure interpret val (p a).values := by
    unfold WRect.tens resMeasure WRect.valMeasure
    rw [dite_eq_left (p a).unitsDef, dite_eq_left ⟨(p a).valuesDef, (p a).valuesSub⟩]
    rfl
  rw [hR, Finset.sum_congr rfl fun a _ => hRp a]
  refine grid_additive (good := fun X => isRVSet M₀ S (unitSet O v (Equiv.refl _) X))
    (good' := fun Q => (G : Set (Additive O.ValueGroupˣ)).Definable JG Q ∧ Q ⊆ R.rect.values)
    ?_ ?_ ?_ ?_ (fun X Y hX hY hXY => resMeasure_union hv hs laws sat res hX hY hXY)
    (resMeasure_empty hv hs laws sat res) ?_ ?_ ?_ ?_
    (fun X Y hX hY hXY => WRect.valMeasure_union interpret val R hX hY hXY)
    (WRect.valMeasure_empty interpret val R)
    R.rect.unitsDef ⟨R.rect.valuesDef, subset_rfl⟩ (fun a => (p a).units) (fun a => (p a).values)
    (fun a => (p a).unitsDef) (fun a => ⟨(p a).valuesDef, (p a).valuesSub⟩) (fun a => (p a).unitsSub)
    (fun a => (p a).valuesSub) hdisj hcover
  · rw [show unitSet O v (Equiv.refl _) (∅ : Set (Fin R.rect.m → v.ker)) = ∅ from Set.image_empty _]
    exact isRVSet_empty'
  · intro X Y hX hY
    rw [unitTuple_image_inter]
    exact isRVSet_inter hX hY
  · intro X Y hX hY
    rw [unitTuple_image_diff, Set.sdiff_eq]
    exact isRVSet_inter hX (isRVSet_compl hY)
  · intro X Y hX hY
    rw [unitTuple_image_union]
    exact SortedDefinableOver.union hX hY
  · exact ⟨definable_empty, empty_subset _⟩
  · exact fun X Y hX hY => ⟨hX.1.inter hY.1, inter_subset_left.trans hX.2⟩
  · exact fun X Y hX hY => ⟨by rw [Set.sdiff_eq]; exact hX.1.inter hY.1.compl,
      sdiff_subset.trans hX.2⟩
  · exact fun X Y hX hY => ⟨hX.1.union hY.1, union_subset hX.2 hY.2⟩

end Cuts

end IntegrationTCVF.Section3
