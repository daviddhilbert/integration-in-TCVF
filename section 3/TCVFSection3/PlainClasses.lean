module

public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.Remark324Forcing
import all Section4.SignedValueGeneration

/-!
# Notation 3.15 · The distinguished elements without volume forms

In the first paper's total Grothendieck semirings `K₊ RES[*]` and `K₊ Γ[*]` (`ResidueSemiring`,
`SemiringOfSets`), and in the ring `K RV[*]` (`rvScissors`), all elements below being classes, or
combinations of classes, of one degree:

* `1_K = [{1}]`, the class of a one-point object of degree `0`, which is `1` (`oneKClass`,
  `oneKClass_eq_one`); the degree-one elements `[1] = [{1}]`, `[T] = [K⁺]`, `[-T] = [K⁻]` and
  `[A] = [T] + [-T] + [1]` of `K₊ RES[*]` (`resOneClass`, `resTClass`, `resNegTClass`, `resAClass`);
* `1_Γ = [Γ⁰]`, of degree `0`, which is `1` (`oneGammaClass`, `oneGammaClass_eq_one`); the
  degree-one elements `[e] = [{1}]`, `[H] = [(0, 1)]` and `[H⁻¹] = [(1, ∞)]` of `K₊ Γ[*]`, the
  intervals of the signed value group, whose order is inverse to that of `|Γ|` (`eClass`,
  `HClass`, `HinvClass`);
* `P = [1] - [RV°°]`, a difference of degree-one classes in `K RV[*]` (`PclassRV`), and in
  `K μRV[*]` with the `RV`-volume form `1` (`PclassMuRV`), which goes to `P` of `K μΓRV[*]`
  (`muRVToGammaRV_PclassMuRV`).

The elements with the constant volume form `1` in `K μΓRV[*]` are those of `Remark324` and
`Remark324Forcing` (`oneObj`, `Tobj`, `RVooObj`, `Hobj`, `Pclass`); their underlying objects of `RV`
are the ones used here.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open GeneralizedEuler.Section4.ValueObject

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### `RES` and `RV` -/

section Residue

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "lab" => signedLabel O hO.out

/-- A set of points with coordinates of unsigned value `1`, with the identity label, is an object
of `RES`. -/
theorem setRVObject_isResidue {n : ℕ} {X : Set (Fin n → RV0 O)} (hX : isRVSet M₀ S X)
    (hnz : ∀ x ∈ X, ∀ i, x i ≠ 0) (h1 : ∀ x ∈ X, ∀ i, unsignedValue O (x i) = 1) :
    (setRVObject X hX hnz).IsResidue M₀ S lab := by
  refine (rvObject_isResidue_iff _ _ _ _).mpr ?_
  refine ((Set.finite_univ (α := Fin n → SignTypeˣ)).image
    fun s i => ((s i, 1) : SignedValueGroup O)).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨fun i => (lab (x.val i)).1, Set.mem_univ _, funext fun i => ?_⟩
  have h : (lab (x.val i)).2 = 1 :=
    Units.val_eq_one.mp ((signedLabel_snd (hnz _ x.property i)).trans (h1 _ x.property i))
  exact Prod.ext rfl h.symm

/-- The point of degree `0` is an object of `RES`. -/
theorem pointRVObject_isResidue : (pointRVObject (S := S)).IsResidue M₀ S lab :=
  (rvObject_isResidue_iff _ _ _ _).mpr ((Set.finite_singleton
    (Fin.elim0 : Fin 0 → SignedValueGroup O)).subset (by
      rintro _ ⟨x, rfl⟩
      exact funext fun i => i.elim0))

/-- **`1_K = [{1}]`** in `K₊ RES[*]`, the class of the one-point object of degree `0`. -/
@[expose]
def oneKClass : ResidueSemiring M₀ S lab :=
  residueClass (pointRVObject (S := S)) pointRVObject_isResidue

theorem oneKClass_eq_one : oneKClass (S := S) = 1 :=
  residue_class_one _ _ ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr
    ⟨Set.mem_univ _, fun _ _ => funext fun i => i.elim0⟩⟩

/-- **`[1] = [{1}]`**, a degree-one element of `K₊ RES[*]`. -/
@[expose]
def resOneClass : ResidueSemiring M₀ S lab :=
  residueClass (setRVObject (Oneset O) (isRVSet_Oneset (S := S)) Oneset_ne_zero)
    (setRVObject_isResidue _ _ fun x hx i => by
      rw [Fin.fin_one_eq_zero i, show x 0 = 1 from hx, map_one])

/-- **`[T] = [K⁺]`**, a degree-one element of `K₊ RES[*]`: the class of the positive leading terms
of unsigned value `1`. -/
@[expose]
def resTClass : ResidueSemiring M₀ S lab :=
  residueClass (setRVObject (Tset O) (isRVSet_Tset (S := S)) Tset_ne_zero)
    (setRVObject_isResidue _ _ fun x hx i => by rw [Fin.fin_one_eq_zero i]; exact hx.2)

variable (O) in
/-- `-T = K⁻`: the negative leading terms of unsigned value `1`. -/
@[expose]
def TnegSet : Set (Fin 1 → RV0 O) :=
  {x | x 0 ≠ 0 ∧ ¬ IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) = 1}

theorem isRVSet_TnegSet : isRVSet M₀ S (TnegSet O) :=
  isRVSet_inter (isRVSet_compl (isRVSet_eq_param (S := S) (0 : Fin 1) 0 zero_mem_base))
    (isRVSet_inter (isRVSet_compl (isRVSet_pos (S := S) 0)) (isRVSet_unit (S := S) 0))

omit [IsStrictOrderedRing K] hO in
theorem TnegSet_ne_zero : ∀ x ∈ TnegSet O, ∀ i, x i ≠ 0 := fun x hx i => by
  rw [Fin.fin_one_eq_zero i]
  exact hx.1

/-- **`[-T] = [K⁻]`**, a degree-one element of `K₊ RES[*]`. -/
@[expose]
def resNegTClass : ResidueSemiring M₀ S lab :=
  residueClass (setRVObject (TnegSet O) (isRVSet_TnegSet (S := S)) TnegSet_ne_zero)
    (setRVObject_isResidue _ _ fun x hx i => by rw [Fin.fin_one_eq_zero i]; exact hx.2.2)

/-- **`[A] = [T] + [-T] + [1]`**, a degree-one element of `K₊ RES[*]`. -/
@[expose]
def resAClass : ResidueSemiring M₀ S lab :=
  resTClass (S := S) + resNegTClass (S := S) + resOneClass (S := S)

/-- **`P = [1] - [RV°°]`**, a degree-one element of the ring `K RV[*]`. -/
@[expose]
def PclassRV (neg : rv O (-1) ∈ S.carrier .rv) : (rvScissors M₀ S).Ring :=
  (rvScissors M₀ S).rcls (setRVObject (Oneset O) (isRVSet_Oneset (S := S)) Oneset_ne_zero) -
    (rvScissors M₀ S).rcls (setRVObject (RVoo O) (isRVSet_RVoo (S := S) neg) RVoo_ne_zero)

/-- **`P = [1] - [RV°°]`**, a degree-one element of the ring `K μRV[*]`, with the constant
`RV`-volume form `1`. -/
@[expose]
def PclassMuRV (neg : rv O (-1) ∈ S.carrier .rv) : (muRV M₀ S).Ring :=
  (muRV M₀ S).rcls (RVObject.withUnitForm (oneObj (S := S)).toRVObject) -
    (muRV M₀ S).rcls (RVObject.withUnitForm (RVooObj (S := S) neg).toRVObject)

/-- `K μRV[*] → K μΓRV[*]` sends `P` to `P`. -/
theorem muRVToGammaRV_PclassMuRV (neg : rv O (-1) ∈ S.carrier .rv) :
    muRVToGammaRV S (PclassMuRV neg) = Pclass neg := by
  rw [PclassMuRV, map_sub, muRVToGammaRV_rcls, muRVToGammaRV_rcls,
    withUnitForm_toGamma (oneObj (S := S)) fun _ => rfl,
    withUnitForm_toGamma (RVooObj (S := S) neg) fun _ => rfl]
  rfl

end Residue

/-! ### `Γ` -/

section Value

variable {F : Type*} [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

/-- **`1_Γ = [Γ⁰]`** in `K₊ Γ[*]`, the class of the point of degree `0`. -/
@[expose]
def oneGammaClass : SemiringOfSets (J := JS) A :=
  pieceClass ({Fin.elim0} : Set (Fin 0 → SignedValueGroup O)) definable_singleton_elim0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem oneGammaClass_eq_one : oneGammaClass (JS := JS) (A := A) = 1 :=
  pieceClass_degree_zero _ _

/-- **`[e] = [{1}]`**, a degree-one element of `K₊ Γ[*]`. -/
@[expose]
def eClass : SemiringOfSets (J := JS) A :=
  pieceClass {v : Fin 1 → SignedValueGroup O | v 0 = 1} (gdef_one hmul)

include interpret in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- The positive signed values are definable. -/
theorem definable_posSign : A.Definable JS {v : Fin 1 → SignedValueGroup O | (v 0).1 = 1} := by
  apply (interpret _).mpr
  intro b
  by_cases h : b 0 = 1
  · convert (Set.definable_univ :
      (Gm : Set (Additive O.ValueGroupˣ)).Definable JG (univ : Set (Fin 1 → Additive O.ValueGroupˣ)))
      using 1
    ext x
    exact iff_of_true h trivial
  · convert (Set.definable_empty :
      (Gm : Set (Additive O.ValueGroupˣ)).Definable JG (∅ : Set (Fin 1 → Additive O.ValueGroupˣ)))
      using 1
    ext x
    exact iff_of_false h id

variable (O) in
/-- `H = (0, 1)` in the signed value group: positive, of unsigned value `< 1` in Lean's order. -/
@[expose]
def HvalSet : Set (Fin 1 → SignedValueGroup O) := {v | (v 0).1 = 1 ∧ (v 0).2 < 1}

variable (O) in
/-- `H⁻¹ = (1, ∞)` in the signed value group. -/
@[expose]
def HinvSet : Set (Fin 1 → SignedValueGroup O) := {v | (v 0).1 = 1 ∧ 1 < (v 0).2}

include interpret hV in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem HvalSet_definable : A.Definable JS (HvalSet O) :=
  (definable_posSign interpret).inter (rvooSet_definable hV interpret)

include interpret hV in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem HinvSet_definable : A.Definable JS (HinvSet O) := by
  refine (definable_posSign interpret).inter ?_
  apply (interpret _).mpr
  intro b
  convert (hV.lt' le_rfl (JG.definableFun_const _ Gm.zero_mem) (Set.DefinableFun.proj JG) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG {x : Fin 1 → Additive O.ValueGroupˣ | 0 < x 0})
    using 1
  ext x
  exact Iff.rfl

/-- **`[H] = [(0, 1)]`**, a degree-one element of `K₊ Γ[*]`. -/
@[expose]
def HClass : SemiringOfSets (J := JS) A := pieceClass (HvalSet O) (HvalSet_definable hV interpret)

/-- **`[H⁻¹] = [(1, ∞)]`**, a degree-one element of `K₊ Γ[*]`. -/
@[expose]
def HinvClass : SemiringOfSets (J := JS) A :=
  pieceClass (HinvSet O) (HinvSet_definable hV interpret)

end Value

end IntegrationTCVF.Section3
