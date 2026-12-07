module

public import TCVFSection3.HalfLines
public import TCVFSection3.ValuePieces
import all Section4.SignedValueGeneration

/-!
# Remark 3.24 · The relation `[H]² + [H][e] = 0` in `K μΓ[*]`

The two morphisms of `μΓ[2]` of Remark 3.24 and the relation they give in the Grothendieck ring
`K μΓ[*]` of the value category (`(muGamma A F).Ring`).

The signed value group `Γ` is `SignedValueGroup O`; a positive element `γ` is `(1, |γ|)`, and on
positive elements the order of `Γ` is Lean's order of the second coordinate in `O.ValueGroupˣ`
(as for `H = (0, 1)`, which is `HvalSet O = halfSet O 1`). In the coordinates `(t, x)` of `Γ²`:

* `EvalSet`: `t ∈ H` and `x > t`; `E'valSet`: `t ∈ H` and `x > 1`; both carry the volume form
  `(t, x) ↦ x⁻¹` (`Eval`, `E'val`);
* `MidvalSet`: `t < x < 1` (with `t`, `x` positive), and `LinevalSet`: `t ∈ H`, `x = 1`, with the
  same volume form (`Midval`, `Lineval`);
* `HHvalSet = H × H` with the volume form `1` (`HHval`), and `e = {1}` with the volume form `1`
  (`eVal`).

The morphisms:

* `quotValHom : Eval → E'val`, `(t, x) ↦ (t, x/t)`, whose linear part in the additive coordinates
  of `|Γ|` is `quotValMatrix = !![1, 0; -1, 1]` at every point (`quotValHom_linearPart`), of
  determinant `1` (`quotValMatrix_det`);
* `prodValHom : HHval → Midval`, `(a, b) ↦ (ab, b)`, with linear part
  `prodValMatrix = !![1, 1; 0, 1]` (`prodValHom_linearPart`), of determinant `1`
  (`prodValMatrix_det`).

`EvalSet` is the disjoint union of `MidvalSet`, `LinevalSet` and `E'valSet` (`cls_Eval_cut`), the
class of `HHval` is `[H]²` (`cls_HHval`) and that of `Lineval` is `[H][e]` (`cls_Lineval`), where
`[H]` is the class of `halfVal … 1`. Hence `[H]² + [H][e] = 0` in `K μΓ[*]`
(`relation_H_sq_value`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open GeneralizedEuler.Section4.ValueObject

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### The sets -/

section Sets

variable (O)

/-- `E = {(t, x) : t ∈ H, x > t}` in `Γ²`. -/
@[expose]
def EvalSet : Set (Fin 2 → SignedValueGroup O) :=
  {v | (v 0).1 = 1 ∧ (v 0).2 < 1 ∧ (v 1).1 = 1 ∧ (v 0).2 < (v 1).2}

/-- `E' = {(t, x) : t ∈ H, x > 1}` in `Γ²`. -/
@[expose]
def E'valSet : Set (Fin 2 → SignedValueGroup O) :=
  {v | (v 0).1 = 1 ∧ (v 0).2 < 1 ∧ (v 1).1 = 1 ∧ 1 < (v 1).2}

/-- `{(t, x) : 0 < t < x < 1}` in `Γ²`. -/
@[expose]
def MidvalSet : Set (Fin 2 → SignedValueGroup O) :=
  {v | (v 0).1 = 1 ∧ (v 1).1 = 1 ∧ (v 0).2 < (v 1).2 ∧ (v 1).2 < 1}

/-- `H × e = {(t, 1) : t ∈ H}` in `Γ²`. -/
@[expose]
def LinevalSet : Set (Fin 2 → SignedValueGroup O) :=
  {v | (v 0).1 = 1 ∧ (v 0).2 < 1 ∧ v 1 = 1}

/-- `H² = H × H` in `Γ²`. -/
@[expose]
def HHvalSet : Set (Fin 2 → SignedValueGroup O) :=
  {v | (v 0).1 = 1 ∧ (v 0).2 < 1 ∧ (v 1).1 = 1 ∧ (v 1).2 < 1}

/-- `e = {1}` in `Γ`. -/
@[expose]
def eValSet : Set (Fin 1 → SignedValueGroup O) := {v | v 0 = 1}

variable {O}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem EvalSet_eq_union : EvalSet O = MidvalSet O ∪ (LinevalSet O ∪ E'valSet O) := by
  ext v
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    rcases lt_trichotomy (v 1).2 1 with h | h | h
    · exact Or.inl ⟨h0, h2, h3, h⟩
    · exact Or.inr (Or.inl ⟨h0, h1, Prod.ext h2 h⟩)
    · exact Or.inr (Or.inr ⟨h0, h1, h2, h⟩)
  · rintro (⟨h0, h2, h3, h⟩ | ⟨h0, h1, h⟩ | ⟨h0, h1, h2, h⟩)
    · exact ⟨h0, h3.trans h, h2, h3⟩
    · refine ⟨h0, h1, by rw [h]; rfl, ?_⟩
      rw [h]
      exact h1
    · exact ⟨h0, h1, h2, h1.trans h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem disjoint_MidvalSet_rest : Disjoint (MidvalSet O) (LinevalSet O ∪ E'valSet O) := by
  refine Set.disjoint_left.mpr ?_
  rintro v ⟨-, -, -, h⟩ (⟨-, -, h'⟩ | ⟨-, -, -, h'⟩)
  · rw [h'] at h
    exact lt_irrefl _ h
  · exact lt_asymm h h'

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem disjoint_LinevalSet_E'valSet : Disjoint (LinevalSet O) (E'valSet O) := by
  refine Set.disjoint_left.mpr ?_
  rintro v ⟨-, -, h⟩ ⟨-, -, -, h'⟩
  rw [h] at h'
  exact lt_irrefl _ h'

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem MidvalSet_subset : MidvalSet O ⊆ EvalSet O := by
  rw [EvalSet_eq_union]
  exact subset_union_left

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem LineE'valSet_subset : LinevalSet O ∪ E'valSet O ⊆ EvalSet O := by
  rw [EvalSet_eq_union]
  exact subset_union_right

end Sets

/-! ### The maps -/

section Maps

/-- `(t, x) ↦ (t, x/t)`. -/
@[expose]
def quotValMap (y : Fin 2 → SignedValueGroup O) : Fin 2 → SignedValueGroup O := ![y 0, y 1 / y 0]

/-- `(t, y) ↦ (t, yt)`, the inverse of `quotValMap`. -/
@[expose]
def quotValMapInv (y : Fin 2 → SignedValueGroup O) : Fin 2 → SignedValueGroup O :=
  ![y 0, y 1 * y 0]

/-- `(a, b) ↦ (ab, b)`. -/
@[expose]
def prodValMap (y : Fin 2 → SignedValueGroup O) : Fin 2 → SignedValueGroup O := ![y 0 * y 1, y 1]

/-- `(t, x) ↦ (t/x, x)`, the inverse of `prodValMap`. -/
@[expose]
def prodValMapInv (y : Fin 2 → SignedValueGroup O) : Fin 2 → SignedValueGroup O :=
  ![y 0 / y 1, y 1]

omit [LinearOrder K] [IsStrictOrderedRing K] hO

theorem quotValMap_mem {y : Fin 2 → SignedValueGroup O} (hy : y ∈ EvalSet O) :
    quotValMap y ∈ E'valSet O := by
  obtain ⟨h0, h1, h2, h3⟩ := hy
  refine ⟨h0, h1, ?_, ?_⟩
  · change (y 1 / y 0).1 = 1
    rw [Prod.fst_div, h0, h2, div_one]
  · change 1 < (y 1 / y 0).2
    rw [Prod.snd_div]
    exact one_lt_div'.mpr h3

theorem quotValMapInv_mem {y : Fin 2 → SignedValueGroup O} (hy : y ∈ E'valSet O) :
    quotValMapInv y ∈ EvalSet O := by
  obtain ⟨h0, h1, h2, h3⟩ := hy
  refine ⟨h0, h1, ?_, ?_⟩
  · change (y 1 * y 0).1 = 1
    rw [Prod.fst_mul, h0, h2, mul_one]
  · change (y 0).2 < (y 1 * y 0).2
    rw [Prod.snd_mul]
    exact lt_mul_of_one_lt_left' _ h3

theorem prodValMap_mem {y : Fin 2 → SignedValueGroup O} (hy : y ∈ HHvalSet O) :
    prodValMap y ∈ MidvalSet O := by
  obtain ⟨h0, h1, h2, h3⟩ := hy
  refine ⟨?_, h2, ?_, h3⟩
  · change (y 0 * y 1).1 = 1
    rw [Prod.fst_mul, h0, h2, mul_one]
  · change (y 0 * y 1).2 < (y 1).2
    rw [Prod.snd_mul]
    exact mul_lt_of_lt_one_left' _ h1

theorem prodValMapInv_mem {y : Fin 2 → SignedValueGroup O} (hy : y ∈ MidvalSet O) :
    prodValMapInv y ∈ HHvalSet O := by
  obtain ⟨h0, h1, h2, h3⟩ := hy
  refine ⟨?_, ?_, h1, h3⟩
  · change (y 0 / y 1).1 = 1
    rw [Prod.fst_div, h0, h1, div_one]
  · change (y 0 / y 1).2 < 1
    rw [Prod.snd_div]
    exact div_lt_one'.mpr h2

/-- `(t, x) ↦ (t, x/t)` as a bijection `E → E'`. -/
@[expose]
def quotValEquiv : EvalSet O ≃ E'valSet O where
  toFun x := ⟨quotValMap x.val, quotValMap_mem x.property⟩
  invFun y := ⟨quotValMapInv y.val, quotValMapInv_mem y.property⟩
  left_inv x := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [quotValMap, quotValMapInv])
  right_inv y := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [quotValMap, quotValMapInv])

/-- `(a, b) ↦ (ab, b)` as a bijection `H² → {t < x < 1}`. -/
@[expose]
def prodValEquiv : HHvalSet O ≃ MidvalSet O where
  toFun x := ⟨prodValMap x.val, prodValMap_mem x.property⟩
  invFun y := ⟨prodValMapInv y.val, prodValMapInv_mem y.property⟩
  left_inv x := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [prodValMap, prodValMapInv])
  right_inv y := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [prodValMap, prodValMapInv])

theorem quotValEquiv_apply (x : EvalSet O) :
    (quotValEquiv x).val = ![x.val 0, x.val 1 / x.val 0] := rfl

theorem prodValEquiv_apply (x : HHvalSet O) :
    (prodValEquiv x).val = ![x.val 0 * x.val 1, x.val 1] := rfl

end Maps

/-! ### The linear parts -/

section Matrices

variable (F) [Field F]

/-- The linear part of `(t, x) ↦ (t, x/t)` in additive coordinates: `(t, x) ↦ (t, x - t)`. -/
@[expose]
def quotValMatrix : Matrix (Fin 2) (Fin 2) F := !![1, 0; -1, 1]

/-- The linear part of `(a, b) ↦ (ab, b)` in additive coordinates: `(a, b) ↦ (a + b, b)`. -/
@[expose]
def prodValMatrix : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1]

theorem quotValMatrix_det : (quotValMatrix F).det = 1 := by
  simp [quotValMatrix, Matrix.det_fin_two_of]

theorem prodValMatrix_det : (prodValMatrix F).det = 1 := by
  simp [prodValMatrix, Matrix.det_fin_two_of]

variable {F} [Module F (Additive O.ValueGroupˣ)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem quotVal_affine (x : EvalSet O) (i : Fin 2) :
    Additive.ofMul ((quotValEquiv x).val i).2 =
      ∑ j, quotValMatrix F i j • Additive.ofMul (x.val j).2 +
        (0 : Fin 2 → Additive O.ValueGroupˣ) i := by
  fin_cases i
  · simp [quotValEquiv_apply, quotValMatrix, Fin.sum_univ_two]
  · simp [quotValEquiv_apply, quotValMatrix, Fin.sum_univ_two, ofMul_div]
    abel

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem prodVal_affine (x : HHvalSet O) (i : Fin 2) :
    Additive.ofMul ((prodValEquiv x).val i).2 =
      ∑ j, prodValMatrix F i j • Additive.ofMul (x.val j).2 +
        (0 : Fin 2 → Additive O.ValueGroupˣ) i := by
  fin_cases i
  · simp [prodValEquiv_apply, prodValMatrix, Fin.sum_univ_two]
  · simp [prodValEquiv_apply, prodValMatrix, Fin.sum_univ_two]

end Matrices

/-! ### Definability -/

section Definability

variable [Field F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder K] [IsStrictOrderedRing K] hO

include interpret hV in
theorem definable_valLT {n : ℕ} (i j : Fin n) :
    A.Definable JS {v : Fin n → SignedValueGroup O | (v i).2 < (v j).2} := by
  apply (interpret _).mpr
  intro b
  convert (hV.lt' le_rfl (Set.DefinableFun.proj JG) (Set.DefinableFun.proj JG) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG
      {x : Fin n → Additive O.ValueGroupˣ | x i < x j}) using 1
  ext x
  exact Iff.rfl

include interpret hV in
theorem definable_valLT_one {n : ℕ} (i : Fin n) :
    A.Definable JS {v : Fin n → SignedValueGroup O | (v i).2 < 1} := by
  apply (interpret _).mpr
  intro b
  convert (hV.lt' le_rfl (Set.DefinableFun.proj JG) (JG.definableFun_const _ Gm.zero_mem) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG
      {x : Fin n → Additive O.ValueGroupˣ | x i < 0}) using 1
  ext x
  exact Iff.rfl

include interpret hV in
theorem definable_one_valLT {n : ℕ} (i : Fin n) :
    A.Definable JS {v : Fin n → SignedValueGroup O | 1 < (v i).2} := by
  apply (interpret _).mpr
  intro b
  convert (hV.lt' le_rfl (JG.definableFun_const _ Gm.zero_mem) (Set.DefinableFun.proj JG) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG
      {x : Fin n → Additive O.ValueGroupˣ | 0 < x i}) using 1
  ext x
  exact Iff.rfl

include interpret in
theorem definable_coord_pos {n : ℕ} (i : Fin n) :
    A.Definable JS {v : Fin n → SignedValueGroup O | (v i).1 = 1} :=
  (definable_posSign @interpret).preimage_comp (fun _ : Fin 1 => i)

include hmul in
theorem definable_coord_eq_one {n : ℕ} (i : Fin n) :
    A.Definable JS {v : Fin n → SignedValueGroup O | v i = 1} :=
  (gdef_one hmul).preimage_comp (fun _ : Fin 1 => i)

include interpret hV in
theorem EvalSet_definable : A.Definable JS (EvalSet O) :=
  (definable_coord_pos @interpret 0).inter ((definable_valLT_one hV @interpret 0).inter
    ((definable_coord_pos @interpret 1).inter (definable_valLT hV @interpret 0 1)))

include interpret hV in
theorem E'valSet_definable : A.Definable JS (E'valSet O) :=
  (definable_coord_pos @interpret 0).inter ((definable_valLT_one hV @interpret 0).inter
    ((definable_coord_pos @interpret 1).inter (definable_one_valLT hV @interpret 1)))

include interpret hV in
theorem MidvalSet_definable : A.Definable JS (MidvalSet O) :=
  (definable_coord_pos @interpret 0).inter ((definable_coord_pos @interpret 1).inter
    ((definable_valLT hV @interpret 0 1).inter (definable_valLT_one hV @interpret 1)))

include interpret hV hmul in
theorem LinevalSet_definable : A.Definable JS (LinevalSet O) :=
  (definable_coord_pos @interpret 0).inter ((definable_valLT_one hV @interpret 0).inter
    (definable_coord_eq_one hmul 1))

include interpret hV in
theorem HHvalSet_definable : A.Definable JS (HHvalSet O) :=
  (definable_coord_pos @interpret 0).inter ((definable_valLT_one hV @interpret 0).inter
    ((definable_coord_pos @interpret 1).inter (definable_valLT_one hV @interpret 1)))

include hmul in
theorem eValSet_definable : A.Definable JS (eValSet O) := gdef_one hmul

include hmul in
/-- The volume form `(t, x) ↦ x⁻¹` on a definable subset of `Γ²` is definable. -/
theorem invSecondForm_definable {D : Set (Fin 2 → SignedValueGroup O)} (hD : A.Definable JS D) :
    A.Definable JS {w : Fin (2 + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last 2) = (x.val 1)⁻¹} := by
  have hprod : A.Definable JS {w : Fin 3 → SignedValueGroup O | w 1 * w 2 = 1} := by
    have h := Definable.exists_of_finite (β := Fin 1)
      (((gdef_one (J := JS) (A := A) hmul).preimage_comp
        fun _ : Fin 1 => (Sum.inr 0 : Fin 3 ⊕ Fin 1)).inter
        (gdef_mul hmul (Sum.inl 1 : Fin 3 ⊕ Fin 1) (Sum.inl 2) (Sum.inr 0)))
    convert h using 1
    ext w
    change w 1 * w 2 = 1 ↔ ∃ u : Fin 1 → SignedValueGroup O, u 0 = 1 ∧ u 0 = w 1 * w 2
    exact ⟨fun h => ⟨fun _ => 1, rfl, h.symm⟩, fun ⟨u, hu, h⟩ => h ▸ hu⟩
  have h := (hD.preimage_comp Fin.castSucc).inter hprod
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨show Fin.init w ∈ D from hx ▸ x.property, ?_⟩
    change w 1 * w (Fin.last 2) = 1
    rw [hw, show x.val 1 = w 1 from congrFun hx 1, mul_inv_cancel]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨Fin.init w, h1⟩, rfl, ?_⟩
    change w (Fin.last 2) = (w 1)⁻¹
    exact eq_inv_of_mul_eq_one_right h2

include interpret hV hmul in
theorem quotVal_graph_definable :
    A.Definable JS {w : Fin 2 ⊕ Fin 2 → SignedValueGroup O |
      ∃ x : EvalSet O, x.val = w ∘ Sum.inl ∧ (quotValEquiv x).val = w ∘ Sum.inr} := by
  have h := ((EvalSet_definable hV @interpret).preimage_comp Sum.inl).inter
    ((gdef_eq (A := A) (J := JS) (Sum.inr 0 : Fin 2 ⊕ Fin 2) (Sum.inl 0)).inter
      (gdef_mul hmul (Sum.inr 1 : Fin 2 ⊕ Fin 2) (Sum.inl 0) (Sum.inl 1)))
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hy⟩
    have g0 := congrFun hx 0
    have g1 := congrFun hx 1
    have h0 := congrFun hy 0
    have h1 := congrFun hy 1
    simp only [quotValEquiv_apply, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at g0 g1 h0 h1
    refine ⟨show w ∘ Sum.inl ∈ EvalSet O from hx ▸ x.property, ?_, ?_⟩
    · change w (Sum.inr 0) = w (Sum.inl 0)
      rw [← h0, g0]
    · change w (Sum.inl 1) = w (Sum.inr 1) * w (Sum.inl 0)
      rw [← h1, ← g0, ← g1, div_mul_cancel]
  · rintro ⟨hw, h0, h1⟩
    change w (Sum.inr 0) = w (Sum.inl 0) at h0
    change w (Sum.inl 1) = w (Sum.inr 1) * w (Sum.inl 0) at h1
    refine ⟨⟨w ∘ Sum.inl, hw⟩, rfl, funext fun i => ?_⟩
    fin_cases i
    · simp [quotValEquiv_apply, h0]
    · simp [quotValEquiv_apply, h1]

include interpret hV hmul in
theorem prodVal_graph_definable :
    A.Definable JS {w : Fin 2 ⊕ Fin 2 → SignedValueGroup O |
      ∃ x : HHvalSet O, x.val = w ∘ Sum.inl ∧ (prodValEquiv x).val = w ∘ Sum.inr} := by
  have h := ((HHvalSet_definable hV @interpret).preimage_comp Sum.inl).inter
    ((gdef_mul hmul (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inl 1) (Sum.inr 0)).inter
      (gdef_eq (A := A) (J := JS) (Sum.inr 1 : Fin 2 ⊕ Fin 2) (Sum.inl 1)))
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hy⟩
    have g0 := congrFun hx 0
    have g1 := congrFun hx 1
    have h0 := congrFun hy 0
    have h1 := congrFun hy 1
    simp only [prodValEquiv_apply, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at g0 g1 h0 h1
    refine ⟨show w ∘ Sum.inl ∈ HHvalSet O from hx ▸ x.property, ?_, ?_⟩
    · change w (Sum.inr 0) = w (Sum.inl 0) * w (Sum.inl 1)
      rw [← h0, g0, g1]
    · change w (Sum.inr 1) = w (Sum.inl 1)
      rw [← h1, g1]
  · rintro ⟨hw, h0, h1⟩
    change w (Sum.inr 0) = w (Sum.inl 0) * w (Sum.inl 1) at h0
    change w (Sum.inr 1) = w (Sum.inl 1) at h1
    refine ⟨⟨w ∘ Sum.inl, hw⟩, rfl, funext fun i => ?_⟩
    fin_cases i
    · simp [prodValEquiv_apply, h0]
    · simp [prodValEquiv_apply, h1]

end Definability

/-! ### The objects of `μΓ[1]` and `μΓ[2]` -/

section Objects

variable [Field F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

/-- `E = {(t, x) : t ∈ H, x > t}` with the volume form `(t, x) ↦ x⁻¹`, in `μΓ[2]`. -/
@[expose]
def Eval : MuValueObject (J := JS) A 2 :=
  MuValueObject.single (EvalSet O) (EvalSet_definable hV @interpret) (fun x => (x.val 1)⁻¹)
    (invSecondForm_definable hmul (EvalSet_definable hV @interpret))

/-- `E' = {(t, x) : t ∈ H, x > 1}` with the volume form `(t, x) ↦ x⁻¹`, in `μΓ[2]`. -/
@[expose]
def E'val : MuValueObject (J := JS) A 2 :=
  MuValueObject.single (E'valSet O) (E'valSet_definable hV @interpret) (fun x => (x.val 1)⁻¹)
    (invSecondForm_definable hmul (E'valSet_definable hV @interpret))

/-- `{(t, x) : t < x < 1}` with the volume form `(t, x) ↦ x⁻¹`, in `μΓ[2]`. -/
@[expose]
def Midval : MuValueObject (J := JS) A 2 :=
  MuValueObject.single (MidvalSet O) (MidvalSet_definable hV @interpret) (fun x => (x.val 1)⁻¹)
    (invSecondForm_definable hmul (MidvalSet_definable hV @interpret))

/-- `H × e = {(t, 1) : t ∈ H}` with the volume form `(t, x) ↦ x⁻¹`, in `μΓ[2]`. -/
@[expose]
def Lineval : MuValueObject (J := JS) A 2 :=
  MuValueObject.single (LinevalSet O) (LinevalSet_definable hV @interpret hmul)
    (fun x => (x.val 1)⁻¹) (invSecondForm_definable hmul (LinevalSet_definable hV @interpret hmul))

/-- `H²` with the volume form `1`, in `μΓ[2]`. -/
@[expose]
def HHval : MuValueObject (J := JS) A 2 :=
  MuValueObject.single (HHvalSet O) (HHvalSet_definable hV @interpret) (fun _ => 1)
    (definable_constValueForm (HHvalSet_definable hV @interpret) 1 (gdef_one hmul))

/-- `e = {1}` with the volume form `1`, in `μΓ[1]`. -/
@[expose]
def eVal : MuValueObject (J := JS) A 1 :=
  MuValueObject.single (eValSet O) (eValSet_definable hmul) (fun _ => 1)
    (definable_constValueForm (eValSet_definable hmul) 1 (gdef_one hmul))

end Objects

/-! ### Morphisms of `μΓ[h]` given by one affine map -/

section Affine

variable [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}

omit [LinearOrder K] [IsStrictOrderedRing K] hO

/-- The bijection of points of two one-piece objects given by a bijection of their pieces. -/
@[expose]
def singlePointsEquiv {h : ℕ} {D E : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    (η : D ≃ E) :
    (MuValueObject.single D hD σ hσ).data.points ≃ (MuValueObject.single E hE τ hτ).data.points :=
  Equiv.sigmaCongrRight fun _ => η

omit [LinearOrder F] in
/-- An affine bijection `γ ↦ Mγ + δ` (in the additive coordinates of `|Γ|`) onto a set of positive
values has the linear part `M` at every point. -/
theorem singlePointsEquiv_linearPart {h : ℕ} {D E : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    (η : D ≃ E) (hEpos : ∀ y ∈ E, ∀ i, (y i).1 = 1)
    (M : Matrix (Fin h) (Fin h) F) (δ : Fin h → Additive O.ValueGroupˣ)
    (haff : ∀ (x : D) i, Additive.ofMul ((η x).val i).2 =
      ∑ j, M i j • Additive.ofMul (x.val j).2 + δ i)
    (p : (MuValueObject.single D hD σ hσ).data.points) :
    HasLinearPartAt F (singlePointsEquiv hD hE σ τ hσ hτ η) p M := by
  refine ⟨univ, @isOpen_univ _ (@Pi.topologicalSpace (Fin h) _ fun _ => gammaTopology O),
    mem_univ _, δ, fun q _ _ _ => ⟨Fin.subsingleton_one.elim _ _, fun i => ?_, fun i => haff q.2 i⟩⟩
  change ((η q.2).val i).1 = ((η p.2).val i).1
  rw [hEpos _ (η q.2).property i, hEpos _ (η p.2).property i]

/-- **A morphism of `μΓ[h]` given by one affine bijection** `γ ↦ Mγ + δ` between one-piece
objects, onto a set of positive values, that multiplies the volume forms as Definition 3.14 asks,
`σ = τ ∘ η · jcb_Γ η · sgn det M`. -/
@[expose]
def singleAffineHom {h : ℕ} {D E : Set (Fin h → SignedValueGroup O)}
    (hD : A.Definable JS D) (hE : A.Definable JS E)
    (σ : D → SignedValueGroup O) (τ : E → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = τ x})
    (η : D ≃ E)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (η x).val = w ∘ Sum.inr})
    (hEpos : ∀ y ∈ E, ∀ i, (y i).1 = 1)
    (M : Matrix (Fin h) (Fin h) F) (δ : Fin h → Additive O.ValueGroupˣ)
    (haff : ∀ (x : D) i, Additive.ofMul ((η x).val i).2 =
      ∑ j, M i j • Additive.ofMul (x.val j).2 + δ i)
    (s : SignTypeˣ) (hs : (s : SignType) = SignType.sign M.det)
    (hform : ∀ x : D, σ x = τ (η x) * valueJacobian O x.val (η x).val * (s, 1)) :
    MuValueObject.Hom F (MuValueObject.single D hD σ hσ) (MuValueObject.single E hE τ hτ) where
  toEquiv := singlePointsEquiv hD hE σ τ hσ hτ η
  definable i j := by
    convert hgraph using 1
    ext w
    constructor
    · rintro ⟨x, hx, y, hy, hΦ⟩
      refine ⟨x, hx, ?_⟩
      have := congrArg (fun q => (q.2 : Fin h → SignedValueGroup O)) hΦ
      exact this.trans hy
    · rintro ⟨x, hx, hy⟩
      refine ⟨x, hx, η x, hy, ?_⟩
      exact Sigma.ext (Fin.subsingleton_one.elim _ _) HEq.rfl
  everywhere p := by
    change (σ p.2).2 = (τ (η p.2)).2 * (valueJacobian O p.2.val (η p.2).val).2
    rw [hform p.2, Prod.snd_mul, Prod.snd_mul, mul_one]
  generic := ⟨fun _ => ∅, fun _ => definable_empty, fun _ => gammaDimLT_empty h, fun p _ =>
    ⟨M, s, singlePointsEquiv_linearPart hD hE σ τ hσ hτ η hEpos M δ haff p, hs, hform p.2⟩⟩

end Affine

/-! ### The two morphisms of Remark 3.24 -/

section Morphisms

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder K] [IsStrictOrderedRing K] hO

theorem signType_one_eq_sign_one : ((1 : SignTypeˣ) : SignType) = SignType.sign (1 : F) := by
  rw [sign_one, Units.val_one]

omit [IsStrictOrderedRing F] in
theorem E'valSet_pos : ∀ y ∈ E'valSet O, ∀ i, (y i).1 = 1 := by
  rintro y ⟨h0, -, h1, -⟩ i
  fin_cases i
  exacts [h0, h1]

omit [IsStrictOrderedRing F] in
theorem MidvalSet_pos : ∀ y ∈ MidvalSet O, ∀ i, (y i).1 = 1 := by
  rintro y ⟨h0, h1, -, -⟩ i
  fin_cases i
  exacts [h0, h1]

theorem quotVal_form_aux {G : Type*} [CommGroup G] (a b : G) :
    b⁻¹ = (b / a)⁻¹ * ((a * b)⁻¹ * (a * (b / a))) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_div]
  abel

omit [IsStrictOrderedRing F] in
/-- The identity of volume forms for `(t, x) ↦ (t, x/t)`:
`x⁻¹ = (x/t)⁻¹ · jcb_Γ · 1`. -/
theorem quotVal_form (x : EvalSet O) :
    (x.val 1)⁻¹ = ((quotValEquiv x).val 1)⁻¹ * valueJacobian O x.val (quotValEquiv x).val *
      ((1 : SignTypeˣ), (1 : O.ValueGroupˣ)) := by
  rw [Prod.mk_one_one, mul_one]
  simp only [quotValEquiv_apply, valueJacobian, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact quotVal_form_aux _ _

omit [IsStrictOrderedRing F] in
/-- The identity of volume forms for `(a, b) ↦ (ab, b)`: `1 = b⁻¹ · jcb_Γ · 1`. -/
theorem prodVal_form (x : HHvalSet O) :
    (1 : SignedValueGroup O) = ((prodValEquiv x).val 1)⁻¹ *
      valueJacobian O x.val (prodValEquiv x).val * ((1 : SignTypeˣ), (1 : O.ValueGroupˣ)) := by
  rw [Prod.mk_one_one, mul_one]
  simp only [prodValEquiv_apply, valueJacobian, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  group

/-- **Remark 3.24: the morphism `(t, x) ↦ (t, x/t) : E → E'` of `μΓ[2]`.** -/
@[expose]
def quotValHom : MuValueObject.Hom F (Eval hV @interpret hmul) (E'val hV @interpret hmul) :=
  singleAffineHom _ _ _ _ _ _ quotValEquiv (quotVal_graph_definable hV @interpret hmul)
    E'valSet_pos (quotValMatrix F) 0 quotVal_affine 1
    (by rw [quotValMatrix_det]; exact signType_one_eq_sign_one) quotVal_form

/-- **Remark 3.24: the morphism `(a, b) ↦ (ab, b)` from `H²` with the volume form `1` onto
`{(t, x) : t < x < 1}` with the volume form `x⁻¹`, in `μΓ[2]`.** -/
@[expose]
def prodValHom : MuValueObject.Hom F (HHval hV @interpret hmul) (Midval hV @interpret hmul) :=
  singleAffineHom _ _ _ _ _ _ prodValEquiv (prodVal_graph_definable hV @interpret hmul)
    MidvalSet_pos (prodValMatrix F) 0 prodVal_affine 1
    (by rw [prodValMatrix_det]; exact signType_one_eq_sign_one) prodVal_form

theorem quotValHom_apply (p : (Eval hV @interpret hmul).data.points) :
    (((quotValHom hV @interpret hmul).toEquiv p).2 : Fin 2 → SignedValueGroup O) =
      ![p.2.val 0, p.2.val 1 / p.2.val 0] := rfl

theorem prodValHom_apply (p : (HHval hV @interpret hmul).data.points) :
    (((prodValHom hV @interpret hmul).toEquiv p).2 : Fin 2 → SignedValueGroup O) =
      ![p.2.val 0 * p.2.val 1, p.2.val 1] := rfl

/-- The linear part of `quotValHom` is `!![1, 0; -1, 1]` at every point. -/
theorem quotValHom_linearPart (p : (Eval hV @interpret hmul).data.points) :
    HasLinearPartAt F (quotValHom hV @interpret hmul).toEquiv p (quotValMatrix F) :=
  singlePointsEquiv_linearPart _ _ _ _ _ _ quotValEquiv E'valSet_pos _ 0 quotVal_affine p

/-- The linear part of `prodValHom` is `!![1, 1; 0, 1]` at every point. -/
theorem prodValHom_linearPart (p : (HHval hV @interpret hmul).data.points) :
    HasLinearPartAt F (prodValHom hV @interpret hmul).toEquiv p (prodValMatrix F) :=
  singlePointsEquiv_linearPart _ _ _ _ _ _ prodValEquiv MidvalSet_pos _ 0 prodVal_affine p

end Morphisms

/-! ### The classes -/

section Classes

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder K] [IsStrictOrderedRing K]

/-- `[E] = [E']` in `K₊ μΓ[*]`. -/
theorem cls_Eval_eq :
    (muGamma (J := JS) A F).cls (Eval hV @interpret hmul) =
      (muGamma (J := JS) A F).cls (E'val hV @interpret hmul) :=
  GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F) ⟨quotValHom hV @interpret hmul⟩

/-- `[H²] = [{t < x < 1}]` in `K₊ μΓ[*]`. -/
theorem cls_HHval_eq_Midval :
    (muGamma (J := JS) A F).cls (HHval hV @interpret hmul) =
      (muGamma (J := JS) A F).cls (Midval hV @interpret hmul) :=
  GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F) ⟨prodValHom hV @interpret hmul⟩

/-- **The cut** `E = {t < x < 1} ⊔ (H × e) ⊔ E'` in `K₊ μΓ[*]`. -/
theorem cls_Eval_cut :
    (muGamma (J := JS) A F).cls (Eval hV @interpret hmul) =
      (muGamma (J := JS) A F).cls (Midval hV @interpret hmul) +
        (muGamma (J := JS) A F).cls (Lineval hV @interpret hmul) +
        (muGamma (J := JS) A F).cls (E'val hV @interpret hmul) := by
  have hU := (LinevalSet_definable hV @interpret hmul).union (E'valSet_definable hV @interpret)
  have h1 := cls_single_union (F := F) (EvalSet_definable hV @interpret)
    (fun x => (x.val 1)⁻¹) (invSecondForm_definable hmul (EvalSet_definable hV @interpret))
    (MidvalSet_definable hV @interpret) hU MidvalSet_subset LineE'valSet_subset
    disjoint_MidvalSet_rest EvalSet_eq_union.symm
  have h2 := cls_single_union (F := F) hU (fun x => (x.val 1)⁻¹) (invSecondForm_definable hmul hU)
    (LinevalSet_definable hV @interpret hmul) (E'valSet_definable hV @interpret)
    subset_union_left subset_union_right disjoint_LinevalSet_E'valSet rfl
  rw [add_assoc]
  exact h1.trans (congrArg _ h2)

/-- `[H²] = [H]²` in `K₊ μΓ[*]`, where `[H]` is the class of `H` with the volume form `1`. -/
theorem cls_HHval :
    (muGamma (J := JS) A F).cls (HHval hV @interpret hmul) =
      (muGamma (J := JS) A F).cls (halfVal hV @interpret hmul 1) *
        (muGamma (J := JS) A F).cls (halfVal hV @interpret hmul 1) := by
  rw [← cls_prod_gamma F hmul]
  refine (GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
    (MuValueObject.isomorphic_of_perm F
      ((halfVal hV @interpret hmul 1).prod hmul (halfVal hV @interpret hmul 1))
      (HHval hV @interpret hmul) (finCongr rfl) 1 (fun _ x => ?_) (fun _ x => ?_))).symm
  · exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩
  · change (1 : SignedValueGroup O) * 1 =
      1 * signElement O (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)))
    rw [Equiv.Perm.sign_one, map_one, mul_one]

/-- `[H × e] = [H][e]` in `K₊ μΓ[*]`, both with the volume form `1`. -/
theorem cls_Lineval :
    (muGamma (J := JS) A F).cls (Lineval hV @interpret hmul) =
      (muGamma (J := JS) A F).cls (halfVal hV @interpret hmul 1) *
        (muGamma (J := JS) A F).cls (eVal hmul) := by
  rw [← cls_prod_gamma F hmul]
  refine (GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
    (MuValueObject.isomorphic_of_perm F
      ((halfVal hV @interpret hmul 1).prod hmul (eVal hmul))
      (Lineval hV @interpret hmul) (finCongr rfl) 1 (fun _ x => ?_) (fun _ x => ?_))).symm
  · exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  · have hx : x.val 1 = 1 := x.property.2
    change (1 : SignedValueGroup O) * 1 =
      (x.val 1)⁻¹ * signElement O (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)))
    rw [hx, Equiv.Perm.sign_one, map_one, inv_one, mul_one]

/-- **Remark 3.24 in `K₊ μΓ[*]`**: `[H]² + [H][e] + [E'] = [E']`. -/
theorem relation_H_sq_value_semiring :
    (muGamma (J := JS) A F).cls (halfVal hV @interpret hmul 1) *
        (muGamma (J := JS) A F).cls (halfVal hV @interpret hmul 1) +
      (muGamma (J := JS) A F).cls (halfVal hV @interpret hmul 1) *
        (muGamma (J := JS) A F).cls (eVal hmul) +
      (muGamma (J := JS) A F).cls (E'val hV @interpret hmul) =
    (muGamma (J := JS) A F).cls (E'val hV @interpret hmul) := by
  rw [← cls_HHval, ← cls_Lineval, cls_HHval_eq_Midval, ← cls_Eval_cut, cls_Eval_eq]

/-- **Remark 3.24: `[H]² + [H][e] = 0` in `K μΓ[*]`**, where `H = (0, 1)` and `e = {1}` carry the
volume form `1`. -/
theorem relation_H_sq_value :
    (muGamma (J := JS) A F).rcls (halfVal hV @interpret hmul 1) *
        (muGamma (J := JS) A F).rcls (halfVal hV @interpret hmul 1) +
      (muGamma (J := JS) A F).rcls (halfVal hV @interpret hmul 1) *
        (muGamma (J := JS) A F).rcls (eVal hmul) = 0 := by
  have h := congrArg (muGamma (J := JS) A F).toRing
    (relation_H_sq_value_semiring (F := F) hV @interpret hmul)
  rw [map_add] at h
  have h' := add_eq_right.mp h
  rw [map_add, map_mul, map_mul] at h'
  convert h' using 3 <;> exact (GradedScissors.toRing_cls _ _).symm

end Classes

end IntegrationTCVF.Section3
