module

public import TCVFSection3.SetObjects

/-!
# Remark 3.24 · The relation `[H^♯]² + [H^♯][e^♯] = 0` in degree `2` of `K μΓRV[*]`

The relation in degree `2` on which Remark 3.24 rests is `relation_H_sq`. It is proved directly
for the `RV`-lifts, with volume form `vrv(y)⁻¹` on `Eset`, `E'set`, `Midset`, `Lineset` (built
with `pairObj`), and volume form `1` on `Hobj`, `Tobj` and their products:

* `Hset` (`H^♯`) and `Tset` (`e^♯ = K^+`) are the positive leading terms of unsigned value `< 1`
  and `= 1`; `Hobj`, `Tobj` are the corresponding objects;
* in the pairs `(s, y)` of positive leading terms below, the conditions `y > s`, `y > 1` and
  `s < y < 1` compare unsigned values (`unsignedValue`, in Lean's order), not elements of `RV`:
  `Eset` (`s ∈ H^♯`, `|s| < |y|`) is cut into `Midset` (`|s| < |y| < 1`), `Lineset` (`|y| = 1`)
  and `E'set` (`|y| > 1`) (`cls_Eobj_cut`), and `quotMap : (s, y) ↦ (s, y/s)` identifies `Eset`
  with `E'set` (`Eobj_isomorphic`);
* `prodMap : (r, w) ↦ (rw, w)` identifies `H^♯ × H^♯` with `Midset` (`HH_isomorphic`), and
  `H^♯ × e^♯` is identified with `Lineset` (`HT_isomorphic`).

The consequence for ring maps that kill `P` (`remark_3_24`: the images of `[H^♯]` and `[1]` square
to `0`) is in `TCVFSection3.Remark324Forcing`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Algebra in `RV₀` -/

section Algebra

theorem commGroup_quot_aux {G : Type*} [CommGroup G] (b0 b1 c0 c1 : G) :
    b1 * c1 / (b0 * c0) / (b1 / b0) = c1 / c0 := by
  rw [div_div_div_eq, div_eq_div_iff_mul_eq_mul]
  ac_rfl

theorem commGroup_prod_aux {G : Type*} [CommGroup G] (b0 b1 c0 c1 : G) :
    b0 * c0 * (b1 * c1) / (b0 * b1) = c0 * c1 := by
  rw [div_eq_iff_eq_mul]
  ac_rfl

theorem commGroup_self_div_aux {G : Type*} [CommGroup G] (b c : G) : b * c / b = c := by
  rw [div_eq_iff_eq_mul]
  ac_rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO

theorem rv_quot_aux {a0 a1 r0 r1 : RV0 O} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (hr0 : r0 ≠ 0)
    (hr1 : r1 ≠ 0) : a1 * r1 / (a0 * r0) / (a1 / a0) = r1 / r0 := by
  obtain ⟨b0, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨b1, rfl⟩ := WithZero.ne_zero_iff_exists.mp h1
  obtain ⟨c0, rfl⟩ := WithZero.ne_zero_iff_exists.mp hr0
  obtain ⟨c1, rfl⟩ := WithZero.ne_zero_iff_exists.mp hr1
  simp only [← WithZero.coe_mul, ← WithZero.coe_div]
  exact congrArg _ (commGroup_quot_aux b0 b1 c0 c1)

theorem rv_prod_aux {a0 a1 r0 r1 : RV0 O} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (hr0 : r0 ≠ 0)
    (hr1 : r1 ≠ 0) : a0 * r0 * (a1 * r1) / (a0 * a1) = r0 * r1 := by
  obtain ⟨b0, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨b1, rfl⟩ := WithZero.ne_zero_iff_exists.mp h1
  obtain ⟨c0, rfl⟩ := WithZero.ne_zero_iff_exists.mp hr0
  obtain ⟨c1, rfl⟩ := WithZero.ne_zero_iff_exists.mp hr1
  simp only [← WithZero.coe_mul, ← WithZero.coe_div]
  exact congrArg _ (commGroup_prod_aux b0 b1 c0 c1)

theorem rv_self_div_aux {a r : RV0 O} (h : a ≠ 0) (hr : r ≠ 0) : a * r / a = r := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨c, rfl⟩ := WithZero.ne_zero_iff_exists.mp hr
  simp only [← WithZero.coe_mul, ← WithZero.coe_div]
  exact congrArg _ (commGroup_self_div_aux b c)

theorem residueRV_div (u v : Residue O) : residueRV O (u / v) = residueRV O u / residueRV O v := by
  rw [div_eq_mul_inv u v, residueRV_mul, residueRV_inv]
  exact (div_eq_mul_inv (residueRV O u) (residueRV O v)).symm

theorem residueRV_ne_zero {u : Residue O} (hu : u ≠ 0) : residueRV O u ≠ 0 := by
  rw [Ne, ← residueRV_zero O]
  exact fun h => hu (residueRV_injective O h)

theorem commGroup_div_mul_aux {G : Type*} [CommGroup G] (a b : G) : a / b * b = a := by
  rw [div_mul_cancel]

theorem commGroup_mul_div_aux {G : Type*} [CommGroup G] (a b : G) : a * b / b = a := by
  rw [mul_div_cancel_right]

theorem rv_div_mul_aux {a b : RV0 O} (ha : a ≠ 0) (hb : b ≠ 0) : a / b * b = a := by
  obtain ⟨c, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [← WithZero.coe_mul, ← WithZero.coe_div]
  exact congrArg _ (commGroup_div_mul_aux c d)

theorem rv_mul_div_aux {a b : RV0 O} (ha : a ≠ 0) (hb : b ≠ 0) : a * b / b = a := by
  obtain ⟨c, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [← WithZero.coe_mul, ← WithZero.coe_div]
  exact congrArg _ (commGroup_mul_div_aux c d)

theorem rv_div_ne_zero {a b : RV0 O} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  obtain ⟨c, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  exact WithZero.coe_ne_zero

end Algebra

/-! ### Signed labels -/

section Labels

theorem signedLabel_div {s t : RV0 O} (hs : s ≠ 0) (ht : t ≠ 0) :
    signedLabel O hO.out (s / t) = signedLabel O hO.out s / signedLabel O hO.out t := by
  apply WithZero.coe_injective
  rw [signedLabel_coe O hO.out (rv_div_ne_zero hs ht), WithZero.coe_div,
    signedLabel_coe O hO.out hs, signedLabel_coe O hO.out ht]
  exact map_div₀ (signedValue O hO.out) s t

theorem signedLabel_mul' {s t : RV0 O} (hs : s ≠ 0) (ht : t ≠ 0) :
    signedLabel O hO.out (s * t) = signedLabel O hO.out s * signedLabel O hO.out t :=
  signedLabel_mul O hO.out hs ht

/-- A positive leading term of value `1` has signed value `1`. -/
theorem signedLabel_of_unit {t : RV0 O} (hpos : IsPositiveRV O t) (h1 : unsignedValue O t = 1) :
    signedLabel O hO.out t = 1 := by
  have hne := hpos.ne_zero
  obtain ⟨⟨x, hx⟩, rfl⟩ := hpos
  apply WithZero.coe_injective
  rw [signedLabel_coe O hO.out hne, signedValue_rv_of_ne_zero O hO.out hx.ne', WithZero.coe_inj]
  rw [unsignedValue_rv] at h1
  ext
  · simp [sign_pos hx]
  · simpa using h1

end Labels

/-! ### The sets -/

section Sets

variable (O)

/-- `H^♯`: positive leading terms of unsigned value less than `1`. -/
@[expose]
def Hset : Set (Fin 1 → RV0 O) := {x | IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1}

/-- `e^♯ = K^+`: positive leading terms of unsigned value `1`. -/
@[expose]
def Tset : Set (Fin 1 → RV0 O) := {x | IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) = 1}

/-- `E^♯`: the pairs `(s, y)` with `s ∈ H^♯`, `y` positive and `y > s` as values, that is
`unsignedValue s < unsignedValue y`. -/
@[expose]
def Eset : Set (Fin 2 → RV0 O) :=
  {x | (IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1) ∧ IsPositiveRV O (x 1) ∧
    unsignedValue O (x 0) < unsignedValue O (x 1)}

/-- `E'^♯`: the pairs `(s, y)` with `s ∈ H^♯`, `y` positive and `y > 1` as values, that is
`1 < unsignedValue y`. -/
@[expose]
def E'set : Set (Fin 2 → RV0 O) :=
  {x | (IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1) ∧ IsPositiveRV O (x 1) ∧
    1 < unsignedValue O (x 1)}

/-- `{s < y < 1}^♯`: the pairs `(s, y)` with `s ∈ H^♯`, `y` positive and
`unsignedValue s < unsignedValue y < 1` (a comparison of values). -/
@[expose]
def Midset : Set (Fin 2 → RV0 O) :=
  {x | (IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1) ∧ IsPositiveRV O (x 1) ∧
    unsignedValue O (x 0) < unsignedValue O (x 1) ∧ unsignedValue O (x 1) < 1}

/-- `(H × e)^♯`: the pairs `(s, y)` with `s ∈ H^♯`, `y` positive and `unsignedValue y = 1`. -/
@[expose]
def Lineset : Set (Fin 2 → RV0 O) :=
  {x | (IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1) ∧ IsPositiveRV O (x 1) ∧
    unsignedValue O (x 1) = 1}

variable {O}

omit [IsStrictOrderedRing K] hO in
theorem Eset_eq_union : Eset O = Midset O ∪ (Lineset O ∪ E'set O) := by
  ext x
  simp only [Eset, Midset, Lineset, E'set, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨h0, h1, hlt⟩
    rcases lt_trichotomy (unsignedValue O (x 1)) 1 with h | h | h
    · exact Or.inl ⟨h0, h1, hlt, h⟩
    · exact Or.inr (Or.inl ⟨h0, h1, h⟩)
    · exact Or.inr (Or.inr ⟨h0, h1, h⟩)
  · rintro (⟨h0, h1, hlt, -⟩ | ⟨h0, h1, h⟩ | ⟨h0, h1, h⟩)
    · exact ⟨h0, h1, hlt⟩
    · exact ⟨h0, h1, h ▸ h0.2⟩
    · exact ⟨h0, h1, h0.2.trans h⟩

omit [IsStrictOrderedRing K] hO in
theorem disjoint_Midset_rest : Disjoint (Midset O) (Lineset O ∪ E'set O) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, -, -, h⟩ (⟨-, -, h'⟩ | ⟨-, -, h'⟩)
  · exact h.ne h'
  · exact h.not_gt h'

omit [IsStrictOrderedRing K] hO in
theorem disjoint_Lineset_E'set : Disjoint (Lineset O) (E'set O) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, -, h⟩ ⟨-, -, h'⟩
  exact h'.ne' h

end Sets

/-! ### `E^♯ ≅ E'^♯` by `(s, y) ↦ (s, y/s)` -/

section Quotient

/-- `(s, y) ↦ (s, y/s)`. -/
@[expose]
def quotMap (y : Fin 2 → RV0 O) : Fin 2 → RV0 O := ![y 0, y 1 / y 0]

/-- `(s, z) ↦ (s, z s)`, its inverse. -/
@[expose]
def quotMapInv (y : Fin 2 → RV0 O) : Fin 2 → RV0 O := ![y 0, y 1 * y 0]

omit hO in
theorem quotMap_mem {x : Fin 2 → RV0 O} (hx : x ∈ Eset O) : quotMap x ∈ E'set O := by
  obtain ⟨⟨h0, hs⟩, h1, hlt⟩ := hx
  refine ⟨⟨h0, hs⟩, IsPositiveRV.div O h1 h0, ?_⟩
  change 1 < unsignedValue O (x 1 / x 0)
  rw [show unsignedValue O (x 1 / x 0) = unsignedValue O (x 1) / unsignedValue O (x 0) from
    map_div₀ (unsignedValue O) _ _]
  exact (one_lt_div₀ (zero_lt_iff.mpr (unsignedValue_ne_zero O h0.ne_zero))).mpr hlt

omit hO in
theorem quotMapInv_mem {x : Fin 2 → RV0 O} (hx : x ∈ E'set O) : quotMapInv x ∈ Eset O := by
  obtain ⟨⟨h0, hs⟩, h1, hgt⟩ := hx
  refine ⟨⟨h0, hs⟩, IsPositiveRV.mul O h1 h0, ?_⟩
  change unsignedValue O (x 0) < unsignedValue O (x 1 * x 0)
  rw [show unsignedValue O (x 1 * x 0) = unsignedValue O (x 1) * unsignedValue O (x 0) from
    map_mul (unsignedValue O) _ _]
  have := mul_lt_mul_of_pos_right hgt (zero_lt_iff.mpr (unsignedValue_ne_zero O h0.ne_zero))
  simpa using this

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem quotMapInv_quotMap {x : Fin 2 → RV0 O} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    quotMapInv (quotMap x) = x := by
  funext i
  fin_cases i
  · rfl
  · exact rv_div_mul_aux h1 h0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem quotMap_quotMapInv {x : Fin 2 → RV0 O} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    quotMap (quotMapInv x) = x := by
  funext i
  fin_cases i
  · rfl
  · exact rv_mul_div_aux h1 h0

end Quotient

/-! ### `H^♯ × H^♯ ≅ {s < y < 1}^♯` by `(r, w) ↦ (rw, w)` -/

section Product

/-- `(r, w) ↦ (rw, w)`. -/
@[expose]
def prodMap (y : Fin 2 → RV0 O) : Fin 2 → RV0 O := ![y 0 * y 1, y 1]

/-- `(s, y) ↦ (s/y, y)`, its inverse. -/
@[expose]
def prodMapInv (y : Fin 2 → RV0 O) : Fin 2 → RV0 O := ![y 0 / y 1, y 1]

omit hO in
theorem prodMap_mem {x : Fin 2 → RV0 O}
    (hx : (IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1) ∧
      IsPositiveRV O (x 1) ∧ unsignedValue O (x 1) < 1) : prodMap x ∈ Midset O := by
  obtain ⟨⟨h0, hs0⟩, h1, hs1⟩ := hx
  have hlt : unsignedValue O (x 0 * x 1) < unsignedValue O (x 1) := by
    rw [show unsignedValue O (x 0 * x 1) = unsignedValue O (x 0) * unsignedValue O (x 1) from
      map_mul (unsignedValue O) _ _]
    have := mul_lt_mul_of_pos_right hs0 (zero_lt_iff.mpr (unsignedValue_ne_zero O h1.ne_zero))
    simpa using this
  exact ⟨⟨IsPositiveRV.mul O h0 h1, hlt.trans hs1⟩, h1, hlt, hs1⟩

omit hO in
theorem prodMapInv_mem {x : Fin 2 → RV0 O} (hx : x ∈ Midset O) :
    (IsPositiveRV O (prodMapInv x 0) ∧ unsignedValue O (prodMapInv x 0) < 1) ∧
      IsPositiveRV O (prodMapInv x 1) ∧ unsignedValue O (prodMapInv x 1) < 1 := by
  obtain ⟨⟨h0, -⟩, h1, hlt, hs1⟩ := hx
  refine ⟨⟨IsPositiveRV.div O h0 h1, ?_⟩, h1, hs1⟩
  change unsignedValue O (x 0 / x 1) < 1
  rw [show unsignedValue O (x 0 / x 1) = unsignedValue O (x 0) / unsignedValue O (x 1) from
    map_div₀ (unsignedValue O) _ _]
  exact (div_lt_one₀ (zero_lt_iff.mpr (unsignedValue_ne_zero O h1.ne_zero))).mpr hlt

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem prodMapInv_prodMap {x : Fin 2 → RV0 O} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    prodMapInv (prodMap x) = x := by
  funext i
  fin_cases i
  · exact rv_mul_div_aux h0 h1
  · rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem prodMap_prodMapInv {x : Fin 2 → RV0 O} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    prodMap (prodMapInv x) = x := by
  funext i
  fin_cases i
  · exact rv_div_mul_aux h0 h1
  · rfl

end Product

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

section Definability

variable (neg : rv O (-1) ∈ S.carrier .rv)
include neg

theorem isRVSet_Hset : isRVSet M₀ S (Hset O) :=
  isRVSet_inter (isRVSet_pos (S := S) 0) (isRVSet_small neg 0)

omit neg in
theorem isRVSet_Tset : isRVSet M₀ S (Tset O) :=
  isRVSet_inter (isRVSet_pos (S := S) 0) (isRVSet_unit (S := S) 0)

theorem isRVSet_Eset : isRVSet M₀ S (Eset O) := by
  have h := isRVSet_inter (isRVSet_inter (isRVSet_pos (S := S) (I := Fin 2) 0) (isRVSet_small neg 0))
    (isRVSet_pos_unsignedValue_lt (S := S) (I := Fin 2) 0 1)
  convert h using 1
  ext x
  simp only [Eset, mem_ofPred_eq, mem_inter_iff]
  tauto

theorem isRVSet_E'set : isRVSet M₀ S (E'set O) := by
  have h := isRVSet_inter (isRVSet_inter (isRVSet_pos (S := S) (I := Fin 2) 0) (isRVSet_small neg 0))
    (isRVSet_inter (isRVSet_pos (S := S) (I := Fin 2) 1)
      (isRVSet_inter (isRVSet_compl (isRVSet_small neg (I := Fin 2) 1))
        (isRVSet_compl (isRVSet_unit (S := S) (I := Fin 2) 1))))
  convert h using 1
  ext x
  simp only [E'set, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, h.not_gt, h.ne'⟩
  · rintro ⟨h0, h1, h, h'⟩
    exact ⟨h0, h1, lt_of_le_of_ne (not_lt.mp h) (Ne.symm h')⟩

theorem isRVSet_Midset : isRVSet M₀ S (Midset O) := by
  have h := isRVSet_inter (isRVSet_Eset neg) (isRVSet_small neg (I := Fin 2) 1)
  convert h using 1
  ext x
  simp only [Midset, Eset, mem_ofPred_eq, mem_inter_iff]
  tauto

theorem isRVSet_Lineset : isRVSet M₀ S (Lineset O) := by
  have h := isRVSet_inter (isRVSet_inter (isRVSet_pos (S := S) (I := Fin 2) 0) (isRVSet_small neg 0))
    (isRVSet_inter (isRVSet_pos (S := S) (I := Fin 2) 1) (isRVSet_unit (S := S) (I := Fin 2) 1))
  convert h using 1
  ext x
  simp only [Lineset, mem_ofPred_eq, mem_inter_iff]

end Definability

/-! ### Volume forms and objects -/

section Objects

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rv_one_ne_zero : (1 : RV0 O) ≠ 0 := WithZero.coe_ne_zero

/-- The constant volume form `1` is definable. -/
theorem isRVSet_unitForm {n : ℕ} {A : Set (Fin n → RV0 O)} (hA : isRVSet M₀ S A) :
    isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ((fun _ : Fin n → RV0 O => (1 : SignedValueGroup O))
        (w ∘ Sum.inl) : WithZero (SignedValueGroup O))} := by
  have h := isRVSet_constForm hA (one_mem_base (S := S)) rv_one_ne_zero
  simpa [signedLabel_one] using h

/-- `vrv(z) = vrv(y)⁻¹` is `vrv(z y) = 1`. -/
theorem signedValue_eq_inv_iff {y z : RV0 O} (hy : y ≠ 0) :
    signedValue O hO.out z = ((signedLabel O hO.out y)⁻¹ : SignedValueGroup O) ↔
      signedValue O hO.out (z * y) = signedValue O hO.out 1 := by
  rw [map_mul, map_one, ← signedLabel_coe O hO.out hy]
  constructor
  · intro h
    rw [h, ← WithZero.coe_mul, inv_mul_cancel, WithZero.coe_one]
  · intro h
    have hz : signedValue O hO.out z ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h
      exact zero_ne_one h
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hz
    rw [← hg] at h ⊢
    rw [← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj] at h
    rw [WithZero.coe_inj]
    exact eq_inv_of_mul_eq_one_left h

/-- The volume form `vrv(y)⁻¹` on a set of pairs `(s, y)` is definable. -/
theorem isRVSet_invForm {A : Set (Fin 2 → RV0 O)} (hA : isRVSet M₀ S A)
    (hA1 : ∀ x ∈ A, x 1 ≠ 0) :
    isRVSet M₀ S {w : Fin 2 ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ((fun x : Fin 2 → RV0 O =>
        (signedLabel O hO.out (x 1))⁻¹) (w ∘ Sum.inl) : WithZero (SignedValueGroup O))} := by
  -- the extra coordinate is the product `z y`
  have hD : isRVSet M₀ S ({w : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∘ Sum.inl ∈ A} ∩
      ({w | w (.inr 0) = w (.inl (.inr 0)) * w (.inl (.inl 1))} ∩
        {w | signedValue O hO.out (w (.inr 0)) = signedValue O hO.out 1})) :=
    isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) (Sum.inl ∘ Sum.inl) hA)
      (isRVSet_inter (isRVSet_mul _ _ _)
        (isRVSet_signedValue_eq_param (S := S) _ 1 (one_mem_base (S := S))))
  have hP := isRVSet_project (M := M₀) (S := S) hD
  convert hP using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨fun _ => w (.inr 0) * w (.inl 1), hw, rfl, ?_⟩
    exact (signedValue_eq_inv_iff (hA1 _ hw)).mp h
  · rintro ⟨y, hw, hy, h⟩
    refine ⟨hw, (signedValue_eq_inv_iff (hA1 _ hw)).mpr ?_⟩
    have hy' : y 0 = w (.inr 0) * w (.inl 1) := hy
    change signedValue O hO.out (y 0) = _ at h
    rw [hy'] at h
    exact h

variable (neg : rv O (-1) ∈ S.carrier .rv)

omit [IsStrictOrderedRing K] hO neg in
theorem Hset_ne_zero : ∀ x ∈ Hset O, ∀ i, x i ≠ 0 := fun x hx i => by
  rw [Fin.fin_one_eq_zero i]
  exact hx.1.ne_zero

omit [IsStrictOrderedRing K] hO neg in
theorem Tset_ne_zero : ∀ x ∈ Tset O, ∀ i, x i ≠ 0 := fun x hx i => by
  rw [Fin.fin_one_eq_zero i]
  exact hx.1.ne_zero

omit [IsStrictOrderedRing K] hO neg in
theorem pair_ne_zero {A : Set (Fin 2 → RV0 O)}
    (hA : ∀ x ∈ A, IsPositiveRV O (x 0) ∧ IsPositiveRV O (x 1)) : ∀ x ∈ A, ∀ i, x i ≠ 0 :=
  fun x hx i => by
    fin_cases i
    · exact (hA x hx).1.ne_zero
    · exact (hA x hx).2.ne_zero

/-- The object `H^♯` with the volume form `1`. -/
abbrev Hobj : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet (Hset O) (isRVSet_Hset neg) Hset_ne_zero (fun _ => 1)
    (isRVSet_unitForm (isRVSet_Hset neg))

omit neg in
/-- The object `K^+` with the volume form `1`. -/
abbrev Tobj : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet (Tset O) isRVSet_Tset Tset_ne_zero (fun _ => 1)
    (isRVSet_unitForm isRVSet_Tset)

omit [IsStrictOrderedRing K] hO neg in
theorem Eset_pos : ∀ x ∈ Eset O, IsPositiveRV O (x 0) ∧ IsPositiveRV O (x 1) :=
  fun _ hx => ⟨hx.1.1, hx.2.1⟩

omit [IsStrictOrderedRing K] hO neg in
theorem E'set_pos : ∀ x ∈ E'set O, IsPositiveRV O (x 0) ∧ IsPositiveRV O (x 1) :=
  fun _ hx => ⟨hx.1.1, hx.2.1⟩

omit [IsStrictOrderedRing K] hO neg in
theorem Midset_pos : ∀ x ∈ Midset O, IsPositiveRV O (x 0) ∧ IsPositiveRV O (x 1) :=
  fun _ hx => ⟨hx.1.1, hx.2.1⟩

omit [IsStrictOrderedRing K] hO neg in
theorem Lineset_pos : ∀ x ∈ Lineset O, IsPositiveRV O (x 0) ∧ IsPositiveRV O (x 1) :=
  fun _ hx => ⟨hx.1.1, hx.2.1⟩

/-- A set of pairs with the volume form `vrv(y)⁻¹`. -/
abbrev pairObj (A : Set (Fin 2 → RV0 O)) (hA : isRVSet M₀ S A)
    (hpos : ∀ x ∈ A, IsPositiveRV O (x 0) ∧ IsPositiveRV O (x 1)) : MuGammaRVObject M₀ S 2 :=
  MuGammaRVObject.ofSet A hA (pair_ne_zero hpos) (fun x => (signedLabel O hO.out (x 1))⁻¹)
    (isRVSet_invForm hA fun x hx => (pair_ne_zero hpos x hx 1))

end Objects

/-! ### The isomorphism `E^♯ ≅ E'^♯` -/

section EIso

/-- The normalized coordinate functions of `(s, y) ↦ (s, y/s)`. -/
@[expose]
def quotMapPartials : Fin 2 → Fin 2 → Residue O → Residue O :=
  ![![fun t => t, fun _ => 1], ![fun t => t⁻¹, fun t => t] ]

theorem quotMap_partials {a : Fin 2 → RV0 O} (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) :
    HasNormalizedPartials O quotMap a !![1, 0; -1, 1] := by
  refine hasNormalizedPartials_of_eventually _ a quotMapPartials (fun i j => ?_) _ (fun i j => ?_)
  · filter_upwards [eventually_ne_nhds (one_ne_zero (α := Residue O))] with t ht
    have hι : residueRV O t ≠ 0 := residueRV_ne_zero ht
    have hι1 : residueRV O (1 : Residue O) ≠ 0 := by rw [residueRV_one]; exact rv_one_ne_zero
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · change rvResidue O (a 0 * residueRV O (Function.update (1 : Fin 2 → Residue O) 0 t 0) / a 0) = t
      rw [Function.update_self]
      exact rvResidue_mul_residueRV_div O h0 t
    · change rvResidue O (a 0 * residueRV O (Function.update (1 : Fin 2 → Residue O) 1 t 0) / a 0) = 1
      rw [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Pi.one_apply]
      exact rvResidue_mul_residueRV_div O h0 1
    · change rvResidue O (a 1 * residueRV O (Function.update (1 : Fin 2 → Residue O) 0 t 1) /
          (a 0 * residueRV O (Function.update (1 : Fin 2 → Residue O) 0 t 0)) / (a 1 / a 0)) = t⁻¹
      rw [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        Pi.one_apply, rv_quot_aux h0 h1 hι hι1, ← residueRV_div, rvResidue_residueRV, one_div]
    · change rvResidue O (a 1 * residueRV O (Function.update (1 : Fin 2 → Residue O) 1 t 1) /
          (a 0 * residueRV O (Function.update (1 : Fin 2 → Residue O) 1 t 0)) / (a 1 / a 0)) = t
      rw [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        Pi.one_apply, rv_quot_aux h0 h1 hι1 hι, ← residueRV_div, rvResidue_residueRV, div_one]
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact hasOrderDerivAt_id' 1
    · exact hasOrderDerivAt_const 1 1
    · change IntegrationTCVF.Section2.HasOrderDerivAt (fun t : Residue O => t⁻¹) (-1) 1
      simpa using hasOrderDerivAt_inv (hasOrderDerivAt_id' (1 : Residue O)) one_ne_zero
    · exact hasOrderDerivAt_id' 1

/-- The graph of `(s, y) ↦ (s, y/s)` on a definable set is definable. -/
theorem definable_quotMap_graph {D : Set (Fin 2 → RV0 O)} (hD : isRVSet M₀ S D) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : D => (quotMap x.val : Fin 2 → RV0 O)) := by
  have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.inl hD)
    (isRVSet_inter (isRVSet_eq (S := S) (I := Fin 2 ⊕ Fin 2) (.inr 0) (.inl 0))
      (isRVSet_div (S := S) (I := Fin 2 ⊕ Fin 2) (.inl 1) (.inl 0) (.inr 1)))
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : D, x.val = a .rv ∘ Sum.inl ∧ quotMap x.val = a .rv ∘ Sum.inr) ↔
    (a .rv ∘ Sum.inl ∈ D ∧ a .rv (.inr 0) = a .rv (.inl 0) ∧
      a .rv (.inr 1) = a .rv (.inl 1) / a .rv (.inl 0))
  constructor
  · rintro ⟨x, hx, hq⟩
    have q0 : x.val 0 = a .rv (.inr 0) := congrFun hq 0
    have q1 : x.val 1 / x.val 0 = a .rv (.inr 1) := congrFun hq 1
    have x0 : x.val 0 = a .rv (.inl 0) := congrFun hx 0
    have x1 : x.val 1 = a .rv (.inl 1) := congrFun hx 1
    refine ⟨hx ▸ x.property, ?_, ?_⟩
    · rw [← q0, x0]
    · rw [← q1, x0, x1]
  · rintro ⟨hx, h0, h1⟩
    refine ⟨⟨a .rv ∘ Sum.inl, hx⟩, rfl, ?_⟩
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm

/-- `E^♯ ≅ E'^♯` (Remark 3.24), by the lift `(s, y) ↦ (s, y/s)` of `(t, x) ↦ (t, x/t)`. -/
theorem Eobj_isomorphic (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) :
    (pairObj (Eset O) (isRVSet_Eset neg) Eset_pos).Isomorphic
      (pairObj (S := S) (E'set O) (isRVSet_E'set neg) E'set_pos) := by
  let F : (Eset O) ≃ (E'set O) :=
    { toFun := fun x => ⟨quotMap x.val, quotMap_mem x.property⟩
      invFun := fun y => ⟨quotMapInv y.val, quotMapInv_mem y.property⟩
      left_inv := fun x => Subtype.ext
        (quotMapInv_quotMap x.property.1.1.ne_zero x.property.2.1.ne_zero)
      right_inv := fun y => Subtype.ext
        (quotMap_quotMapInv y.property.1.1.ne_zero y.property.2.1.ne_zero) }
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ F ?_ quotMap (fun _ => rfl)
    (fun _ => !![1, 0; -1, 1]) (fun _ => 1) (fun x _ => quotMap_partials
      x.property.1.1.ne_zero x.property.2.1.ne_zero) (fun _ _ => ?_) (fun x => ?_)
  · exact definable_quotMap_graph (isRVSet_Eset neg)
  · rw [show (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) (Residue O)).det = 1 by
      simp [Matrix.det_fin_two], residueRV_one, map_one, map_one]
    rfl
  · obtain ⟨y', hy⟩ := x
    let y : Fin 2 → RV0 O := y'
    change (signedLabel O hO.out (y 1))⁻¹ = (signedLabel O hO.out (y 1 / y 0))⁻¹ *
      valueJacobian O (fun i => signedLabel O hO.out (y i))
        (fun i => signedLabel O hO.out (quotMap y i)) * signElement O 1
    have h0 := hy.1.1.ne_zero
    have h1 := hy.2.1.ne_zero
    simp only [valueJacobian, Fin.prod_univ_two, quotMap, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, mul_one]
    rw [signedLabel_div h1 h0]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div]
    abel

end EIso

/-! ### `H^♯ × H^♯ ≅ {s < y < 1}^♯` and `H^♯ × K^+ ≅ (H × e)^♯` -/

section ProdIso

/-- The product of two objects with the identity label has the identity label. -/
theorem prod_setRVObject_label {m n : ℕ} {A : Set (Fin m → RV0 O)} {B : Set (Fin n → RV0 O)}
    (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B) (hnzA : ∀ x ∈ A, ∀ i, x i ≠ 0)
    (hnzB : ∀ x ∈ B, ∀ i, x i ≠ 0)
    (x : (RVObject.cartesianProduct (setRVObject A hA hnzA) (setRVObject B hB hnzB)).carrier) :
    ((RVObject.cartesianProduct (setRVObject A hA hnzA) (setRVObject B hB hnzB)).label x :
      Fin (m + n) → RV0 O) = x.val := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  simp only [RVObject.cartesianProduct, RVObject.productLabel, Function.comp_apply,
    Equiv.symm_apply_apply]
  cases j <;> rfl

/-- The graph of `(r, w) ↦ (rw, w)` on a definable set is definable. -/
theorem definable_prodMap_graph {D : Set (Fin 2 → RV0 O)} (hD : isRVSet M₀ S D) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : D => (prodMap x.val : Fin 2 → RV0 O)) := by
  have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.inl hD)
    (isRVSet_inter (isRVSet_mul (S := S) (I := Fin 2 ⊕ Fin 2) (.inl 0) (.inl 1) (.inr 0))
      (isRVSet_eq (S := S) (I := Fin 2 ⊕ Fin 2) (.inr 1) (.inl 1)))
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : D, x.val = a .rv ∘ Sum.inl ∧ prodMap x.val = a .rv ∘ Sum.inr) ↔
    (a .rv ∘ Sum.inl ∈ D ∧ a .rv (.inr 0) = a .rv (.inl 0) * a .rv (.inl 1) ∧
      a .rv (.inr 1) = a .rv (.inl 1))
  constructor
  · rintro ⟨x, hx, hq⟩
    have q0 : x.val 0 * x.val 1 = a .rv (.inr 0) := congrFun hq 0
    have q1 : x.val 1 = a .rv (.inr 1) := congrFun hq 1
    have x0 : x.val 0 = a .rv (.inl 0) := congrFun hx 0
    have x1 : x.val 1 = a .rv (.inl 1) := congrFun hx 1
    refine ⟨hx ▸ x.property, ?_, ?_⟩
    · rw [← q0, x0, x1]
    · rw [← q1, x1]
  · rintro ⟨hx, h0, h1⟩
    refine ⟨⟨a .rv ∘ Sum.inl, hx⟩, rfl, ?_⟩
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm

/-- The normalized coordinate functions of `(r, w) ↦ (rw, w)`. -/
@[expose]
def prodMapPartials : Fin 2 → Fin 2 → Residue O → Residue O :=
  ![![fun t => t, fun t => t], ![fun _ => 1, fun t => t] ]

theorem prodMap_partials {a : Fin 2 → RV0 O} (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) :
    HasNormalizedPartials O prodMap a !![1, 1; 0, 1] := by
  refine hasNormalizedPartials_of_eventually _ a prodMapPartials (fun i j => ?_) _ (fun i j => ?_)
  · filter_upwards [eventually_ne_nhds (one_ne_zero (α := Residue O))] with t ht
    have hι : residueRV O t ≠ 0 := residueRV_ne_zero ht
    have hι1 : residueRV O (1 : Residue O) ≠ 0 := by rw [residueRV_one]; exact rv_one_ne_zero
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · change rvResidue O (a 0 * residueRV O (Function.update (1 : Fin 2 → Residue O) 0 t 0) *
          (a 1 * residueRV O (Function.update (1 : Fin 2 → Residue O) 0 t 1)) / (a 0 * a 1)) = t
      rw [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        Pi.one_apply, rv_prod_aux h0 h1 hι hι1, ← residueRV_mul, mul_one, rvResidue_residueRV]
    · change rvResidue O (a 0 * residueRV O (Function.update (1 : Fin 2 → Residue O) 1 t 0) *
          (a 1 * residueRV O (Function.update (1 : Fin 2 → Residue O) 1 t 1)) / (a 0 * a 1)) = t
      rw [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        Pi.one_apply, rv_prod_aux h0 h1 hι1 hι, ← residueRV_mul, one_mul, rvResidue_residueRV]
    · change rvResidue O (a 1 * residueRV O (Function.update (1 : Fin 2 → Residue O) 0 t 1) /
          a 1) = 1
      rw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), Pi.one_apply]
      exact rvResidue_mul_residueRV_div O h1 1
    · change rvResidue O (a 1 * residueRV O (Function.update (1 : Fin 2 → Residue O) 1 t 1) /
          a 1) = t
      rw [Function.update_self]
      exact rvResidue_mul_residueRV_div O h1 t
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact hasOrderDerivAt_id' 1
    · exact hasOrderDerivAt_id' 1
    · exact hasOrderDerivAt_const 1 1
    · exact hasOrderDerivAt_id' 1

/-- `H^♯ × H^♯ ≅ {s < y < 1}^♯` (Remark 3.24), by the lift `(r, w) ↦ (rw, w)` of
`(a, b) ↦ (ab, b)`. -/
theorem HH_isomorphic (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) :
    ((Hobj neg).prod (Hobj neg)).Isomorphic
      (pairObj (S := S) (Midset O) (isRVSet_Midset neg) Midset_pos) := by
  have hlab : ∀ x : ((Hobj neg).prod (Hobj neg)).carrier,
      (((Hobj neg).prod (Hobj neg)).label x : Fin 2 → RV0 O) = x.val :=
    prod_setRVObject_label (S := S) (isRVSet_Hset neg) (isRVSet_Hset neg)
      Hset_ne_zero Hset_ne_zero
  let F : ((Hobj neg).prod (Hobj neg)).carrier ≃ (Midset O) :=
    { toFun := fun x => ⟨prodMap x.val, prodMap_mem x.property⟩
      invFun := fun y => ⟨prodMapInv y.val, prodMapInv_mem y.property⟩
      left_inv := fun x => Subtype.ext
        (prodMapInv_prodMap x.property.1.1.ne_zero x.property.2.1.ne_zero)
      right_inv := fun y => Subtype.ext
        (prodMap_prodMapInv y.property.1.1.ne_zero y.property.2.1.ne_zero) }
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ F
    (definable_prodMap_graph ((Hobj neg).prod (Hobj neg)).definable) prodMap
    (fun x => (congrArg prodMap (hlab x)).symm) (fun _ => !![1, 1; 0, 1]) (fun _ => 1)
    (fun x _ => ?_) (fun _ _ => ?_) (fun x => ?_)
  · rw [hlab x]
    exact prodMap_partials x.property.1.1.ne_zero x.property.2.1.ne_zero
  · rw [show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (Residue O)).det = 1 by
      simp [Matrix.det_fin_two], residueRV_one, map_one, map_one]
    rfl
  · obtain ⟨y', hy⟩ := x
    let y : Fin 2 → RV0 O := y'
    have h0 : y 0 ≠ 0 := hy.1.1.ne_zero
    have h1 : y 1 ≠ 0 := hy.2.1.ne_zero
    rw [hlab]
    change (1 : SignedValueGroup O) * 1 = (signedLabel O hO.out (y 1))⁻¹ *
      valueJacobian O (fun i => signedLabel O hO.out (y i))
        (fun i => signedLabel O hO.out (prodMap y i)) * signElement O 1
    simp only [valueJacobian, Fin.prod_univ_two, prodMap, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, mul_one]
    rw [signedLabel_mul' h0 h1]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel

/-- `H^♯ × K^+ ≅ (H × e)^♯` (Remark 3.24): the same set, with the volume forms `1` and
`vrv(y)⁻¹ = 1`. -/
theorem HT_isomorphic (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) :
    ((Hobj neg).prod (Tobj (S := S))).Isomorphic
      (pairObj (S := S) (Lineset O) (isRVSet_Lineset neg) Lineset_pos) := by
  have hlab : ∀ x : ((Hobj neg).prod (Tobj (S := S))).carrier,
      (((Hobj neg).prod (Tobj (S := S))).label x : Fin 2 → RV0 O) = x.val :=
    prod_setRVObject_label (S := S) (isRVSet_Hset neg) isRVSet_Tset Hset_ne_zero Tset_ne_zero
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun x => ?_) (fun x => ?_)
  · rw [hlab x]
    rfl
  · obtain ⟨y', hy⟩ := x
    let y : Fin 2 → RV0 O := y'
    change (1 : SignedValueGroup O) * 1 = (signedLabel O hO.out (y 1))⁻¹ *
      signElement O (Equiv.Perm.sign 1)
    have hu : signedLabel O hO.out (y 1) = 1 := signedLabel_of_unit hy.2.1 hy.2.2
    rw [hu, Equiv.Perm.sign_one, map_one]
    simp

end ProdIso

/-! ### The relation `[H^♯]² + [H^♯][e^♯] = 0` -/

section Relation

omit [IsStrictOrderedRing K] hO in
theorem LineE'_pos : ∀ x ∈ Lineset O ∪ E'set O, IsPositiveRV O (x 0) ∧ IsPositiveRV O (x 1) := by
  rintro x (hx | hx)
  · exact Lineset_pos x hx
  · exact E'set_pos x hx

/-- In the total semiring `K₊ μΓRV[*]`, on classes of degree `2`:
`[E^♯] = [{s < y < 1}^♯] + ([(H × e)^♯] + [E'^♯])`. -/
theorem cls_Eobj_cut (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) :
    (muGammaRV M₀ S).cls (pairObj (S := S) (Eset O) (isRVSet_Eset neg) Eset_pos) =
      (muGammaRV M₀ S).cls (pairObj (S := S) (Midset O) (isRVSet_Midset neg) Midset_pos) +
        ((muGammaRV M₀ S).cls (pairObj (S := S) (Lineset O) (isRVSet_Lineset neg) Lineset_pos) +
          (muGammaRV M₀ S).cls (pairObj (S := S) (E'set O) (isRVSet_E'set neg) E'set_pos)) := by
  have hLE : isRVSet M₀ S (Lineset O ∪ E'set O) :=
    SortedDefinableOver.union (isRVSet_Lineset neg) (isRVSet_E'set neg)
  have h1 := cls_ofSet_union laws sat (isRVSet_Eset neg) (isRVSet_Midset neg) hLE
    (pair_ne_zero Eset_pos) disjoint_Midset_rest Eset_eq_union.symm
    (fun x => (signedLabel O hO.out (x 1))⁻¹)
    (isRVSet_invForm (isRVSet_Eset neg) fun x hx => pair_ne_zero Eset_pos x hx 1)
    (isRVSet_invForm (isRVSet_Midset neg) fun x hx => pair_ne_zero Midset_pos x hx 1)
    (isRVSet_invForm hLE fun x hx => pair_ne_zero LineE'_pos x hx 1)
  have h2 := cls_ofSet_union laws sat hLE (isRVSet_Lineset neg) (isRVSet_E'set neg)
    (pair_ne_zero LineE'_pos) disjoint_Lineset_E'set rfl
    (fun x => (signedLabel O hO.out (x 1))⁻¹)
    (isRVSet_invForm hLE fun x hx => pair_ne_zero LineE'_pos x hx 1)
    (isRVSet_invForm (isRVSet_Lineset neg) fun x hx => pair_ne_zero Lineset_pos x hx 1)
    (isRVSet_invForm (isRVSet_E'set neg) fun x hx => pair_ne_zero E'set_pos x hx 1)
  exact h1.trans (congrArg _ h2)

/-- **Remark 3.24**, the relation `[H^♯]² + [H^♯][e^♯] = 0` in the ring `K μΓRV[*]`, between
products of degree-one classes, where `e^♯ = K^+`. -/
theorem relation_H_sq (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (neg : rv O (-1) ∈ S.carrier .rv) :
    (muGammaRV M₀ S).rcls (Hobj neg) * (muGammaRV M₀ S).rcls (Hobj neg) +
      (muGammaRV M₀ S).rcls (Hobj neg) * (muGammaRV M₀ S).rcls (Tobj (S := S)) = 0 := by
  have hcut := cls_Eobj_cut laws sat neg
  have hiso := GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S) (Eobj_isomorphic laws sat neg)
  have hmid : (muGammaRV M₀ S).cls (pairObj (S := S) (Midset O) (isRVSet_Midset neg) Midset_pos) =
      (muGammaRV M₀ S).cls (Hobj neg) * (muGammaRV M₀ S).cls (Hobj neg) :=
    (GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S) (HH_isomorphic laws sat neg)).symm.trans
      (cls_prod laws sat _ _)
  have hline : (muGammaRV M₀ S).cls
      (pairObj (S := S) (Lineset O) (isRVSet_Lineset neg) Lineset_pos) =
      (muGammaRV M₀ S).cls (Hobj neg) * (muGammaRV M₀ S).cls (Tobj (S := S)) :=
    (GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S) (HT_isomorphic laws sat neg)).symm.trans
      (cls_prod laws sat _ _)
  rw [hiso, hmid, hline] at hcut
  have h := congrArg (muGammaRV M₀ S).toRing hcut
  simp only [map_add, map_mul] at h
  rw [← add_assoc] at h
  have e1 : (muGammaRV M₀ S).rcls (Hobj neg) =
      (muGammaRV M₀ S).toRing ((muGammaRV M₀ S).cls (Hobj neg)) :=
    (GradedScissors.toRing_cls (C := muGammaRV M₀ S) (Hobj neg)).symm
  have e2 : (muGammaRV M₀ S).rcls (Tobj (S := S)) =
      (muGammaRV M₀ S).toRing ((muGammaRV M₀ S).cls (Tobj (S := S))) :=
    (GradedScissors.toRing_cls (C := muGammaRV M₀ S) (Tobj (S := S))).symm
  rw [e1, e2]
  exact add_eq_right.mp h.symm

end Relation

end Canonical

end IntegrationTCVF.Section3
