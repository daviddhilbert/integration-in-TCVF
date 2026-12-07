module

public import Section2.SignedValue
public import Section2.LeadingTermOrder
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import all Section2.SignedValue

/-!
# Remark 2.2: signed values modulo sign, and the sign of a tuple

The first paper's `SignedValue` gives the signed value group `Γ = SignTypeˣ × |Γ|ˣ`, the signed
values `Γ₀ = WithZero Γ` with the order `signedValueLinearOrder` induced from the field, the
signed valuation `signedValuation` (the composite of `rv` and `vrv`), and the map
`signedToUnsignedWithZero` that forgets the sign. This module adds the rest of Remark 2.2:

* the classes of `Γ₀` modulo `±1` are the fibers of `signedToUnsignedWithZero`
  (`signedToUnsignedWithZero_eq_iff`), so the quotient `Γ₀/±1` is isomorphic to the unsigned
  value group `|Γ|_∞` as a monoid with zero (`signedValueSignQuotientEquiv`);
* the nonnegative signed values with the order of `Γ₀` are order-isomorphic to `|Γ|_∞`
  (`nonnegSignedValueOrderIso`). Lean orders `O.ValueGroup` multiplicatively, with `0 = val(0)`
  at the bottom; this is the inverse of the conventional additive order on `|Γ|_∞`, which is the
  inversion the remark mentions;
* the sign of a tuple `γ ∈ Γ^n` is the sign of `Π γ` (`tupleSign`), the product of the signs of
  the coordinates.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open GeneralizedEuler.Section2

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)

/-- The signed value `-1`. -/
@[expose]
def signedNegOne : SignedValueGroup O := (-1, 1)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signedToUnsignedWithZero_coe (g : SignedValueGroup O) :
    signedToUnsignedWithZero O (g : WithZero (SignedValueGroup O)) = (g.2 : O.ValueGroup) := by
  unfold signedToUnsignedWithZero
  rfl

/-- The signed valuation is `vrv ∘ rv`. -/
theorem signedValuation_apply (hO : IsOrderConvex O) (x : K) :
    signedValuation O hO x = signedValue O hO (rv O x) := by
  unfold signedValuation
  rfl

theorem signedValue_coe_unit (hO : IsOrderConvex O) (t : RV O) :
    signedValue O hO (t : RV0 O) = (signedValueUnit O hO t : WithZero (SignedValueGroup O)) := by
  unfold signedValue
  rfl

private theorem signType_units_eq_or_eq_neg (u v : SignTypeˣ) : u = v ∨ u = -1 * v := by
  revert u v
  decide

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Two signed values have the same unsigned value exactly when they agree up to sign. -/
theorem signedToUnsignedWithZero_eq_iff (a b : WithZero (SignedValueGroup O)) :
    signedToUnsignedWithZero O a = signedToUnsignedWithZero O b ↔
      a = b ∨ a = (signedNegOne O : WithZero (SignedValueGroup O)) * b := by
  induction a using WithZero.recZeroCoe with
  | zero =>
    induction b using WithZero.recZeroCoe with
    | zero => simp
    | coe h =>
      rw [map_zero, signedToUnsignedWithZero_coe]
      constructor
      · intro e
        exact absurd e.symm (Units.ne_zero _)
      · rintro (e | e)
        · exact absurd e (WithZero.zero_ne_coe)
        · rw [← WithZero.coe_mul] at e
          exact absurd e (WithZero.zero_ne_coe)
  | coe g =>
    induction b using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero, signedToUnsignedWithZero_coe, mul_zero]
      constructor
      · intro e
        exact absurd e (Units.ne_zero _)
      · rintro (e | e) <;> exact absurd e WithZero.coe_ne_zero
    | coe h =>
      rw [signedToUnsignedWithZero_coe, signedToUnsignedWithZero_coe, ← WithZero.coe_mul,
        WithZero.coe_inj, WithZero.coe_inj, Units.val_inj]
      constructor
      · intro e
        rcases signType_units_eq_or_eq_neg g.1 h.1 with e1 | e1
        · exact Or.inl (Prod.ext e1 e)
        · exact Or.inr (Prod.ext e1 (by simp [signedNegOne, e]))
      · rintro (e | e)
        · exact e ▸ rfl
        · rw [e]
          simp [signedNegOne]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signedToUnsignedWithZero_surjective :
    Function.Surjective (signedToUnsignedWithZero O) := by
  intro γ
  by_cases hγ : γ = 0
  · exact ⟨0, by rw [hγ, map_zero]⟩
  · exact ⟨((1, Units.mk0 γ hγ) : SignedValueGroup O), by
      rw [signedToUnsignedWithZero_coe]
      rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The kernel congruence of forgetting the sign relates exactly the values that agree up to
sign: its classes are the classes of `Γ₀` modulo `±1`. -/
theorem con_ker_signedToUnsigned_iff (a b : WithZero (SignedValueGroup O)) :
    Con.ker (signedToUnsignedWithZero O : WithZero (SignedValueGroup O) →* O.ValueGroup) a b ↔
      a = b ∨ a = (signedNegOne O : WithZero (SignedValueGroup O)) * b :=
  signedToUnsignedWithZero_eq_iff O a b

/-- **Remark 2.2.** `Γ₀/±1 ≅ |Γ|_∞`: the quotient of the signed values by the classes modulo
`±1` (the kernel congruence of forgetting the sign, `con_ker_signedToUnsigned_iff`) is
isomorphic, as a monoid with zero, to the unsigned value group. -/
def signedValueSignQuotientEquiv :
    (Con.ker (signedToUnsignedWithZero O : WithZero (SignedValueGroup O) →* O.ValueGroup)).Quotient
      ≃* O.ValueGroup :=
  Con.quotientKerEquivOfSurjective _ (signedToUnsignedWithZero_surjective O)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signedValueSignQuotientEquiv_mk (a : WithZero (SignedValueGroup O)) :
    signedValueSignQuotientEquiv O (a : (Con.ker (signedToUnsignedWithZero O :
      WithZero (SignedValueGroup O) →* O.ValueGroup)).Quotient) = signedToUnsignedWithZero O a := by
  unfold signedValueSignQuotientEquiv
  rfl

variable (hO : IsOrderConvex O)

/-- Every signed value is the signed valuation of a field element. -/
theorem exists_signedValuation_eq (a : WithZero (SignedValueGroup O)) :
    ∃ x : K, signedValuation O hO x = a := by
  induction a using WithZero.recZeroCoe with
  | zero => exact ⟨0, map_zero _⟩
  | coe g =>
    obtain ⟨t, ht⟩ := signedValueUnit_surjective O hO g
    obtain ⟨x, hx⟩ := rv_surjective O (t : RV0 O)
    refine ⟨x, ?_⟩
    rw [signedValuation_apply, hx, signedValue_coe_unit, ht]

/-- A nonzero signed value is positive, in the order of `Γ₀`, exactly when its sign is `+`. -/
theorem signedValue_pos_iff (g : SignedValueGroup O) :
    (signedValueLinearOrder O hO).lt 0 (g : WithZero (SignedValueGroup O)) ↔ g.1 = 1 := by
  obtain ⟨x, hx⟩ := exists_signedValuation_eq O hO (g : WithZero (SignedValueGroup O))
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact WithZero.zero_ne_coe hx
  have hsign : (g.1 : SignType) = SignType.sign x := by
    have h := hx.symm
    rw [signedValuation_apply, signedValue_rv_of_ne_zero O hO hx0, WithZero.coe_inj] at h
    rw [h]
    rfl
  have hlt := signedValuation_lt_iff O hO 0 x
  rw [map_zero, hx] at hlt
  rw [hlt, ← Units.val_inj, hsign, Units.val_one, sign_eq_one_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, WithZero.zero_ne_coe⟩⟩

set_option linter.style.haveILetI false in
/-- On nonnegative signed values, the order of `Γ₀` is the order of the unsigned values. -/
theorem signedValue_le_iff_of_nonneg {a b : WithZero (SignedValueGroup O)}
    (ha : (signedValueLinearOrder O hO).le 0 a) (hb : (signedValueLinearOrder O hO).le 0 b) :
    (signedValueLinearOrder O hO).le a b ↔
      signedToUnsignedWithZero O a ≤ signedToUnsignedWithZero O b := by
  let o := signedValueLinearOrder O hO
  obtain ⟨x, rfl⟩ := exists_signedValuation_eq O hO a
  obtain ⟨y, rfl⟩ := exists_signedValuation_eq O hO b
  have hxu : signedToUnsignedWithZero O (signedValuation O hO x) = O.valuation x := by
    rw [signedValuation_apply, signedToUnsigned_signedValue, unsignedValue_rv]
  have hyu : signedToUnsignedWithZero O (signedValuation O hO y) = O.valuation y := by
    rw [signedValuation_apply, signedToUnsigned_signedValue, unsignedValue_rv]
  -- nonnegative signed values come from nonnegative field elements
  have nonneg (z : K) (hz : o.le 0 (signedValuation O hO z)) : 0 ≤ z := by
    by_contra! hneg
    have h := (signedValuation_lt_iff O hO z 0).mpr ⟨hneg, by
      rw [map_zero]
      exact fun e => hneg.ne ((map_eq_zero _).mp e)⟩
    rw [map_zero] at h
    exact absurd hz (@not_le_of_gt _ o.toPreorder _ _ h)
  have hx := nonneg x ha
  have hy := nonneg y hb
  rw [hxu, hyu]
  constructor
  · intro hle
    rcases @LE.le.lt_or_eq _ o.toPartialOrder _ _ hle with hlt | heq
    · exact valuation_le_of_nonneg_le O hO hx ((signedValuation_lt_iff O hO x y).mp hlt).1.le
    · rw [← hxu, ← hyu, heq]
  · intro hv
    by_contra hle
    have hlt : o.lt (signedValuation O hO y) (signedValuation O hO x) :=
      @lt_of_not_ge _ o _ _ hle
    have h := (signedValuation_lt_iff O hO y x).mp hlt
    have hvy := valuation_le_of_nonneg_le O hO hy h.1.le
    have heq : O.valuation x = O.valuation y := le_antisymm hv hvy
    apply h.2
    rw [signedValuation_eq_iff]
    refine ⟨?_, heq.symm⟩
    rcases hx.lt_or_eq with hx' | hx'
    · have hy' : 0 < y := lt_of_le_of_ne hy (fun e => by
        rw [← e, map_zero, map_eq_zero] at heq
        exact hx'.ne' heq)
      rw [sign_pos hx', sign_pos hy']
    · subst hx'
      rw [map_zero, eq_comm, map_eq_zero] at heq
      rw [heq]

/-- The nonnegative signed values, ordered as in `Γ₀`. -/
@[expose]
def NonnegSignedValue : Type _ :=
  {a : WithZero (SignedValueGroup O) // (signedValueLinearOrder O hO).le 0 a}

instance : LE (NonnegSignedValue O hO) :=
  ⟨fun a b => (signedValueLinearOrder O hO).le a.1 b.1⟩

/-- **Remark 2.2.** The nonnegative signed values, with the order of `Γ₀`, are order-isomorphic
to the unsigned value group `|Γ|_∞` by forgetting the sign. -/
def nonnegSignedValueOrderIso : NonnegSignedValue O hO ≃o O.ValueGroup := by
  classical
  exact
    { toFun := fun a => signedToUnsignedWithZero O a.1
      invFun := fun γ => if hγ : γ = 0 then ⟨0, (signedValueLinearOrder O hO).le_refl 0⟩ else
        ⟨((1, Units.mk0 γ hγ) : SignedValueGroup O),
          @le_of_lt _ (signedValueLinearOrder O hO).toPreorder _ _
            ((signedValue_pos_iff O hO _).mpr rfl)⟩
      left_inv := by
        rintro ⟨a, ha⟩
        induction a using WithZero.recZeroCoe with
        | zero =>
          apply Subtype.ext
          simp
        | coe g =>
          have hg : g.1 = 1 := (signedValue_pos_iff O hO g).mp
            (@lt_of_le_of_ne _ (signedValueLinearOrder O hO).toPartialOrder _ _ ha
              WithZero.zero_ne_coe)
          have hne : signedToUnsignedWithZero O (g : WithZero (SignedValueGroup O)) ≠ 0 := by
            rw [signedToUnsignedWithZero_coe]
            exact Units.ne_zero _
          simp only [hne, ↓reduceDIte]
          apply Subtype.ext
          change ((((1, Units.mk0 _ hne) : SignedValueGroup O)) : WithZero (SignedValueGroup O)) =
            (g : WithZero (SignedValueGroup O))
          rw [WithZero.coe_inj]
          exact Prod.ext hg.symm (Units.ext (signedToUnsignedWithZero_coe O g))
      right_inv := by
        intro γ
        by_cases hγ : γ = 0
        · simp [hγ]
        · simp only [hγ, ↓reduceDIte]
          rfl
      map_rel_iff' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        exact (signedValue_le_iff_of_nonneg O hO ha hb).symm }

/-- **Remark 2.2.** The sign `sgn(γ)` of a tuple `γ ∈ Γ^n`: the sign of the product `Π γ`. -/
@[expose]
def tupleSign {ι : Type*} [Fintype ι] (γ : ι → SignedValueGroup O) : SignTypeˣ :=
  (∏ i, γ i).1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The sign of a tuple is the product of the signs of its coordinates. -/
theorem tupleSign_eq_prod {ι : Type*} [Fintype ι] (γ : ι → SignedValueGroup O) :
    tupleSign O γ = ∏ i, (γ i).1 := by
  unfold tupleSign
  exact map_prod (MonoidHom.fst SignTypeˣ O.ValueGroupˣ) γ Finset.univ

/-- `sgn(γ) = +` exactly when `Π γ ∈ Γ^+`, in the order of `Γ₀`. -/
theorem tupleSign_eq_one_iff {ι : Type*} [Fintype ι] (γ : ι → SignedValueGroup O) :
    tupleSign O γ = 1 ↔
      (signedValueLinearOrder O hO).lt 0
        (((∏ i, γ i : SignedValueGroup O)) : WithZero (SignedValueGroup O)) :=
  (signedValue_pos_iff O hO _).symm

end IntegrationTCVF.Section2
