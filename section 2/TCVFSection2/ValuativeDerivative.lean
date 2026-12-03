module

public import TCVFSection2.DiscToDisc
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Definition 2.39 · Differentiability through the valuation

Definition 2.39: `f : VF^n → VF^m` is differentiable at `a` if there is a linear map
`λ : VF^n → VF^m` such that, for every `ε ∈ |Γ|`, if `val(b)` is sufficiently large then
`val(f(a + b) - f(a) - λ(b)) - val(b) > ε`. The paper adds that `λ` is unique if it exists, and
that this notion agrees with the one defined through o-minimality.

In the multiplicative notation the value of a tuple is the largest value of a coordinate
(`tupleValue`), "`val(b)` sufficiently large" reads `tupleValue b < δ` for some nonzero `δ`, and
the inequality reads `tupleValue (f(a + b) - f(a) - λ(b)) < ε · tupleValue b`; the condition is
asked for `b ≠ 0`, where `val(b)` is finite. Lean proves the uniqueness of `λ`
(`HasValDerivAt.unique`) when the valuation is nontrivial, and, in one variable, that the
condition with `λ(b) = d · b` is the convergence of the difference quotients to `d` in the order
topology (`hasValDerivAt₁_iff_tendsto`), which is the usual derivative of o-minimal calculus.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open GeneralizedEuler.Section2 Set Filter Topology

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The value of a tuple: `val(b) = min_i val(b_i)` in the paper, the largest coordinate value in
the multiplicative notation. -/
@[expose]
def tupleValue {n : Type*} [Fintype n] (b : n → K) : O.ValueGroup :=
  Finset.univ.sup fun i => O.valuation (b i)

/-- **Definition 2.39.** `λ` is a valuative derivative of `f` at `a`. -/
@[expose]
def HasValDerivAt {n m : Type*} [Fintype n] [Fintype m] (f : (n → K) → (m → K))
    (l : (n → K) →ₗ[K] (m → K)) (a : n → K) : Prop :=
  ∀ ε : O.ValueGroup, ε ≠ 0 → ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ b : n → K, b ≠ 0 →
    tupleValue O b < δ → tupleValue O (f (a + b) - f a - l b) < ε * tupleValue O b

/-- Definition 2.39 in one variable, with `λ(b) = d · b`. -/
@[expose]
def HasValDerivAt₁ (f : K → K) (d a : K) : Prop :=
  ∀ ε : O.ValueGroup, ε ≠ 0 → ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ h : K, h ≠ 0 →
    O.valuation h < δ → O.valuation (f (a + h) - f a - d * h) < ε * O.valuation h

variable {O}

section TupleValue

variable {n : Type*} [Fintype n]

theorem tupleValue_le_iff {b : n → K} {r : O.ValueGroup} :
    tupleValue O b ≤ r ↔ ∀ i, O.valuation (b i) ≤ r := by
  simp [tupleValue, Finset.sup_le_iff]

theorem valuation_le_tupleValue (b : n → K) (i : n) : O.valuation (b i) ≤ tupleValue O b :=
  Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i)

theorem tupleValue_sub_le (x y : n → K) :
    tupleValue O (x - y) ≤ max (tupleValue O x) (tupleValue O y) := by
  rw [tupleValue_le_iff]
  intro i
  exact (O.valuation.map_sub _ _).trans
    (max_le_max (valuation_le_tupleValue x i) (valuation_le_tupleValue y i))

theorem tupleValue_smul (t : K) (b : n → K) :
    tupleValue O (t • b) = O.valuation t * tupleValue O b := by
  apply le_antisymm
  · rw [tupleValue_le_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_le_mul_right (valuation_le_tupleValue b i) _
  · by_cases hn : IsEmpty n
    · have : tupleValue O b = 0 := by
        rw [← le_zero_iff, tupleValue_le_iff]
        exact fun i => isEmptyElim i
      rw [this, mul_zero]
      exact zero_le
    · rw [not_isEmpty_iff] at hn
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => O.valuation (b i))
      have h := valuation_le_tupleValue (O := O) (t • b) i
      simp only [Pi.smul_apply, smul_eq_mul, map_mul] at h
      rw [show tupleValue O b = O.valuation (b i) from hi]
      exact h

theorem tupleValue_eq_zero_iff {b : n → K} : tupleValue O b = 0 ↔ b = 0 := by
  constructor
  · intro h
    funext i
    have := valuation_le_tupleValue (O := O) b i
    rw [h, le_zero_iff, map_eq_zero] at this
    exact this
  · rintro rfl
    rw [← le_zero_iff, tupleValue_le_iff]
    intro i
    simp

end TupleValue

/-- A nontrivial valuation has nonzero values below any nonzero value. -/
theorem exists_valuation_lt {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) {r : O.ValueGroup}
    (hr : r ≠ 0) : ∃ t : K, t ≠ 0 ∧ O.valuation t < r := by
  obtain ⟨s, hs⟩ := O.valuation_surjective r
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hr (by rw [← hs, map_zero])
  refine ⟨s * c, mul_ne_zero hs0 hc0, ?_⟩
  rw [map_mul, hs]
  calc r * O.valuation c < r * 1 := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hr)
    _ = r := mul_one r

/-- **Definition 2.39**, uniqueness: for a nontrivial valuation, a valuative derivative is
unique. -/
theorem HasValDerivAt.unique {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) {n m : Type*}
    [Fintype n] [Fintype m] {f : (n → K) → (m → K)} {l₁ l₂ : (n → K) →ₗ[K] (m → K)}
    {a : n → K} (h₁ : HasValDerivAt O f l₁ a) (h₂ : HasValDerivAt O f l₂ a) : l₁ = l₂ := by
  ext1 e
  by_contra hne
  set D := l₁ e - l₂ e with hD
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  have hvD : tupleValue O D ≠ 0 := fun h => hD0 (tupleValue_eq_zero_iff.mp h)
  have hve : tupleValue O e ≠ 0 := fun h => he0 (tupleValue_eq_zero_iff.mp h)
  set ε := tupleValue O D * (tupleValue O e)⁻¹ with hε
  have hε0 : ε ≠ 0 := mul_ne_zero hvD (inv_ne_zero hve)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := h₁ ε hε0
  obtain ⟨δ₂, hδ₂, hb₂⟩ := h₂ ε hε0
  have hδ : min δ₁ δ₂ ≠ 0 := by
    rcases min_choice δ₁ δ₂ with h | h <;> rw [h] <;> assumption
  obtain ⟨t, ht0, ht⟩ := exists_valuation_lt hc0 hc (mul_ne_zero hδ (inv_ne_zero hve))
  have hvt : O.valuation t ≠ 0 := (map_ne_zero O.valuation).mpr ht0
  set b := t • e with hb
  have hb0 : b ≠ 0 := smul_ne_zero ht0 he0
  have hvb : tupleValue O b = O.valuation t * tupleValue O e := tupleValue_smul t e
  have hsmall : tupleValue O b < min δ₁ δ₂ := by
    rw [hvb]
    calc O.valuation t * tupleValue O e
        < min δ₁ δ₂ * (tupleValue O e)⁻¹ * tupleValue O e :=
          mul_lt_mul_of_pos_right ht (zero_lt_iff.mpr hve)
      _ = min δ₁ δ₂ := by rw [mul_assoc, inv_mul_cancel₀ hve, mul_one]
  have hX₁ := hb₁ b hb0 (hsmall.trans_le (min_le_left _ _))
  have hX₂ := hb₂ b hb0 (hsmall.trans_le (min_le_right _ _))
  have hdiff : (f (a + b) - f a - l₂ b) - (f (a + b) - f a - l₁ b) = t • D := by
    rw [hD, hb, smul_sub, map_smul, map_smul]
    abel
  have hlt := (tupleValue_sub_le (O := O) (f (a + b) - f a - l₂ b) (f (a + b) - f a - l₁ b)).trans_lt
    (max_lt hX₂ hX₁)
  rw [hdiff, tupleValue_smul, hvb, hε] at hlt
  have heq : tupleValue O D * (tupleValue O e)⁻¹ * (O.valuation t * tupleValue O e) =
      O.valuation t * tupleValue O D := by
    rw [mul_comm (O.valuation t), ← mul_assoc, mul_assoc (tupleValue O D), inv_mul_cancel₀ hve,
      mul_one, mul_comm]
  rw [heq] at hlt
  exact lt_irrefl _ hlt

section Topology

variable [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]

/-- For an order-convex valuation ring with a nontrivial valuation, the open discs around a
point form a basis of its neighbourhoods in the order topology. -/
theorem nhds_hasBasis_openDisc (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) (x : K) :
    (𝓝 x).HasBasis (fun ε : O.ValueGroup => ε ≠ 0) fun ε => {y | O.valuation (y - x) < ε} := by
  refine (nhds_basis_Ioo_pos x).to_hasBasis (fun s hs => ?_) (fun ε hε => ?_)
  · refine ⟨O.valuation s, (map_ne_zero O.valuation).mpr hs.ne', fun y hy => ?_⟩
    have h := abs_lt_abs_of_valuation_lt hO hy
    rw [abs_of_pos hs, abs_lt] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · obtain ⟨t, ht0, ht⟩ := exists_valuation_lt hc0 hc hε
    refine ⟨|t|, abs_pos.mpr ht0, fun y hy => ?_⟩
    have hy' : |y - x| ≤ |(|t|)| := by
      rw [abs_abs, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    refine (valuation_le_of_abs_le_abs O hO hy').trans_lt ?_
    rwa [valuation_abs]

/-- **Definition 2.39** in one variable agrees with the derivative of o-minimal calculus: `d` is
a valuative derivative of `f` at `a` exactly when the difference quotients of `f` at `a`
converge to `d` in the order topology. -/
theorem hasValDerivAt₁_iff_tendsto (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) (f : K → K) (d a : K) :
    HasValDerivAt₁ O f d a ↔ Tendsto (fun h => (f (a + h) - f a) / h) (𝓝[≠] 0) (𝓝 d) := by
  have hb0 := nhdsWithin_hasBasis (nhds_hasBasis_openDisc hO hc0 hc (0 : K)) {0}ᶜ
  rw [hb0.tendsto_iff (nhds_hasBasis_openDisc hO hc0 hc d)]
  -- the two conditions agree for each `h ≠ 0`
  have key (h : K) (hh : h ≠ 0) (ε : O.ValueGroup) :
      O.valuation (f (a + h) - f a - d * h) < ε * O.valuation h ↔
        O.valuation ((f (a + h) - f a) / h - d) < ε := by
    have hvh : 0 < O.valuation h := zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hh)
    have hrw : f (a + h) - f a - d * h = ((f (a + h) - f a) / h - d) * h := by
      field_simp
    rw [hrw, map_mul]
    exact mul_lt_mul_iff_of_pos_right hvh
  constructor
  · intro H ε hε
    obtain ⟨δ, hδ, hδ'⟩ := H ε hε
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have hh0 : h ≠ 0 := hh.2
    have hvh : O.valuation h < δ := by simpa using hh.1
    exact (key h hh0 ε).mp (hδ' h hh0 hvh)
  · intro H ε hε
    obtain ⟨δ, hδ, hδ'⟩ := H ε hε
    refine ⟨δ, hδ, fun h hh hvh => (key h hh ε).mpr ?_⟩
    exact hδ' h ⟨by simpa using hvh, hh⟩

end Topology

end IntegrationTCVF.Section2
