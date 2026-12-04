module

public import TCVFSection3.Jacobians
public import TCVFSection3.ResidueRays
public import Section2.RVVectorSpace
public import TCVFSection3.FiberedPieces

/-!
# Normalized Jacobians of monomial maps

The isomorphisms of `μΓ[k]` are lifted to `RV` by the monomial maps of the first paper's
Lemma 4.12, `t ↦ (c_i Π_j (d_j t_j)^{A_ij})_i`, where the powers are the power functions
`P e` of the first paper and the constants `c`, `d` restore signs and values. Their normalized
partial derivatives are the derivatives at `1` of the residue power functions `x ↦ x^{A_ij}`.

That the residue power function `x ↦ x^e` has derivative `e` at `1`, read in the residue field
through the order-preserving embedding of the field of exponents, is Miller's theorem on power
functions in o-minimal expansions of fields; it is the hypothesis `PowerDerivatives` here, stated
next to the first paper's hypotheses on the power functions (`powers`).

* `hasNormalizedPartials_scaledMonomial`: the normalized partial derivatives of a monomial map
  at a point where its arguments are positive form the matrix `ι(A)` of the exponents.
* `sign_det_embed`: the sign of its determinant is the sign of `det A`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [Field F]

/-! ### Power functions on the positive part of `RV` -/

section Powers

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem smul_add_of_module {M : Type*} [AddCommMonoid M] [Module F M] (e : F) (a b : M) :
    e • (a + b) = e • a + e • b :=
  smul_add e a b

variable [Module F (Additive (PositiveRV O))] {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

include powers in
/-- The power functions keep positive elements of `RV` positive. -/
theorem isPositiveRV_power (e : F) {a : RV0 O} (ha : IsPositiveRV O a) :
    IsPositiveRV O (P e a) := by
  obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ha
  have h := powers e (Additive.ofMul x)
  rw [toMul_ofMul] at h
  rw [← h]
  exact positiveRVToRV0_pos O _

include powers in
/-- The power functions are multiplicative on the positive part of `RV`. -/
theorem power_mul_of_pos (e : F) {a b : RV0 O} (ha : IsPositiveRV O a)
    (hb : IsPositiveRV O b) : P e (a * b) = P e a * P e b := by
  obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ha
  obtain ⟨y, rfl⟩ := exists_positiveRV_of_positive O hb
  have h := powers e (Additive.ofMul x + Additive.ofMul y)
  have hadd : e • (Additive.ofMul x + Additive.ofMul y) =
      e • Additive.ofMul x + e • Additive.ofMul y :=
    smul_add_of_module e (Additive.ofMul x) (Additive.ofMul y)
  rw [hadd] at h
  change positiveRVToRV0 O ((e • Additive.ofMul x).toMul * (e • Additive.ofMul y).toMul) =
    P e (positiveRVToRV0 O (x * y)) at h
  rw [positiveRVToRV0_mul, positiveRVToRV0_mul, powers e (Additive.ofMul x),
    powers e (Additive.ofMul y)] at h
  exact h.symm

end Powers

/-! ### Miller's theorem on the derivative of power functions -/

section Derivatives

variable [hO : Fact (IsOrderConvex O)]

variable (O) in
/-- The power function `x ↦ x^e` of the residue field, read through `RV`: the residue of
`P e` at the image of `x`. -/
@[expose]
def residuePower (P : F → RV0 O → RV0 O) (e : F) (x : Residue O) : Residue O :=
  rvResidue O (P e (residueRV O x))

variable (O) in
/-- Miller's theorem on power functions, a literature hypothesis: under an order-preserving
embedding `ι` of the ordered field of exponents into the residue field, the residue power
function `x ↦ x^e` has derivative `ι e` at `1` (so `(x^e)' = e x^{e-1}`). -/
structure PowerDerivatives [LinearOrder F] (P : F → RV0 O → RV0 O) where
  /-- The embedding of the field of exponents into the residue field. -/
  embed : F →+* Residue O
  strictMono : StrictMono embed
  deriv : ∀ e, HasOrderDerivativeAt (residuePower O P e) 1 (embed e)

/-- A derivative at `1` depends only on the values at positive points. -/
theorem hasOrderDerivativeAt_one_congr_pos {f g : Residue O → Residue O} {d : Residue O}
    (hfg : ∀ s, 0 < s → f s = g s) (hg : HasOrderDerivativeAt g 1 d) :
    HasOrderDerivativeAt f 1 d := by
  rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hg ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun h hh hlt => ?_⟩
  have h1 : |h| < 1 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hpos : 0 < 1 + h := by
    have := neg_lt_of_abs_lt h1
    linarith
  rw [hfg (1 + h) hpos, hfg 1 one_pos]
  exact H h hh (lt_of_lt_of_le hlt (min_le_left _ _))

/-- A strictly monotone ring homomorphism keeps signs. -/
theorem sign_embed [LinearOrder F] (ι : F →+* Residue O) (hι : StrictMono ι) (x : F) :
    SignType.sign (ι x) = SignType.sign x :=
  hι.sign_comp x

/-- The determinant of the matrix of exponents read in the residue field has the sign of the
determinant of the matrix of exponents. -/
theorem sign_det_embed [LinearOrder F] (ι : F →+* Residue O) (hι : StrictMono ι) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) :
    SignType.sign (A.map ι).det = SignType.sign A.det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, sign_embed ι hι]

/-! ### Monomial maps -/

variable (O) in
/-- The monomial map `t ↦ (c_i Π_j P(A_ij)(t_j d_j))_i`. -/
@[expose]
def scaledMonomial {m n : ℕ} (P : F → RV0 O → RV0 O) (c : Fin m → RV0 O)
    (A : Matrix (Fin m) (Fin n) F) (d : Fin n → RV0 O) (t : Fin n → RV0 O) (i : Fin m) : RV0 O :=
  c i * ∏ j, P (A i j) (t j * d j)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The coordinates of a normalized chart in which only the coordinate `j` moves. -/
theorem normalizedChart_update {n : ℕ} (u : Fin n → RV0 O) (j : Fin n) (s : Residue O)
    (l : Fin n) :
    normalizedChart O u (Function.update 1 j s) l =
      if l = j then u l * residueRV O s else u l := by
  unfold normalizedChart
  by_cases h : l = j
  · subst h
    simp
  · simp only [Function.update_of_ne h, h, Pi.one_apply, residueRV_one, reduceIte]
    exact mul_one (u l)

variable [Module F (Additive (PositiveRV O))] {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

include powers in
/-- Moving the coordinate `j` of a monomial map by the positive residue `s` multiplies its
coordinate `i` by `P(A_ij)(s)`. -/
theorem scaledMonomial_chart {m n : ℕ} (c : Fin m → RV0 O) (A : Matrix (Fin m) (Fin n) F)
    (d : Fin n → RV0 O) {u : Fin n → RV0 O} (hu : ∀ j, IsPositiveRV O (u j * d j))
    (i : Fin m) (j : Fin n) {s : Residue O} (hs : 0 < s) :
    scaledMonomial O P c A d (normalizedChart O u (Function.update 1 j s)) i =
      scaledMonomial O P c A d u i * P (A i j) (residueRV O s) := by
  have hr : IsPositiveRV O (residueRV O s) := isPositiveRV_residueRV_iff.mpr hs
  unfold scaledMonomial
  have hfac (l : Fin n) : P (A i l) (normalizedChart O u (Function.update 1 j s) l * d l) =
      P (A i l) (u l * d l) * (if l = j then P (A i j) (residueRV O s) else 1) := by
    rw [normalizedChart_update]
    by_cases h : l = j
    · subst h
      simp only [reduceIte]
      rw [mul_right_comm (u l), power_mul_of_pos powers _ (hu l) hr]
    · simp only [h, reduceIte]
      exact (mul_one (P (A i l) (u l * d l))).symm
  rw [Finset.prod_congr rfl fun l _ => hfac l, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, reduceIte]
  exact (mul_assoc (c i) _ _).symm

omit hO in
include powers in
/-- The coordinates of a monomial map at a point with positive arguments are nonzero. -/
theorem scaledMonomial_ne_zero {m n : ℕ} {c : Fin m → RV0 O} (hc : ∀ i, c i ≠ 0)
    (A : Matrix (Fin m) (Fin n) F) (d : Fin n → RV0 O) {u : Fin n → RV0 O}
    (hu : ∀ j, IsPositiveRV O (u j * d j)) (i : Fin m) : scaledMonomial O P c A d u i ≠ 0 :=
  mul_ne_zero (hc i) (Finset.prod_ne_zero_iff.mpr fun j _ =>
    IsPositiveRV.ne_zero O (isPositiveRV_power powers _ (hu j)))

include powers in
/-- The normalized partial derivatives of a monomial map at a point with positive arguments
are the exponents read in the residue field. -/
theorem hasNormalizedPartials_scaledMonomial [LinearOrder F] (pd : PowerDerivatives O P)
    {m n : ℕ} {c : Fin m → RV0 O} (hc : ∀ i, c i ≠ 0) (A : Matrix (Fin m) (Fin n) F)
    (d : Fin n → RV0 O) {u : Fin n → RV0 O} (hu : ∀ j, IsPositiveRV O (u j * d j)) :
    HasNormalizedPartials O (scaledMonomial O P c A d) u (A.map pd.embed) := by
  intro i j
  refine hasOrderDerivativeAt_one_congr_pos (fun s hs => ?_) (pd.deriv (A i j))
  rw [scaledMonomial_chart powers c A d hu i j hs,
    rv_mul_div_cancel_left O (scaledMonomial_ne_zero powers hc A d hu i)]
  rfl

end Derivatives

end IntegrationTCVF.Section3

/-!
# Composition of monomial maps

On the positive part of `RV` the power functions `P e` of the first paper satisfy the laws of an
action of the field of exponents: `P(e + e') = P(e) P(e')`, `P(e) ∘ P(e') = P(e e')`, and `P(e)` is
multiplicative. So a monomial map `t ↦ (c_i Π_j P(M_ij)(t_j))_i` composed with a monomial map with
positive constants and positive values is the monomial map with the product of the matrices of
exponents (`scaledMonomial_comp`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [Field F] [Module F (Additive (PositiveRV O))] {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem smul_zero_of_module {M : Type*} [AddCommMonoid M] [Module F M] (e : F) :
    e • (0 : M) = 0 :=
  smul_zero e

omit [LinearOrder K] [IsStrictOrderedRing K] [Module F (Additive (PositiveRV O))] [Field F] in
/-- The monomial map with the scaling `1`. -/
theorem scaledMonomial_one {m n : ℕ} (c : Fin m → RV0 O) (M : Matrix (Fin m) (Fin n) F)
    (t : Fin n → RV0 O) (i : Fin m) :
    scaledMonomial O P c M 1 t i = c i * ∏ j, P (M i j) (t j) := by
  unfold scaledMonomial
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrArg (P (M i j)) (mul_one (t j))

include powers

/-- `P(e + e') = P(e) P(e')` on the positive part of `RV`. -/
theorem power_add_of_pos (e e' : F) {a : RV0 O} (ha : IsPositiveRV O a) :
    P (e + e') a = P e a * P e' a := by
  obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ha
  have h := powers (e + e') (Additive.ofMul x)
  rw [add_smul] at h
  change positiveRVToRV0 O ((e • Additive.ofMul x).toMul * (e' • Additive.ofMul x).toMul) =
    P (e + e') (positiveRVToRV0 O x) at h
  rw [positiveRVToRV0_mul, powers e (Additive.ofMul x), powers e' (Additive.ofMul x)] at h
  exact h.symm

/-- `P(e) ∘ P(e') = P(e e')` on the positive part of `RV`. -/
theorem power_power_of_pos (e e' : F) {a : RV0 O} (ha : IsPositiveRV O a) :
    P e (P e' a) = P (e * e') a := by
  obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ha
  have h1 := powers e' (Additive.ofMul x)
  have h2 := powers e (e' • Additive.ofMul x)
  have h3 := powers (e * e') (Additive.ofMul x)
  rw [mul_smul] at h3
  rw [toMul_ofMul] at h1 h3
  rw [← h1, ← h2, h3]

omit powers in
theorem isPositiveRV_finsetProd {ι : Type*} (s : Finset ι) {a : ι → RV0 O}
    (ha : ∀ i, IsPositiveRV O (a i)) : IsPositiveRV O (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isPositiveRV_one O
  | insert j s hj ih => rw [Finset.prod_insert hj]; exact (ha j).mul O ih

/-- `P(e) 1 = 1`. -/
theorem power_one_eq (e : F) : P e 1 = 1 := by
  have h := powers e 0
  have h0 : e • (0 : Additive (PositiveRV O)) = 0 := smul_zero_of_module e
  rw [h0, toMul_zero, positiveRVToRV0_one] at h
  exact h.symm

/-- `P(e)` of a finite product of positive elements. -/
theorem power_prod_of_pos {ι : Type*} (e : F) (s : Finset ι) {a : ι → RV0 O}
    (ha : ∀ i, IsPositiveRV O (a i)) : P e (∏ i ∈ s, a i) = ∏ i ∈ s, P e (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact power_one_eq powers e
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      power_mul_of_pos powers e (ha j) (isPositiveRV_finsetProd s ha), ih]

/-- `P(Σ e_j) = Π P(e_j)` on the positive part of `RV`. -/
theorem power_sum_of_pos {ι : Type*} (s : Finset ι) (e : ι → F) {a : RV0 O}
    (ha : IsPositiveRV O a) : P (∑ j ∈ s, e j) a = ∏ j ∈ s, P (e j) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact power_zero_of_pos P powers ha
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, power_add_of_pos powers _ _ ha, ih]


/-- **The composite of two monomial maps is monomial**, with the product of the matrices of
exponents, when the inner map has positive constants and the argument is positive. -/
theorem scaledMonomial_comp {l m n : ℕ} (c : Fin l → RV0 O) (M : Matrix (Fin l) (Fin m) F)
    {c' : Fin m → RV0 O} (hc' : ∀ j, IsPositiveRV O (c' j)) (M' : Matrix (Fin m) (Fin n) F)
    {t : Fin n → RV0 O} (ht : ∀ j, IsPositiveRV O (t j)) :
    scaledMonomial O P c M 1 (scaledMonomial O P c' M' 1 t) =
      scaledMonomial O P (fun i => c i * ∏ j, P (M i j) (c' j)) (M * M') 1 t := by
  funext i
  have hin (j : Fin m) : scaledMonomial O P c' M' 1 t j = c' j * ∏ l', P (M' j l') (t l') :=
    scaledMonomial_one c' M' t j
  have hpos (j : Fin m) : IsPositiveRV O (∏ l', P (M' j l') (t l')) :=
    isPositiveRV_finsetProd _ fun l' => isPositiveRV_power powers _ (ht l')
  rw [scaledMonomial_one, scaledMonomial_one]
  have hstep (j : Fin m) : P (M i j) (scaledMonomial O P c' M' 1 t j) =
      P (M i j) (c' j) * ∏ l', P (M i j * M' j l') (t l') := by
    rw [hin, power_mul_of_pos powers _ (hc' j) (hpos j),
      power_prod_of_pos powers _ _ fun l' => isPositiveRV_power powers _ (ht l')]
    congr 1
    exact Finset.prod_congr rfl fun l' _ => power_power_of_pos powers _ _ (ht l')
  rw [Finset.prod_congr rfl fun j _ => hstep j, Finset.prod_mul_distrib]
  refine Eq.trans ?_ (mul_assoc (c i) (∏ j, P (M i j) (c' j))
    (∏ j, P ((M * M') i j) (t j))).symm
  congr 2
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l' _ => ?_
  rw [Matrix.mul_apply, power_sum_of_pos powers _ _ (ht l')]

end IntegrationTCVF.Section3
