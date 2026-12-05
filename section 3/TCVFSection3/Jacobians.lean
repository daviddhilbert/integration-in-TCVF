module

public import Section2.TorsorDerivative
public import Section2.ResidueOrder
public import Section2.ValueFiberTopology
public import Section2.DimensionWithBot
public import Section4.SignedRectangleFactors
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TCVFSection2.Unfoldings
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Constructions

/-!
# Jacobians (§2.3 of the paper, used in Definitions 3.4, 3.10 and 3.14)

The paper differentiates definable functions between sets in `RV` through their normalized
versions. For `u ∈ U ⊆ RV^n` and `f : U → V ⊆ RV^n'`, the induced function
`f* : U/u → V/f(u)` sends `x` near `1` to `f(u x)/f(u)`; near `1` the set `U/u` lies in
`(K^+)^n`, so the *normalized partial derivatives* `∂*_j f_i(u) = ∂_j f*_i(1)` are derivatives in
the residue field `K`. They form the *normalized Jacobian* `jcb_K f(u)`, and the *`RV`-Jacobian*
is `jcb_RV f(u) = (Π u)⁻¹ · Π f(u) · jcb_K f(u)`. A correspondence `F ⊆ RV^n × RV^n'` is a *local
function at* `(u, v) ∈ F` if near `(u, v)` it is the graph of a function defined on an open
neighbourhood of `u`; its Jacobians at `(u, v)` are those of that function at `u`.

For `U ⊆ RV^n × Γ^m` and `V ⊆ RV^n' × Γ^m'` the `Γ`-Jacobian of a correspondence at
`((u, α), (v, β))` is `(Π(vrv(u), α))⁻¹ Π(vrv(v), β)` in the signed value group, and the
`|Γ|`-Jacobian is its absolute value, written additively in the paper.

Lean conventions, as in the first paper's formalization:

* `RV0 O` is `RV` with zero, `residueRV` embeds the residue field `Residue O`, and `rvResidue`
  is its partial inverse (zero off the residue field).
* The signed value group `Γ` is `SignedValueGroup O = SignTypeˣ × O.ValueGroupˣ` and
  `vrv` is `signedValue`, with values in `Γ` with zero (the zero of `RV` goes to zero).
* The unsigned value group `|Γ|` is the group of units `O.ValueGroupˣ` of Mathlib's
  multiplicative `O.ValueGroup`, which adds an absorbing `0` playing the role of `∞` (the value
  of the zero of `RV`); the paper's sum `Σ |vrv(u_i)|` is a product here.
* The order of the residue field and the order topology of `RV` are those of the first paper
  (`residueLinearOrder`, `rvOrderTopology`), made scoped instances below from a `Fact` that the
  valuation ring is order-convex.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

section Instances

variable [hO : Fact (IsOrderConvex O)]

/-- The order of the residue field, from the order of `K` (first paper, `residueLinearOrder`). -/
@[instance_reducible]
scoped instance residueOrder : LinearOrder (Residue O) := residueLinearOrder O hO.out

/-- The residue field is an ordered field (first paper, `residue_isOrderedRing`). -/
scoped instance residueStrictOrderedRing : IsStrictOrderedRing (Residue O) :=
  @IsOrderedRing.toIsStrictOrderedRing (Residue O) _ _ (residue_isOrderedRing O hO.out) _ _

/-- The order topology of `RV` (first paper, `rvOrderTopology`). -/
@[instance_reducible]
scoped instance rvTopology : TopologicalSpace (RV0 O) := rvOrderTopology O hO.out

end Instances

variable (O)

/-! ### `RV`-dimension -/

section Dimension

variable [Fact (IsOrderConvex O)]

/-- A set in `RV^n` has `RV`-dimension less than `k`. The dimension is the first paper's
`projectionDimensionWithBot` in the order topology of `RV`, with `⊥` for the empty set, so
`RV`-dimension less than `0` means empty. -/
@[expose]
def RVDimLT {n : ℕ} (D : Set (Fin n → RV0 O)) (k : ℕ) : Prop :=
  projectionDimensionWithBot D < (k : WithBot ℕ)

theorem rvDimLT_empty {n : ℕ} (k : ℕ) : RVDimLT O (∅ : Set (Fin n → RV0 O)) k := by
  simp [RVDimLT, projectionDimensionWithBot]

theorem RVDimLT.mono {n : ℕ} {D D' : Set (Fin n → RV0 O)} {k : ℕ} (h : RVDimLT O D k)
    (hD : D' ⊆ D) : RVDimLT O D' k := by
  unfold RVDimLT at *
  rcases D'.eq_empty_or_nonempty with rfl | hne
  · simp [projectionDimensionWithBot]
  · rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hne]
    rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty (hne.mono hD)] at h
    exact lt_of_le_of_lt (WithBot.coe_le_coe.mpr (projectionDimension_mono hD)) h

end Dimension

/-! ### Normalized derivatives -/

/-- The normalized chart of `RV^n` at `u`: a residue tuple `x` near `1` goes to `u · x`. -/
@[expose]
def normalizedChart {n : ℕ} (u : Fin n → RV0 O) (x : Fin n → Residue O) : Fin n → RV0 O :=
  fun i => u i * residueRV O (x i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem normalizedChart_one {n : ℕ} (u : Fin n → RV0 O) : normalizedChart O u 1 = u := by
  funext i
  simp only [normalizedChart, Pi.one_apply, residueRV_one]
  exact mul_one (u i)

section Local

variable [Fact (IsOrderConvex O)]

/-- §2.3: the correspondence `C ⊆ RV^n × RV^m` is a local function at `(u, v)` with local
function `φ`: there are open `U ∋ u`, `V ∋ v` with `φ(U) ⊆ V` and `C ∩ (U × V)` the graph of
`φ` on `U`.

The predicate does not itself require `(u, v) ∈ C`. Section 2.3 uses it at pairs of the
correspondence, and so does this package: the Jacobian conditions of the morphisms are stated at
`(f(u), g(F(u)))`, which lies in `F†` by definition. At such a pair `φ(u) = v`
(`IsLocalFunctionAt.apply_eq`), and the predicate is `IsLocalFunctionAtPair`. -/
@[expose]
def IsLocalFunctionAt {n m : ℕ} (C : Set ((Fin n → RV0 O) × (Fin m → RV0 O)))
    (u : Fin n → RV0 O) (v : Fin m → RV0 O) (φ : (Fin n → RV0 O) → Fin m → RV0 O) : Prop :=
  ∃ U V : Set _, IsOpen U ∧ IsOpen V ∧ u ∈ U ∧ v ∈ V ∧ Set.MapsTo φ U V ∧
    ∀ x ∈ U, ∀ y ∈ V, (x, y) ∈ C ↔ y = φ x

/-- §2.3: locality at a pair of the correspondence: `(u, v) ∈ C` and `C` is a local function at
`(u, v)` with local function `φ`. -/
@[expose]
def IsLocalFunctionAtPair {n m : ℕ} (C : Set ((Fin n → RV0 O) × (Fin m → RV0 O)))
    (u : Fin n → RV0 O) (v : Fin m → RV0 O) (φ : (Fin n → RV0 O) → Fin m → RV0 O) : Prop :=
  (u, v) ∈ C ∧ IsLocalFunctionAt O C u v φ

/-- At a pair of the correspondence, the local function takes the value `v` at `u`. -/
theorem IsLocalFunctionAt.apply_eq {n m : ℕ} {C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))}
    {u : Fin n → RV0 O} {v : Fin m → RV0 O} {φ : (Fin n → RV0 O) → Fin m → RV0 O}
    (h : IsLocalFunctionAt O C u v φ) (hmem : (u, v) ∈ C) : φ u = v := by
  obtain ⟨U, V, -, -, hu, hv, -, hC⟩ := h
  exact ((hC u hu v hv).mp hmem).symm

theorem IsLocalFunctionAtPair.apply_eq {n m : ℕ} {C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))}
    {u : Fin n → RV0 O} {v : Fin m → RV0 O} {φ : (Fin n → RV0 O) → Fin m → RV0 O}
    (h : IsLocalFunctionAtPair O C u v φ) : φ u = v :=
  h.2.apply_eq O h.1

/-- §2.3: the normalized partial derivatives of `φ` at `u` are the entries of `D`:
`D i j = ∂_j φ*_i(1)`, where `φ*(x) = φ(u x)/φ(u)` is read in the residue field. -/
@[expose]
def HasNormalizedPartials {n m : ℕ} (φ : (Fin n → RV0 O) → Fin m → RV0 O)
    (u : Fin n → RV0 O) (D : Matrix (Fin m) (Fin n) (Residue O)) : Prop :=
  ∀ i j, HasOrderDerivativeAt
    (fun s : Residue O => rvResidue O (φ (normalizedChart O u (Function.update 1 j s)) i / φ u i))
    1 (D i j)

/-- §2.3: the normalized Jacobian `jcb_K C(u, v)` of a correspondence `C ⊆ RV^k × RV^k` is `J`:
`C` is a local function at `(u, v)` whose normalized partial derivatives at `u` exist and have
determinant `J`. -/
@[expose]
def HasNormalizedJacobian {k : ℕ} (C : Set ((Fin k → RV0 O) × (Fin k → RV0 O)))
    (u v : Fin k → RV0 O) (J : Residue O) : Prop :=
  ∃ φ D, IsLocalFunctionAt O C u v φ ∧ HasNormalizedPartials O φ u D ∧ D.det = J

end Local

/-- §2.3: the `RV`-Jacobian `jcb_RV = (Π u)⁻¹ · Π v · jcb_K` of a correspondence at `(u, v)`
whose normalized Jacobian is `J`. -/
@[expose]
def rvJacobian {k : ℕ} (u v : Fin k → RV0 O) (J : Residue O) : RV0 O :=
  (∏ i, u i)⁻¹ * (∏ i, v i) * residueRV O J

/-! ### `Γ`-Jacobians -/

/-- §2.3: the `Γ`-Jacobian `(Π vrv(u))⁻¹ Π vrv(v)` of a correspondence at `(u, v)`, in the
signed value group with zero. -/
@[expose]
def gammaJacobian (hO : IsOrderConvex O) {k : ℕ} (u v : Fin k → RV0 O) :
    WithZero (SignedValueGroup O) :=
  (∏ i, signedValue O hO (u i))⁻¹ * ∏ i, signedValue O hO (v i)

/-- §2.3: the `|Γ|`-Jacobian `-Σ |vrv(u)| + Σ |vrv(v)|` of a correspondence at `(u, v)`, written
multiplicatively in `O.ValueGroup` (the unsigned value group with `0` for `∞`). -/
@[expose]
def absGammaJacobian {k : ℕ} (u v : Fin k → RV0 O) : O.ValueGroup :=
  (∏ i, unsignedValue O (u i))⁻¹ * ∏ i, unsignedValue O (v i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unsignedValue_inv (t : RV0 O) : unsignedValue O t⁻¹ = (unsignedValue O t)⁻¹ :=
  map_inv₀ (unsignedValue O) t

theorem signedValue_inv (hO : IsOrderConvex O) (t : RV0 O) :
    signedValue O hO t⁻¹ = (signedValue O hO t)⁻¹ :=
  map_inv₀ (signedValue O hO) t

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signedToUnsignedWithZero_inv (t : WithZero (SignedValueGroup O)) :
    signedToUnsignedWithZero O t⁻¹ = (signedToUnsignedWithZero O t)⁻¹ :=
  map_inv₀ (signedToUnsignedWithZero O) t

/-- Applying `vrv` to the `RV`-Jacobian gives the `Γ`-Jacobian times the sign of `jcb_K`
(`vrv` of a nonzero residue is its sign). -/
theorem signedValue_rvJacobian (hO : IsOrderConvex O) {k : ℕ} (u v : Fin k → RV0 O)
    (J : Residue O) :
    signedValue O hO (rvJacobian O u v J) =
      gammaJacobian O hO u v * signedValue O hO (residueRV O J) := by
  simp only [rvJacobian, gammaJacobian, map_mul, signedValue_inv, map_prod]

/-! ### `VF`-Jacobians -/

section VF

/-- §2.3: the Jacobian of a map on an open subset of `VF^k` at `a` is `J`: the partial
derivatives of `g` at `a`, in the order topology of `K`, exist and have determinant `J`.

At a single point this asks only for the coordinate partial derivatives, not for total
differentiability. The volume-form conditions use it outside a set of smaller dimension, and on
that locus the essential bijections have strict partial derivatives (`VFRegularity`,
`vfRegularity`), which is the regularity of §2.3. -/
@[expose]
def HasVFJacobianAt {k : ℕ} (g : (Fin k → K) → Fin k → K) (a : Fin k → K) (J : K) : Prop :=
  ∃ D : Matrix (Fin k) (Fin k) K, (∀ i j, HasOrderDerivativeAt
    (fun r : K => g (Function.update a j r) i) (a j) (D i j)) ∧ D.det = J

end VF

/-! ### Coordinate permutations -/

section Derivatives

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem hasOrderDerivativeAt_id (x : R) : HasOrderDerivativeAt (fun s : R => s) x 1 := by
  rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
  intro ε hε
  refine ⟨1, one_pos, fun h hh _ => ?_⟩
  rw [show (x + h - x) / h - 1 = 0 by field_simp; ring, abs_zero]
  exact hε

theorem hasOrderDerivativeAt_const (c x : R) : HasOrderDerivativeAt (fun _ : R => c) x 0 := by
  rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
  intro ε hε
  refine ⟨1, one_pos, fun h _ _ => ?_⟩
  simpa using hε

end Derivatives

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Cancellation in `RV₀` (stated for its own division). -/
theorem rv_mul_div_cancel_left {u : RV0 O} (hu : u ≠ 0) (r : RV0 O) : u * r / u = r := by
  have h1 : u * r / u = u * r * u⁻¹ := div_eq_mul_inv (u * r) u
  have h2 : u * r = r * u := mul_comm u r
  have h3 : r * u * u⁻¹ = r := mul_inv_cancel_right₀ hu r
  rw [h1, h2, h3]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Dividing `u · x` by `u` recovers the residue `x`. -/
theorem rvResidue_mul_residueRV_div {u : RV0 O} (hu : u ≠ 0) (r : Residue O) :
    rvResidue O (u * residueRV O r / u) = r := by
  rw [rv_mul_div_cancel_left O hu, rvResidue_residueRV]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The product of the coordinates does not change under a permutation of the coordinates. -/
theorem prod_comp_perm {n : ℕ} (u : Fin n → RV0 O) (σ : Equiv.Perm (Fin n)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i :=
  Equiv.prod_comp σ u

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The `RV`-Jacobian of a coordinate permutation is its normalized Jacobian. -/
theorem rvJacobian_perm {n : ℕ} {u : Fin n → RV0 O} (hu : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin n)) (J : Residue O) : rvJacobian O u (u ∘ σ) J = residueRV O J := by
  have hp : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  rw [rvJacobian, prod_comp_perm]
  exact (congrArg (· * residueRV O J) (inv_mul_cancel₀ hp)).trans (one_mul _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Only the zero of `RV` has unsigned value `∞`. -/
theorem unsignedValue_ne_zero {t : RV0 O} (ht : t ≠ 0) : unsignedValue O t ≠ 0 := by
  obtain ⟨x, rfl⟩ := rv_surjective O t
  rw [unsignedValue_rv]
  exact (map_ne_zero O.valuation).mpr fun hx => ht (by rw [hx, map_zero])

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The `|Γ|`-Jacobian of a coordinate permutation is `1` (`0` in the additive notation). -/
theorem absGammaJacobian_perm {n : ℕ} {u : Fin n → RV0 O} (hu : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin n)) : absGammaJacobian O u (u ∘ σ) = 1 := by
  have hp : ∏ i, unsignedValue O (u i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (hu i)
  rw [absGammaJacobian, show ∏ i, unsignedValue O ((u ∘ σ) i) = ∏ i, unsignedValue O (u i) from
    Equiv.prod_comp σ (fun i => unsignedValue O (u i))]
  exact inv_mul_cancel₀ hp

section Permutation

variable [Fact (IsOrderConvex O)]

/-- The normalized partial derivatives of a coordinate permutation `y ↦ y ∘ σ` form its
permutation matrix. -/
theorem hasNormalizedPartials_perm {n : ℕ} {u : Fin n → RV0 O} (hu : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin n)) :
    HasNormalizedPartials O (fun y => y ∘ σ) u (σ.permMatrix (Residue O)) := by
  intro i j
  have heq : (fun s : Residue O =>
      rvResidue O ((fun y => y ∘ σ) (normalizedChart O u (Function.update 1 j s)) i /
        (fun y => y ∘ σ) u i)) = fun s => Function.update (1 : Fin n → Residue O) j s (σ i) := by
    funext s
    exact rvResidue_mul_residueRV_div O (hu (σ i)) _
  rw [heq]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases h : σ i = j
  · subst h
    simpa using hasOrderDerivativeAt_id (1 : Residue O)
  · simpa [Function.update_of_ne h, h] using hasOrderDerivativeAt_const (1 : Residue O) 1

end Permutation

/-! ### Signs -/

/-- The element `±1` of the signed value group given by a unit of `ℤ`. -/
@[expose]
def signElement : ℤˣ →* SignedValueGroup O where
  toFun s := (if s = 1 then 1 else -1, 1)
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signElement_mul_self (s : ℤˣ) : signElement O s * signElement O s = 1 := by
  rw [← map_mul, Int.units_mul_self, map_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signElement_snd (s : ℤˣ) : (signElement O s).2 = 1 := rfl

/-- `vrv` of the residue `±1` is the element `±1` of the signed value group. -/
theorem signedValue_residueRV_units (hO : IsOrderConvex O) (s : ℤˣ) :
    signedValue O hO (residueRV O ((s : ℤ) : Residue O)) = (signElement O s : WithZero _) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, residueRV_one, map_one, map_one]
    exact WithZero.coe_one.symm
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [residueRV_neg_one, signedValue_rv_of_ne_zero O hO (by norm_num)]
    simp only [signElement, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    ext <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The residues `±1` have unsigned value `1` (`0` in the additive notation). -/
theorem unsignedValue_residueRV_units (s : ℤˣ) :
    unsignedValue O (residueRV O ((s : ℤ) : Residue O)) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [residueRV_neg_one, unsignedValue_rv]
    simp

end IntegrationTCVF.Section3
