module

public import TCVFSection3.VFSemirings
import all Section2.SignedValue

/-!
# The exchange rule in `K₊ μVF[*]` and `K₊ μΓVF[*]`

The paragraph after Definition 3.14: exchanging the factors of a product of objects of degrees `k`
and `l` permutes the `VF`-coordinates by the block exchange, whose Jacobian is its sign
`(-1)^{kl}` (`sign_blockSwap`), so `A × B` is isomorphic to `(B × A) × [(-1)^{kl}]`, the point of
degree `0` with the volume form `(-1)^{kl}` (`MuVFObject.exchange_isomorphic`); hence
`[A][B] = [-1]^{kl}[B][A]` in `K₊ μVF[*]` (`exchange_vf`), where `[-1]` is the class of the point
`minusOnePointVF` with the volume form `-1`, and `[-1]^2 = 1` (`cls_minusOnePointVF_sq`). The
classes of points of degree `0` are central (`cls_pointVF_mul_comm`). The same holds in the ring
`K μVF[*]` (`exchange_vf_ring`).

For `μΓVF` the volume form of `[-1]` is `vrv(-1)`, and the sign is read through the signed
valuation (`MuGammaVFObject.exchange_isomorphic`, `exchange_gammaVF`, `exchange_gammaVF_ring`,
`cls_minusOnePointGammaVF_sq`).

These hold under the inputs of Remark 3.5 and the hypothesis `neg` that `rv(-1)` lies in the
base, which makes the point `[-1]` definable.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open VFReindex

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-! ### Classes of products, relabellings and points in `K₊ μVF[*]` -/

/-- The class of the product of two objects is the product of their classes. -/
theorem cls_prod_vf (I : MuVFInputs S) {k l : ℕ} (U : MuVFObject M₀ S k)
    (V : MuVFObject M₀ S l) : (muVF S).cls (U.prod V) = (muVF S).cls U * (muVF S).cls V :=
  GradedScissors.cls_eq_mul (C := muVF S) ⟨MuVFObject.Hom.refl I _⟩

/-- Moving the `VF`-coordinates by a cast between equal degrees does not change the class. -/
theorem cls_relabel_cast_vf (I : MuVFInputs S) {m n : ℕ} (h : m = n) (U : MuVFObject M₀ S m) :
    (muVF S).cls (U.relabel (finCongr h)) = (muVF S).cls U := by
  subst h
  exact GradedScissors.cls_eq_of_iso (C := muVF S) (MuVFObject.relabel_cast_isomorphic I U)

/-- A point with the volume form `1` is the unit. -/
theorem cls_pointVF_eq_one {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (h1 : t = 1) :
    (muVF S).cls (MuVFObject.point t ht ht0) = 1 :=
  GradedScissors.cls_eq_one (C := muVF S) (MuVFObject.point_isUnit ht ht0 h1)

/-- Points with the same volume form have the same class. -/
theorem cls_pointVF_congr {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) (h : t = t') :
    (muVF S).cls (MuVFObject.point t ht ht0) = (muVF S).cls (MuVFObject.point t' ht' ht0') := by
  subst h
  rfl

/-- The product of two points is the point with the product of the volume forms. -/
theorem cls_pointVF_mul (I : MuVFInputs S) {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) :
    (muVF S).cls (MuVFObject.point t ht ht0) * (muVF S).cls (MuVFObject.point t' ht' ht0') =
      (muVF S).cls (MuVFObject.point (t * t') (mul_mem_base ht ht') (mul_ne_zero ht0 ht0')) := by
  rw [← cls_prod_vf I]
  exact GradedScissors.cls_eq_of_iso (C := muVF S) (MuVFObject.isomorphic_of_reindex I _ _ 1
    (Equiv.refl _) (fun _ => ⟨fun _ => mem_univ _, fun _ => ⟨mem_univ _, mem_univ _⟩⟩)
    (fun _ => rv_form_aux rfl rv_sign_one))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The coordinates of the factor `X` of `E × X` and `X × E` for a point `E` of degree `0`. -/
private theorem point_comm_coords {k r : ℕ}
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin (0 + r)))) :
    mixedRight (fun s => x s ∘ relabelVars (finCongr (Nat.zero_add k)) s) =
      mixedLeft (reindexPoint (1 : Equiv.Perm (Fin (k + 0)))
        (finCongr (by omega) : Fin (r + 0) ≃ Fin (0 + r)) x) := by
  funext s i
  cases s <;> simp only [mixedLeft, mixedRight, leftVars, rightVars, reindexPoint, reindexVars,
    relabelVars, Function.comp_apply] <;> congr 1 <;> ext <;> simp

/-- The classes of points of degree `0` commute with every class. -/
theorem cls_pointVF_mul_comm (I : MuVFInputs S) {t : RV0 O} (ht : t ∈ S.carrier .rv)
    (ht0 : t ≠ 0) {k : ℕ} (X : MuVFObject M₀ S k) :
    (muVF S).cls (MuVFObject.point t ht ht0) * (muVF S).cls X =
      (muVF S).cls X * (muVF S).cls (MuVFObject.point t ht ht0) := by
  rw [← cls_prod_vf I, ← cls_prod_vf I,
    ← cls_relabel_cast_vf I (Nat.zero_add k) ((MuVFObject.point t ht ht0).prod X)]
  refine GradedScissors.cls_eq_of_iso (C := muVF S) (MuVFObject.isomorphic_of_reindex I _ _ 1
    (finCongr (by omega) : Fin (X.rvArity + 0) ≃ Fin (0 + X.rvArity)) (fun x => ?_) (fun x => ?_))
  · have h := point_comm_coords (O := O) x
    exact ⟨fun hx => ⟨h ▸ hx.2, mem_univ _⟩, fun hx => ⟨mem_univ _, h.symm ▸ hx.1⟩⟩
  · exact rv_form_aux ((mul_comm (G := RV0 O) _ _).trans
      (congrArg (· * t) (congrArg X.form (Subtype.ext (point_comm_coords x.1))))) rv_sign_one

/-! ### The point `[-1]` of `K₊ μVF[*]` -/

/-- The point of degree `0` with the volume form `rv(±1)`. -/
abbrev signPointVF (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) : MuVFObject M₀ S 0 :=
  MuVFObject.point (rv O ((s : ℤ) : K)) (signRep_mem neg s) (signRep_ne_zero s)

/-- The point `[-1]` of degree `0` with the volume form `rv(-1)`. -/
abbrev minusOnePointVF (neg : rv O (-1) ∈ S.carrier .rv) : MuVFObject M₀ S 0 :=
  signPointVF neg (-1)

theorem cls_signPointVF_one (neg : rv O (-1) ∈ S.carrier .rv) :
    (muVF S).cls (signPointVF neg 1) = 1 :=
  cls_pointVF_eq_one _ _ (by simp)

theorem cls_signPointVF_mul (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv) (s s' : ℤˣ) :
    (muVF S).cls (signPointVF neg s) * (muVF S).cls (signPointVF neg s') =
      (muVF S).cls (signPointVF neg (s * s')) := by
  rw [cls_pointVF_mul I]
  exact cls_pointVF_congr _ _ _ _ (by rw [← map_mul, ← Int.cast_mul, ← Units.val_mul])

/-- `[-1]^n` is the point with the volume form `rv((-1)^n)`. -/
theorem cls_minusOnePointVF_pow (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv) (n : ℕ) :
    (muVF S).cls (minusOnePointVF neg) ^ n = (muVF S).cls (signPointVF neg ((-1) ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cls_signPointVF_one]
  | succ n ih => rw [pow_succ, ih, cls_signPointVF_mul I, pow_succ]

/-- `[-1]^2 = 1` in `K₊ μVF[*]`. -/
theorem cls_minusOnePointVF_sq (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv) :
    (muVF S).cls (minusOnePointVF neg) ^ 2 = 1 := by
  rw [cls_minusOnePointVF_pow I, show ((-1 : ℤˣ) ^ 2) = 1 by decide, cls_signPointVF_one]

/-! ### The exchange rule in `K₊ μVF[*]` -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The coordinates of the two factors of `A × B` and of `(B × A) × E`, for the exchange. -/
private theorem exchange_coords {k l r s : ℕ}
    (x : SortedAssignment (CanonicalSort O) (MixedVariables (k + l) (Fin (r + s)))) :
    let y := fun t => reindexPoint (blockSwap k l)
      ((finCongr (Nat.add_zero (s + r))).trans finAddFlip) x t ∘
        relabelVars (finCongr (by omega : l + k + 0 = k + l)) t
    mixedLeft (mixedLeft y) = mixedRight x ∧ mixedRight (mixedLeft y) = mixedLeft x := by
  refine ⟨?_, ?_⟩ <;> funext t i <;> cases t
  · change x .vf (blockSwap k l (finCongr _ (Fin.castAdd 0 (Fin.castAdd k i)))) =
      x .vf (Fin.natAdd k i)
    rw [show finCongr (by omega : l + k + 0 = k + l) (Fin.castAdd 0 (Fin.castAdd k i)) =
      (finCongr (Nat.add_comm k l)).symm (Fin.castAdd k i) from Fin.ext rfl, blockSwap_castAdd]
  · change x .rv (finAddFlip (finCongr (Nat.add_zero _) (Fin.castAdd 0 (Fin.castAdd r i)))) =
      x .rv (Fin.natAdd r i)
    rw [show finCongr (Nat.add_zero _) (Fin.castAdd 0 (Fin.castAdd r i)) = Fin.castAdd r i
      from Fin.ext rfl, finAddFlip_apply_castAdd]
  · change x .vf (blockSwap k l (finCongr _ (Fin.castAdd 0 (Fin.natAdd l i)))) =
      x .vf (Fin.castAdd l i)
    rw [show finCongr (by omega : l + k + 0 = k + l) (Fin.castAdd 0 (Fin.natAdd l i)) =
      (finCongr (Nat.add_comm k l)).symm (Fin.natAdd l i) from Fin.ext rfl, blockSwap_natAdd]
  · change x .rv (finAddFlip (finCongr (Nat.add_zero _) (Fin.castAdd 0 (Fin.natAdd s i)))) =
      x .rv (Fin.castAdd s i)
    rw [show finCongr (Nat.add_zero _) (Fin.castAdd 0 (Fin.natAdd s i)) = Fin.natAdd s i
      from Fin.ext rfl, finAddFlip_apply_natAdd]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The identity of volume forms of the exchange. -/
private theorem rv_exchange_aux {u v u' v' d c : RV0 O} (hu : u' = u) (hv : v' = v) (hd : d = c)
    (hc : c * c = 1) : u * v = v' * u' * d * c := by
  subst hu hv hd
  rw [mul_assoc (G := RV0 O) _ d, hc, mul_one (M := RV0 O), mul_comm (G := RV0 O)]

/-- **The exchange of the factors**: `A × B` is isomorphic to `(B × A) × E`, for the point `E`
with the volume form `rv(sgn)` of the block exchange, the degrees identified. -/
theorem MuVFObject.exchange_isomorphic (I : MuVFInputs S) {t : RV0 O} (ht : t ∈ S.carrier .rv)
    (ht0 : t ≠ 0) {k l : ℕ} (hts : t = rv O ((Equiv.Perm.sign (blockSwap k l) : ℤ) : K))
    (A : MuVFObject M₀ S k) (B : MuVFObject M₀ S l) :
    (A.prod B).Isomorphic (((B.prod A).prod (MuVFObject.point t ht ht0)).relabel
      (finCongr (by omega : l + k + 0 = k + l))) := by
  refine MuVFObject.isomorphic_of_reindex I _ _ (blockSwap k l)
    ((finCongr (Nat.add_zero _)).trans finAddFlip) (fun x => ?_) (fun x => ?_)
  · obtain ⟨hL, hR⟩ := exchange_coords (O := O) x
    exact ⟨fun h => ⟨⟨hL ▸ h.2, hR ▸ h.1⟩, mem_univ _⟩, fun h => ⟨hR.symm ▸ h.1.2, hL.symm ▸ h.1.1⟩⟩
  · obtain ⟨hL, hR⟩ := exchange_coords (O := O) x.1
    refine rv_exchange_aux (congrArg A.form (Subtype.ext hR)) (congrArg B.form (Subtype.ext hL))
      hts ?_
    rw [← map_mul (rv O), ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp

/-- **The exchange rule** (the paragraph after Definition 3.14), in `K₊ μVF[*]`:
`[A][B] = [-1]^{kl}[B][A]` for objects `A`, `B` of degrees `k`, `l`. -/
theorem exchange_vf (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ}
    (A : MuVFObject M₀ S k) (B : MuVFObject M₀ S l) :
    (muVF S).cls A * (muVF S).cls B =
      (muVF S).cls (minusOnePointVF neg) ^ (k * l) * ((muVF S).cls B * (muVF S).cls A) := by
  have hts : rv O ((((-1) ^ (k * l) : ℤˣ) : ℤ) : K) =
      rv O ((Equiv.Perm.sign (blockSwap k l) : ℤ) : K) := by
    rw [sign_blockSwap]
  rw [← cls_prod_vf I A B, GradedScissors.cls_eq_of_iso (C := muVF S)
    (MuVFObject.exchange_isomorphic I (signRep_mem neg _) (signRep_ne_zero _) hts A B),
    cls_relabel_cast_vf I, cls_prod_vf I, cls_minusOnePointVF_pow I neg, ← cls_prod_vf I B A,
    cls_pointVF_mul_comm I]

/-- **The exchange rule** in the ring `K μVF[*]`. -/
theorem exchange_vf_ring (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ}
    (A : MuVFObject M₀ S k) (B : MuVFObject M₀ S l) :
    (muVF S).rcls A * (muVF S).rcls B =
      (muVF S).rcls (minusOnePointVF neg) ^ (k * l) * ((muVF S).rcls B * (muVF S).rcls A) := by
  have h := congrArg (muVF S).toRing (exchange_vf I neg A B)
  simp only [map_mul, map_pow] at h
  rwa [GradedScissors.toRing_cls (C := muVF S) (U := A),
    GradedScissors.toRing_cls (C := muVF S) (U := B),
    GradedScissors.toRing_cls (C := muVF S) (U := minusOnePointVF neg)] at h

/-! ### Classes of products, relabellings and points in `K₊ μΓVF[*]` -/

/-- The class of the product of two objects is the product of their classes. -/
theorem cls_prod_gammaVF (I : MuVFInputs S) {k l : ℕ} (U : MuGammaVFObject M₀ S k)
    (V : MuGammaVFObject M₀ S l) :
    (muGammaVF S).cls (U.prod V) = (muGammaVF S).cls U * (muGammaVF S).cls V :=
  GradedScissors.cls_eq_mul (C := muGammaVF S) ⟨MuGammaVFObject.Hom.refl I _⟩

/-- Moving the `VF`-coordinates by a cast between equal degrees does not change the class. -/
theorem cls_relabel_cast_gammaVF (I : MuVFInputs S) {m n : ℕ} (h : m = n)
    (U : MuGammaVFObject M₀ S m) :
    (muGammaVF S).cls (U.relabel (finCongr h)) = (muGammaVF S).cls U := by
  subst h
  exact GradedScissors.cls_eq_of_iso (C := muGammaVF S)
    (MuGammaVFObject.relabel_cast_isomorphic I U)

/-- A point with the volume form `vrv(t) = 1` is the unit. -/
theorem cls_pointGammaVF_eq_one {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (h1 : signedLabel O hO.out t = 1) : (muGammaVF S).cls (MuGammaVFObject.point t ht ht0) = 1 :=
  GradedScissors.cls_eq_one (C := muGammaVF S) (MuGammaVFObject.point_isUnit ht ht0 h1)

/-- Points with the same volume form have the same class. -/
theorem cls_pointGammaVF_congr {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0)
    (h : signedLabel O hO.out t = signedLabel O hO.out t') :
    (muGammaVF S).cls (MuGammaVFObject.point t ht ht0) =
      (muGammaVF S).cls (MuGammaVFObject.point t' ht' ht0') :=
  GradedScissors.cls_eq_of_iso (C := muGammaVF S) (MuGammaVFObject.isomorphic_of_degree_zero _ _
    (Equiv.refl _) (definable_toPoint mixedSet_univ_definable _) fun _ => h)

/-- The product of two points is the point with the product of the volume forms. -/
theorem cls_pointGammaVF_mul (I : MuVFInputs S) {t t' : RV0 O} (ht : t ∈ S.carrier .rv)
    (ht0 : t ≠ 0) (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) :
    (muGammaVF S).cls (MuGammaVFObject.point t ht ht0) *
        (muGammaVF S).cls (MuGammaVFObject.point t' ht' ht0') =
      (muGammaVF S).cls
        (MuGammaVFObject.point (t * t') (mul_mem_base ht ht') (mul_ne_zero ht0 ht0')) := by
  rw [← cls_prod_gammaVF I]
  exact GradedScissors.cls_eq_of_iso (C := muGammaVF S) (MuGammaVFObject.isomorphic_of_reindex I
    _ _ 1 (Equiv.refl _) (fun _ => ⟨fun _ => mem_univ _, fun _ => ⟨mem_univ _, mem_univ _⟩⟩)
    (fun _ => gamma_form_aux (signedLabel_mul O hO.out ht0 ht0').symm signedValuation_sign_one))

/-- The classes of points of degree `0` commute with every class. -/
theorem cls_pointGammaVF_mul_comm (I : MuVFInputs S) {t : RV0 O} (ht : t ∈ S.carrier .rv)
    (ht0 : t ≠ 0) {k : ℕ} (X : MuGammaVFObject M₀ S k) :
    (muGammaVF S).cls (MuGammaVFObject.point t ht ht0) * (muGammaVF S).cls X =
      (muGammaVF S).cls X * (muGammaVF S).cls (MuGammaVFObject.point t ht ht0) := by
  rw [← cls_prod_gammaVF I, ← cls_prod_gammaVF I,
    ← cls_relabel_cast_gammaVF I (Nat.zero_add k) ((MuGammaVFObject.point t ht ht0).prod X)]
  refine GradedScissors.cls_eq_of_iso (C := muGammaVF S) (MuGammaVFObject.isomorphic_of_reindex I
    _ _ 1 (finCongr (by omega) : Fin (X.rvArity + 0) ≃ Fin (0 + X.rvArity)) (fun x => ?_)
    (fun x => ?_))
  · have h := point_comm_coords (O := O) x
    exact ⟨fun hx => ⟨h ▸ hx.2, mem_univ _⟩, fun hx => ⟨mem_univ _, h.symm ▸ hx.1⟩⟩
  · exact gamma_form_aux ((mul_comm _ _).trans (congrArg (· * signedLabel O hO.out t)
      (congrArg X.form (Subtype.ext (point_comm_coords x.1))))) signedValuation_sign_one

/-! ### The point `[-1]` of `K₊ μΓVF[*]` -/

/-- The point of degree `0` with the volume form `vrv(±1)`. -/
abbrev signPointGammaVF (neg : rv O (-1) ∈ S.carrier .rv) (s : ℤˣ) : MuGammaVFObject M₀ S 0 :=
  MuGammaVFObject.point (rv O ((s : ℤ) : K)) (signRep_mem neg s) (signRep_ne_zero s)

/-- The point `[-1]` of degree `0` with the volume form `vrv(-1)`. -/
abbrev minusOnePointGammaVF (neg : rv O (-1) ∈ S.carrier .rv) : MuGammaVFObject M₀ S 0 :=
  signPointGammaVF neg (-1)

theorem cls_signPointGammaVF_one (neg : rv O (-1) ∈ S.carrier .rv) :
    (muGammaVF S).cls (signPointGammaVF neg 1) = 1 :=
  cls_pointGammaVF_eq_one _ _ (by rw [signedLabel_signRep, map_one])

theorem cls_signPointGammaVF_mul (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv)
    (s s' : ℤˣ) :
    (muGammaVF S).cls (signPointGammaVF neg s) * (muGammaVF S).cls (signPointGammaVF neg s') =
      (muGammaVF S).cls (signPointGammaVF neg (s * s')) := by
  rw [cls_pointGammaVF_mul I]
  apply cls_pointGammaVF_congr
  rw [signedLabel_mul O hO.out (signRep_ne_zero s) (signRep_ne_zero s'), signedLabel_signRep,
    signedLabel_signRep, signedLabel_signRep, map_mul]

/-- `[-1]^n` is the point with the volume form `vrv((-1)^n)`. -/
theorem cls_minusOnePointGammaVF_pow (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv)
    (n : ℕ) :
    (muGammaVF S).cls (minusOnePointGammaVF neg) ^ n =
      (muGammaVF S).cls (signPointGammaVF neg ((-1) ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cls_signPointGammaVF_one]
  | succ n ih => rw [pow_succ, ih, cls_signPointGammaVF_mul I, pow_succ]

/-- `[-1]^2 = 1` in `K₊ μΓVF[*]`. -/
theorem cls_minusOnePointGammaVF_sq (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv) :
    (muGammaVF S).cls (minusOnePointGammaVF neg) ^ 2 = 1 := by
  rw [cls_minusOnePointGammaVF_pow I, show ((-1 : ℤˣ) ^ 2) = 1 by decide,
    cls_signPointGammaVF_one]

/-! ### The exchange rule in `K₊ μΓVF[*]` -/

/-- The signed valuation of a sign is the corresponding element `±1` of the signed value group. -/
theorem signedValuation_signRep (s : ℤˣ) :
    signedValuation O hO.out ((s : ℤ) : K) = (signElement O s : WithZero (SignedValueGroup O)) := by
  change signedValue O hO.out (rv O ((s : ℤ) : K)) = _
  rw [← signedLabel_coe O hO.out (signRep_ne_zero s), signedLabel_signRep]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The identity of `Γ`-volume forms of the exchange. -/
private theorem gamma_exchange_aux {u v u' v' d c : SignedValueGroup O} (hu : u' = u)
    (hv : v' = v) (hd : d = c) (hc : c * c = 1) :
    ((u * v : SignedValueGroup O) : WithZero (SignedValueGroup O)) =
      ((v' * u' * d : SignedValueGroup O) : WithZero (SignedValueGroup O)) * c := by
  subst hu hv hd
  rw [← WithZero.coe_mul, mul_assoc _ d, hc, mul_one, mul_comm]

/-- **The exchange of the factors** in `μΓVF`: `A × B` is isomorphic to `(B × A) × E`, for the
point `E` with the volume form `vv(sgn)` of the block exchange, the degrees identified. -/
theorem MuGammaVFObject.exchange_isomorphic (I : MuVFInputs S) {t : RV0 O}
    (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) {k l : ℕ}
    (hts : signedLabel O hO.out t = signElement O (Equiv.Perm.sign (blockSwap k l)))
    (A : MuGammaVFObject M₀ S k) (B : MuGammaVFObject M₀ S l) :
    (A.prod B).Isomorphic (((B.prod A).prod (MuGammaVFObject.point t ht ht0)).relabel
      (finCongr (by omega : l + k + 0 = k + l))) := by
  refine MuGammaVFObject.isomorphic_of_reindex I _ _ (blockSwap k l)
    ((finCongr (Nat.add_zero _)).trans finAddFlip) (fun x => ?_) (fun x => ?_)
  · obtain ⟨hL, hR⟩ := exchange_coords (O := O) x
    exact ⟨fun h => ⟨⟨hL ▸ h.2, hR ▸ h.1⟩, mem_univ _⟩, fun h => ⟨hR.symm ▸ h.1.2, hL.symm ▸ h.1.1⟩⟩
  · obtain ⟨hL, hR⟩ := exchange_coords (O := O) x.1
    rw [signedValuation_signRep]
    exact gamma_exchange_aux (congrArg A.form (Subtype.ext hR)) (congrArg B.form (Subtype.ext hL))
      hts (signElement_mul_self O _)

/-- **The exchange rule** (the paragraph after Definition 3.14), in `K₊ μΓVF[*]`:
`[A][B] = [-1]^{kl}[B][A]` for objects `A`, `B` of degrees `k`, `l`. -/
theorem exchange_gammaVF (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ}
    (A : MuGammaVFObject M₀ S k) (B : MuGammaVFObject M₀ S l) :
    (muGammaVF S).cls A * (muGammaVF S).cls B =
      (muGammaVF S).cls (minusOnePointGammaVF neg) ^ (k * l) *
        ((muGammaVF S).cls B * (muGammaVF S).cls A) := by
  have hts : signedLabel O hO.out (rv O ((((-1) ^ (k * l) : ℤˣ) : ℤ) : K)) =
      signElement O (Equiv.Perm.sign (blockSwap k l)) := by
    rw [signedLabel_signRep, sign_blockSwap]
  rw [← cls_prod_gammaVF I A B, GradedScissors.cls_eq_of_iso (C := muGammaVF S)
    (MuGammaVFObject.exchange_isomorphic I (signRep_mem neg _) (signRep_ne_zero _) hts A B),
    cls_relabel_cast_gammaVF I, cls_prod_gammaVF I, cls_minusOnePointGammaVF_pow I neg,
    ← cls_prod_gammaVF I B A, cls_pointGammaVF_mul_comm I]

/-- **The exchange rule** in the ring `K μΓVF[*]`. -/
theorem exchange_gammaVF_ring (I : MuVFInputs S) (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ}
    (A : MuGammaVFObject M₀ S k) (B : MuGammaVFObject M₀ S l) :
    (muGammaVF S).rcls A * (muGammaVF S).rcls B =
      (muGammaVF S).rcls (minusOnePointGammaVF neg) ^ (k * l) *
        ((muGammaVF S).rcls B * (muGammaVF S).rcls A) := by
  have h := congrArg (muGammaVF S).toRing (exchange_gammaVF I neg A B)
  simp only [map_mul, map_pow] at h
  rwa [GradedScissors.toRing_cls (C := muGammaVF S) (U := A),
    GradedScissors.toRing_cls (C := muGammaVF S) (U := B),
    GradedScissors.toRing_cls (C := muGammaVF S) (U := minusOnePointGammaVF neg)] at h

end IntegrationTCVF.Section3
