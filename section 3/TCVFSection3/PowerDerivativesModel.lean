module

public import TCVFSection3.MonomialSigns
public import TCVFSection3.CanonicalDefinability
public import TCVFSection3.ResidueReflections
public import TCVFSection3.ResidueCurves
public import TCVFSection3.ResidueRays
public import Section4.ResidueEulerMeasure
public import TCVFSection3.FiberedPieces
import all Section3.TorsorRegularity
import all Section4.ResidueEulerMeasure

/-!
# Miller's theorem on the derivatives of the residue powers, from the model

The hypothesis `PowerDerivatives O P` (module `MonomialJacobians`) is proved here
(`powerDerivativesOfModel`): the residue power `x ↦ x^e` is a definable endomorphism of the
positive residues for the multiplication; it is differentiable at some positive point by generic
smoothness, hence at `1` by the homomorphism law; its derivative at `1` is additive in `e` by the
product rule and multiplicative by the chain rule, so `e ↦ (x^e)'(1)` is a ring homomorphism
from the field of exponents to the residue field (`powerExponentHom`); it is strictly monotone
because positive powers are increasing (`hmono`, the literature input `PaperLiterature.hmono`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open FirstOrder FirstOrder.Language Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Definability of the residue powers -/

section Definability

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

/-- The graph of a power function is a definable relation. -/
theorem isRVSet_power {I : Type} (e : E) (i l : I) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S {x : I → RV0 O | x l = P e (x i)} := by
  have h := SortedDefinableOver.coordinate_eq_term
    (M := canonicalStructure (L := J) O hO.out P) (A := S.carrier)
    (Var := RVVariables I) .rv l (rvPowerTerm e (rvVar (S := S) i))
  unfold isRVSet
  convert h using 1
  ext a
  change a .rv l = P e (a .rv i) ↔ _
  rw [Set.mem_ofPred_eq, realize_rvPowerTerm]
  rfl

end Definability

/-! ### The residue powers -/

section Laws

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

include hv hs powers

theorem residuePower_pos (e : F) {r : Residue O} (hr : 0 < r) : 0 < residuePower O P e r := by
  have h := isPositiveRV_power powers e (isPositiveRV_residueRV_iff.mpr hr)
  rw [power_residueRV hv hs powers hr] at h
  exact isPositiveRV_residueRV_iff.mp h

/-- `x ↦ x^e` is a multiplicative homomorphism of the positive residues. -/
theorem residuePower_mul (e : F) {a b : Residue O} (ha : 0 < a) (hb : 0 < b) :
    residuePower O P e (a * b) = residuePower O P e a * residuePower O P e b := by
  apply residueRV_injective O
  rw [← power_residueRV hv hs powers (mul_pos ha hb), residueRV_mul, residueRV_mul,
    power_mul_of_pos powers e (isPositiveRV_residueRV_iff.mpr ha)
      (isPositiveRV_residueRV_iff.mpr hb),
    power_residueRV hv hs powers ha, power_residueRV hv hs powers hb]

theorem residuePower_add (e e' : F) {a : Residue O} (ha : 0 < a) :
    residuePower O P (e + e') a = residuePower O P e a * residuePower O P e' a := by
  apply residueRV_injective O
  rw [← power_residueRV hv hs powers ha, residueRV_mul,
    power_add_of_pos powers e e' (isPositiveRV_residueRV_iff.mpr ha),
    power_residueRV hv hs powers ha, power_residueRV hv hs powers ha]

theorem residuePower_mul_exp (e e' : F) {a : Residue O} (ha : 0 < a) :
    residuePower O P (e * e') a = residuePower O P e (residuePower O P e' a) := by
  apply residueRV_injective O
  rw [← power_residueRV hv hs powers ha,
    ← power_power_of_pos powers e e' (isPositiveRV_residueRV_iff.mpr ha),
    power_residueRV hv hs powers ha,
    power_residueRV hv hs powers (residuePower_pos hv hs powers e' ha)]

theorem residuePower_one {a : Residue O} (ha : 0 < a) : residuePower O P 1 a = a := by
  apply residueRV_injective O
  rw [← power_residueRV hv hs powers ha,
    power_one_of_pos P powers (isPositiveRV_residueRV_iff.mpr ha)]

theorem residuePower_zero {a : Residue O} (ha : 0 < a) : residuePower O P 0 a = 1 := by
  apply residueRV_injective O
  rw [← power_residueRV hv hs powers ha,
    power_zero_of_pos P powers (isPositiveRV_residueRV_iff.mpr ha), residueRV_one]

theorem residuePower_at_one (e : F) : residuePower O P e 1 = 1 := by
  apply residueRV_injective O
  rw [← power_residueRV hv hs powers one_pos, residueRV_one, power_one_eq powers]

end Laws

/-! ### Definability and differentiability of the residue powers -/

section Smooth

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))

variable (O) in
/-- The residue power `x ↦ x^e` on the positive residues, extended by `0`. -/
@[expose]
def posResiduePower (P : F → RV0 O → RV0 O) (e : F) (x : Residue O) : Residue O :=
  if 0 < x then residuePower O P e x else 0

include hv hs powers hres trace in
/-- The residue power is definable in the residue field, over the residues of `S`. -/
theorem definableFun_posResiduePower (e : F) :
    (residueRV O ⁻¹' S.carrier .rv).DefinableFun J
      (fun x : Fin 1 → Residue O => posResiduePower O P e (x 0)) := by
  obtain ⟨T, hT, Fm, qe, only, terms⟩ := hres
  have hgraph := trace _ (isRVSet_power (S := S) (I := Option (Fin 1)) e (some 0) none)
  have hpos : (residueRV O ⁻¹' S.carrier .rv).Definable J
      {w : Option (Fin 1) → Residue O | 0 < w (some 0)} :=
    definable_lt_of_fun Fm terms (fieldDefinableFun_zero Fm terms) (Set.DefinableFun.proj J)
  have hzero : (residueRV O ⁻¹' S.carrier .rv).Definable J
      {w : Option (Fin 1) → Residue O | w none = 0} := by
    have h1 := definable_le_of_fun Fm terms (A := residueRV O ⁻¹' S.carrier .rv)
      (Set.DefinableFun.proj J (α := Option (Fin 1)) (i := none))
      (fieldDefinableFun_zero Fm terms)
    have h2 := definable_le_of_fun Fm terms (A := residueRV O ⁻¹' S.carrier .rv)
      (fieldDefinableFun_zero Fm terms)
      (Set.DefinableFun.proj J (α := Option (Fin 1)) (i := none))
    convert h1.inter h2 using 1
    ext w
    simp only [mem_setOf_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  unfold Set.DefinableFun
  convert (hpos.inter hgraph).union (hpos.compl.inter hzero) using 1
  ext w
  simp only [Function.tupleGraph, posResiduePower, Function.comp_apply, mem_setOf_eq,
    mem_union, mem_inter_iff, mem_compl_iff, residueTrace]
  by_cases hw : 0 < w (some 0)
  · simp only [hw, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    rw [power_residueRV hv hs powers hw]
    exact ⟨fun h => by rw [h], fun h => (residueRV_injective O h).symm⟩
  · simp only [hw, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
    exact eq_comm

include hv hs powers hres trace in
/-- Generic smoothness at one positive point and the homomorphism law give a derivative at `1`. -/
theorem exists_hasOrderDerivativeAt_residuePower_one
    (smooth : HasOMinimalGenericSmoothness J (Residue O)) (e : F) :
    ∃ d, HasOrderDerivativeAt (residuePower O P e) 1 d := by
  have hdef := (definableFun_posResiduePower hv hs powers hres trace (S := S) e).mono
    (subset_univ _)
  obtain ⟨V, -, -, hVint, ⟨Jt⟩⟩ :=
    smooth 1 (fun y (_ : Fin 1) => posResiduePower O P e (y 0)) (fun _ => hdef)
  have hex : ∃ y ∈ V, 0 < y 0 := by
    by_contra hno
    push Not at hno
    have hW : IsOpen {y : Fin 1 → Residue O | 0 < y 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have hsub : {y : Fin 1 → Residue O | 0 < y 0} ⊆ interior Vᶜ :=
      interior_maximal (fun y hy hyV => (hno y hyV).not_gt hy) hW
    rw [hVint] at hsub
    exact hsub (show (fun _ => (1 : Residue O)) ∈ {y : Fin 1 → Residue O | 0 < y 0} from one_pos)
  obtain ⟨y, hyV, hy⟩ := hex
  have h := Jt.derivative [] (by simp) y hyV 0 0
  rw [Jt.base] at h
  simp only [Function.update_self] at h
  set a := y 0
  set d := Jt.entry [0] y 0
  have h1 : HasOrderDerivativeAt (residuePower O P e) a d := by
    refine hasOrderDerivativeAt_congr_nhds h ?_
    filter_upwards [lt_mem_nhds hy] with t ht
    simp only [posResiduePower, ht, ↓reduceIte]
  have hpa := residuePower_pos hv hs powers e hy
  have h1' := IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr h1
  have hlin : IntegrationTCVF.Section2.HasOrderDerivAt (fun t : Residue O => a * t) (a * 1) 1 :=
    hasOrderDerivAt_const_mul a (hasOrderDerivAt_id' 1)
  have hcomp := hasOrderDerivAt_comp_order hlin (by rw [mul_one]; exact h1')
  have hscaled := hasOrderDerivAt_const_mul (residuePower O P e a)⁻¹ hcomp
  refine ⟨_, hasOrderDerivativeAt_one_congr_pos (fun t ht => ?_)
    (IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mp hscaled)⟩
  simp only [Function.comp_apply]
  rw [residuePower_mul hv hs powers e hy ht]
  field_simp [hpa.ne']

end Smooth

/-! ### Monotonicity -/

section Monotone

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A function increasing to the right of `x` has a nonnegative derivative there. -/
theorem nonneg_of_hasOrderDerivativeAt_of_le {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : R → R} {x d : R} (hf : HasOrderDerivativeAt f x d)
    (hle : ∀ h, 0 < h → h < 1 → f x ≤ f (x + h)) : 0 ≤ d := by
  by_contra hd
  push Not at hd
  rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff] at hf
  obtain ⟨δ, hδ, H⟩ := hf (-d) (by linarith)
  set h := min (δ / 2) (1 / 2) with hh
  have h0 : 0 < h := lt_min (by linarith) (by norm_num)
  have hδ' : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 : h < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hq : 0 ≤ (f (x + h) - f x) / h := div_nonneg (sub_nonneg.mpr (hle h h0 h1)) h0.le
  have := H h h0.ne' (by rwa [abs_of_pos h0])
  rw [abs_lt] at this
  linarith [this.2]

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (hmono : ∀ e, 0 < e → StrictMono (g e))

local instance pdRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

include hv hs powers agrees hmono in
/-- For a positive exponent the residue power is increasing on the positive residues. -/
theorem residuePower_le_of_le {e : F} (he : 0 < e) {a b : Residue O} (ha : 0 < a)
    (hab : a ≤ b) : residuePower O P e a ≤ residuePower O P e b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hb : 0 < b := ha.trans hlt
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective b
  have hx : (0 : K) < x := by
    have := ((residue_lt_residue_iff O hO.out (x := 0) (y := x)).mp (by simpa using ha)).1
    exact_mod_cast this
  have hxy : (x : K) < y := by
    have := ((residue_lt_residue_iff O hO.out).mp hlt).1
    exact_mod_cast this
  have hy : (0 : K) < y := hx.trans hxy
  have hg := hmono e he (show (⟨x, hx⟩ : PositiveField K) < ⟨y, hy⟩ from hxy)
  have ex : P e (residueRV O (IsLocalRing.residue O x)) = rv O (g e ⟨x, hx⟩ : K) := by
    rw [residueRV_residue_of_ne_zero O x ha.ne']
    exact agrees e ⟨x, hx⟩
  have ey : P e (residueRV O (IsLocalRing.residue O y)) = rv O (g e ⟨y, hy⟩ : K) := by
    rw [residueRV_residue_of_ne_zero O y hb.ne']
    exact agrees e ⟨y, hy⟩
  have hrv : rv O (g e ⟨x, hx⟩ : K) ≤ rv O (g e ⟨y, hy⟩ : K) := by
    by_cases heq : rv O (g e ⟨x, hx⟩ : K) = rv O (g e ⟨y, hy⟩ : K)
    · exact heq.le
    · exact ((rv_lt_rv_iff O hO.out).mpr ⟨hg, heq⟩).le
  rw [power_residueRV hv hs powers ha] at ex
  rw [power_residueRV hv hs powers hb] at ey
  rw [← ex, ← ey] at hrv
  exact (residueRV_strictMono O hO.out).le_iff_le.mp hrv

end Monotone

/-! ### Miller's theorem -/

section Construction

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (hmono : ∀ e, 0 < e → StrictMono (g e))

/-- The derivative at `1` of the residue power `x ↦ x^e`. -/
@[expose]
def powerExponent (e : F) : Residue O :=
  (exists_hasOrderDerivativeAt_residuePower_one hv hs powers hres trace smooth e).choose

theorem hasOrderDerivativeAt_powerExponent (e : F) :
    HasOrderDerivativeAt (residuePower O P e) 1 (powerExponent hv hs powers hres trace smooth e) :=
  (exists_hasOrderDerivativeAt_residuePower_one hv hs powers hres trace smooth e).choose_spec

/-- The derivative at `1` of the residue powers is a ring homomorphism. -/
@[expose]
def powerExponentHom : F →+* Residue O where
  toFun := powerExponent hv hs powers hres trace smooth
  map_one' := by
    refine (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth 1).unique ?_
    exact hasOrderDerivativeAt_one_congr_pos (fun t ht => residuePower_one hv hs powers ht)
      (hasOrderDerivativeAt_id 1)
  map_zero' := by
    refine (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth 0).unique ?_
    exact hasOrderDerivativeAt_one_congr_pos (fun t ht => residuePower_zero hv hs powers ht)
      (hasOrderDerivativeAt_const 1 1)
  map_add' e e' := by
    refine (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth (e + e')).unique ?_
    have h := hasOrderDerivAt_mul
      (IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr
        (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth e))
      (IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr
        (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth e'))
    rw [residuePower_at_one hv hs powers, residuePower_at_one hv hs powers, mul_one,
      one_mul] at h
    exact hasOrderDerivativeAt_one_congr_pos (fun t ht => residuePower_add hv hs powers e e' ht)
      (IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mp h)
  map_mul' e e' := by
    refine (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth (e * e')).unique ?_
    have h := hasOrderDerivAt_comp_order
      (IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr
        (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth e'))
      (by
        rw [residuePower_at_one hv hs powers]
        exact IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr
          (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth e))
    exact hasOrderDerivativeAt_one_congr_pos
      (fun t ht => residuePower_mul_exp hv hs powers e e' ht)
      (IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mp h)

include agrees hmono in
theorem powerExponentHom_strictMono :
    StrictMono (powerExponentHom hv hs powers hres trace smooth) := by
  intro a b hab
  set ι := powerExponentHom hv hs powers hres trace smooth
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hnn : 0 ≤ ι (b - a) :=
    nonneg_of_hasOrderDerivativeAt_of_le
      (hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth (b - a))
      (fun h h0 _ => residuePower_le_of_le hv hs powers g agrees hmono hpos one_pos
        (by linarith))
  have hne : ι (b - a) ≠ 0 := (map_ne_zero ι).mpr hpos.ne'
  have := lt_of_le_of_ne hnn hne.symm
  rw [map_sub] at this
  exact sub_pos.mp this

/-- **Miller's theorem in the residue field, from the model**: the input `PowerDerivatives`. -/
@[expose]
def powerDerivativesOfModel : PowerDerivatives O P where
  embed := powerExponentHom hv hs powers hres trace smooth
  strictMono := powerExponentHom_strictMono hv hs powers hres trace smooth g agrees hmono
  deriv := hasOrderDerivativeAt_powerExponent hv hs powers hres trace smooth

end Construction

end IntegrationTCVF.Section3
