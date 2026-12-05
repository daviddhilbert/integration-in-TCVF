module

public import TCVFSection5.JvarStrict
public import TCVFSection5.JvarDefs
public import TCVFSection5.EulerJvar
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TCVFSection5.RVProducts
import all Section4.SignedValueGeneration
import all Section4.ValuePullback

/-!
# Two-sided annular blowup ideals

The exchange rule gives right multiplication closure for the homogeneous generators of `J_var`
and `(P_Γ)`. The class `P_γ` depends only on the unsigned value of its aperture point.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set
open GeneralizedEuler.Section4.Polyhedral IntegrationTCVF.Section2 IntegrationTCVF.Section3

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {P : F → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out
local notation "𝒞" => muRVdb M₀ S

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (neg : rv O (-1) ∈ S.carrier .rv)

private def exchangePoint (s : ℤˣ) : (𝒞).Obj 0 :=
  ⟨rvSignPoint neg s, ⟨0, fun _ j => j.elim0⟩⟩

private theorem exchangePoint_one : (𝒞).rcls (exchangePoint neg 1) = 1 := by
  apply GradedScissors.rcls_eq_one
  exact ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr
    ⟨mem_univ _, fun _ _ => funext fun i => i.elim0⟩, fun _ => rvSign_one⟩

private theorem rcls_eq_of_relabel_iso {k l : ℕ} (e : k = l) (U : (𝒞).Obj k) (V : (𝒞).Obj l)
    (h : V.1.Isomorphic (U.1.relabel (finCongr e))) : (𝒞).rcls V = (𝒞).rcls U := by
  subst l
  exact GradedScissors.rcls_eq_of_iso (C := 𝒞) h

include laws sat in
private theorem rcls_exchange_right {k l : ℕ} (U : (𝒞).Obj k) (V : (𝒞).Obj l) :
    (𝒞).rcls U * (𝒞).rcls V =
      ((𝒞).rcls V * (𝒞).rcls U) * (𝒞).rcls (exchangePoint neg ((-1) ^ (k * l))) := by
  let products := muRVdbPlusProducts laws sat
  let N := exchangePoint neg ((-1) ^ (k * l))
  let W := products.prod (products.prod V U) N
  let e : l + k + 0 = k + l := by omega
  have hs : rvSign (O := O) ((-1) ^ (k * l)) *
      residueRV O (((Equiv.Perm.sign (blockSwap k l)) : ℤ) : Residue O) = 1 := by
    rw [sign_blockSwap]
    exact rvSign_mul_self _
  calc
    _ = (𝒞).rcls (products.prod U V) := (GradedScissors.rcls_eq_mul (products.isProduct U V)).symm
    _ = (𝒞).rcls W := rcls_eq_of_relabel_iso e W (products.prod U V)
      (exchange_isomorphic_rv laws sat (rvSign_mem neg _) (rvSign_ne_zero _) hs U.1 V.1)
    _ = _ := by
      rw [GradedScissors.rcls_eq_mul (products.isProduct (products.prod V U) N),
        GradedScissors.rcls_eq_mul (products.isProduct V U)]

include laws sat in
private theorem rcls_exchange_left {k l : ℕ} (U : (𝒞).Obj k) (V : (𝒞).Obj l) :
    (𝒞).rcls U * (𝒞).rcls V =
      ((𝒞).rcls V * (𝒞).rcls (exchangePoint neg ((-1) ^ (k * l)))) * (𝒞).rcls U := by
  -- A degree-zero sign point exchanges with no additional sign.
  have h := rcls_exchange_right laws sat neg U (exchangePoint neg ((-1) ^ (k * l)))
  rw [Nat.mul_zero, pow_zero, exchangePoint_one, mul_one] at h
  rw [rcls_exchange_right laws sat neg U V, mul_assoc, h, ← mul_assoc]

private theorem span_isTwoSided_of_rcls {D : GradedScissors} {s : Set D.Ring}
    (right_mem : ∀ {k : ℕ} (V : D.Obj k) {x : D.Ring},
      x ∈ s → x * D.rcls V ∈ Ideal.span s) : (Ideal.span s).IsTwoSided := by
  let I : Ideal D.Ring := Ideal.span s
  have hcls {k : ℕ} (V : D.Obj k) {x : D.Ring} (hx : x ∈ I) : x * D.rcls V ∈ I := by
    have hle : I ≤ Submodule.comap (LinearMap.mulRight D.Ring (D.rcls V)) I :=
      Ideal.span_le.mpr fun _ hz => right_mem V hz
    exact hle hx
  refine ⟨fun {x} y => ?_⟩
  suffices ∀ z ∈ I, z * y ∈ I from this x
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (D.Rel ℤ)) y
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro z hz
    rw [eq_intCast (algebraMap ℤ (FreeAlgebra ℤ D.Generator)) r, map_intCast,
      (Int.cast_commute r z).eq.symm]
    exact I.mul_mem_left _ hz
  | grade1 g => exact fun z hz => hcls g.2 hz
  | mul a b ha hb =>
    intro z hz
    rw [map_mul, ← mul_assoc]
    exact hb _ (ha _ hz)
  | add a b ha hb =>
    intro z hz
    rw [map_add, mul_add]
    exact I.add_mem (ha _ hz) (hb _ hz)

include laws sat neg in
/-- The left span of the annular elementary blowup differences is closed under right multiplication. -/
theorem jvar_isTwoSided : (Jvar S).IsTwoSided := by
  unfold Jvar
  apply span_isTwoSided_of_rcls
  rintro l V x ⟨d, U, Ub, j, hj, t, ht, hUb, rfl⟩
  rw [sub_mul, rcls_exchange_left laws sat neg Ub V, rcls_exchange_left laws sat neg U V,
    ← mul_sub]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨d, U, Ub, j, hj, t, ht, hUb, rfl⟩)

variable (S) in
/-- The two-sided ideal generated by the differences `[U♭] - [U]` for annular elementary blowups. -/
@[expose]
def jvarTwoSided : TwoSidedIdeal (𝒞).Ring :=
  @Ideal.toTwoSided _ _ (Jvar S) (jvar_isTwoSided laws sat neg)

/-- The underlying left ideal of the annular elementary blowup differences. -/
@[simp]
theorem jvarTwoSided_asIdeal : (jvarTwoSided S laws sat neg).asIdeal = Jvar S := by
  unfold jvarTwoSided
  exact @Ideal.asIdeal_toTwoSided _ _ (Jvar S) (jvar_isTwoSided laws sat neg)

variable [Field F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (hV : OrderedValueData JG G.toAddSubgroup)

include laws sat neg in
/-- The left span of the constant-aperture classes is closed under right multiplication. -/
theorem pGammaIdeal_isTwoSided : (PGammaIdeal interpret defSharp hmul hV).IsTwoSided := by
  unfold PGammaIdeal
  apply span_isTwoSided_of_rcls
  rintro l V x ⟨t, ht, ht0, hG, hsmall, rfl⟩
  have hgen : PgammaMuRV interpret defSharp hmul hV ht ht0 hG hsmall ∈
      PGammaIdeal interpret defSharp hmul hV := by
    unfold PGammaIdeal
    exact Ideal.subset_span ⟨t, ht, ht0, hG, hsmall, rfl⟩
  change PgammaMuRV interpret defSharp hmul hV ht ht0 hG hsmall * (𝒞).rcls V ∈
    PGammaIdeal interpret defSharp hmul hV
  unfold PgammaMuRV at hgen ⊢
  rw [sub_mul, add_mul, rcls_exchange_left laws sat neg _ V, rcls_exchange_left laws sat neg _ V,
    rcls_exchange_left laws sat neg _ V, ← mul_add, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hgen

/-- The two-sided ideal generated by the constant-aperture classes `P_γ`. -/
@[expose]
def pGammaTwoSided : TwoSidedIdeal (𝒞).Ring :=
  @Ideal.toTwoSided _ _ (PGammaIdeal interpret defSharp hmul hV)
    (pGammaIdeal_isTwoSided laws sat neg interpret defSharp hmul hV)

/-- The underlying left ideal of the constant-aperture classes. -/
@[simp]
theorem pGammaTwoSided_asIdeal :
    (pGammaTwoSided laws sat neg interpret defSharp hmul hV).asIdeal =
      PGammaIdeal interpret defSharp hmul hV := by
  unfold pGammaTwoSided
  exact @Ideal.asIdeal_toTwoSided _ _ (PGammaIdeal interpret defSharp hmul hV)
    (pGammaIdeal_isTwoSided laws sat neg interpret defSharp hmul hV)

/-- The class `P_γ` is the same for admissible representatives of the same unsigned value. -/
theorem pgammaMuRV_congr {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) (hG : Additive.ofMul (lab t).2 ∈ G)
    (hG' : Additive.ofMul (lab t').2 ∈ G) (hsmall : (lab t).2 < 1) (hsmall' : (lab t').2 < 1)
    (h : (lab t).2 = (lab t').2) :
    PgammaMuRV interpret defSharp hmul hV ht ht0 hG hsmall =
      PgammaMuRV interpret defSharp hmul hV ht' ht0' hG' hsmall' := by
  have hann : ∀ (u u' : O.ValueGroupˣ), u = u' → ∀ (hg : Additive.ofMul u ∈ G)
      (hg' : Additive.ofMul u' ∈ G) (h1 : u < 1) (h1' : u' < 1),
      (𝒞).rcls ⟨RVObject.withUnitForm (annulusObj interpret defSharp hmul hV hg).toRVObject,
        annulusObj_isDoublyBounded interpret defSharp hmul hV hg h1⟩ =
      (𝒞).rcls ⟨RVObject.withUnitForm (annulusObj interpret defSharp hmul hV hg').toRVObject,
        annulusObj_isDoublyBounded interpret defSharp hmul hV hg' h1'⟩ := by
    intro u u' hu
    subst u'
    intros
    rfl
  have hpoint :
      (𝒞).rcls ⟨RVObject.withUnitForm (tpointObj ht ht0).toRVObject,
        tpointObj_isDoublyBounded ht ht0⟩ =
      (𝒞).rcls ⟨RVObject.withUnitForm (tpointObj ht' ht0').toRVObject,
        tpointObj_isDoublyBounded ht' ht0'⟩ := by
    have hval : unsignedValue O t = unsignedValue O t' :=
      (signedLabel_snd ht0).symm.trans ((congrArg Units.val h).trans (signedLabel_snd ht0'))
    have hJac {x y : Fin 1 → RV0 O} (hx : x 0 = t) (hy : y 0 = t') :
        absGammaJacobian O x y = 1 := by
      simp only [absGammaJacobian, Fin.prod_univ_one, hx, hy, hval,
        inv_mul_cancel₀ (unsignedValue_ne_zero O ht0')]
    obtain ⟨e, he⟩ := exists_point_equiv ht ht0 ht' ht0'
    refine GradedScissors.rcls_eq_of_iso (C := 𝒞) ⟨⟨e, he,
      ⟨{x : Fin 1 → RV0 O | x 0 = t}, isRVSet_eq_param (S := S) (0 : Fin 1) t ht, rvDimLT_point t,
        fun x hx => absurd x.property hx⟩, fun x => ?_⟩⟩
    change unsignedValue O 1 = unsignedValue O 1 * absGammaJacobian O x.val (e x).val
    rw [hJac x.property (e x).property, mul_one]
  unfold PgammaMuRV
  rw [hann _ _ h hG hG' hsmall hsmall', hpoint]

variable [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {JH : Language} [JH.Structure (Residue O)]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

variable (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (lang : ValueLanguage (J := JG) G)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (pd : PowerDerivatives O P)
  (B : Set (Residue O)) (g : F → PositiveField K →* PositiveField K)
  (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (primitives : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
  (base : ∀ t : S.carrier .rv,
    ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
    ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
  (qe : ∀ {n} (φ : SortedFormula J F (FullRVVariables S (Fin n))),
    ∃ q : SortedFormula J F (FullRVVariables S (Fin n)), q.IsQF ∧
      ∀ x, q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)
  (gsat : ∀ m (Δ : Set (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m))),
    (∀ t : Finset (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m)), (↑t : Set _) ⊆ Δ →
      ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
    ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (omin : IsOMinimal (K := Residue O) J)
  (orient : HasPeterzilStarchenkoOrientation (k := Residue O) J)

  (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)

include hv hs powers reps witness lang semi affine pd B g agrees units clamp primitives base qe
  gsat pull hres trace cells smooth separate omin orient χ ordinary unitLine in
/-- The constant-aperture ideal is strictly contained in the varying-aperture ideal when the base
contains a nonzero point of unsigned value less than one in the multiplicative order. -/
theorem remark_5_27_Jvar_gt_twoSided {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hsmall : unsignedValue O t < 1) :
    pGammaTwoSided laws sat neg interpret defSharp hmul hV < jvarTwoSided S laws sat neg := by
  apply (TwoSidedIdeal.lt_iff _ _).mpr
  have h : ((pGammaTwoSided laws sat neg interpret defSharp hmul hV).asIdeal : Set (𝒞).Ring) ⊂
      ((jvarTwoSided S laws sat neg).asIdeal : Set (𝒞).Ring) := by
    rw [pGammaTwoSided_asIdeal, jvarTwoSided_asIdeal]
    exact SetLike.coe_ssubset_coe.mpr
      (remark_5_27_Jvar_gt hv hs powers reps interpret defSharp witness lang semi affine laws sat
        pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin orient χ hV ordinary unitLine ht ht0 hsmall)
  simpa only [TwoSidedIdeal.coe_asIdeal] using h

end IntegrationTCVF.Section5
