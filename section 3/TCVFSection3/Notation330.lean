module

public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.Proposition331
public import TCVFSection3.RVDiscs
import all Section4.ValuePullback
import all Section4.Objects

/-!
# Notation 3.30 in `K RV^db[*]` and `K μRV^db[*]`, in degree one

For a point `t = t_γ` of `RV` over the base with `|vrv(t)| < 1` (the paper's `|γ| > 0`, in Lean's
orientation), `P_γ = [RV°° ∖ RV°°_{|γ|}] + [{t_γ}] - [1]`, a combination of degree-one classes.
The set of the annulus object is `RV°° ∖ RV°°_{|γ|}`, with `RV°°_δ = rv(𝔐_δ ∖ 0)` defined for every
extended radius `δ` (`RVooRadius`, module `RVDiscs`; `annulusObj_carrier_eq_diff`). `P_γ` lies:

* in the ring `K RV^db[*]` (`PgammaRV`); there `[{t}] = [1]` for every nonzero point `t` over the
  base, since `x ↦ x / t` is a definable bijection (`rvdb_point_eq_one`), so `P_γ` is the class
  of the annulus (`PgammaRV_eq_annulus`);
* in the ring `K μRV^db[*]`, with the constant `RV`-volume form `1` (`PgammaMuRV`); composing the
  volume forms with `vrv` sends it to `P_γ` in `K μΓRV^db[*]` (`muRVdbToGamma_PgammaMuRV`).

For every nonzero point `t` over the base, the degree-one classes `[{t}]` and `[1]` agree, in
`K μRV^db[*]` and in `K μΓRV^db[*]`, exactly when the unsigned value `|vrv(t)|` is the identity
`1` of `O.ValueGroupˣ`, the paper's `|γ| = 0` (`muRV_point_eq_one_iff`, `tpoint_eq_one_iff`).
If `|γ| ≠ 0` the classes differ, by `tpoint_ne_one` (through `K μRV^db[*] → K μΓRV^db[*]`). If
`|γ| = 0` the map `x ↦ x / t` is an isomorphism: a point of `RV` has `RV`-dimension `0`, as the
order of `RV` is dense (`rvDimLT_singleton`), so the Jacobian identity is required nowhere, and
the identity of total weights holds. The criterion depends only on the unsigned value, so it
covers the points of signed value `1` and `-1` alike. On the domain `|γ| > 0` of `P_γ` the case
`|γ| = 0` does not occur.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set Polynomial
open GeneralizedEuler.Section4.Polyhedral

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### A point of `RV` has `RV`-dimension `0` -/

/-- **A point of `RV^(n+1)` has `RV`-dimension less than `n + 1`**: the order of `RV` is dense. -/
theorem rvDimLT_singleton {n : ℕ} (x : Fin (n + 1) → RV0 O) : RVDimLT O {x} (n + 1) := by
  refine rvDimLT_of_interior_eq_empty (Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
  let := rvLinearOrder O hO.out
  have := rv_denselyOrdered (O := O) hO.out
  obtain ⟨a, b, hab, hbox⟩ := (mem_interior_iff_box _ _).mp hy
  obtain ⟨z, hz1, hz2⟩ := exists_between (hab 0).2
  have hy' : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  have hz : Function.update y 0 z = x := hbox _ fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Function.update_self]
      exact ⟨(hab 0).1.trans hz1, hz2⟩
    · rw [Function.update_of_ne hi]
      exact hab i
  have h0 := congrFun (hz.trans hy'.symm) 0
  rw [Function.update_self] at h0
  exact (ne_of_gt hz1) h0

/-! ### Scalings -/

section Scaling

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- Two nonzero points over the base are definably equivalent, by `x ↦ (t' / t) x`. -/
theorem exists_point_equiv {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) :
    ∃ e : {x : Fin 1 → RV0 O | x 0 = t} ≃ {x : Fin 1 → RV0 O | x 0 = t'},
      SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort O) fun x => ((e x).val : Fin 1 → RV0 O)) := by
  have hc0 : t' * t⁻¹ ≠ 0 := mul_ne_zero ht0' (inv_ne_zero (G₀ := RV0 O) ht0)
  have hct (u : RV0 O) (hu : u = t) : t' * t⁻¹ * u = t' := by
    rw [hu, mul_assoc (G := RV0 O), inv_mul_cancel₀ (G₀ := RV0 O) ht0, mul_one]
  refine rvDefinablyEquivalent_of_scale (isRVSet_eq_param (S := S) (0 : Fin 1) t ht) (fun _ => t' * t⁻¹)
    (fun _ => hc0) (isRVSet_mapGraph_mul (fun _ => mul_mem_base ht' (rv_inv_mem_base ht))
      (fun _ => hc0)) fun x => ?_
  change x 0 = t ↔ t' * t⁻¹ * x 0 = t'
  constructor
  · exact hct (x 0)
  · intro hx
    calc x 0 = (t' * t⁻¹)⁻¹ * (t' * t⁻¹ * x 0) :=
          (inv_mul_cancel_left₀ (G₀ := RV0 O) hc0 _).symm
      _ = (t' * t⁻¹)⁻¹ * (t' * t⁻¹ * t) := by rw [hx, hct t rfl]
      _ = t := inv_mul_cancel_left₀ (G₀ := RV0 O) hc0 _

end Scaling

/-! ### Notation 3.30 -/

section Notation330



variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS JH : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] [JH.Structure (Residue O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (lang : ValueLanguage (J := JG) G)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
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
  (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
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
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (omin : IsOMinimal (K := Residue O) J)
  (constRank : HasConstantRankFibers J (Residue O))

  (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG G.toAddSubgroup)
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)


local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

/-! #### In `K RV^db[*]` -/

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- **The annulus of Notation 3.30 is `RV°° ∖ RV°°_{|γ|}`**: the set of `annulusObj` for `u = |γ|`
is the difference of `RV°° = RV°°_1` and `RV°°_u = rv(𝔐_u ∖ 0)`, in Lean's orientation. -/
theorem annulusObj_carrier_eq_diff {u : O.ValueGroupˣ} (hg : Additive.ofMul u ∈ G) :
    (annulusObj interpret defSharp hmul hV hg).carrier = RVoo O \ RVooRadius O (u : O.ValueGroup) := by
  rw [annulusObj_carrier, RVoo_diff_RVooRadius]


omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- **`[{t}] = [1]`** for the degree-one classes in `K RV^db[*]`, for every nonzero point `t` over
the base. -/
theorem rvdb_point_eq_one {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (rvdb M₀ S).rcls ⟨(tpointObj ht ht0).toRVObject, tpointObj_isDoublyBounded ht ht0⟩ =
      (rvdb M₀ S).rcls ⟨(oneObj (S := S)).toRVObject, oneObj_isDoublyBounded⟩ := by
  obtain ⟨e, he⟩ := exists_point_equiv ht ht0 (one_mem_base (S := S)) rv_one_ne_zero
  exact GradedScissors.rcls_eq_of_iso (C := rvdb M₀ S) (show RVDefinablyEquivalent _ _ _ _ from ⟨e, he⟩)

/-- **Notation 3.30: `P_γ = [RV°° ∖ RV°°_{|γ|}] + [{t_γ}] - [1]`**, a degree-one element of the
ring `K RV^db[*]`; the set of the annulus object is `RVoo O \ RVooRadius O |γ|`
(`annulusObj_carrier_eq_diff`). -/
@[expose]
def PgammaRV {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hG : Additive.ofMul (lab t).2 ∈ G) (hsmall : (lab t).2 < 1) : (rvdb M₀ S).Ring :=
  (rvdb M₀ S).rcls ⟨(annulusObj interpret defSharp hmul hV hG).toRVObject,
      annulusObj_isDoublyBounded interpret defSharp hmul hV hG hsmall⟩ +
    (rvdb M₀ S).rcls ⟨(tpointObj ht ht0).toRVObject, tpointObj_isDoublyBounded ht ht0⟩ -
    (rvdb M₀ S).rcls ⟨(oneObj (S := S)).toRVObject, oneObj_isDoublyBounded⟩

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- In `K RV^db[*]`, `P_γ` is the class of the annulus `RV°° ∖ RV°°_{|γ|}`. -/
theorem PgammaRV_eq_annulus {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hG : Additive.ofMul (lab t).2 ∈ G) (hsmall : (lab t).2 < 1) :
    PgammaRV interpret defSharp hmul hV ht ht0 hG hsmall =
      (rvdb M₀ S).rcls ⟨(annulusObj interpret defSharp hmul hV hG).toRVObject,
        annulusObj_isDoublyBounded interpret defSharp hmul hV hG hsmall⟩ := by
  rw [PgammaRV, rvdb_point_eq_one ht ht0, add_sub_cancel_right]

/-! #### In `K μRV^db[*]` -/

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- The class of an object of `μΓRV^db` with the volume form `1` is the image of its class with the
`RV`-volume form `1`. -/
theorem rcls_withUnitForm_toGamma {k : ℕ} (U : MuGammaRVObject M₀ S k) (hU : U.IsDoublyBounded)
    (h : ∀ x, U.form x = 1) :
    muRVdbToGamma S ((muRVdb M₀ S).rcls ⟨RVObject.withUnitForm U.toRVObject, hU⟩) =
      (muGammaRVdb M₀ S).rcls ⟨U, hU⟩ := by
  rw [muRVdbToGamma_rcls]
  exact congrArg (muGammaRVdb M₀ S).rcls (Subtype.ext (withUnitForm_toGamma U h))

/-- **Notation 3.30: `P_γ`**, a degree-one element of the ring `K μRV^db[*]`, with the constant
`RV`-volume form `1`. -/
@[expose]
def PgammaMuRV {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hG : Additive.ofMul (lab t).2 ∈ G) (hsmall : (lab t).2 < 1) : (muRVdb M₀ S).Ring :=
  (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (annulusObj interpret defSharp hmul hV hG).toRVObject,
      annulusObj_isDoublyBounded interpret defSharp hmul hV hG hsmall⟩ +
    (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (tpointObj ht ht0).toRVObject,
      tpointObj_isDoublyBounded ht ht0⟩ -
    (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (oneObj (S := S)).toRVObject, oneObj_isDoublyBounded⟩

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- **`K μRV^db[*] → K μΓRV^db[*]` sends `P_γ` to `P_γ`.** -/
theorem muRVdbToGamma_PgammaMuRV {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hG : Additive.ofMul (lab t).2 ∈ G) (hsmall : (lab t).2 < 1) :
    muRVdbToGamma S (PgammaMuRV interpret defSharp hmul hV ht ht0 hG hsmall) =
      Pgamma interpret defSharp hmul hV ht ht0 hG hsmall := by
  rw [PgammaMuRV, map_sub, map_add, rcls_withUnitForm_toGamma _ _
      (annulusObj_form interpret defSharp hmul hV hG),
    rcls_withUnitForm_toGamma _ _ fun _ => rfl, rcls_withUnitForm_toGamma _ _ fun _ => rfl]
  rfl

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank χ hV
      ordinary unitLine in
/-- **`[{t_γ}] ≠ [1]` in `K μRV^db[*]` when `|γ| ≠ 0`** (classes of degree one): their images in
`K μΓRV^db[*]` differ (`tpoint_ne_one`). -/
theorem muRV_point_ne_one {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (h1 : (lab t).2 ≠ 1) :
    (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (tpointObj ht ht0).toRVObject,
      tpointObj_isDoublyBounded ht ht0⟩ ≠
      (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (oneObj (S := S)).toRVObject, oneObj_isDoublyBounded⟩ := by
  intro h
  have h' := congrArg (muRVdbToGamma S) h
  rw [rcls_withUnitForm_toGamma _ _ fun _ => rfl, rcls_withUnitForm_toGamma _ _ fun _ => rfl] at h'
  exact tpoint_ne_one hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g
    agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul
    omin constRank χ hV ordinary unitLine ht ht0 h1 h'

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- `|vrv(t)| = 1` makes `x ↦ x / t` preserve the total weight of the volume form `1`. -/
theorem absGammaJacobian_point {t : RV0 O} (ht0 : t ≠ 0) (h1 : (lab t).2 = 1) {x y : Fin 1 → RV0 O}
    (hx : x 0 = t) (hy : y 0 = 1) : absGammaJacobian O x y = 1 := by
  have hut : unsignedValue O t = 1 := by rw [← signedLabel_snd ht0, h1, Units.val_one]
  simp only [absGammaJacobian, Fin.prod_univ_one, hx, hy, hut, map_one, inv_one, mul_one]

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- The set of the point `{t}` has `RV`-dimension `0`. -/
theorem rvDimLT_point (t : RV0 O) : RVDimLT O {x : Fin 1 → RV0 O | x 0 = t} 1 :=
  RVDimLT.mono O (rvDimLT_singleton (O := O) (fun _ => t)) fun y hy =>
    _root_.funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hy

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- **`[{t}] = [1]` in `K μRV^db[*]` when `|γ| = 0`** (classes of degree one): `x ↦ x / t` is an
isomorphism, since a point has `RV`-dimension `0` and the total weights agree. -/
theorem muRV_point_eq_one {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (h1 : (lab t).2 = 1) :
    (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (tpointObj ht ht0).toRVObject,
      tpointObj_isDoublyBounded ht ht0⟩ =
      (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (oneObj (S := S)).toRVObject, oneObj_isDoublyBounded⟩ := by
  obtain ⟨e, he⟩ := exists_point_equiv ht ht0 (one_mem_base (S := S)) rv_one_ne_zero
  refine GradedScissors.rcls_eq_of_iso (C := muRVdb M₀ S) ⟨⟨e, he,
    ⟨{x : Fin 1 → RV0 O | x 0 = t}, isRVSet_eq_param (S := S) (0 : Fin 1) t ht, rvDimLT_point t,
      fun x hx => absurd x.property hx⟩, fun x => ?_⟩⟩
  change unsignedValue O 1 = unsignedValue O 1 * absGammaJacobian O x.val (e x).val
  rw [absGammaJacobian_point ht0 h1 x.property (e x).property, mul_one]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank χ hV
      ordinary unitLine in
/-- **Notation 3.30: for the degree-one classes in `K μRV^db[*]`, `[{t_γ}] = [1]` exactly when
`|γ| = 0`.** -/
theorem muRV_point_eq_one_iff {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (tpointObj ht ht0).toRVObject,
      tpointObj_isDoublyBounded ht ht0⟩ =
      (muRVdb M₀ S).rcls ⟨RVObject.withUnitForm (oneObj (S := S)).toRVObject, oneObj_isDoublyBounded⟩ ↔
      (lab t).2 = 1 :=
  ⟨fun h => by_contra fun h1 => muRV_point_ne_one hv hs powers reps interpret defSharp witness lang
      semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace
      cells smooth T separate hmul omin constRank χ hV ordinary unitLine ht ht0 h1 h,
    muRV_point_eq_one ht ht0⟩

/-! #### In `K μΓRV^db[*]` -/

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- **`[{t}] = [1]` in `K μΓRV^db[*]` when `|γ| = 0`** (classes of degree one), for `t` of either
sign. -/
theorem tpoint_eq_one {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (h1 : (lab t).2 = 1) :
    (muGammaRVdb M₀ S).rcls ⟨tpointObj ht ht0, tpointObj_isDoublyBounded ht ht0⟩ =
      (muGammaRVdb M₀ S).rcls ⟨oneObj (S := S), oneObj_isDoublyBounded⟩ := by
  have h := congrArg (muRVdbToGamma S) (muRV_point_eq_one ht ht0 h1)
  rwa [rcls_withUnitForm_toGamma _ _ fun _ => rfl, rcls_withUnitForm_toGamma _ _ fun _ => rfl] at h

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank χ hV
      ordinary unitLine in
/-- **Notation 3.30: for the degree-one classes in `K μΓRV^db[*]`, `[{t_γ}] = [1]` exactly when
`|γ| = 0`.** -/
theorem tpoint_eq_one_iff {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (muGammaRVdb M₀ S).rcls ⟨tpointObj ht ht0, tpointObj_isDoublyBounded ht ht0⟩ =
      (muGammaRVdb M₀ S).rcls ⟨oneObj (S := S), oneObj_isDoublyBounded⟩ ↔ (lab t).2 = 1 :=
  ⟨fun h => by_contra fun h1 => tpoint_ne_one hv hs powers reps interpret defSharp witness lang
      semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace
      cells smooth T separate hmul omin constRank χ hV ordinary unitLine ht ht0 h1 h,
    tpoint_eq_one ht ht0⟩

end Notation330

end IntegrationTCVF.Section3
