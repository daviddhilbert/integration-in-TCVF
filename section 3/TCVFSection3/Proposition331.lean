module

public import TCVFSection3.DoublyBounded
public import TCVFSection3.EulerTotal
public import TCVFSection3.LambdaDoublyBounded
import all Section4.ValuePullback
import all Section4.SignedValueGeneration

/-!
# Notation 3.30 and Proposition 3.31 · The retraction `𝔼^db`

For a definable point `t = t_γ` of `RV` with `|γ| > 0` (in Lean's orientation, `|vrv(t)| < 1`),
the element
`P_γ = [RV°° ∖ RV°°_{|γ|}] + [{t_γ}] - [1]`, a degree-one element of the ring `K μΓRV^db[*]`,
with the volume form `1` (`Pgamma`). The annulus `RV°° ∖ RV°°_{|γ|}` is the lift `(D^♯, 1)` of
`D = {x ∈ Γ : |γ| ≤ |x| < 1}` with both signs (`annulusObj`, `annulusObj_carrier`; its set is
`RVoo O \ RVooRadius O |γ|` by `annulusObj_carrier_eq_diff` of module `Notation330`), and `{t}`
(`tpointObj`) is `[t] · [1]` (`cls_point_mul_oneObj`), where `[t]` is the point of degree `0` with
the volume form `vrv(t)`. Two choices of `t_γ` with the same signed value give the same `P_γ`
(`Pgamma_congr`), and `[{t_γ}] ≠ [1]` when `|γ| ≠ 0` (`tpoint_ne_one`).

Proposition 3.31 is proved through the inverse of `μΓD` on all of `K₊ μΓRV[*]`
(Proposition 3.19) followed by the Euler integral: `(φ ⊗ λ^ι) ∘ μΓD⁻¹` extends to
`K μΓRV[*] → B` (`eulerRetractionRing`), and
`𝔼^db : K μΓRV^db[*] → K μΓRV[*] → B → ℤ[X]` (`eulerRetractionDB`) composes it with the inclusion
and with `eulerPoly`, the Euler integral of the coefficients of the polynomial component, which is
how Notation 3.28 identifies the quotient by `P` with `ℤ[X]`. This direct definition does not pass
through the quotient. The version with values in `B^db / P`, for
`B^db = ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]`, is also constructed (`eulerRetractionDBQuot`): on doubly
bounded classes the polynomial component of `(φ ⊗ λ^ι) ∘ μΓD⁻¹` lies in `B^db`
(`eulerRetractionSemiring_cls_mem_db`), and the identification `B^db / P ≅ ℤ[X]`
(`dbQuotientEquiv`) carries `eulerRetractionDBQuot` to `eulerRetractionDB`
(`dbQuotientEquiv_eulerRetractionDBQuot`). Both maps keep only the polynomial component, so in
degree `0` they do not see the sign of a point.

* `(φ ⊗ λ^ι)(μΓD⁻¹(P_γ)) = (-2 o_γ - 2 p_γ + p_γ - p₀) X` (`eulerRetractionRing_Pgamma`): the
  annulus goes to `-λ(D) X = -2 (o_γ + p_γ) X` (`lamE_annulusVal`), `[t]` to `p_γ` and `[1]` to
  `p₀ X`. So `𝔼^db(P_γ) = (2 - 2 + 1 - 1) X = 0` (`prop_3_31_Pgamma`).
* `𝔼^db = φ / P` on `K₊ μΓRES[*]` (`prop_3_31_residue`).
* `𝔼^db` is graded (`prop_3_31_graded`), by the gradedness of `(φ ⊗ λ^ι) ∘ μΓD⁻¹`
  (`eulerRetractionSemiring_cls_mem`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set Polynomial
open GeneralizedEuler.Section4.Polyhedral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### The annulus `RV°° ∖ RV°°_γ` in `Γ` -/

section Annulus

variable [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (O) in
/-- The signed values of `RV°° ∖ RV°°_γ`, for `g = |γ|`: `g ≤ |x| < 1`, either sign. -/
@[expose]
def annulusSet (g : O.ValueGroupˣ) : Set (Fin 1 → SignedValueGroup O) :=
  {x | g ≤ (x 0).2 ∧ (x 0).2 < 1}

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include interpret hV in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem annulusSet_definable {g : O.ValueGroupˣ} (hg : Additive.ofMul g ∈ Gm) :
    A.Definable JS (annulusSet O g) := by
  apply (interpret _).mpr
  intro b
  have h1 := (hV.lt' le_rfl (Set.DefinableFun.proj JG) (JG.definableFun_const _ hg) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG
      {x : Fin 1 → Additive O.ValueGroupˣ | x 0 < Additive.ofMul g})
  have h2 := (hV.lt' le_rfl (Set.DefinableFun.proj JG) (JG.definableFun_const _ Gm.zero_mem) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG {x : Fin 1 → Additive O.ValueGroupˣ | x 0 < 0})
  convert h1.compl.inter h2 using 1
  ext x
  exact ⟨fun h => ⟨not_lt.mpr h.1, h.2⟩, fun h => ⟨not_lt.mp h.1, h.2⟩⟩

include interpret hV hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem annulusForm_one_definable {g : O.ValueGroupˣ} (hg : Additive.ofMul g ∈ Gm) :
    A.Definable JS {w : Fin (1 + 1) → SignedValueGroup O |
      ∃ x : annulusSet O g, x.val = Fin.init w ∧
        w (Fin.last 1) = (fun _ => (1 : SignedValueGroup O)) x} :=
  definable_constValueForm (annulusSet_definable hV interpret hg) 1 (gdef_one hmul)

/-- The value object `(D, 1)` of `μΓ[1]`, `D = {|γ| ≤ |x| < 1}` with both signs. -/
@[expose]
def annulusVal {g : O.ValueGroupˣ} (hg : Additive.ofMul g ∈ Gm) : MuValueObject (J := JS) A 1 :=
  MuValueObject.single (annulusSet O g) (annulusSet_definable hV interpret hg) (fun _ => 1)
    (annulusForm_one_definable hV interpret hmul hg)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- `λ(D, 1) = 2 · 1_{[g, 0)} = 2 (q₀ - q_g)`, in the paper's terms `2 (o_γ + p_γ)`. -/
theorem lamE_annulusVal {g : O.ValueGroupˣ} (hg : Additive.ofMul g ∈ Gm) (hg1 : g < 1) :
    (annulusVal hV interpret hmul hg).lamE hmul χ interpret hV =
      (2 : ℤ) • (EulerFn.lowRay 0 Gm.toAddSubgroup.zero_mem -
        EulerFn.lowRay (Additive.ofMul g) (show Additive.ofMul g ∈ Gm.toAddSubgroup from hg)) := by
  classical
  have hg0 : Additive.ofMul g < 0 := hg1
  ext x
  rw [EulerFn.zsmul_toFun, sub_eq_add_neg, EulerFn.add_toFun, EulerFn.neg_toFun,
    EulerFn.lowRay_toFun, EulerFn.lowRay_toFun]
  have h1 : (∑ t, signedChi χ ((annulusVal hV interpret hmul hg).levelSet t x)) =
      signedChi χ ((annulusVal hV interpret hmul hg).levelSet ⟨0, Nat.one_pos⟩ x) :=
    Fin.sum_univ_one _
  change ∑ t, signedChi χ ((annulusVal hV interpret hmul hg).levelSet t x) = _
  rw [h1]
  unfold signedChi
  have hstr (b : Fin 1 → SignTypeˣ) : stratum b ((annulusVal hV interpret hmul hg).levelSet
      ⟨0, Nat.one_pos⟩ x) =
      if Additive.ofMul g ≤ x ∧ x < 0 then {z : Fin 1 → Additive O.ValueGroupˣ | z 0 = x}
      else ∅ := by
    ext z
    change (∃ h : (fun i => ((b i, (z i).toMul) : SignedValueGroup O)) ∈ annulusSet O g,
      Additive.ofMul ((1 : SignedValueGroup O) * ∏ i, ((b i, (z i).toMul) : SignedValueGroup O)).2 =
          x) ↔ _
    simp only [Fin.prod_univ_one, one_mul]
    split_ifs with hx
    · constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        change g ≤ (z 0).toMul ∧ (z 0).toMul < 1
        rw [show z 0 = x from h]
        exact hx
    · constructor
      · rintro ⟨h1, h2⟩
        exact hx (by rw [← h2]; exact h1)
      · intro h
        exact absurd h (Set.notMem_empty _)
  simp only [hstr]
  rw [Finset.sum_const, Finset.card_univ, card_signPatterns_one]
  by_cases hx : Additive.ofMul g ≤ x ∧ x < 0
  · rw [ite_pos_eq hx, ite_pos_eq hx.2, ite_neg_eq (not_lt.mpr hx.1),
      EulerCharacteristic.chi_singleton₁]
    rfl
  · rw [ite_neg_eq hx, χ.chi_empty]
    by_cases h0 : x < 0
    · rw [ite_pos_eq h0, ite_pos_eq (lt_of_not_ge fun h => hx ⟨h, h0⟩)]
      rfl
    · rw [ite_neg_eq h0, ite_neg_eq fun h => h0 (h.trans hg0)]
      rfl

end Annulus

/-! ### Proposition 3.31 -/

section DoublyBoundedRetraction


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
/-- The base points have value coordinates in `G`. -/
local notation "baseG" => (fun t => base_valueCoordinate hv hs t (And.left (base t)))
/-- `(φ ⊗ λ^ι) ∘ μΓD⁻¹` on `K₊ μΓRV[*]`, with all its arguments. -/
local notation "𝔼₊" => eulerRetractionSemiring hv hs powers reps interpret defSharp witness lang
    semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin constRank χ hV ordinary unitLine

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `(φ ⊗ λ^ι) ∘ μΓD⁻¹` of the lift `(D^♯, σ ∘ vrv)` of a value object is `λ^ι` of its class. -/
theorem eulerRetractionSemiring_sharp {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (σ : D → SignedValueGroup O)
    (hσ : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = σ x}) :
    𝔼₊ ((muGammaRV M₀ S).cls (sharpObject defSharp hD σ hσ)) =
      lambdaIotaHom χ hV interpret defSharp witness baseG hmul
        ((muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ)) := by
  have hcls : (muGammaRV M₀ S).cls (sharpObject defSharp hD σ hσ) =
      muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        ((muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ)) := by
    rw [muGammaToRV_cls]
    exact (Fin.sum_univ_one (fun _ : Fin 1 =>
      (muGammaRV M₀ S).cls (sharpObject defSharp hD σ hσ))).symm
  rw [hcls, eulerRetractionSemiring_value]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `(φ ⊗ λ^ι) ∘ μΓD⁻¹` of the point `[t]` of degree `0` (volume form `vrv(t)`) is `λ^ι` of the
point `vrv(t)` of `μΓ[0]`, by the balance `[t] ⊗ 1 = 1 ⊗ [vrv(t)]` of the tensor product. -/
theorem eulerRetractionSemiring_point {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = lab t}) :
    𝔼₊ ((muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0)) =
      lambdaIotaHom χ hV interpret defSharp witness baseG hmul
        ((muGamma (J := JS) A F).cls (MuValueObject.point (lab t) hc)) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  rw [show (muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0) =
      GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U)
        ((muGammaRES M₀ S).cls ⟨_, MuGammaRVObject.point_isResidue t ht ht0⟩) from
      (resInclusion_cls (U := (⟨_, MuGammaRVObject.point_isResidue t ht ht0⟩ :
        (muGammaRES M₀ S).Obj 0))).symm]
  unfold eulerRetractionSemiring
  rw [RingHom.comp_apply]
  change phiLambda χ hV interpret defSharp witness baseG hmul laws sat neg hres trace cells smooth
    T separate ordinary unitLine
        ((muGammaDEquiv hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B
        g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
        hmul omin constRank).symm _) = _
  rw [muGammaDEquiv_symm_residue, tensor_balPoint interpret defSharp witness laws sat baseG neg
    hres trace cells smooth T separate hmul ht ht0 hc, phiLambda_tmul, map_one, one_mul]

/-! #### The values of `λ^ι` at points -/

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- In `B`, an element of degree `0` times `f X` is `ι(b₀) f X`. -/
theorem homogPart_zero_mul_homogElt {b : lambdaTarget χ hV} (hb : b ∈ homogPart χ hV 0)
    (f : EulerFn χ hV) :
    b * homogElt 1 one_ne_zero f = homogElt 1 one_ne_zero (iotaHom χ hV b.val.1 * f) := by
  obtain ⟨c, hc, -⟩ := hb
  have hp : iotaHom χ hV b.val.1 = b.val.2.coeff 0 := b.property
  have hc0 : c = iotaHom χ hV b.val.1 := by
    rw [hp, hc, Polynomial.coeff_monomial, ite_pos_eq rfl]
  apply Subtype.ext
  apply Prod.ext
  · change b.val.1 * 0 = 0
    exact mul_zero _
  · change b.val.2 * monomial 1 f = monomial 1 (iotaHom χ hV b.val.1 * f)
    rw [hc, monomial_mul_monomial, hc0]

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- `λ^ι` of the point `c` of `μΓ[0]` has the constant term `p_c ∈ ℤΓ`. -/
theorem lambdaIota_point_fst (c : SignedValueGroup O)
    (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = c}) :
    (lambdaIotaHom χ hV interpret defSharp witness baseG hmul
        ((muGamma (J := JS) A F).cls (MuValueObject.point c hc))).val.1 = pointVal G c := by
  classical
  unfold lambdaIotaHom
  rw [RingHom.comp_apply, lambdaInvolution_fst, lambdaHom_cls]
  change (MuValueObject.point (J := JS) (A := A) c hc).deg0 G = pointVal G c
  rw [MuValueObject.deg0_zero]
  have h1 : ∀ t : Fin (MuValueObject.point (J := JS) (A := A) c hc).tags, t = ⟨0, Nat.one_pos⟩ :=
    fun t => Fin.ext (Nat.lt_one_iff.mp (t.isLt : (t : ℕ) < 1))
  rw [Fintype.sum_eq_single ⟨0, Nat.one_pos⟩ (fun t ht => absurd (h1 t) ht),
    dite_pos_eq (show ((MuValueObject.point (J := JS) (A := A) c hc).piece
      ⟨0, Nat.one_pos⟩).Nonempty from Set.univ_nonempty)]
  rfl

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- `λ^ι[c] · f X = p_{|c|} f X` for a point `c` over the base. -/
theorem lambdaIota_point_mul (c : SignedValueGroup O)
    (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = c})
    (hcG : Additive.ofMul c.2 ∈ G) (f : EulerFn χ hV) :
    lambdaIotaHom χ hV interpret defSharp witness baseG hmul
        ((muGamma (J := JS) A F).cls (MuValueObject.point c hc)) * homogElt 1 one_ne_zero f =
      homogElt 1 one_ne_zero (EulerFn.pt (Additive.ofMul c.2)
        (show Additive.ofMul c.2 ∈ G.toAddSubgroup from hcG) * f) := by
  rw [homogPart_zero_mul_homogElt χ hV (lambdaIota_mem_homogPart (hv := hv) (hs := hs)
      (base := base) (χ := χ) (hV := hV) (interpret := interpret) (defSharp := defSharp)
      (witness := witness) (hmul := hmul) (U := MuValueObject.point c hc)),
    lambdaIota_point_fst (hv := hv) (hs := hs) (base := base), iotaHom_pointVal,
    absPoint_of_mem χ hV hcG]

include defSharp witness base in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ]
  [LinearOrder F] [IsStrictOrderedRing F] in
/-- The signed value of a point of `RV` over the base has its absolute value in `G`. -/
theorem labValue_mem_base {t : RV0 O} (hc : A.Definable JS
    {w : Fin 1 → SignedValueGroup O | w 0 = lab t}) :
    Additive.ofMul (lab t).2 ∈ G :=
  MuValueObject.form_mem_base (defSharp := defSharp) (witness := witness) (base := baseG)
    (U := MuValueObject.point (lab t) hc) ⟨0, Nat.one_pos⟩ ⟨Fin.elim0, Set.mem_univ _⟩

/-! #### The objects of Notation 3.30 -/

/-- **`RV°° ∖ RV°°_γ`** with the volume form `1`, for `u = |γ|`: the lift `(D^♯, 1)` of
`annulusVal`. Its set is `RVoo O \ RVooRadius O u`, with `RV°°_u = rv(𝔐_u ∖ 0)`
(`annulusObj_carrier_eq_diff`, module `Notation330`). -/
@[expose]
def annulusObj {u : O.ValueGroupˣ} (hg : Additive.ofMul u ∈ G) : MuGammaRVObject M₀ S 1 :=
  sharpObject defSharp (annulusSet_definable hV interpret hg) (fun _ => 1)
    (annulusForm_one_definable hV interpret hmul hg)

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- The set of `annulusObj` is `RV°° ∖ RV°°_γ = {x : u ≤ vrv(x) < 1}`. -/
theorem annulusObj_carrier {u : O.ValueGroupˣ} (hg : Additive.ofMul u ∈ G) :
    (annulusObj interpret defSharp hmul hV hg).carrier =
      {x : Fin 1 → RV0 O | x 0 ≠ 0 ∧ (u : O.ValueGroup) ≤ unsignedValue O (x 0) ∧
        unsignedValue O (x 0) < 1} := by
  refine Set.ext fun (x : Fin 1 → RV0 O) => ?_
  change ((∀ j, x j ≠ 0) ∧ (u ≤ (lab (x 0)).2 ∧ (lab (x 0)).2 < 1)) ↔
    x 0 ≠ 0 ∧ (u : O.ValueGroup) ≤ unsignedValue O (x 0) ∧ unsignedValue O (x 0) < 1
  have key (u : O.ValueGroupˣ) : ((u : O.ValueGroup) < 1 ↔ u < 1) := by
    rw [← Units.val_one, Units.val_lt_val]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0 0, ?_, ?_⟩ <;> rw [unsignedValue_of_signedLabel O hO.out _ (h0 0)]
    · exact Units.val_le_val.mpr h1
    · exact (key _).mpr h2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact h0, ?_, ?_⟩
    · rw [unsignedValue_of_signedLabel O hO.out _ h0] at h1
      exact Units.val_le_val.mp h1
    · rw [unsignedValue_of_signedLabel O hO.out _ h0] at h2
      exact (key _).mp h2

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- The volume form of `annulusObj` is `1`. -/
theorem annulusObj_form {u : O.ValueGroupˣ} (hg : Additive.ofMul u ∈ G)
    (x : (annulusObj interpret defSharp hmul hV hg).carrier) :
    (annulusObj interpret defSharp hmul hV hg).form x = 1 := by
  change sharpForm (fun _ : annulusSet O u => (1 : SignedValueGroup O)) x.val = 1
  rw [sharpForm_of_mem _ x.property.2]

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- `RV°° ∖ RV°°_γ` is doubly bounded. -/
theorem annulusObj_isDoublyBounded {u : O.ValueGroupˣ} (hg : Additive.ofMul u ∈ G)
    (hg1 : u < 1) : (annulusObj interpret defSharp hmul hV hg).IsDoublyBounded := by
  refine ⟨|Additive.ofMul u|, fun x j => ?_⟩
  let y : Fin 1 → RV0 O := x.val
  have hx : y ∈ sharp M₀ lab (annulusSet O u) := x.property
  rw [Fin.fin_one_eq_zero j]
  have h : u ≤ (lab (y 0)).2 ∧ (lab (y 0)).2 < 1 := hx.2
  change |Additive.ofMul (lab (y 0)).2| ≤ |Additive.ofMul u|
  have hg0 : Additive.ofMul u < 0 := hg1
  have hv0 : Additive.ofMul (lab (y 0)).2 < 0 := h.2
  rw [abs_of_neg hv0, abs_of_neg hg0]
  exact neg_le_neg h.1

/-- **The point `{t}`** of `μΓRV[1]` with the volume form `1`. -/
@[expose]
def tpointObj {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet {x : Fin 1 → RV0 O | x 0 = t} (isRVSet_eq_param (S := S) (0 : Fin 1) t ht)
    (fun x hx i => by rw [Fin.fin_one_eq_zero i, show x 0 = t from hx]; exact ht0) (fun _ => 1)
    (isRVSet_unitForm (isRVSet_eq_param (S := S) (0 : Fin 1) t ht))

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- `{t}` is doubly bounded. -/
theorem tpointObj_isDoublyBounded {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (tpointObj ht ht0).IsDoublyBounded := by
  refine ⟨|Additive.ofMul (lab t).2|, fun x j => ?_⟩
  let y : Fin 1 → RV0 O := x.val
  have hx : y 0 = t := x.property
  rw [Fin.fin_one_eq_zero j]
  change |Additive.ofMul (lab (y 0)).2| ≤ _
  rw [hx]

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- `[1]` is doubly bounded. -/
theorem oneObj_isDoublyBounded : (oneObj (S := S)).IsDoublyBounded :=
  tpointObj_isDoublyBounded (S := S) one_mem_base rv_one_ne_zero

include laws sat in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- **`[t] · [1] = [{t}]`**: `[t] · ({1}, 1) = ({1}, vrv(t))`, and `x ↦ t x` is an isomorphism
`({1}, vrv(t)) ≅ ({t}, 1)`. -/
theorem cls_point_mul_oneObj {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0) * (muGammaRV M₀ S).cls (oneObj (S := S)) =
      (muGammaRV M₀ S).cls (tpointObj ht ht0) := by
  rw [cls_point_mul_ofSet laws sat ht ht0 isRVSet_Oneset Oneset_ne_zero (fun _ => 1)
    (fun _ => lab t) (isRVSet_unitForm isRVSet_Oneset) (isRVSet_constForm isRVSet_Oneset ht ht0)
    (fun _ => (mul_one _).symm)]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
  refine isomorphic_of_scale laws sat _ (isRVSet_eq_param (S := S) (0 : Fin 1) t ht) _
    (fun x hx i => by rw [Fin.fin_one_eq_zero i, show x 0 = t from hx]; exact ht0)
    (fun _ => lab t)
    (MuGammaRVObject.ofSet (Oneset O) isRVSet_Oneset Oneset_ne_zero (fun _ => lab t)
      (isRVSet_constForm isRVSet_Oneset ht ht0)).form_graph
    (fun _ => 1) (tpointObj ht ht0).form_graph (fun _ => t) (fun _ => ht0)
    (isRVSet_mapGraph_mul (fun _ => ht) (fun _ => ht0)) (fun x => ?_) (fun x => ?_)
  · change x 0 = 1 ↔ t * x 0 = t
    constructor
    · intro h
      rw [h]
      exact mul_one t
    · intro h
      rw [← inv_mul_cancel_left₀ (G₀ := RV0 O) ht0 (x 0), h, inv_mul_cancel₀ (G₀ := RV0 O) ht0]
  · have hx1 : x.val 0 = 1 := x.property
    change lab t = 1 * valueJacobian O (fun i => lab (x.val i)) (fun i => lab (t * x.val i))
    have e1 : (fun i => lab (x.val i)) = fun _ : Fin 1 => (1 : SignedValueGroup O) :=
      funext fun i => by rw [Fin.fin_one_eq_zero i, hx1, signedLabel_one]
    have e2 : (fun i => lab (t * x.val i)) = fun _ : Fin 1 => lab t :=
      funext fun i => by rw [Fin.fin_one_eq_zero i, hx1]; exact congrArg _ (mul_one t)
    rw [e1, e2]
    unfold valueJacobian
    simp

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- The base is closed under the inverse of `RV`. -/
theorem rv_inv_mem_base {t : RV0 O} (ht : t ∈ S.carrier .rv) : t⁻¹ ∈ S.carrier .rv := by
  let args : SortedArgs (CanonicalSort O) [.rv] := Fin.cases t (fun i => i.elim0)
  exact S.closed .rvInv args (fun i => Fin.cases ht (fun j => j.elim0) i)

include laws sat in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- `{t} ≅ {t'}` with the volume form `1` when `vrv(t) = vrv(t')`, by `x ↦ (t'/t) x`. -/
theorem tpointObj_isomorphic {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) (h : lab t = lab t') :
    (tpointObj ht ht0).Isomorphic (tpointObj ht' ht0') := by
  have hc0 : t' * t⁻¹ ≠ 0 := mul_ne_zero ht0' (inv_ne_zero (G₀ := RV0 O) ht0)
  have hct (u : RV0 O) (hu : u = t) : t' * t⁻¹ * u = t' := by
    rw [hu, mul_assoc (G := RV0 O), inv_mul_cancel₀ (G₀ := RV0 O) ht0, mul_one]
  refine isomorphic_of_scale laws sat (isRVSet_eq_param (S := S) (0 : Fin 1) t ht)
    (isRVSet_eq_param (S := S) (0 : Fin 1) t' ht') _ _ (fun _ => 1) (tpointObj ht ht0).form_graph
    (fun _ => 1) (tpointObj ht' ht0').form_graph (fun _ => t' * t⁻¹) (fun _ => hc0)
    (isRVSet_mapGraph_mul (fun _ => mul_mem_base ht' (rv_inv_mem_base ht)) (fun _ => hc0))
    (fun x => ?_) (fun x => ?_)
  · change x 0 = t ↔ t' * t⁻¹ * x 0 = t'
    constructor
    · exact hct (x 0)
    · intro hx
      calc x 0 = (t' * t⁻¹)⁻¹ * (t' * t⁻¹ * x 0) :=
            (inv_mul_cancel_left₀ (G₀ := RV0 O) hc0 _).symm
        _ = (t' * t⁻¹)⁻¹ * (t' * t⁻¹ * t) := by rw [hx, hct t rfl]
        _ = t := inv_mul_cancel_left₀ (G₀ := RV0 O) hc0 _
  · have hx : x.val 0 = t := x.property
    change (1 : SignedValueGroup O) = 1 * valueJacobian O (fun i => lab (x.val i))
      (fun i => lab (t' * t⁻¹ * x.val i))
    have e1 : (fun i => lab (x.val i)) = fun _ : Fin 1 => lab t :=
      funext fun i => by rw [Fin.fin_one_eq_zero i, hx]
    have e2 : (fun i => lab (t' * t⁻¹ * x.val i)) = fun _ : Fin 1 => lab t' :=
      funext fun i => by rw [Fin.fin_one_eq_zero i, hct _ hx]
    rw [e1, e2, h]
    unfold valueJacobian
    simp

/-! #### `(φ ⊗ λ^ι) ∘ μΓD⁻¹` on `K μΓRV[*]` -/

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **`(φ ⊗ λ^ι) ∘ μΓD⁻¹` on the Grothendieck ring `K μΓRV[*]`.** -/
@[expose]
def eulerRetractionRing : (muGammaRV M₀ S).Ring →+* lambdaTarget χ hV :=
  GradedScissors.ringLift _ 𝔼₊

/-- `(φ ⊗ λ^ι) ∘ μΓD⁻¹` on `K μΓRV[*]`, with all its arguments. -/
local notation "𝔼ᵣ" => eulerRetractionRing hv hs powers reps interpret defSharp witness lang semi
    affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin constRank χ hV ordinary unitLine

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
theorem eulerRetractionRing_rcls {k : ℕ} (W : MuGammaRVObject M₀ S k) :
    𝔼ᵣ ((muGammaRV M₀ S).rcls W) = 𝔼₊ ((muGammaRV M₀ S).cls W) := by
  unfold eulerRetractionRing
  exact GradedScissors.ringLift_rcls (muGammaRV M₀ S) _ W

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `[K⁺] ↦ -p₀ X` in `B`, before any quotient. -/
theorem eulerRetractionRing_Tobj :
    𝔼ᵣ ((muGammaRV M₀ S).rcls (Tobj (S := S))) = homogElt 1 one_ne_zero (-1) := by
  rw [rcls_Tobj_eq_sharp (defSharp := defSharp) (hmul := hmul) (laws := laws) (sat := sat),
    eulerRetractionRing_rcls, eulerRetractionSemiring_sharp hv hs powers reps interpret defSharp
        witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg
        hres trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine,
    show MuValueObject.single ({fun _ => 1} : Set (Fin 1 → SignedValueGroup O))
      (ones_definable hmul 1) (fun _ => 1) (onesForm_definable hmul 1) = onesObj hmul 1 from rfl,
    lambdaIota_deg1 (hv := hv) (hs := hs) (base := base), lamE_ones]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `[1] ↦ p₀ X` in `B`, before any quotient, from `[K⁺] + [1] = 0`. -/
theorem eulerRetractionRing_one :
    𝔼ᵣ ((muGammaRV M₀ S).rcls (oneObj (S := S))) = homogElt 1 one_ne_zero 1 := by
  have h := congrArg (𝔼ᵣ) (rcls_Tobj_add_one laws sat hres)
  rw [map_add, map_zero] at h
  rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h), eulerRetractionRing_Tobj,
    ← homogElt_neg, neg_neg]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `[{t}] ↦ p_{|vrv(t)|} X`. -/
theorem eulerRetractionRing_tpoint {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    𝔼ᵣ ((muGammaRV M₀ S).rcls (tpointObj ht ht0)) =
      homogElt 1 one_ne_zero (EulerFn.pt (Additive.ofMul (lab t).2)
        (labValue_mem_base (defSharp := defSharp) (witness := witness) (hv := hv) (hs := hs)
          (base := base) (hc := gdef_signedLabel_base (reflect := (definable_of_isRVSet_sharp hv hs
            powers interpret B g agrees units clamp primitives base qe)) ht ht0))) := by
  have hc := gdef_signedLabel_base (reflect :=
      (definable_of_isRVSet_sharp hv hs powers interpret B g agrees units clamp primitives base qe))
      ht ht0
  have h := congrArg (muGammaRV M₀ S).toRing (cls_point_mul_oneObj laws sat ht ht0)
  rw [map_mul, GradedScissors.toRing_cls, GradedScissors.toRing_cls,
    GradedScissors.toRing_cls] at h
  rw [← h, map_mul, eulerRetractionRing_one, eulerRetractionRing_rcls,
    eulerRetractionSemiring_point hv hs powers reps interpret defSharp witness lang semi affine laws
        sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin constRank χ hV ordinary unitLine ht ht0 hc,
    lambdaIota_point_mul (hv := hv) (hs := hs) (base := base) (χ := χ) (hV := hV)
      (interpret := interpret) (defSharp := defSharp) (witness := witness) (hmul := hmul)
      (c := lab t) (hc := hc) (hcG := labValue_mem_base (defSharp := defSharp) (witness := witness)
        (hv := hv) (hs := hs) (base := base) (hc := hc)), mul_one]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `[RV°° ∖ RV°°_γ] ↦ -λ(D) X = -2 (q₀ - q_g) X`. -/
theorem eulerRetractionRing_annulus {u : O.ValueGroupˣ} (hg : Additive.ofMul u ∈ G)
    (hg1 : u < 1) :
    𝔼ᵣ ((muGammaRV M₀ S).rcls (annulusObj interpret defSharp hmul hV hg)) =
      homogElt 1 one_ne_zero (-((2 : ℤ) • (EulerFn.lowRay 0 G.toAddSubgroup.zero_mem -
        EulerFn.lowRay (Additive.ofMul u) (show Additive.ofMul u ∈ G.toAddSubgroup from hg)))) := by
  rw [eulerRetractionRing_rcls]
  unfold annulusObj
  rw [eulerRetractionSemiring_sharp hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul omin constRank χ hV ordinary unitLine,
    show MuValueObject.single (annulusSet O u) (annulusSet_definable hV interpret hg) (fun _ => 1)
      (annulusForm_one_definable hV interpret hmul hg) = annulusVal hV interpret hmul hg from rfl,
    lambdaIota_deg1 (hv := hv) (hs := hs) (base := base), lamE_annulusVal χ hV interpret hmul hg
        hg1]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
theorem eulerRetractionRing_toRing (x : (muGammaRV M₀ S).Semiring) :
    𝔼ᵣ ((muGammaRV M₀ S).toRing x) = 𝔼₊ x := by
  unfold eulerRetractionRing
  exact GradedScissors.ringLift_toRing (muGammaRV M₀ S) _ x

/-! #### `P_γ` and `𝔼^db` -/

/-- **Notation 3.30: `P_γ = [RV°° ∖ RV°°_{|γ|}] + [{t_γ}] - [1]`**, a degree-one element of the
ring `K μΓRV^db[*]`, with the volume form `1`, for a point `t = t_γ` of `RV` over the base with
`|vrv(t)| < 1` (the paper's `|γ| > 0`, in Lean's orientation). (That `|vrv(t)|` is in `G` is
automatic, `labValue_mem_base`.) -/
@[expose]
def Pgamma {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (hG : Additive.ofMul (lab t).2 ∈ G)
    (hsmall : (lab t).2 < 1) : (muGammaRVdb M₀ S).Ring :=
  (muGammaRVdb M₀ S).rcls ⟨annulusObj interpret defSharp hmul hV hG,
      annulusObj_isDoublyBounded interpret defSharp hmul hV hG hsmall⟩ +
    (muGammaRVdb M₀ S).rcls ⟨tpointObj ht ht0, tpointObj_isDoublyBounded ht ht0⟩ -
    (muGammaRVdb M₀ S).rcls ⟨oneObj (S := S), oneObj_isDoublyBounded⟩

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.31: `𝔼^db : K μΓRV^db[*] → ℤ[X]`**: the composite of the inclusion
`K μΓRV^db[*] → K μΓRV[*]`, of `(φ ⊗ λ^ι) ∘ μΓD⁻¹` and of `eulerPoly`, the Euler integral of the
coefficients of the polynomial component, by which Notation 3.28 identifies
`ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X] / P` with `ℤ[X]`. The version with values in `B^db / P` is
`eulerRetractionDBQuot`, carried to this map by `dbQuotientEquiv`
(`dbQuotientEquiv_eulerRetractionDBQuot`). -/
@[expose]
def eulerRetractionDB : (muGammaRVdb M₀ S).Ring →+* ℤ[X] :=
  (eulerPoly χ hV).comp
      ((eulerRetractionRing hv hs powers reps interpret defSharp witness lang semi affine laws sat
      pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
      hmul omin constRank χ hV ordinary unitLine).comp dbToRV)

/-- `𝔼^db`, with all its arguments. -/
local notation "𝔼db" => eulerRetractionDB hv hs powers reps interpret defSharp witness lang semi
    affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin constRank χ hV ordinary unitLine

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **The computation in the proof of Proposition 3.31**:
`(φ ⊗ λ^ι)(μΓD⁻¹(P_γ)) = (-2 o_γ - 2 p_γ + p_γ - p₀) X`, with `o_γ` the characteristic function
of the open interval between `|γ|` and `0`. -/
theorem eulerRetractionRing_Pgamma {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hG : Additive.ofMul (lab t).2 ∈ G) (hsmall : (lab t).2 < 1) :
    𝔼ᵣ (dbToRV (Pgamma interpret defSharp hmul hV ht ht0 hG hsmall)) =
      homogElt 1 one_ne_zero
        (-((2 : ℤ) • EulerFn.ioo (Additive.ofMul (lab t).2) 0
            (show Additive.ofMul (lab t).2 ∈ G.toAddSubgroup from hG) G.toAddSubgroup.zero_mem) -
          (2 : ℤ) • EulerFn.pt (Additive.ofMul (lab t).2)
            (show Additive.ofMul (lab t).2 ∈ G.toAddSubgroup from hG) +
          EulerFn.pt (Additive.ofMul (lab t).2)
            (show Additive.ofMul (lab t).2 ∈ G.toAddSubgroup from hG) - 1) := by
  have hg0 : Additive.ofMul (lab t).2 < 0 := hsmall
  unfold Pgamma
  rw [map_sub, map_add, dbToRV_rcls, dbToRV_rcls, dbToRV_rcls, map_sub, map_add,
    eulerRetractionRing_annulus hv hs powers reps interpret defSharp witness lang semi affine laws
        sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin constRank χ hV ordinary unitLine hG hsmall,
    eulerRetractionRing_tpoint hv hs powers reps interpret defSharp witness lang semi affine laws
        sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin constRank χ hV ordinary unitLine ht ht0,
    eulerRetractionRing_one hv hs powers reps interpret defSharp witness lang semi affine laws sat
        pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin constRank χ hV ordinary unitLine, ← homogElt_add, ← homogElt_sub,
    EulerFn.lowRay_sub_lowRay (show Additive.ofMul (lab t).2 ∈ G.toAddSubgroup from hG)
      G.toAddSubgroup.zero_mem hg0]
  congr 1
  rw [smul_add]
  abel

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.31, first property: every `P_γ` vanishes**: `𝔼^db(P_γ) =
ε(-2 o_γ - 2 p_γ + p_γ - p₀) X = (2 - 2 + 1 - 1) X = 0`. -/
theorem prop_3_31_Pgamma {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hG : Additive.ofMul (lab t).2 ∈ G) (hsmall : (lab t).2 < 1) :
    𝔼db (Pgamma interpret defSharp hmul hV ht ht0 hG hsmall) = 0 := by
  have hg0 : Additive.ofMul (lab t).2 < 0 := hsmall
  change eulerPoly χ hV (𝔼ᵣ (dbToRV (Pgamma interpret defSharp hmul hV ht ht0 hG hsmall))) = 0
  rw [eulerRetractionRing_Pgamma hv hs powers reps interpret defSharp witness lang semi affine laws
      sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul omin constRank χ hV ordinary unitLine ht ht0 hG hsmall, eulerPoly_homogElt]
  simp only [map_sub, map_add, map_neg, map_zsmul, map_one, EulerFn.totalIntegral_ioo _ _ hg0,
    EulerFn.totalIntegral_pt]
  norm_num

include laws sat in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- **`P_γ` does not depend on the choice of `t_γ`**: points with the same signed value give
the same element. -/
theorem Pgamma_congr {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht0' : t' ≠ 0) (hG : Additive.ofMul (lab t).2 ∈ G)
    (hG' : Additive.ofMul (lab t').2 ∈ G) (hsmall : (lab t).2 < 1) (hsmall' : (lab t').2 < 1)
    (h : lab t = lab t') :
    Pgamma interpret defSharp hmul hV ht ht0 hG hsmall =
      Pgamma interpret defSharp hmul hV ht' ht0' hG' hsmall' := by
  have hann : ∀ (u u' : O.ValueGroupˣ), u = u' → ∀ (hg : Additive.ofMul u ∈ G)
      (hg' : Additive.ofMul u' ∈ G) (h1 : u < 1) (h1' : u' < 1),
      (muGammaRVdb M₀ S).rcls ⟨annulusObj interpret defSharp hmul hV hg,
        annulusObj_isDoublyBounded interpret defSharp hmul hV hg h1⟩ =
      (muGammaRVdb M₀ S).rcls ⟨annulusObj interpret defSharp hmul hV hg',
        annulusObj_isDoublyBounded interpret defSharp hmul hV hg' h1'⟩ := by
    intro u u' hu
    subst hu
    intros
    rfl
  unfold Pgamma
  rw [hann _ _ (congrArg Prod.snd h) hG hG' hsmall hsmall',
    GradedScissors.rcls_eq_of_iso (C := muGammaRVdb M₀ S)
      (U := ⟨tpointObj ht ht0, tpointObj_isDoublyBounded ht ht0⟩)
      (V := ⟨tpointObj ht' ht0', tpointObj_isDoublyBounded ht' ht0'⟩)
      (tpointObj_isomorphic laws sat ht ht0 ht' ht0' h)]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank χ hV
      ordinary unitLine in
/-- **`[{t_γ}] ≠ [1]` in `K μΓRV^db[*]` when `|γ| ≠ 0`** (classes of degree one): their
images under `(φ ⊗ λ^ι) ∘ μΓD⁻¹` are `p_{|γ|} X` and `p₀ X`. -/
theorem tpoint_ne_one {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (h1 : (lab t).2 ≠ 1) :
    (muGammaRVdb M₀ S).rcls ⟨tpointObj ht ht0, tpointObj_isDoublyBounded ht ht0⟩ ≠
      (muGammaRVdb M₀ S).rcls ⟨oneObj (S := S), oneObj_isDoublyBounded⟩ := by
  intro h
  have h' := congrArg (fun z => ((𝔼ᵣ (dbToRV z)).val.2.coeff 1).toFun (Additive.ofMul (lab t).2)) h
  simp only [dbToRV_rcls] at h'
  rw [eulerRetractionRing_tpoint hv hs powers reps interpret defSharp witness lang semi affine laws
      sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul omin constRank χ hV ordinary unitLine ht ht0,
    eulerRetractionRing_one hv hs powers reps interpret defSharp witness lang semi affine laws sat
        pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin constRank χ hV ordinary unitLine] at h'
  have hx : ∀ f : EulerFn χ hV, (homogElt 1 one_ne_zero f).val.2.coeff 1 = f := fun f => by
    change (monomial 1 f).coeff 1 = f
    rw [Polynomial.coeff_monomial, ite_pos_eq rfl]
  rw [hx, hx, EulerFn.pt_toFun, ite_pos_eq rfl, EulerFn.one_toFun] at h'
  by_cases h0 : Additive.ofMul (lab t).2 = 0
  · exact h1 h0
  · rw [ite_neg_eq h0] at h'
    exact one_ne_zero h'

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.31, second property: `𝔼^db(x) = φ(x) / P` on `K₊ μΓRES[*]`**, that is, the
image of `φ(x)` under the identification `eulerPoly`. -/
theorem prop_3_31_residue (x : (muGammaRES M₀ S).Semiring) :
    𝔼db ((muGammaRVdb M₀ S).toRing (resToDB T separate witness x)) =
      eulerPoly χ hV (phiHom χ hV T separate witness ordinary baseG x) := by
  have h := RingHom.congr_fun (dbInclusion_comp_resToDB (S := S) T separate witness) x
  change eulerPoly χ hV (𝔼ᵣ (dbToRV ((muGammaRVdb M₀ S).toRing (resToDB T separate witness x)))) = _
  rw [dbToRV_toRing, show GradedScissors.fullInclusion (muGammaRV M₀ S)
      (fun U => MuGammaRVObject.IsDoublyBounded U) (resToDB T separate witness x) =
      GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U) x from h,
    eulerRetractionRing_toRing, eulerRetractionSemiring_residue]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.31: `𝔼^db` is graded**: the class of an object of `μΓRV^db[k]` goes to
`ℤ X^k`. -/
theorem prop_3_31_graded {k : ℕ} (W : (muGammaRVdb M₀ S).Obj k) :
    ∃ c : ℤ, 𝔼db ((muGammaRVdb M₀ S).rcls W) = monomial k c := by
  change ∃ c : ℤ, eulerPoly χ hV (𝔼ᵣ (dbToRV ((muGammaRVdb M₀ S).rcls W))) = monomial k c
  rw [dbToRV_rcls, eulerRetractionRing_rcls]
  exact eulerPoly_mem_homogPart χ hV
    (eulerRetractionSemiring_cls_mem hv hs powers reps interpret defSharp witness lang semi affine
        laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth
        T separate hmul omin constRank χ hV ordinary unitLine W.1)

/-! #### Values in `B^db = ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]` -/

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- `Σ_t χ(U_t) p_{|t|} ∈ ℤ|Γ|`. -/
theorem phiFn_mem_ptRing {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    phiFn χ hV T separate witness ordinary U ∈ EulerFn.ptRing χ hV := by
  classical
  unfold phiFn weightSum
  refine sum_mem fun t _ => zsmul_mem ?_ _
  unfold absPoint
  split_ifs with h
  · exact Subring.subset_closure ⟨⟨_, h⟩, rfl⟩
  · exact zero_mem _

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- The polynomial component of `φ` lies in `ℤ|Γ|[X] ⊆ B^db`. -/
theorem phiVal_snd_mem_dbTarget {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    (phiVal χ hV T separate witness ordinary U).val.2 ∈ dbTarget χ hV := by
  change monomial k (phiFn χ hV T separate witness ordinary U) ∈ dbTarget χ hV
  have h := phiFn_mem_ptRing (χ := χ) (hV := hV) (T := T) (separate := separate)
    (witness := witness) (ordinary := ordinary) U
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [monomial_zero_left]
    exact C_mem_dbTarget χ hV h
  · exact monomial_mem_dbTarget χ hV hk.ne' (EulerFn.ptRing_le_fnDB χ hV h)

omit [DenselyOrdered O.ValueGroupˣ] in
include semi in
/-- The polynomial component of `λ^ι` of a doubly bounded object of `μΓ` lies in `B^db`. -/
theorem lambdaIota_snd_mem_dbTarget {r : ℕ} (U : MuValueObject (J := JS) A r)
    (hU : U.IsDoublyBounded) :
    (lambdaIotaHom χ hV interpret defSharp witness baseG hmul
      ((muGamma (J := JS) A F).cls U)).val.2 ∈ dbTarget χ hV := by
  unfold lambdaIotaHom
  rw [RingHom.comp_apply, lambdaInvolution_snd, lambdaHom_cls]
  change (monomial r (U.lamE hmul χ interpret hV)).comp (-X) ∈ dbTarget χ hV
  rw [monomial_comp_neg]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [monomial_zero_left, pow_zero, one_zsmul]
    refine C_mem_dbTarget χ hV ?_
    have h := U.iota_deg0 defSharp witness baseG hmul χ interpret hV
    rw [coeff_monomial, ite_pos_eq rfl] at h
    rw [← h]
    exact iotaHom_mem_ptRing χ hV _
  · exact monomial_mem_dbTarget χ hV hr.ne'
      (zsmul_mem (U.lamE_mem_fnDB interpret semi hmul χ hV hU) _)

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- The polynomial component of `(φ ⊗ λ^ι) ∘ μΓD⁻¹` of the class of an object `(V, ω)` with `V`
doubly bounded lies in `B^db`: the pieces `[(U', 1)] · [(I, σ)^♯]` of Lemma 3.17 have `I` doubly
bounded. -/
theorem eulerRetractionSemiring_ofSet_mem_db {n : ℕ} (V : Set (Fin n → RV0 O))
    (hVd : isRVSet M₀ S V) (hnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    {γ : Additive O.ValueGroupˣ} (hb : ∀ y ∈ V, ∀ i, |labelValue O (y i)| ≤ γ) :
    (𝔼₊ ((muGammaRV M₀ S).cls (MuGammaRVObject.ofSet V hVd hnz ω hω))).val.2 ∈ dbTarget χ hV := by
  have hA : isRVSet M₀ S (mixedValuePullback O hO.out (formGraph V ω)) := by
    rw [mixedValuePullback_formGraph]
    exact hω
  obtain ⟨N, p, hmono, hdisj, hcover⟩ := lemma_3_17_monomial v hv s hs P S B g agrees units clamp
    powers primitives base reps qe gsat pull neg (formGraph V ω) hA (fun q hq => hnz q.1 hq.1)
  rw [formGraph_projection] at hcover
  have himg (i : Fin N) : (p i).map '' (p i).domain ⊆ V := fun y hy => by
    have h' : y ∈ ⋃ i, (p i).map '' (p i).domain := mem_iUnion.mpr ⟨i, hy⟩
    rw [hcover] at h'
    exact h'
  have hB (i : Fin N) : isRVSet M₀ S ((p i).map '' (p i).domain) :=
    isRVSet_image_of_graph (p i).map_definable
  rw [cls_ofSet_iUnion laws sat N hVd hnz ω hω (fun i => (p i).map '' (p i).domain) hB himg hdisj
    hcover, map_sum]
  change (∑ i, 𝔼₊ ((muGammaRV M₀ S).cls _)).val.2 ∈ dbTarget χ hV
  rw [AddSubmonoidClass.coe_finsetSum, Prod.snd_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨I, hI, σ, hσ, hIv, h⟩ := (p i).cls_eq_mul hv powers defSharp
    (definable_of_isRVSet_sharp hv hs powers interpret B g agrees units clamp primitives base qe)
    laws sat pd neg hnz hω (hmono i) (himg i) (hB i) _ _
  obtain ⟨β, hβ⟩ := FiberedPiece.valueLabels_bounded hv powers (hmono i) (himg i) hb
  have hIdb : (MuValueObject.single I hI σ hσ).IsDoublyBounded :=
    ⟨β, fun _ x j => hβ x.val (hIv ▸ x.property) j⟩
  have hres' : MuGammaRVObject.IsResidue (MuGammaRVObject.ofSet (p i).residueSet
      (p i).residueSet_definable
      (fun x hx j => ne_zero_of_positiveResidue ((p i).residueSet_pos x hx j)) (fun _ => 1)
      (isRVSet_unitForm (p i).residueSet_definable)) := by
    refine (rvObject_isResidue_iff _ _ _ _).mpr
      ((Set.finite_singleton (fun _ => (1 : SignedValueGroup O))).subset ?_)
    rintro _ ⟨x, rfl⟩
    exact funext fun j => signedLabel_of_positiveResidue ((p i).residueSet_pos _ x.property j)
  have e1 : (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet (p i).residueSet
      (p i).residueSet_definable
      (fun x hx j => ne_zero_of_positiveResidue ((p i).residueSet_pos x hx j)) (fun _ => 1)
      (isRVSet_unitForm (p i).residueSet_definable)) =
      GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U)
        ((muGammaRES M₀ S).cls ⟨_, hres'⟩) :=
    (GradedScissors.fullInclusion_cls (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U)
      ⟨_, hres'⟩).symm
  have e2 : (muGammaRV M₀ S).cls (sharpObject defSharp hI σ hσ) =
      muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        ((muGamma (J := JS) A F).cls (MuValueObject.single I hI σ hσ)) := by
    rw [muGammaToRV_cls]
    exact (Fin.sum_univ_one (fun _ : Fin 1 =>
      (muGammaRV M₀ S).cls (sharpObject defSharp hI σ hσ))).symm
  rw [h, map_mul, e1, e2, eulerRetractionSemiring_residue, eulerRetractionSemiring_value,
    phiHom_cls]
  change (phiVal χ hV T separate witness ordinary ⟨_, hres'⟩).val.2 *
      (lambdaIotaHom χ hV interpret defSharp witness baseG hmul
        ((muGamma (J := JS) A F).cls (MuValueObject.single I hI σ hσ))).val.2 ∈ dbTarget χ hV
  exact mul_mem (phiVal_snd_mem_dbTarget (χ := χ) (hV := hV) (T := T) (separate := separate)
      (witness := witness) (ordinary := ordinary) _)
    (lambdaIota_snd_mem_dbTarget (hv := hv) (hs := hs) (base := base) (χ := χ) (hV := hV)
      (interpret := interpret) (defSharp := defSharp) (witness := witness) (hmul := hmul)
      (semi := semi) (U := MuValueObject.single I hI σ hσ) (hU := hIdb))

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **The polynomial component of `(φ ⊗ λ^ι) ∘ μΓD⁻¹` of the class of a doubly bounded object lies
in `B^db`.** -/
theorem eulerRetractionSemiring_cls_mem_db {k : ℕ} (W : MuGammaRVObject M₀ S k)
    (hW : W.IsDoublyBounded) : (𝔼₊ ((muGammaRV M₀ S).cls W)).val.2 ∈ dbTarget χ hV := by
  obtain ⟨γ, hγ⟩ := hW
  obtain ⟨Nq, Q, hQ, hQW, hinj, -, hWs⟩ := exists_injective_pieces laws sat W
  rw [hWs, map_sum]
  change (∑ i, 𝔼₊ ((muGammaRV M₀ S).cls _)).val.2 ∈ dbTarget χ hV
  rw [AddSubmonoidClass.coe_finsetSum, Prod.snd_sum]
  refine sum_mem fun i _ => ?_
  rw [GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
    (isomorphic_ofSet_imageForm laws sat _ (hinj i))]
  refine eulerRetractionSemiring_ofSet_mem_db hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine _ _ _ _ _
    (γ := γ) ?_
  rintro _ ⟨x, rfl⟩ j
  exact hγ ⟨x.val, hQW i x.property⟩ j

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- The polynomial component of `(φ ⊗ λ^ι) ∘ μΓD⁻¹` on `K₊ μΓRV^db[*]`, with values in `B^db`
(the component in `ℤΓ` is dropped). -/
@[expose]
def eulerRetractionDBTarget : (muGammaRVdb M₀ S).Semiring →+* dbTarget χ hV :=
  ((RingHom.snd _ _).comp ((lambdaTarget χ hV).subtype.comp
    (𝔼₊.comp (GradedScissors.fullInclusion (muGammaRV M₀ S)
      (fun U => MuGammaRVObject.IsDoublyBounded U))))).codRestrict (dbTarget χ hV) fun x =>
    GradedScissors.mem_of_cls (muGammaRVdb M₀ S) _ (dbTarget χ hV).toSubsemiring (fun {_} U => by
      change (𝔼₊ (GradedScissors.fullInclusion (muGammaRV M₀ S)
        (fun U => MuGammaRVObject.IsDoublyBounded U) ((muGammaRVdb M₀ S).cls U))).val.2 ∈ _
      rw [dbInclusion_cls]
      exact eulerRetractionSemiring_cls_mem_db hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine U.1 U.2) x

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.31 with values in `B^db / P`**: `𝔼^db : K μΓRV^db[*] → B^db / P`, built from
the polynomial component (`eulerRetractionDBTarget`). -/
@[expose]
def eulerRetractionDBQuot : (muGammaRVdb M₀ S).Ring →+* dbTarget χ hV ⧸ dbIdeal χ hV :=
  (Ideal.Quotient.mk _).comp (GradedScissors.ringLift _
    (eulerRetractionDBTarget hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine))

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.31: `𝔼^db` with values in `B^db / P`, followed by the identification
`B^db / P ≅ ℤ[X]` of Notation 3.28, is `eulerRetractionDB`.** -/
theorem dbQuotientEquiv_eulerRetractionDBQuot (x : (muGammaRVdb M₀ S).Ring) :
    dbQuotientEquiv χ hV (fun D hD => semi D hD)
        (eulerRetractionDBQuot hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine x) =
      𝔼db x := by
  have h : (dbQuotientEquiv χ hV (fun D hD => semi D hD) : _ →+* ℤ[X]).comp
      (eulerRetractionDBQuot hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine) = 𝔼db :=
    GradedScissors.ringHom_ext (muGammaRVdb M₀ S) fun {_} U => by
      rw [RingHom.comp_apply]
      unfold eulerRetractionDBQuot
      rw [RingHom.comp_apply, GradedScissors.ringLift_rcls]
      erw [dbQuotientEquiv_mk]
      change ((𝔼₊ (GradedScissors.fullInclusion (muGammaRV M₀ S)
        (fun U => MuGammaRVObject.IsDoublyBounded U) ((muGammaRVdb M₀ S).cls U))).val.2).map
          (EulerFn.totalIntegral χ hV) = _
      rw [dbInclusion_cls]
      change _ = eulerPoly χ hV (𝔼ᵣ (dbToRV ((muGammaRVdb M₀ S).rcls U)))
      rw [dbToRV_rcls, eulerRetractionRing_rcls]
      rfl
  exact RingHom.congr_fun h x

end DoublyBoundedRetraction

end IntegrationTCVF.Section3
