module

public import TCVFSection5.JvarDefs
public import TCVFSection5.JvarStrict
public import TCVFSection3.ExchangeRV
import all Section4.ValuePullback

/-!
# `𝔼^db` vanishes on `J_var` (Remark 5.27)

Section 3 proves `𝔼^db(P_γ) = 0` (Proposition 3.31), which covers the elementary blowups with a
constant aperture. The retraction also vanishes on the image in `K μΓRV^db[*]` of every difference
`[U♭] - [U]` of an annular elementary blowup whose aperture may vary with the point, hence on the
image of `J_var`.

We first show that in each degree the polynomial retraction only depends on the definable
carrier. To compare two carriers, we add a nonzero RV coordinate to absorb the ratio of the
total weights and a singleton coordinate to raise the degree. Their Euler polynomials are
nonzero, so we can cancel both factors. Multiplication by the aperture then identifies the
full punctured ray with the ray below the aperture. The difference is the shell, whose Euler
polynomial therefore vanishes. The remaining marked graph projects bijectively onto `U`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set Polynomial
open GeneralizedEuler.Section4.Polyhedral IntegrationTCVF.Section2 IntegrationTCVF.Section3
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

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

local notation "𝔼db" => eulerRetractionDB hv hs powers reps interpret defSharp witness lang semi affine laws sat
    pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
    hmul omin constRank χ hV ordinary unitLine

local notation "𝔼ring" => eulerRetractionRing hv hs powers reps interpret defSharp witness lang semi
    affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth
    T separate hmul omin constRank χ hV ordinary unitLine

local notation "𝔼rv" => RingHom.comp (eulerPoly χ hV) (RingHom.comp 𝔼ring (muRVToGammaRV S))

local notation "FullValueSet" => (Set.univ : Set (Fin 1 → SignedValueGroup O))

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
private theorem fullValueForm_definable : A.Definable JS {w : Fin 2 → SignedValueGroup O |
    ∃ x : FullValueSet, x.val = Fin.init w ∧ w (Fin.last 1) = 1} :=
  definable_constValueForm Set.definable_univ 1 (gdef_one hmul)

private def eulerFullFactor : MuRVObject M₀ S 1 :=
  IntegrationTCVF.Section3.RVObject.withUnitForm
    (IntegrationTCVF.Section3.sharpObject defSharp Set.definable_univ
      (fun _ : FullValueSet => 1) (fullValueForm_definable hmul)).toRVObject

private def eulerPointFactor : MuRVObject M₀ S 1 :=
  IntegrationTCVF.Section3.RVObject.withUnitForm (oneObj (S := S)).toRVObject

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
private theorem eulerRV_fullFactor_ne_zero :
    𝔼rv ((muRV M₀ S).rcls (eulerFullFactor defSharp hmul)) ≠ 0 := by
  classical
  let V := MuValueObject.single FullValueSet Set.definable_univ (fun _ => 1)
    (fullValueForm_definable hmul)
  have hfun (x : Additive O.ValueGroupˣ) : (V.lamE hmul χ interpret hV).toFun x = 2 := by
    have hstr (b : Fin 1 → SignTypeˣ) : stratum b (V.levelSet ⟨0, Nat.one_pos⟩ x) =
        {z : Fin 1 → Additive O.ValueGroupˣ | z 0 = x} := by
      ext z
      change (∃ _ : (fun i => ((b i, (z i).toMul) : SignedValueGroup O)) ∈ FullValueSet,
        Additive.ofMul ((1 : SignedValueGroup O) * ∏ i,
          ((b i, (z i).toMul) : SignedValueGroup O)).2 = x) ↔ z 0 = x
      simp
    change (∑ t, signedChi χ (V.levelSet t x)) = 2
    rw [show (∑ t, signedChi χ (V.levelSet t x)) =
        signedChi χ (V.levelSet ⟨0, Nat.one_pos⟩ x) from Fin.sum_univ_one _]
    unfold signedChi
    rw [show (∑ b : Fin 1 → SignTypeˣ, χ.chi (stratum b (V.levelSet ⟨0, Nat.one_pos⟩ x))) =
        ∑ _ : Fin 1 → SignTypeˣ, (1 : ℤ) from Finset.sum_congr rfl fun b _ =>
          (congrArg χ.chi (hstr b)).trans (χ.chi_singleton₁ x),
      Finset.sum_const, Finset.card_univ, card_signPatterns_one]
    rfl
  have hε : EulerFn.totalIntegral χ hV (V.lamE hmul χ interpret hV) =
      2 * (2 * χ.rayValue + 1) := by
    rw [EulerFn.totalIntegral_apply,
      χ.integral_const_indicator (D := Set.univ) Set.definable_univ 2
        (fun x => by simpa using hfun (x 0)), χ.chi_line hV]
  change eulerPoly χ hV (𝔼ring (muRVToGammaRV S
    ((muRV M₀ S).rcls (eulerFullFactor defSharp hmul)))) ≠ 0
  rw [muRVToGammaRV_rcls, eulerFullFactor,
    withUnitForm_toGamma _ (fun x => by
      rw [sharpObject_form, sharpForm_of_mem _ (Set.mem_univ _)]),
    eulerRetractionRing_rcls,
    eulerRetractionSemiring_sharp hv hs powers reps interpret defSharp witness lang semi affine laws
      sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul omin constRank χ hV ordinary unitLine,
    lambdaIota_deg1 (hv := hv) (hs := hs) (base := base), eulerPoly_homogElt, map_neg,
    show (MuValueObject.single FullValueSet Set.definable_univ (fun _ => 1)
      (fullValueForm_definable hmul)).lamE hmul χ interpret hV = V.lamE hmul χ interpret hV from rfl,
    hε]
  intro hz
  have hc : -(2 * (2 * χ.rayValue + 1)) = 0 := by
    simpa using congrArg (fun p : ℤ[X] => p.coeff 1) hz
  omega

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
private theorem eulerRV_pointFactor_ne_zero :
    𝔼rv ((muRV M₀ S).rcls (eulerPointFactor (S := S))) ≠ 0 := by
  change eulerPoly χ hV (𝔼ring (muRVToGammaRV S
    ((muRV M₀ S).rcls (eulerPointFactor (S := S))))) ≠ 0
  rw [muRVToGammaRV_rcls, eulerPointFactor, withUnitForm_toGamma _ (fun _ => rfl),
    eulerRetractionRing_one hv hs powers reps interpret defSharp witness lang semi affine laws sat
      pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
      hmul omin constRank χ hV ordinary unitLine, eulerPoly_homogElt_one]
  simpa only [pow_one] using (Polynomial.X_ne_zero : (Polynomial.X : ℤ[X]) ≠ 0)

private def totalRVWeight {k : ℕ} (U : MuRVObject M₀ S k) (x : U.carrier) : RV0 O :=
  U.form x * ∏ i, U.label x i

private theorem totalRVWeight_ne_zero {k : ℕ} (U : MuRVObject M₀ S k) (x : U.carrier) :
    totalRVWeight U x ≠ 0 :=
  mul_ne_zero (U.form_ne_zero x) (Finset.prod_ne_zero_iff.mpr fun i _ => U.nonzero x i)

private theorem isRVSet_totalRVWeight {k : ℕ} (U : MuRVObject M₀ S k) :
    isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ totalRVWeight U x = w (.inr 0)} := by
  let I := Fin U.arity ⊕ Fin 1
  let H := Fin 1 ⊕ Fin k
  have hf : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => U.form x) = w ∘ Sum.inr} :=
    U.form_graph
  have hl : isRVSet M₀ S {w : Fin U.arity ⊕ Fin k → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
  let pf : Fin U.arity ⊕ Fin 1 → I ⊕ H := Sum.elim (fun i => .inl (.inl i)) (fun i => .inr (.inl i))
  let pl : Fin U.arity ⊕ Fin k → I ⊕ H := Sum.elim (fun i => .inl (.inl i)) (fun i => .inr (.inr i))
  have h := isRVSet_project (isRVSet_inter (isRVSet_precomp pf hf)
    (isRVSet_inter (isRVSet_precomp pl hl)
      (isRVSet_mul_prod (S := S) k (Sum.inr ∘ Sum.inr) (.inr (.inl 0)) (.inl (.inr 0)))))
  convert h using 1
  ext w
  change (∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ totalRVWeight U x = w (.inr 0)) ↔
    ∃ z : H → RV0 O,
      (∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => U.form x) = z ∘ Sum.inl) ∧
      (∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ U.label x = z ∘ Sum.inr) ∧
      w (.inr 0) = z (.inl 0) * ∏ i, z (.inr i)
  constructor
  · rintro ⟨x, hx, hw⟩
    exact ⟨Sum.elim (fun _ => U.form x) (U.label x), ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, hw.symm⟩
  · rintro ⟨z, ⟨x, hx, hf⟩, ⟨y, hy, hl⟩, hw⟩
    have he : y = x := Subtype.ext (hy.trans hx.symm)
    subst y
    exact ⟨x, hx, by rw [totalRVWeight, congrFun hf 0, hl]; exact hw.symm⟩

private theorem totalRVWeight_prod {k l : ℕ} (U : MuRVObject M₀ S k) (V : MuRVObject M₀ S l)
    (x : (U.prod V).carrier) :
    totalRVWeight (U.prod V) x =
      totalRVWeight U (RVObject.productLeft U.toRVObject V.toRVObject x) *
      totalRVWeight V (RVObject.productRight U.toRVObject V.toRVObject x) := by
  unfold totalRVWeight
  rw [← (finSumFinEquiv (m := k) (n := l)).prod_comp, Fintype.prod_sum_type]
  simp only [MuRVObject.prod, GeneralizedEuler.Section5.RVObject.cartesianProduct, RVObject.productLabel,
    Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  exact mul_mul_mul_comm (U.form _) (V.form _) (∏ i, U.label _ i) (∏ i, V.label _ i)

private theorem eulerRV_stabilized_dim (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U : MuRVObject M₀ S k)
    (R : MuRVObject M₀ S 1) :
    RVDimLT O ((U.prod R).prod eulerPointFactor).carrier ((k + 1) + 1) := by
  let W := (U.prod R).prod eulerPointFactor
  let D : Set (Fin ((k + 1) + 1) → RV0 O) :=
    {w | w ∘ finSumFinEquiv ∘ Sum.inr ∈ Oneset O}
  have hD : isRVSet M₀ S D :=
    isRVSet_precomp (finSumFinEquiv ∘ Sum.inr) (isRVSet_Oneset (S := S))
  have hpoint : Oneset O = {fun _ => (1 : RV0 O)} := by
    ext w
    exact ⟨fun hw => Set.mem_singleton_iff.mpr (funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact hw), fun hw => by
      change w 0 = 1
      rw [Set.mem_singleton_iff.mp hw]⟩
  have hint : interior D = ∅ := by
    refine interior_cylinder_right_eq_empty (A := Oneset O) ?_
    rw [hpoint]
    exact interior_eq_empty_of_rvDimLT (rvDimLT_singleton (n := 0) (fun _ => (1 : RV0 O)))
  have hcarrier : {w | ∃ h : w ∈ W.carrier, W.label ⟨w, h⟩ ∈ D} = W.carrier := by
    ext w
    refine ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ?_⟩⟩
    change W.label ⟨w, h⟩ (finSumFinEquiv (Sum.inr (0 : Fin 1))) = 1
    simp only [W, MuRVObject.prod, GeneralizedEuler.Section5.RVObject.cartesianProduct,
      GeneralizedEuler.Section5.RVObject.productLabel, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inr]
    exact h.2
  change RVDimLT O W.carrier _
  rw [← hcarrier]
  exact rvDimLT_label_preimage laws sat W.toRVObject hD hint

private theorem unsignedValue_totalRVWeight_eq {k : ℕ} {U V : MuRVObject M₀ S k}
    {x : U.carrier} {y : V.carrier} (h : totalRVWeight U x = totalRVWeight V y) :
    unsignedValue O (U.form x) =
      unsignedValue O (V.form y) * absGammaJacobian O (U.label x) (V.label y) := by
  have h' := congrArg (unsignedValue O) h
  simp only [totalRVWeight, map_mul, map_prod] at h'
  let p := ∏ i, unsignedValue O (U.label x i)
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    unsignedValue_ne_zero O (U.nonzero x i)
  calc
    unsignedValue O (U.form x) = p⁻¹ * (unsignedValue O (U.form x) * p) := by
      rw [mul_comm (unsignedValue O (U.form x)), ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    _ = _ := by
      rw [show unsignedValue O (U.form x) * p = _ from h', absGammaJacobian]
      dsimp only [p]
      ac_rfl

private def productCarrierEquiv {k l : ℕ} (U : MuRVObject M₀ S k) (V : MuRVObject M₀ S l) :
    (U.prod V).carrier ≃ U.carrier × V.carrier where
  toFun x := (RVObject.productLeft U.toRVObject V.toRVObject x,
    RVObject.productRight U.toRVObject V.toRVObject x)
  invFun x := ⟨combine x.1.val x.2.val, combine_mem_productCarrier x.1.property x.2.property⟩
  left_inv x := Subtype.ext (combine_split x.val)
  right_inv _ := Prod.ext (Subtype.ext (combine_comp_inl _ _)) (Subtype.ext (combine_comp_inr _ _))

/-- The free nonzero coordinate absorbs the ratio of the total weights. The final point label
makes the stabilized carrier have dimension below its degree. -/
private theorem eulerRV_stabilizationIso (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U V : MuRVObject M₀ S k)
    (he : RVDefinablyEquivalent M₀ S.carrier U.carrier V.carrier) :
    ((U.prod (eulerFullFactor defSharp hmul)).prod (eulerPointFactor (S := S))).Isomorphic
      ((V.prod (eulerFullFactor defSharp hmul)).prod (eulerPointFactor (S := S))) := by
  classical
  obtain ⟨e, he⟩ := he
  let R := eulerFullFactor defSharp hmul
  let Q := eulerPointFactor (S := S)
  let W (X : MuRVObject M₀ S k) := (X.prod R).prod Q
  let re : R.carrier ≃ {r : RV0 O // r ≠ 0} :=
    { toFun := fun r => ⟨r.val (0 : Fin 1), R.nonzero r 0⟩
      invFun := fun r => ⟨fun _ => r.val, by
        change (∀ _ : Fin 1, r.val ≠ 0) ∧ _
        exact ⟨fun _ => r.property, mem_univ _⟩⟩
      left_inv := fun r => Subtype.ext (funext fun i => by
        change r.val (0 : Fin 1) = r.val i
        rw [Fin.fin_one_eq_zero i])
      right_inv := fun _ => rfl }
  let ru := re.trans (unitsEquivNeZero (G₀ := RV0 O)).symm
  let c (X : MuRVObject M₀ S k) : (W X).carrier ≃ (X.carrier × (RV0 O)ˣ) × Q.carrier :=
    (productCarrierEquiv (X.prod R) Q).trans
      (Equiv.prodCongr ((productCarrierEquiv X R).trans (Equiv.prodCongr (Equiv.refl _) ru))
        (Equiv.refl _))
  let a (x : U.carrier) := totalRVWeight U x
  let b (y : V.carrier) := totalRVWeight V y
  let m (x : U.carrier) : (RV0 O)ˣ := Units.mk0 (a x / b (e x))
    (div_ne_zero (a := a x) (b := b (e x)) (totalRVWeight_ne_zero U x) (totalRVWeight_ne_zero V (e x)))
  let F := (c U).trans ((Equiv.prodCongr (e.prodShear (fun x => Equiv.mulLeft (m x)))
    (Equiv.refl _)).trans (c V).symm)
  have hcoord (x : (W U).carrier) : c V (F x) =
      ((e (c U x).1.1, m (c U x).1.1 * (c U x).1.2), (c U x).2) := by
    exact (c V).apply_symm_apply _
  have hweight (X : MuRVObject M₀ S k) (x : (W X).carrier) :
      totalRVWeight (W X) x = totalRVWeight X (c X x).1.1 * ((c X x).1.2 : RV0 O) := by
    change totalRVWeight ((X.prod R).prod Q) x = _
    rw [totalRVWeight_prod, totalRVWeight_prod]
    have hq : totalRVWeight Q (c X x).2 = 1 := by
      simp only [totalRVWeight, Fin.prod_univ_one]
      change 1 * (c X x).2.val (0 : Fin 1) = 1
      exact (one_mul (M := RV0 O) ((c X x).2.val (0 : Fin 1))).trans (c X x).2.property
    have hr : totalRVWeight R (productCarrierEquiv X R
        (productCarrierEquiv (X.prod R) Q x).1).2 = ((c X x).1.2 : RV0 O) := by
      simp only [totalRVWeight, Fin.prod_univ_one]
      change 1 * ((c X x).1.2 : RV0 O) = _
      exact one_mul (M := RV0 O) _
    change totalRVWeight X (c X x).1.1 * (totalRVWeight R _) * totalRVWeight Q (c X x).2 = _
    rw [hq, mul_one (M := RV0 O)]
    exact congrArg (totalRVWeight X (c X x).1.1 * ·) hr
  have hFweight (x : (W U).carrier) : totalRVWeight (W U) x = totalRVWeight (W V) (F x) := by
    rw [hweight, hweight, hcoord]
    change a (c U x).1.1 * ((c U x).1.2 : RV0 O) =
      b (e (c U x).1.1) * ((a (c U x).1.1 / b (e (c U x).1.1)) * ↑(c U x).1.2)
    rw [← mul_assoc (G := RV0 O), mul_comm (G := RV0 O) (b (e (c U x).1.1)),
      rv_div_mul_aux (totalRVWeight_ne_zero U _) (totalRVWeight_ne_zero V _)]
  have hiff (x : (W U).carrier) (y : (W V).carrier) : F x = y ↔
      (c V y).1.1 = e (c U x).1.1 ∧ totalRVWeight (W U) x = totalRVWeight (W V) y := by
    constructor
    · rintro rfl
      exact ⟨congrArg (fun p => p.1.1) (hcoord x), hFweight x⟩
    · rintro ⟨hb, hw⟩
      have hbase : (c V (F x)).1.1 = (c V y).1.1 :=
        (congrArg (fun p => p.1.1) (hcoord x)).trans hb.symm
      have hm := (hFweight x).symm.trans hw
      rw [hweight, hweight, hbase] at hm
      have hr := rv_mul_left_cancel O (totalRVWeight_ne_zero V (c V y).1.1) hm
      apply (c V).injective
      refine Prod.ext (Prod.ext hbase (Units.ext hr)) (Subtype.ext (funext fun i => ?_))
      rw [Fin.fin_one_eq_zero i]
      exact ((c V (F x)).2.property : (c V (F x)).2.val (0 : Fin 1) = 1).trans
        ((c V y).2.property : (c V y).2.val (0 : Fin 1) = 1).symm
  refine ⟨⟨F, ?_, ⟨(W U).carrier, (W U).definable, eulerRV_stabilized_dim laws sat U R,
    fun x hx => (hx x.property).elim⟩,
    fun x => unsignedValue_totalRVWeight_eq (hFweight x)⟩⟩
  let I := Fin (W U).arity ⊕ Fin (W V).arity
  let p (X : MuRVObject M₀ S k) : Fin X.arity → Fin (W X).arity :=
    finSumFinEquiv ∘ Sum.inl ∘ finSumFinEquiv ∘ Sum.inl
  have hg : isRVSet M₀ S {z : Fin U.arity ⊕ Fin V.arity → RV0 O |
      ∃ x : U.carrier, x.val = z ∘ Sum.inl ∧ (e x).val = z ∘ Sum.inr} := he
  let f : Fin U.arity ⊕ Fin V.arity → I ⊕ Fin 1 := Sum.inl ∘ Sum.map (p U) (p V)
  let fl : Fin (W U).arity ⊕ Fin 1 → I ⊕ Fin 1 := Sum.elim (fun i => .inl (.inl i)) Sum.inr
  let fr : Fin (W V).arity ⊕ Fin 1 → I ⊕ Fin 1 := Sum.elim (fun i => .inl (.inr i)) Sum.inr
  have h := isRVSet_project (isRVSet_inter (isRVSet_precomp f hg)
    (isRVSet_inter (isRVSet_precomp fl (isRVSet_totalRVWeight (W U)))
      (isRVSet_precomp fr (isRVSet_totalRVWeight (W V)))))
  change isRVSet M₀ S {z : I → RV0 O |
    ∃ x : (W U).carrier, x.val = z ∘ Sum.inl ∧ (F x).val = z ∘ Sum.inr}
  convert h using 1
  ext z
  change (∃ x : (W U).carrier, x.val = z ∘ Sum.inl ∧ (F x).val = z ∘ Sum.inr) ↔
    ∃ w : Fin 1 → RV0 O,
      (∃ u : U.carrier, u.val = z ∘ Sum.inl ∘ p U ∧ (e u).val = z ∘ Sum.inr ∘ p V) ∧
      (∃ x : (W U).carrier, x.val = z ∘ Sum.inl ∧ totalRVWeight (W U) x = w 0) ∧
      (∃ y : (W V).carrier, y.val = z ∘ Sum.inr ∧ totalRVWeight (W V) y = w 0)
  constructor
  · rintro ⟨x, hx, hy⟩
    use fun _ => totalRVWeight (W U) x
    refine ⟨⟨(c U x).1.1, congrArg (· ∘ p U) hx, ?_⟩, ⟨x, hx, rfl⟩,
      F x, hy, (hFweight x).symm⟩
    exact (congrArg (fun q => q.1.1.val) (hcoord x)).symm.trans (congrArg (· ∘ p V) hy)
  · rintro ⟨w, ⟨u, hu, hv⟩, ⟨x, hx, hw⟩, ⟨y, hy, hw'⟩⟩
    have hux : u = (c U x).1.1 := Subtype.ext (hu.trans (congrArg (· ∘ p U) hx).symm)
    subst u
    have hxy : F x = y := (hiff x y).mpr
      ⟨Subtype.ext ((congrArg (· ∘ p V) hy).trans hv.symm), hw.trans hw'.symm⟩
    exact ⟨x, hx, by rwa [hxy]⟩

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
private theorem eulerRV_eq_of_definablyEquivalent {k : ℕ} (U V : MuRVObject M₀ S k)
    (h : RVDefinablyEquivalent M₀ S.carrier U.carrier V.carrier) :
    𝔼rv ((muRV M₀ S).rcls U) = 𝔼rv ((muRV M₀ S).rcls V) := by
  have he := GradedScissors.rcls_eq_of_iso (C := muRV M₀ S)
    (eulerRV_stabilizationIso defSharp hmul laws sat U V h)
  have hp := congrArg (𝔼rv) he
  simp only [← GradedScissors.toRing_cls, cls_prod_rv laws sat, map_mul] at hp
  simp only [GradedScissors.toRing_cls] at hp
  apply mul_right_cancel₀ (eulerRV_fullFactor_ne_zero hv hs powers reps interpret defSharp witness lang
    semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin constRank χ hV ordinary unitLine)
  exact mul_right_cancel₀ (eulerRV_pointFactor_ne_zero hv hs powers reps interpret defSharp witness lang
    semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin constRank χ hV ordinary unitLine) hp

private theorem definablyEquivalent_of_relation {I I' : Type} {D : Set (I → RV0 O)}
    {E : Set (I' → RV0 O)} {R : Set (I ⊕ I' → RV0 O)} (hR : isRVSet M₀ S R)
    (hmem : ∀ w ∈ R, w ∘ Sum.inl ∈ D ∧ w ∘ Sum.inr ∈ E)
    (hf : ∀ x : D, ∃! y : E, Sum.elim x.val y.val ∈ R)
    (hg : ∀ y : E, ∃! x : D, Sum.elim x.val y.val ∈ R) :
    RVDefinablyEquivalent M₀ S.carrier D E := by
  classical
  let f (x : D) : E := (hf x).exists.choose
  have hF (x : D) : Sum.elim x.val (f x).val ∈ R := (hf x).exists.choose_spec
  let e := Equiv.ofBijective f ⟨fun x x' h => by
    obtain ⟨u, _, hu⟩ := hg (f x)
    exact (hu _ (hF x)).trans (hu _ (by rw [h]; exact hF x')).symm, fun y => by
    obtain ⟨x, hx, _⟩ := hg y
    obtain ⟨z, _, hz⟩ := hf x
    exact ⟨x, (hz _ (hF x)).trans (hz _ hx).symm⟩⟩
  refine ⟨e, ?_⟩
  change isRVSet M₀ S {w : I ⊕ I' → RV0 O |
    ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}
  convert hR using 1
  ext w
  constructor
  · rintro ⟨x, hx, hy⟩
    have hw : Sum.elim x.val (f x).val = w := funext fun i => by
      cases i with
      | inl i => exact congrFun hx i
      | inr i => exact congrFun hy i
    exact hw ▸ hF x
  · intro hw
    obtain ⟨hx, hy⟩ := hmem w hw
    let x : D := ⟨w ∘ Sum.inl, hx⟩
    let y : E := ⟨w ∘ Sum.inr, hy⟩
    have hxy : Sum.elim x.val y.val = w := funext fun i => by cases i <;> rfl
    have hxyR : Sum.elim x.val y.val ∈ R := by rw [hxy]; exact hw
    obtain ⟨z, _, hz⟩ := hf x
    exact ⟨x, rfl, congrArg Subtype.val ((hz _ (hF x)).trans (hz y hxyR).symm)⟩

section BlowupCarriers

variable {k : ℕ}
variable (U : MuRVObject (canonicalStructure (L := J) O hO.out P) S k)
variable (t : Aperture (L := J) (P := P) (S := S) U)

local notation "N" => Fin (U.arity + 2)
local notation "baseCoord" => Fin.castAdd 2
local notation "multCoord" => Fin.natAdd U.arity (0 : Fin 2)
local notation "tagCoord" => Fin.natAdd U.arity (1 : Fin 2)
local notation "zeroAperture" => Aperture.zero (L := J) (P := P) (S := S) U
local notation "rayCarrier" => blowupCarrier (L := J) (P := P) (S := S) U zeroAperture
local notation "annCarrier" => blowupCarrier (L := J) (P := P) (S := S) U t

private theorem blowupTuple_eq {w w' : N → RV0 O}
    (hbase : w ∘ baseCoord = w' ∘ baseCoord) (hval : w multCoord = w' multCoord)
    (htag : w tagCoord = w' tagCoord) : w = w' := by
  funext i
  refine Fin.addCases (fun j => congrFun hbase j) (fun j => ?_) i
  fin_cases j
  · exact hval
  · exact htag

private theorem mem_blowupCarrier_iff {w : N → RV0 O} {x : U.carrier}
    (hx : x.val = w ∘ baseCoord) : w ∈ annCarrier ↔
      (w multCoord, w tagCoord) ∈ multiplierSet O (t.point x) := by
  constructor
  · rintro ⟨y, hy, hm⟩
    rwa [show y = x from Subtype.ext (hy.trans hx.symm)] at hm
  · exact fun hm => ⟨x, hx, hm⟩

private theorem mem_fullBlowupRay {w : N → RV0 O} {x : U.carrier}
    (hx : x.val = w ∘ baseCoord) : w ∈ rayCarrier ↔
      w multCoord ≠ 0 ∧ unsignedValue O (w multCoord) < 1 ∧ w tagCoord = 1 := by
  rw [mem_blowupCarrier_iff U zeroAperture hx]
  simp [Aperture.zero, multiplierSet]

private theorem mem_smallerBlowupRay (ht : ∀ x : U.carrier, t.point x ≠ 0)
    {w : N → RV0 O} {x : U.carrier}
    (hx : x.val = w ∘ baseCoord) :
    w ∈ rayCarrier \ annCarrier ↔
      w multCoord ≠ 0 ∧ unsignedValue O (w multCoord) < unsignedValue O (t.point x) ∧
        w tagCoord = 1 := by
  classical
  rw [mem_sdiff, mem_fullBlowupRay U hx, mem_blowupCarrier_iff U t hx,
    multiplierSet, ite_neg_eq (ht x)]
  change (_ ∧ ¬ (_ ∨ _)) ↔ _
  constructor
  · rintro ⟨⟨hn, hlt, he⟩, h⟩
    exact ⟨hn, lt_of_not_ge fun hle => h (Or.inl ⟨hn, hle, hlt, he⟩), he⟩
  · rintro ⟨hn, hlt, he⟩
    refine ⟨⟨hn, hlt.trans_le (t.nonneg x), he⟩, ?_⟩
    rintro (⟨_, hge, _, _⟩ | ⟨_, h0⟩)
    · exact (not_lt_of_ge hge) hlt
    · exact rv_one_ne_zero (he.symm.trans h0)

private theorem mem_markedBlowup (ht : ∀ x : U.carrier, t.point x ≠ 0)
    {w : N → RV0 O} {x : U.carrier}
    (hx : x.val = w ∘ baseCoord) :
    w ∈ annCarrier \ rayCarrier ↔
      w multCoord = markedPoint O (t.point x) ∧ w tagCoord = 0 := by
  classical
  rw [mem_sdiff, mem_fullBlowupRay U hx, mem_blowupCarrier_iff U t hx,
    multiplierSet, ite_neg_eq (ht x)]
  change ((_ ∨ _) ∧ ¬ _) ↔ _
  constructor
  · rintro ⟨h | h, hn⟩
    · exact (hn ⟨h.1, h.2.2.1, h.2.2.2⟩).elim
    · exact h
  · intro h
    exact ⟨Or.inr h, fun hh => rv_one_ne_zero (hh.2.2.symm.trans h.2)⟩

private theorem isRVSet_rayMultiplication :
    isRVSet M₀ S {w : N ⊕ N → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∘ baseCoord ∧
      w (.inr multCoord) = t.point x * w (.inl multCoord)} := by
  have hGraph : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => t.point x) = w ∘ Sum.inr} :=
    t.graph
  let p : Fin U.arity ⊕ Fin 1 → (N ⊕ N) ⊕ Fin 1 :=
    Sum.elim (fun i => .inl (.inl (baseCoord i))) Sum.inr
  have h := isRVSet_project (M := M₀) (S := S) (isRVSet_inter (isRVSet_precomp p hGraph)
    (isRVSet_mul (S := S) (.inr 0 : (N ⊕ N) ⊕ Fin 1) (.inl (.inl multCoord))
      (.inl (.inr multCoord))))
  convert h using 1
  ext w
  change (∃ x : U.carrier, x.val = w ∘ Sum.inl ∘ baseCoord ∧
      w (.inr multCoord) = t.point x * w (.inl multCoord)) ↔
    ∃ z : Fin 1 → RV0 O, (∃ x : U.carrier, x.val = w ∘ Sum.inl ∘ baseCoord ∧
      (fun _ : Fin 1 => t.point x) = z) ∧ w (.inr multCoord) = z 0 * w (.inl multCoord)
  constructor
  · rintro ⟨x, hx, hm⟩
    exact ⟨fun _ => t.point x, ⟨x, hx, rfl⟩, hm⟩
  · rintro ⟨z, ⟨x, hx, hz⟩, hm⟩
    exact ⟨x, hx, (congrFun hz 0).symm ▸ hm⟩

private theorem fullRay_equivalent_smaller (ht : ∀ x : U.carrier, t.point x ≠ 0)
    (hD : isRVSet M₀ S rayCarrier) (hE : isRVSet M₀ S (rayCarrier \ annCarrier)) :
    RVDefinablyEquivalent M₀ S.carrier rayCarrier (rayCarrier \ annCarrier) := by
  let D : Set (N → RV0 O) := rayCarrier
  let E : Set (N → RV0 O) := D \ annCarrier
  let R : Set (N ⊕ N → RV0 O) := {w | (w ∘ Sum.inl ∈ D ∧ w ∘ Sum.inr ∈ E) ∧
    (∀ i, w (.inl (baseCoord i)) = w (.inr (baseCoord i))) ∧
      (∃ x : U.carrier, x.val = w ∘ Sum.inl ∘ baseCoord ∧
        w (.inr multCoord) = t.point x * w (.inl multCoord))}
  have hEq : isRVSet M₀ S {w : N ⊕ N → RV0 O |
      ∀ i, w (.inl (baseCoord i)) = w (.inr (baseCoord i))} := by
    convert isRVSet_iInter (fun i : Fin U.arity =>
      isRVSet_eq (S := S) (.inl (baseCoord i) : N ⊕ N) (.inr (baseCoord i))) using 1
    ext w
    simp
  have hR : isRVSet M₀ S R :=
    ((isRVSet_precomp Sum.inl hD).inter (isRVSet_precomp Sum.inr hE)).inter
      (hEq.inter (isRVSet_rayMultiplication U t))
  refine definablyEquivalent_of_relation hR (fun _ hw => hw.1) ?_ ?_
  · intro w
    let x := blowupBase (L := J) (S := S) U zeroAperture w
    have hx := blowupBase_val (L := J) (S := S) U zeroAperture w
    have hs := (mem_fullBlowupRay U hx).mp w.property
    let z := combine x.val ![t.point x * w.val multCoord, 1]
    have hz : x.val = z ∘ baseCoord := (combine_comp_castAdd _ _).symm
    have hmul : z multCoord = t.point x * w.val multCoord := combine_natAdd _ _ _
    have htag : z tagCoord = 1 := combine_natAdd _ _ _
    have hsm : z ∈ E := (mem_smallerBlowupRay U t ht hz).mpr ⟨
      by rw [hmul]; exact mul_ne_zero (ht x) hs.1, by
        rw [hmul, map_mul]
        exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (unsignedValue_ne_zero O (ht x))) hs.2.1,
      htag⟩
    let y : E := ⟨z, hsm⟩
    refine ⟨y, ⟨⟨w.property, y.property⟩, fun i => congrFun (hx.symm.trans hz) i,
      x, hx, hmul⟩, ?_⟩
    rintro y' ⟨_, he, x', hx', hm'⟩
    have heq : x' = x := Subtype.ext (hx'.trans hx.symm)
    subst x'
    apply Subtype.ext
    apply blowupTuple_eq U
    · exact (funext he).symm.trans (hx.symm.trans hz)
    · exact hm'.trans hmul.symm
    · exact ((mem_smallerBlowupRay U t ht (hx.trans (funext he))).mp y'.property).2.2.trans
        htag.symm
  · intro y
    let x := blowupBase (L := J) (S := S) U zeroAperture ⟨y.val, y.property.1⟩
    have hx : x.val = y.val ∘ baseCoord := blowupBase_val (L := J) (S := S) U zeroAperture _
    have hs := (mem_smallerBlowupRay U t ht hx).mp y.property
    let z := combine x.val ![(t.point x)⁻¹ * y.val multCoord, 1]
    have hz : x.val = z ∘ baseCoord := (combine_comp_castAdd _ _).symm
    have hmul : z multCoord = (t.point x)⁻¹ * y.val multCoord := combine_natAdd _ _ _
    have htag : z tagCoord = 1 := combine_natAdd _ _ _
    have hsmall : z ∈ D := (mem_fullBlowupRay U hz).mpr ⟨
      by rw [hmul]; exact mul_ne_zero (inv_ne_zero (G₀ := RV0 O) (ht x)) hs.1, by
        rw [hmul, map_mul, unsignedValue_inv, inv_mul_lt_iff₀
          (zero_lt_iff.mpr (unsignedValue_ne_zero O (ht x))), mul_one]
        exact hs.2.1,
      htag⟩
    let w : D := ⟨z, hsmall⟩
    have hsc : y.val multCoord = t.point x * w.val multCoord := by
      change y.val multCoord = t.point x * z multCoord
      rw [hmul, mul_inv_cancel_left₀ (G₀ := RV0 O) (ht x)]
    refine ⟨w, ⟨⟨w.property, y.property⟩, fun i => congrFun (hz.symm.trans hx) i,
      x, hz, hsc⟩, ?_⟩
    rintro w' ⟨_, he, x', hx', hm'⟩
    have hb : x.val = w'.val ∘ baseCoord := hx.trans (funext he).symm
    have heq : x' = x := Subtype.ext (hx'.trans hb.symm)
    subst x'
    apply Subtype.ext
    apply blowupTuple_eq U
    · exact hb.symm.trans hz
    · have hm := congrArg (fun r : RV0 O => (t.point x)⁻¹ * r) (hm'.symm.trans hsc)
      simpa only [Sum.elim_inl, inv_mul_cancel_left₀ (G₀ := RV0 O) (ht x)] using hm
    · exact ((mem_fullBlowupRay U hb).mp w'.property).2.2.trans htag.symm

private theorem markedBlowup_equivalent (ht : ∀ x : U.carrier, t.point x ≠ 0)
    (hD : isRVSet M₀ S (annCarrier \ rayCarrier)) :
    RVDefinablyEquivalent M₀ S.carrier (annCarrier \ rayCarrier) U.carrier := by
  let D : Set (N → RV0 O) := annCarrier \ rayCarrier
  let R : Set (N ⊕ Fin U.arity → RV0 O) := {w |
    (w ∘ Sum.inl ∈ D ∧ w ∘ Sum.inr ∈ U.carrier) ∧
      ∀ i, w (.inl (baseCoord i)) = w (.inr i)}
  have he : isRVSet M₀ S {w : N ⊕ Fin U.arity → RV0 O |
      ∀ i, w (.inl (baseCoord i)) = w (.inr i)} := by
    convert isRVSet_iInter (fun i : Fin U.arity =>
      isRVSet_eq (S := S) (.inl (baseCoord i) : N ⊕ Fin U.arity) (.inr i)) using 1
    ext w
    simp
  have hR : isRVSet M₀ S R :=
    ((isRVSet_precomp Sum.inl hD).inter (isRVSet_precomp Sum.inr U.definable)).inter he
  refine definablyEquivalent_of_relation hR (fun _ hw => hw.1) ?_ ?_
  · intro w
    let x := blowupBase (L := J) (S := S) U t ⟨w.val, w.property.1⟩
    have hx : x.val = w.val ∘ baseCoord := blowupBase_val (L := J) (S := S) U t _
    exact ⟨x, ⟨⟨w.property, x.property⟩, fun i => (congrFun hx i).symm⟩,
      fun x' h => Subtype.ext ((funext h.2).symm.trans hx.symm)⟩
  · intro x
    let w := combine x.val ![markedPoint O (t.point x), 0]
    have hx : x.val = w ∘ baseCoord := (combine_comp_castAdd _ _).symm
    have hv' : w multCoord = markedPoint O (t.point x) := combine_natAdd _ _ _
    have he' : w tagCoord = 0 := combine_natAdd _ _ _
    have hw : w ∈ D := (mem_markedBlowup U t ht hx).mpr ⟨hv', he'⟩
    refine ⟨⟨w, hw⟩, ⟨⟨hw, x.property⟩, fun i => (congrFun hx i).symm⟩, ?_⟩
    intro w' h
    have hx' : x.val = w'.val ∘ baseCoord := (funext h.2).symm
    have h' := (mem_markedBlowup U t ht hx').mp w'.property
    exact Subtype.ext (blowupTuple_eq U (hx'.symm.trans hx)
      (h'.1.trans hv'.symm) (h'.2.trans he'.symm))

end BlowupCarriers

include laws sat in
private theorem muRV_rcls_restrict_add {k : ℕ} (U : MuRVObject M₀ S k)
    {A B : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hdisj : Disjoint A B)
    (hcover : A ∪ B = U.carrier) :
    (muRV M₀ S).rcls U =
      (muRV M₀ S).rcls (U.restrict A hA hAU) +
      (muRV M₀ S).rcls (U.restrict B hB hBU) := by
  apply GradedScissors.rcls_eq_add (C := muRV M₀ S)
  exact ⟨A, B, hA, hB, hAU, hBU, hdisj, hcover, MuRVObject.isomorphic_refl laws sat _,
    MuRVObject.isomorphic_refl laws sat _⟩

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Remark 5.27**: `𝔼^db` takes the same value on `U` and on an annular elementary blowup `U♭`
of `U` whose aperture may vary with the point. -/
theorem eulerRetractionDB_elementaryBlowup {d : ℕ} (U Ub : (muRVdb M₀ S).Obj (d + 1))
    (j : Fin (d + 1)) (hj : FiniteDelete U.1 j) (t : Aperture U.1) (ht : t.IsAnnular)
    (hUb : Ub.1 = elementaryBlowup U.1 j hj t) :
    𝔼db (muRVdbToGamma S ((muRVdb M₀ S).rcls Ub)) =
      𝔼db (muRVdbToGamma S ((muRVdb M₀ S).rcls U)) := by
  suffices h : 𝔼rv ((muRV M₀ S).rcls Ub.1) = 𝔼rv ((muRV M₀ S).rcls U.1) by
    simpa only [muRVdbToGamma_rcls, eulerRetractionDB, RingHom.comp_apply, dbToRV_rcls,
      muRVToGammaRV_rcls] using h
  rw [hUb]
  let W := elementaryBlowup U.1 j hj t
  let D := elementaryBlowup U.1 j hj (Aperture.zero U.1)
  let C := D.carrier ∩ W.carrier
  have hC : isRVSet M₀ S C := D.definable.inter W.definable
  let C₁ := D.restrict C hC inter_subset_left
  let C₂ := W.restrict C hC inter_subset_right
  let E := D.restrict (D.carrier \ W.carrier)
    (D.definable.inter (isRVSet_compl W.definable)) sdiff_subset
  let M := W.restrict (W.carrier \ D.carrier)
    (W.definable.inter (isRVSet_compl D.definable)) sdiff_subset
  have hcmp (X Y : MuRVObject M₀ S (d + 1))
      (h : RVDefinablyEquivalent M₀ S.carrier X.carrier Y.carrier) :
      𝔼rv ((muRV M₀ S).rcls X) = 𝔼rv ((muRV M₀ S).rcls Y) :=
    eulerRV_eq_of_definablyEquivalent hv hs powers reps interpret defSharp witness lang semi
      affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
      smooth T separate hmul omin constRank χ hV ordinary unitLine X Y h
  have h₁ : (muRV M₀ S).rcls D = (muRV M₀ S).rcls C₁ + (muRV M₀ S).rcls E := by
    refine muRV_rcls_restrict_add laws sat D hC E.definable inter_subset_left sdiff_subset
      (disjoint_sdiff_right.mono_left inter_subset_right) ?_
    ext x
    simp only [C, E, MuRVObject.restrict, restrictRVObject, mem_union, mem_sdiff, mem_inter_iff]
    tauto
  have h₂ : (muRV M₀ S).rcls W = (muRV M₀ S).rcls C₂ + (muRV M₀ S).rcls M := by
    refine muRV_rcls_restrict_add laws sat W hC M.definable inter_subset_right sdiff_subset
      (disjoint_sdiff_right.mono_left inter_subset_left) ?_
    ext x
    simp only [C, M, MuRVObject.restrict, restrictRVObject, mem_union, mem_sdiff, mem_inter_iff]
    tauto
  have hray := hcmp D E (fullRay_equivalent_smaller U.1 t ht D.definable E.definable)
  have hshell : 𝔼rv ((muRV M₀ S).rcls C₁) = 0 := by
    rw [h₁, map_add] at hray
    exact add_right_cancel (hray.trans (zero_add _).symm)
  have hsame := hcmp C₂ C₁ ⟨Equiv.refl _, definable_identity_label M₀ S hC⟩
  have hmark := hcmp M U.1 (markedBlowup_equivalent U.1 t ht M.definable)
  change 𝔼rv ((muRV M₀ S).rcls W) = _
  rw [h₂, map_add, hsame, hshell, zero_add, hmark]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Remark 5.27: `𝔼^db` vanishes on the image of `J_var`.** -/
theorem remark_5_27_eulerDB : ∀ x ∈ Jvar S, 𝔼db (muRVdbToGamma S x) = 0 := by
  let E := (𝔼db).comp (muRVdbToGamma S)
  have hker : Jvar S ≤ RingHom.ker E := by
    apply Ideal.span_le.mpr
    rintro _ ⟨d, U, Ub, j, hj, t, ht, hUb, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub, sub_eq_zero]
    exact eulerRetractionDB_elementaryBlowup hv hs powers reps interpret defSharp witness lang semi
      affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
      smooth T separate hmul omin constRank χ hV ordinary unitLine U Ub j hj t ht hUb
  exact fun _ hx => RingHom.mem_ker.mp (hker hx)

end IntegrationTCVF.Section5
