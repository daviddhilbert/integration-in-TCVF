module

public import TCVFSection3.RetractionTarget
public import TCVFSection3.ResidueEulerMap
public import TCVFSection3.Proposition319
import all Section4.ValuePullback

/-!
# §3.2 · The bilinearity of `φ × λ^ι` over `K₊ μΓ^c[*]`

With `λ^ι = λ` composed with `X ↦ -X` (`lambdaIotaHom`), the maps `φ : K₊ μΓRES[*] → B` and
`λ^ι : K₊ μΓ[*] → B` agree on `K₊ μΓ^c[*]` (`phi_comp_finite`): a finite object is a sum of single
points, the image in `K₊ μΓRES[*]` of a single point `({α}, ω)` of degree `k` is the atom
`({α}^♯, ω)`, a translate of `(K⁺)^k`, whose image under `φ` is `χ(K⁺)^k p_{|ω Π α|} X^k`, and
`λ([{α}, ω]) = p_{|ω Π α|} X^k` (`lamFun_singlePoint` computes the function `p_{|ω Π α|}`); the
two sides are compared on a single point in `phi_lambda_singlePoint`. This uses the first paper's
hypothesis that the Euler characteristic of the residue field has the value `-1` on the unit line
`K⁺` (the hypothesis `unitLine`, as in its Lemma 4.22). In degree `0` both sides are the point
`p_ω` of `ℤΓ`.

So `φ ⊗ λ^ι` is defined on the tensor product over `K₊ μΓ^c[*]` (`phiLambda`), with
`phiLambda (a ⊗ b) = φ(a) λ^ι(b)`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set Polynomial
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### The signed Euler characteristic of a point -/

section SignedPoint

variable {JG : Language} [JG.Structure (Additive O.ValueGroupˣ)]
  (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A point has the signed Euler characteristic `1`. -/
theorem signedChi_singleton {k : ℕ} (α : Fin k → SignedValueGroup O) :
    signedChi χ ({α} : Set (Fin k → SignedValueGroup O)) = 1 := by
  classical
  unfold signedChi
  rw [Finset.sum_eq_single (signPattern α) (fun b _ hb => ?_)
      (fun h => absurd (Finset.mem_univ _) h)]
  · have e : stratum (signPattern α) ({α} : Set (Fin k → SignedValueGroup O)) = {absTuple α} := by
      ext y
      simp only [mem_singleton_iff]
      change (fun i => ((signPattern α i, (y i).toMul) : SignedValueGroup O)) = α ↔ _
      constructor
      · intro h
        funext i
        exact congrArg (fun p : SignedValueGroup O => Additive.ofMul p.2) (congrFun h i)
      · rintro rfl
        funext i
        rfl
    rw [e]
    exact χ.chi_singleton _
  · have e : stratum b ({α} : Set (Fin k → SignedValueGroup O)) = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      intro h
      change (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) = α at h
      exact hb (funext fun i => congrArg Prod.fst (congrFun h i))
    rw [e]
    exact χ.chi_empty

end SignedPoint

/-! ### `λ` of a single point -/

section LambdaPoint

variable [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)}

attribute [local instance] lambdaRingAdditiveStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] [Field F]
  [Module F (Additive O.ValueGroupˣ)] in
/-- `λ` of a single point `({α}, ω)` is the characteristic function of `|ω Π α|`. -/
theorem lamFun_singlePoint {k : ℕ} (sp : SinglePoint (JS := JS) A k) (x : Additive O.ValueGroupˣ) :
    sp.obj.lamFun χ x =
      if Additive.ofMul (sp.obj.data.formAt sp.pt * ∏ i, sp.pt.2.val i).2 = x then 1 else 0 := by
  classical
  unfold MuValueObject.lamFun
  refine (Fintype.sum_eq_single (sp.pt.1 : Fin sp.obj.tags) fun t ht => ?_).trans ?_
  rotate_left
  · by_cases hx : Additive.ofMul (sp.obj.data.formAt sp.pt * ∏ i, sp.pt.2.val i).2 = x
    · rw [ite_pos_eq hx]
      have e : sp.obj.levelSet sp.pt.1 x = {sp.pt.2.val} := by
        ext y
        simp only [mem_singleton_iff]
        constructor
        · rintro ⟨hy, -⟩
          exact (sp.mem_piece hy).2
        · rintro rfl
          refine ⟨sp.pt.2.property, ?_⟩
          rw [← hx]
          rfl
      rw [e]
      exact signedChi_singleton χ _
    · rw [ite_neg_eq hx]
      have e : sp.obj.levelSet sp.pt.1 x = ∅ := by
        ext y
        simp only [mem_empty_iff_false, iff_false]
        rintro ⟨hy, hyx⟩
        have hp : (⟨sp.pt.1, ⟨y, hy⟩⟩ : sp.obj.data.points) = sp.pt := sp.eq_pt _
        apply hx
        rw [← hyx]
        unfold MuValueObject.tau
        rw [show (⟨y, hy⟩ : sp.obj.piece sp.pt.1) = sp.pt.2 from
          Subtype.ext (congrArg (fun q : sp.obj.data.points => (q.2 : Fin k → SignedValueGroup O))
              hp)]
        rfl
      rw [e]
      exact signedChi_empty χ
  · have e : sp.obj.levelSet t x = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨hy, -⟩
      exact ht (sp.mem_piece hy).1
    rw [e]
    exact signedChi_empty χ

end LambdaPoint


/-! ### The bilinearity -/

section Bilinear

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {Gm : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ Gm)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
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
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- **`λ^ι = λ` followed by `X ↦ -X`.** -/
@[expose]
def lambdaIotaHom : (muGamma (J := JS) A F).Semiring →+* lambdaTarget χ hV :=
  (lambdaInvolution χ hV).comp (lambdaHom defSharp witness base hmul χ interpret hV)

include interpret defSharp witness base hmul laws sat neg hres trace cells smooth separate in
omit [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- **`φ` and `λ^ι` agree on a single point.** -/
theorem phi_lambda_singlePoint
    (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1) {k : ℕ}
    (sp : SinglePoint (JS := JS) A k) :
    phiHom χ hV T separate witness ordinary base
        (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
          separate hmul (fcls F sp.obj sp.isFinite)) =
      lambdaIotaHom χ hV interpret defSharp witness base hmul
        (GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => MuValueObject.IsFinite U)
          (fcls F sp.obj sp.isFinite)) := by
  classical
  let ω := sp.obj.data.formAt sp.pt
  let α := sp.pt.2.val
  let atom : (muGammaRES M₀ S).Obj k := ⟨atomObject defSharp sp.definable ω
    (definable_formAt_singleton sp.obj sp.pt sp.definable),
    atomObject_isResidue defSharp sp.definable _ _⟩
  have hw : ∀ x, atom.1.weightAt x ∈ ({weightClass O k (ω * ∏ i, α i)} : Finset _) := fun x => by
    rw [atomObject_weightAt defSharp sp.definable ω _ x]
    exact Finset.mem_singleton_self _
  have hwe : weightEulerObj T separate witness ordinary (weightClass O k (ω * ∏ i, α i)) atom =
      (-1 : ℤ) ^ k := by
    rw [weightEulerObj_atom defSharp (ones_definable hmul 1) T separate witness ordinary,
      ite_pos_eq rfl, unitLine]
  have hwsP : weightSum T separate witness ordinary atom (pointVal Gm) =
      (-1 : ℤ) ^ k • pointVal Gm (weightClass O k (ω * ∏ i, α i)) := by
    rw [weightSum_eq T separate witness ordinary atom _ _ hw, Finset.sum_singleton, hwe]
  have hwsA : weightSum T separate witness ordinary atom (absPoint χ hV) =
      (-1 : ℤ) ^ k • absPoint χ hV (weightClass O k (ω * ∏ i, α i)) := by
    rw [weightSum_eq T separate witness ordinary atom _ _ hw, Finset.sum_singleton, hwe]
  -- a point of the atom gives the membership of the weight in the base
  obtain ⟨a, ha, -⟩ := exists_base_point_sharp defSharp witness sp.definable
  have hmem : Additive.ofMul (ω * ∏ i, α i).2 ∈ Gm := by
    have h := MuGammaRVObject.weight_mem_base T separate witness (G := Gm.toAddSubgroup) base atom.1
        atom.2 ⟨a, ha⟩
    rwa [atomObject_weightAt, weightClass_snd] at h
  rw [muGammaFiniteToRES_single, phiHom_cls, finiteInclusion_cls]
  unfold lambdaIotaHom
  rw [RingHom.comp_apply, lambdaHom_cls]
  apply Subtype.ext
  apply Prod.ext
  · change phiDeg0 T separate witness ordinary atom = sp.obj.deg0 Gm
    by_cases hk : k = 0
    · subst hk
      unfold phiDeg0
      rw [ite_pos_eq rfl, hwsP, MuValueObject.deg0_eq_sum_points, pow_zero, one_smul,
          weightClass_zero,
        Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      have : Unique sp.obj.data.points := ⟨⟨sp.pt⟩, sp.eq_pt⟩
      rw [Fintype.sum_unique, show (default : sp.obj.data.points) = sp.pt from sp.eq_pt _]
    · unfold phiDeg0
      rw [ite_neg_eq hk, sp.obj.deg0_of_ne hk]
  · change monomial k (phiFn χ hV T separate witness ordinary atom) =
      (monomial k (sp.obj.lamE hmul χ interpret hV)).comp (-X)
    rw [monomial_comp_neg]
    congr 1
    unfold phiFn
    rw [hwsA, absPoint_weightClass, absPoint_of_mem χ hV hmem]
    congr 1
    ext x
    rw [EulerFn.pt_toFun]
    change _ = sp.obj.lamFun χ x
    rw [lamFun_singlePoint χ sp x]
    by_cases hx : x = Additive.ofMul (ω * ∏ i, α i).2
    · rw [ite_pos_eq hx, ite_pos_eq hx.symm]
    · rw [ite_neg_eq hx, ite_neg_eq fun h => hx h.symm]

include interpret defSharp witness base hmul laws sat neg hres trace cells smooth separate in
omit [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- **`φ ∘ ι = λ^ι ∘ incl` on `K₊ μΓ^c[*]`**: the pair `(φ, λ^ι)` is balanced over `K₊ μΓ^c[*]`. -/
theorem phi_comp_finite
    (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1) :
    (phiHom χ hV T separate witness ordinary base).comp
        (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
          separate hmul) =
      (lambdaIotaHom χ hV interpret defSharp witness base hmul).comp
        (GradedScissors.fullInclusion (muGamma (J := JS) A F)
            (fun U => MuValueObject.IsFinite U)) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨n, s, rfl⟩ := exists_sum_singlePoints hmul interpret defSharp witness base x
  simp only [RingHom.comp_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => phi_lambda_singlePoint χ hV interpret defSharp witness base
    hmul laws sat neg hres trace cells smooth T separate ordinary unitLine (s i).2

/-- **The homomorphism `φ ⊗ λ^ι`** on `K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*]`. -/
@[expose]
def phiLambda (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    (muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
        (muGamma (J := JS) A F).Semiring →+* lambdaTarget χ hV :=
  letI := finiteValueCommSemiring F hmul
  letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  letI : Algebra (muGammaFinite (J := JS) A F).Semiring (lambdaTarget χ hV) :=
    ((phiHom χ hV T separate witness ordinary base).comp
      (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
        separate hmul)).toAlgebra
  (Algebra.TensorProduct.lift
    ({ phiHom χ hV T separate witness ordinary base with commutes' := fun _ => rfl } :
      (muGammaRES M₀ S).Semiring →ₐ[(muGammaFinite (J := JS) A F).Semiring] lambdaTarget χ hV)
    ({ lambdaIotaHom χ hV interpret defSharp witness base hmul with
        commutes' := fun c => (RingHom.congr_fun (phi_comp_finite χ hV interpret defSharp witness
          base hmul laws sat neg hres trace cells smooth T separate ordinary unitLine) c).symm } :
      (muGamma (J := JS) A F).Semiring →ₐ[(muGammaFinite (J := JS) A F).Semiring]
        lambdaTarget χ hV)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem phiLambda_tmul (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)
    (a : (muGammaRES M₀ S).Semiring) (b : (muGamma (J := JS) A F).Semiring) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    phiLambda χ hV interpret defSharp witness base hmul laws sat neg hres trace cells smooth T
        separate ordinary unitLine (a ⊗ₜ b) =
      phiHom χ hV T separate witness ordinary base a *
        lambdaIotaHom χ hV interpret defSharp witness base hmul b :=
  rfl

end Bilinear

end IntegrationTCVF.Section3
