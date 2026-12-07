module

public import TCVFSection3.PhiLambda
public import TCVFSection3.Remark324Forcing
import all Section4.ValuePullback
import all Section4.SignedValueGeneration

/-!
# Proposition 3.23 · The retractions `𝔼_g`, `𝔼_b`

Let `B = ℤΓ ⊕ X fn(|Γ|, ℤ)[X]` and `I = ((p₀ + 2q₀) X)` (`RetractionTarget`). By Proposition 3.19
(`muGammaD_bijective`) and the bilinearity of `φ × λ^ι` over `K₊ μΓ^c[*]` (`PhiLambda`),
`(φ ⊗ λ^ι) ∘ μΓD⁻¹ : K₊ μΓRV[*] → B` is a homomorphism of semirings (`eulerRetractionSemiring`),
and it extends to the Grothendieck ring (`GradedScissors.ringLift`). Composed with the quotient
map, this is the homomorphism `𝔼 : K μΓRV[*] → B / I` of Proposition 3.23 (`eulerRetraction`), for
the given Euler characteristic `χ` of `|Γ|`: `𝔼_g` for the geometric one (`χ(0, ∞) = -1`) and `𝔼_b`
for the bounded one (`χ(0, ∞) = 0`).

* `𝔼` agrees with `φ` on `K₊ μΓRES[*]` (`prop_3_23_residue`), since `μΓD⁻¹([U]) = [U] ⊗ 1`.
* `𝔼(P) = 0` in `B / I` (`prop_3_23_P`): `μΓD⁻¹` sends the lift of an object of `μΓ` to `1 ⊗` its
  class (`eulerRetractionSemiring_sharp`); `K⁺` and `RV°°` are the lifts of the point `1` and of
  the value object `rvooVal` on `{α ∈ Γ : |α| < 1}`, and `[1] = -[K⁺]` (`rcls_Tobj_add_one`).
  So before the quotient `[K⁺]`, `[1]` and `[RV°°]` go to `-p₀ X`, `p₀ X` and `-2 q₀ X`, and `P`
  goes to `(p₀ + 2q₀) X`, the generator of `I`; its image `𝔼(P)` in `B / I` is `0`.
* `𝔼_g(gh) = 2 p₀ X ≠ 0` and `𝔼_b(gh) = 0` for `gh = [(RV°°, 1/vrv)]`
  (`prop_3_23_gh_geometric`, `prop_3_23_gh_bounded`): `λ(gh)` is `χ(RV°°) p₀ = 2 χ(0, ∞) p₀`.
* `𝔼` is graded (`prop_3_23_graded`): by Lemma 3.17 the class of an object of `μΓRV[k]` is a sum
  of products `[(U', 1)] · [(I, σ)^♯]` with `U'` of degree `k'` and `I` of degree `k - k'`, sent to
  `φ_{U'} X^{k'} · λ^ι_I X^{k - k'}`. As `B / I` vanishes in degrees at least two
  (`prop_3_23_vanish`), so does `𝔼` (`eulerRetraction_rcls_of_two_le`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set Polynomial
open GeneralizedEuler.Section4.Polyhedral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

/-! ### Homomorphisms from the Grothendieck ring -/

namespace GradedScissors

universe u

variable (C : GradedScissors.{u}) {R : Type*} [_root_.Ring R]

/-- A homomorphism of semirings from `K₊ C[*]` to a ring extends to the Grothendieck ring
`K C[*]`. -/
@[expose]
def ringLift (f : C.Semiring →+* R) : C.Ring →+* R :=
  (ringConGen (C.Rel ℤ)).lift
    (FreeAlgebra.lift ℤ (fun g : C.Generator => f (C.cls g.2))).toRingHom
    (RingCon.ringConGen_le.mpr fun a b h => by
      change FreeAlgebra.lift ℤ _ a = FreeAlgebra.lift ℤ _ b
      cases h with
      | iso U V h => simpa using congrArg f (cls_eq_of_iso h)
      | empty U h => simpa using congrArg f (cls_eq_zero h)
      | unit U h => simpa using congrArg f (cls_eq_one h)
      | cut U V W h => simpa using congrArg f (cls_eq_add h)
      | prod U V W h => simpa using congrArg f (cls_eq_mul h))

theorem ringLift_rcls (f : C.Semiring →+* R) {k : ℕ} (U : C.Obj k) :
    C.ringLift f (C.rcls U) = f (C.cls U) := by
  simp [ringLift, rcls]

theorem ringLift_toRing (f : C.Semiring →+* R) (x : C.Semiring) :
    C.ringLift f (C.toRing x) = f x :=
  RingHom.congr_fun (semiringHom_ext C (f := (C.ringLift f).comp C.toRing) (g := f) fun U => by
    rw [RingHom.comp_apply, toRing_cls, ringLift_rcls]) x

end GradedScissors


variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### The value objects of `RV°°`, `K⁺` and `gh` -/

section Values

variable [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (O) in
/-- `{α ∈ Γ : |α| < 1}`, either sign: the set of signed values of the points of `RV°°`. -/
@[expose]
def rvooSet : Set (Fin 1 → SignedValueGroup O) := {x | (x 0).2 < 1}

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include interpret hV in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem rvooSet_definable : A.Definable JS (rvooSet O) := by
  apply (interpret _).mpr
  intro b
  convert (hV.lt' le_rfl (Set.DefinableFun.proj JG) (JG.definableFun_const _ Gm.zero_mem) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG {x : Fin 1 → Additive O.ValueGroupˣ | x 0 < 0})
    using 1
  ext x
  exact Iff.rfl

include interpret hV hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem rvooForm_one_definable :
    A.Definable JS {w : Fin (1 + 1) → SignedValueGroup O |
      ∃ x : rvooSet O, x.val = Fin.init w ∧ w (Fin.last 1) = (fun _ => (1 : SignedValueGroup O))
          x} :=
  definable_constValueForm (rvooSet_definable hV interpret) 1 (gdef_one hmul)

include interpret hV hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem rvooForm_inv_definable :
    A.Definable JS {w : Fin (1 + 1) → SignedValueGroup O |
      ∃ x : rvooSet O, x.val = Fin.init w ∧ w (Fin.last 1) = (x.val 0)⁻¹} := by
  have hprod : A.Definable JS {w : Fin 2 → SignedValueGroup O | w 0 * w 1 = 1} := by
    have h := Definable.exists_of_finite (β := Fin 1)
      (((gdef_one (J := JS) (A := A) hmul).preimage_comp
        fun _ : Fin 1 => (Sum.inr 0 : Fin 2 ⊕ Fin 1)).inter
        (gdef_mul hmul (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inl 1) (Sum.inr 0)))
    convert h using 1
    ext w
    change w 0 * w 1 = 1 ↔ ∃ u : Fin 1 → SignedValueGroup O, u 0 = 1 ∧ u 0 = w 0 * w 1
    exact ⟨fun h => ⟨fun _ => 1, rfl, h.symm⟩, fun ⟨u, hu, h⟩ => h ▸ hu⟩
  have h := ((rvooSet_definable hV interpret).preimage_comp Fin.castSucc).inter hprod
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨show Fin.init w ∈ rvooSet O from hx ▸ x.property, ?_⟩
    change w 0 * w (Fin.last 1) = 1
    rw [hw, show x.val 0 = w 0 from congrFun hx 0, mul_inv_cancel]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨Fin.init w, h1⟩, rfl, ?_⟩
    change w (Fin.last 1) = (w 0)⁻¹
    exact eq_inv_of_mul_eq_one_right h2

/-- The value object of `μΓ[1]` on `{α ∈ Γ : |α| < 1}` (in Lean's order; `(0, ∞)` with both signs
in the paper's), with the volume form `1`. Its lift to `RV` has carrier `RV°°`. -/
@[expose]
def rvooVal : MuValueObject (J := JS) A 1 :=
  MuValueObject.single (rvooSet O) (rvooSet_definable hV interpret) (fun _ => 1)
    (rvooForm_one_definable hV interpret hmul)

/-- The value object of `μΓ[1]` on `{α ∈ Γ : |α| < 1}`, with the volume form `γ ↦ γ⁻¹`. Its lift
to `RV`, with carrier `RV°°`, is `gh`. -/
@[expose]
def ghVal : MuValueObject (J := JS) A 1 :=
  MuValueObject.single (rvooSet O) (rvooSet_definable hV interpret) (fun x => (x.val 0)⁻¹)
    (rvooForm_inv_definable hV interpret hmul)

theorem card_signPatterns_one : Fintype.card (Fin 1 → SignTypeˣ) = 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_one]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- `λ` of `rvooVal` is `2 q₀`. -/
theorem lamE_rvooVal :
    (rvooVal hV interpret hmul).lamE hmul χ interpret hV = (2 : ℤ) • EulerFn.lowRay 0
        Gm.toAddSubgroup.zero_mem := by
  classical
  ext x
  rw [EulerFn.zsmul_toFun, EulerFn.lowRay_toFun]
  have h1 : (∑ t, signedChi χ ((rvooVal hV interpret hmul).levelSet t x)) =
      signedChi χ ((rvooVal hV interpret hmul).levelSet ⟨0, Nat.one_pos⟩ x) := Fin.sum_univ_one _
  change ∑ t, signedChi χ ((rvooVal hV interpret hmul).levelSet t x) = _
  rw [h1]
  unfold signedChi
  have hstr (b : Fin 1 → SignTypeˣ) : stratum b ((rvooVal hV interpret hmul).levelSet
      ⟨0, Nat.one_pos⟩ x) =
      if x < 0 then {z : Fin 1 → Additive O.ValueGroupˣ | z 0 = x} else ∅ := by
    ext z
    change (∃ h : (fun i => ((b i, (z i).toMul) : SignedValueGroup O)) ∈ rvooSet O,
      Additive.ofMul ((1 : SignedValueGroup O) * ∏ i, ((b i, (z i).toMul) : SignedValueGroup O)).2 =
          x) ↔ _
    simp only [Fin.prod_univ_one, one_mul]
    split_ifs with hx
    · constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        change (z 0).toMul < 1
        rw [show z 0 = x from h]
        exact hx
    · constructor
      · rintro ⟨h1, h2⟩
        exact hx (by rw [← h2]; exact h1)
      · intro h
        exact absurd h (Set.notMem_empty _)
  simp only [hstr]
  rw [Finset.sum_const, Finset.card_univ, card_signPatterns_one]
  split_ifs with hx
  · rw [EulerCharacteristic.chi_singleton₁]
    rfl
  · rw [χ.chi_empty]
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- `λ` of `ghVal` is `2 χ(0, ∞) p₀`: the weight `γ⁻¹ γ` is `1`. -/
theorem lamE_ghVal :
    (ghVal hV interpret hmul).lamE hmul χ interpret hV = (2 * χ.rayValue) • (1 : EulerFn χ hV) := by
  classical
  ext x
  rw [EulerFn.zsmul_toFun, EulerFn.one_toFun]
  have h1 : (∑ t, signedChi χ ((ghVal hV interpret hmul).levelSet t x)) =
      signedChi χ ((ghVal hV interpret hmul).levelSet ⟨0, Nat.one_pos⟩ x) := Fin.sum_univ_one _
  change ∑ t, signedChi χ ((ghVal hV interpret hmul).levelSet t x) = _
  rw [h1]
  unfold signedChi
  have hstr (b : Fin 1 → SignTypeˣ) : stratum b ((ghVal hV interpret hmul).levelSet ⟨0, Nat.one_pos⟩
      x) =
      if x = 0 then {z : Fin 1 → Additive O.ValueGroupˣ | z 0 < 0} else ∅ := by
    ext z
    change (∃ h : (fun i => ((b i, (z i).toMul) : SignedValueGroup O)) ∈ rvooSet O,
      Additive.ofMul (((b 0, (z 0).toMul) : SignedValueGroup O)⁻¹ *
        ∏ i, ((b i, (z i).toMul) : SignedValueGroup O)).2 = x) ↔ _
    simp only [Fin.prod_univ_one, inv_mul_cancel]
    split_ifs with hx
    · constructor
      · rintro ⟨h, -⟩
        exact h
      · intro h
        exact ⟨h, hx.symm⟩
    · constructor
      · rintro ⟨-, h⟩
        exact absurd h.symm hx
      · intro h
        exact absurd h (Set.notMem_empty _)
  simp only [hstr]
  rw [Finset.sum_const, Finset.card_univ, card_signPatterns_one]
  split_ifs with hx
  · rw [χ.chi_lowerRay hV]
    simp
  · rw [χ.chi_empty]
    simp

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- `λ({1}, 1) = p₀`. -/
theorem lamE_ones : (onesObj hmul 1).lamE hmul χ interpret hV = (1 : EulerFn χ hV) := by
  classical
  ext x
  rw [EulerFn.one_toFun]
  have h1 : (∑ t, signedChi χ ((onesObj hmul 1).levelSet t x)) =
      signedChi χ ((onesObj hmul 1).levelSet ⟨0, Nat.one_pos⟩ x) := Fin.sum_univ_one _
  change ∑ t, signedChi χ ((onesObj hmul 1).levelSet t x) = _
  rw [h1]
  have hl : (onesObj hmul 1).levelSet ⟨0, Nat.one_pos⟩ x =
      if x = 0 then ({fun _ => 1} : Set (Fin 1 → SignedValueGroup O)) else ∅ := by
    ext y
    change (∃ h : y ∈ ({fun _ => 1} : Set (Fin 1 → SignedValueGroup O)),
      Additive.ofMul ((1 : SignedValueGroup O) * ∏ i, y i).2 = x) ↔ _
    split_ifs with hx
    · constructor
      · rintro ⟨h, -⟩
        exact h
      · intro h
        refine ⟨h, ?_⟩
        rw [show y = fun _ => 1 from h]
        simp [hx]
    · constructor
      · rintro ⟨h, h2⟩
        rw [show y = fun _ => 1 from h] at h2
        simp at h2
        exact absurd h2.symm hx
      · intro h
        exact absurd h (Set.notMem_empty _)
  rw [hl]
  split_ifs with hx
  · exact signedChi_singleton χ _
  · exact signedChi_empty χ

end Values

/-! ### The retraction -/

section Retraction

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

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `μΓD` as an isomorphism of `K₊ μΓ^c[*]`-algebras (Proposition 3.19). -/
@[expose]
def muGammaDEquiv :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat
      baseG neg hres trace cells smooth T separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat
      baseG neg hres trace cells smooth T separate hmul
    ((muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
      (muGamma (J := JS) A F).Semiring) ≃ₐ[(muGammaFinite (J := JS) A F).Semiring]
        (muGammaRV M₀ S).Semiring :=
  letI := finiteValueCommSemiring F hmul
  letI := residueAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  letI := rvAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  AlgEquiv.ofBijective _ (muGammaD_bijective hv hs powers reps interpret defSharp witness lang semi
    affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin constRank)

/-- `μΓD`, with all its arguments. -/
local notation "𝔻" => muGammaDEquiv hv hs powers reps interpret defSharp witness lang semi affine
    laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
    separate hmul omin constRank

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **`(φ ⊗ λ^ι) ∘ μΓD⁻¹ : K₊ μΓRV[*] → B`.** -/
@[expose]
def eulerRetractionSemiring : (muGammaRV M₀ S).Semiring →+* lambdaTarget χ hV :=
  letI := finiteValueCommSemiring F hmul
  letI := residueAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  letI := rvAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  (phiLambda χ hV interpret defSharp witness baseG hmul
      laws sat neg hres trace cells smooth T separate ordinary unitLine).comp
    (muGammaDEquiv hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g
      agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul
      omin constRank).symm.toRingEquiv.toRingHom

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.23: the homomorphism `𝔼 : K μΓRV[*] → B / I`.** -/
@[expose]
def eulerRetraction : (muGammaRV M₀ S).Ring →+* lambdaTarget χ hV ⧸ retractionIdeal χ hV :=
  (Ideal.Quotient.mk _).comp (GradedScissors.ringLift _ (eulerRetractionSemiring hv hs powers reps
    interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base
    qe gsat pull neg hres trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine))

/-- `𝔼`, with all its arguments. -/
local notation "𝔼" => eulerRetraction hv hs powers reps interpret defSharp witness lang semi affine
    laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
    separate hmul omin constRank χ hV ordinary unitLine

/-- `(φ ⊗ λ^ι) ∘ μΓD⁻¹`, with all its arguments. -/
local notation "𝔼₊" => eulerRetractionSemiring hv hs powers reps interpret defSharp witness lang
    semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin constRank χ hV ordinary unitLine

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
theorem muGammaDEquiv_symm_residue (x : (muGammaRES M₀ S).Semiring) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat
      baseG neg hres trace cells smooth T separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat
      baseG neg hres trace cells smooth T separate hmul
    (𝔻).symm
      (GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U) x) =
      x ⊗ₜ (1 : (muGamma (J := JS) A F).Semiring) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  rw [AlgEquiv.symm_apply_eq]
  change _ = muGammaD hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
    baseG neg hres trace cells smooth T separate hmul (x ⊗ₜ 1)
  rw [muGammaD_tmul, map_one, mul_one]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
theorem muGammaDEquiv_symm_value (y : (muGamma (J := JS) A F).Semiring) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat
      baseG neg hres trace cells smooth T separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat
      baseG neg hres trace cells smooth T separate hmul
    (𝔻).symm
      (muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd y) =
      (1 : (muGammaRES M₀ S).Semiring) ⊗ₜ y := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  rw [AlgEquiv.symm_apply_eq]
  change _ = muGammaD hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
    baseG neg hres trace cells smooth T separate hmul (1 ⊗ₜ y)
  rw [muGammaD_tmul, map_one, one_mul]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- On `K₊ μΓRES[*]`, `(φ ⊗ λ^ι) ∘ μΓD⁻¹` is `φ`. -/
theorem eulerRetractionSemiring_residue (x : (muGammaRES M₀ S).Semiring) :
    𝔼₊
        (GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U) x) =
      phiHom χ hV T separate witness ordinary baseG x := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  unfold eulerRetractionSemiring
  rw [RingHom.comp_apply]
  change phiLambda χ hV interpret defSharp witness baseG hmul laws sat neg hres trace cells smooth T
    separate ordinary unitLine ((𝔻).symm _) = _
  rw [muGammaDEquiv_symm_residue, phiLambda_tmul, map_one, mul_one]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- On the lifts of `μΓ`, `(φ ⊗ λ^ι) ∘ μΓD⁻¹` is `λ^ι`. -/
theorem eulerRetractionSemiring_value (y : (muGamma (J := JS) A F).Semiring) :
    𝔼₊
        (muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd y) =
      lambdaIotaHom χ hV interpret defSharp witness baseG hmul y := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat
    baseG neg hres trace cells smooth T separate hmul
  unfold eulerRetractionSemiring
  rw [RingHom.comp_apply]
  change phiLambda χ hV interpret defSharp witness baseG hmul laws sat neg hres trace cells smooth T
    separate ordinary unitLine ((𝔻).symm _) = _
  rw [muGammaDEquiv_symm_value, phiLambda_tmul, map_one, one_mul]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.23, second property: `𝔼(x) = φ(x) / I` on `K₊ μΓRES[*]`.** -/
theorem prop_3_23_residue (x : (muGammaRES M₀ S).Semiring) :
    𝔼 ((muGammaRV M₀ S).toRing
        (GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U) x)) =
      Ideal.Quotient.mk (retractionIdeal χ hV)
        (phiHom χ hV T separate witness ordinary baseG x) := by
  unfold eulerRetraction
  rw [RingHom.comp_apply, GradedScissors.ringLift_toRing, eulerRetractionSemiring_residue]

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- The lift of a value object of degree `1` under `λ^ι` is `-λ_I X`. -/
theorem lambdaIota_deg1 (V : MuValueObject (J := JS) A 1) :
    lambdaIotaHom χ hV interpret defSharp witness baseG hmul ((muGamma (J := JS) A F).cls V) =
      homogElt 1 one_ne_zero (-(V.lamE hmul χ interpret hV)) := by
  unfold lambdaIotaHom
  rw [RingHom.comp_apply, lambdaHom_cls]
  apply Subtype.ext
  apply Prod.ext
  · change V.deg0 G = 0
    exact V.deg0_of_ne one_ne_zero
  · change (monomial 1 (V.lamE hmul χ interpret hV)).comp (-X) = monomial 1
      (-(V.lamE hmul χ interpret hV))
    rw [monomial_comp_neg, pow_one, neg_one_zsmul]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `𝔼` of the lift `(D^♯, σ ∘ vrv)` of a value object is `λ^ι` of its class. -/
theorem eulerRetraction_sharp {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (σ : D → SignedValueGroup O)
    (hσ : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = σ x}) :
    𝔼
        ((muGammaRV M₀ S).rcls (sharpObject defSharp hD σ hσ)) =
      Ideal.Quotient.mk (retractionIdeal χ hV) (lambdaIotaHom χ hV interpret defSharp witness baseG
        hmul ((muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ))) := by
  have hcls : (muGammaRV M₀ S).cls (sharpObject defSharp hD σ hσ) =
      muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        ((muGamma (J := JS) A F).cls (MuValueObject.single D hD σ hσ)) := by
    rw [muGammaToRV_cls]
    exact (Fin.sum_univ_one (fun _ : Fin 1 =>
      (muGammaRV M₀ S).cls (sharpObject defSharp hD σ hσ))).symm
  unfold eulerRetraction
  rw [RingHom.comp_apply, GradedScissors.ringLift_rcls, hcls, eulerRetractionSemiring_value]

/-- The lift `gh = (RV°°, 1/vrv)` of the value object `ghVal`. -/
@[expose]
def ghObj : MuGammaRVObject M₀ S 1 :=
  sharpObject defSharp (rvooSet_definable hV interpret) (fun x => (x.val 0)⁻¹)
    (rvooForm_inv_definable hV interpret hmul)

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- The underlying set of `gh` is `RV°°`. -/
theorem ghObj_carrier : (ghObj interpret defSharp hmul hV).carrier = RVoo O := by
  refine Set.ext fun (x : Fin 1 → RV0 O) => ?_
  change ((∀ j, x j ≠ 0) ∧ (lab (x 0)).2 < 1) ↔ x 0 ≠ 0 ∧ unsignedValue O (x 0) < 1
  have key (u : O.ValueGroupˣ) : ((u : O.ValueGroup) < 1 ↔ u < 1) := by
    rw [← Units.val_one, Units.val_lt_val]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0 0, ?_⟩
    rw [unsignedValue_of_signedLabel O hO.out _ (h0 0)]
    exact (key _).mpr h1
  · rintro ⟨h0, h1⟩
    refine ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact h0, ?_⟩
    rw [unsignedValue_of_signedLabel O hO.out _ h0] at h1
    exact (key _).mp h1

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
include laws sat in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- In `K μΓRV[*]`, the class of `RV°°` with the volume form `1` is that of the lift of the value
object `rvooVal` (the two objects are isomorphic). -/
theorem rcls_RVooObj_eq_sharp :
    (muGammaRV M₀ S).rcls (RVooObj (S := S) neg) =
      (muGammaRV M₀ S).rcls (sharpObject defSharp (rvooSet_definable hV interpret) (fun _ => 1)
        (rvooForm_one_definable hV interpret hmul)) := by
  apply GradedScissors.rcls_eq_of_iso (C := muGammaRV M₀ S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun x => ?_) 1
    (fun x => rfl) (fun x => ?_)
  · have h := Set.ext_iff.mp (ghObj_carrier interpret defSharp hmul hV) x
    exact h.symm
  · change (1 : SignedValueGroup O) = sharpForm (fun _ : rvooSet O => (1 : SignedValueGroup O))
      x.val *
      signElement O (Equiv.Perm.sign 1)
    rw [sharpForm_of_mem _ (((Set.ext_iff.mp (ghObj_carrier interpret defSharp hmul hV) x.val).mpr
      x.property).2), Equiv.Perm.sign_one, map_one, mul_one]

include laws sat in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] in
/-- `K⁺` with the volume form `1` is the lift of the point `1` of `Γ`. -/
theorem rcls_Tobj_eq_sharp :
    (muGammaRV M₀ S).rcls (Tobj (S := S)) =
      (muGammaRV M₀ S).rcls (sharpObject defSharp (ones_definable hmul 1) (fun _ => 1)
        (onesForm_definable hmul 1)) := by
  apply GradedScissors.rcls_eq_of_iso (C := muGammaRV M₀ S)
  have hmem (x : Fin 1 → RV0 O) : x ∈ Tset O ↔ x ∈ sharp M₀ lab ({fun _ => 1} :
      Set (Fin 1 → SignedValueGroup O)) := by
    change (IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) = 1) ↔
      ((∀ j, x j ≠ 0) ∧ lab ∘ x = fun _ => 1)
    constructor
    · rintro ⟨hp, h1⟩
      refine ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact hp.ne_zero, funext fun j => ?_⟩
      rw [Fin.fin_one_eq_zero j]
      exact signedLabel_of_unit hp h1
    · rintro ⟨h0, h1⟩
      have hl : lab (x 0) = 1 := congrFun h1 0
      refine ⟨(signedLabel_pos O hO.out (h0 0)).mp (congrArg Prod.fst hl), ?_⟩
      rw [unsignedValue_of_signedLabel O hO.out _ (h0 0), hl]
      rfl
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun x => hmem x) 1
    (fun x => rfl) (fun x => ?_)
  change (1 : SignedValueGroup O) = sharpForm (fun _ :
      ({fun _ => 1} : Set (Fin 1 → SignedValueGroup O)) =>
      (1 : SignedValueGroup O)) x.val * signElement O (Equiv.Perm.sign 1)
  rw [sharpForm_of_mem _ ((hmem x.val).mp x.property).2, Equiv.Perm.sign_one, map_one, mul_one]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `𝔼([K⁺])` is the image of `-p₀ X` in `B / I`. -/
theorem eulerRetraction_Tobj :
    𝔼 ((muGammaRV M₀ S).rcls (Tobj (S := S))) =
      Ideal.Quotient.mk (retractionIdeal χ hV) (homogElt 1 one_ne_zero (-(1 : EulerFn χ hV))) := by
  rw [rcls_Tobj_eq_sharp (defSharp := defSharp) (hmul := hmul) (laws := laws) (sat := sat),
    eulerRetraction_sharp hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
        hmul omin constRank χ hV ordinary unitLine,
    show MuValueObject.single ({fun _ => 1} : Set (Fin 1 → SignedValueGroup O))
      (ones_definable hmul 1) (fun _ => 1) (onesForm_definable hmul 1) = onesObj hmul 1 from rfl,
    lambdaIota_deg1 (hv := hv) (hs := hs) (base := base), lamE_ones]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `𝔼([RV°°])` is the image of `-2 q₀ X` in `B / I`. -/
theorem eulerRetraction_RVoo :
    𝔼 ((muGammaRV M₀ S).rcls (RVooObj (S := S) neg)) =
      Ideal.Quotient.mk (retractionIdeal χ hV)
        (homogElt 1 one_ne_zero (-((2 : ℤ) • EulerFn.lowRay 0 G.toAddSubgroup.zero_mem))) := by
  rw [rcls_RVooObj_eq_sharp (interpret := interpret) (defSharp := defSharp) (hmul := hmul)
      (laws := laws) (sat := sat) (neg := neg) (hV := hV),
    eulerRetraction_sharp hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
        hmul omin constRank χ hV ordinary unitLine,
    show MuValueObject.single (rvooSet O) (rvooSet_definable hV interpret) (fun _ => 1)
      (rvooForm_one_definable hV interpret hmul) = rvooVal hV interpret hmul from rfl,
    lambdaIota_deg1 (hv := hv) (hs := hs) (base := base), lamE_rvooVal]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `𝔼([1]) = -𝔼([K⁺])`, from `[K⁺] + [1] = 0`. -/
theorem eulerRetraction_one :
    𝔼 ((muGammaRV M₀ S).rcls (oneObj (S := S))) =
      -𝔼 ((muGammaRV M₀ S).rcls (Tobj (S := S))) := by
  have h := congrArg (𝔼) (rcls_Tobj_add_one laws sat hres)
  rw [map_add, map_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.23, first property: `𝔼(P) = 0`** in `B / I`: `𝔼(P)` is the image of
`(p₀ + 2 q₀) X`, the generator of `I`. -/
theorem prop_3_23_P : 𝔼 (Pclass (S := S) neg) = 0 := by
  have h1 := eulerRetraction_one hv hs powers reps interpret defSharp witness lang semi affine laws
      sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul omin constRank χ hV ordinary unitLine
  have h2 := eulerRetraction_Tobj hv hs powers reps interpret defSharp witness lang semi affine laws
      sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul omin constRank χ hV ordinary unitLine
  have h3 := eulerRetraction_RVoo hv hs powers reps interpret defSharp witness lang semi affine laws
      sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul omin constRank χ hV ordinary unitLine
  have hP : 𝔼 (Pclass (S := S) neg) = 𝔼 ((muGammaRV M₀ S).rcls (oneObj (S := S))) -
      𝔼 ((muGammaRV M₀ S).rcls (RVooObj (S := S) neg)) := map_sub _ _ _
  refine hP.trans ((congrArg₂ (fun a b => a - b) (h1.trans (congrArg Neg.neg h2)) h3).trans ?_)
  rw [← map_neg, ← map_sub, ← homogElt_neg, ← homogElt_sub, Ideal.Quotient.eq_zero_iff_mem]
  have e : -(-(1 : EulerFn χ hV)) - -((2 : ℤ) • EulerFn.lowRay 0 G.toAddSubgroup.zero_mem) =
      EulerFn.retractionGen := by
    unfold EulerFn.retractionGen
    rw [neg_neg, sub_neg_eq_add, two_zsmul, two_nsmul]
  rw [e]
  exact Ideal.subset_span (Set.mem_singleton _)

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `𝔼(gh)` is the image of `-2 χ(0, ∞) p₀ X` in `B / I`. -/
theorem eulerRetraction_gh :
    𝔼 ((muGammaRV M₀ S).rcls (ghObj interpret defSharp hmul hV)) =
      Ideal.Quotient.mk (retractionIdeal χ hV)
        (homogElt 1 one_ne_zero (-((2 * χ.rayValue) • (1 : EulerFn χ hV)))) := by
  unfold ghObj
  rw [eulerRetraction_sharp hv hs powers reps interpret defSharp witness lang semi affine laws sat
      pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
      hmul omin constRank χ hV ordinary unitLine, show MuValueObject.single (rvooSet O)
      (rvooSet_definable hV interpret)
      (fun x => (x.val 0)⁻¹) (rvooForm_inv_definable hV interpret hmul) = ghVal hV interpret hmul
      from rfl, lambdaIota_deg1 (hv := hv) (hs := hs) (base := base), lamE_ghVal]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.23, third property, geometric case: `𝔼_g(gh) = 2 p₀ X ≠ 0`** in `B / I`
(the image of `2 p₀ X` is nonzero). -/
theorem prop_3_23_gh_geometric (hg : χ.rayValue = -1) :
    𝔼 ((muGammaRV M₀ S).rcls (ghObj interpret defSharp hmul hV)) =
      Ideal.Quotient.mk (retractionIdeal χ hV) (homogElt 1 one_ne_zero (2 : EulerFn χ hV)) ∧
    Ideal.Quotient.mk (retractionIdeal χ hV) (homogElt 1 one_ne_zero (2 : EulerFn χ hV)) ≠ 0 := by
  refine ⟨?_, fun h => two_X_not_mem χ hV (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩
  rw [eulerRetraction_gh, hg]
  congr 2
  rw [show (2 : ℤ) * -1 = -2 by norm_num, neg_smul, neg_neg, two_zsmul, one_add_one_eq_two]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.23, third property, bounded case: `𝔼_b(gh) = 0`.** -/
theorem prop_3_23_gh_bounded (hb : χ.rayValue = 0) :
    𝔼
      ((muGammaRV M₀ S).rcls (ghObj interpret defSharp hmul hV)) = 0 := by
  rw [eulerRetraction_gh, hb, mul_zero, zero_smul, neg_zero, homogElt_zero, map_zero]

/-! #### Gradedness -/

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder F] in
/-- `φ` of an object of `μΓRES[k]` is in the part of degree `k`. -/
theorem phiVal_mem_homogPart {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    phiVal χ hV T separate witness ordinary U ∈ homogPart χ hV k := by
  refine ⟨phiFn χ hV T separate witness ordinary U, rfl, fun hk => ?_⟩
  change phiDeg0 T separate witness ordinary U = 0
  unfold phiDeg0
  rw [ite_neg_eq hk]

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- `λ^ι` of an object of `μΓ[k]` is in the part of degree `k`. -/
theorem lambdaIota_mem_homogPart {k : ℕ} (U : MuValueObject (J := JS) A k) :
    lambdaIotaHom χ hV interpret defSharp witness baseG hmul
      ((muGamma (J := JS) A F).cls U) ∈ homogPart χ hV k := by
  unfold lambdaIotaHom
  rw [RingHom.comp_apply, lambdaHom_cls]
  exact lambdaInvolution_mem_homogPart χ hV
    ⟨U.lamE hmul χ interpret hV, rfl, fun hk => U.deg0_of_ne hk⟩

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `(φ ⊗ λ^ι) ∘ μΓD⁻¹` sends the class of an object `(V, ω)` with `V ⊆ RV^n` into the part of
degree `n`: by Lemma 3.17, `[(V, ω)]` is a sum of products `[(U', 1)] · [(I, σ)^♯]` with
`U' ⊆ RV^{k'}`, `I ⊆ Γ^{n - k'}`, sent to `φ_{U'} X^{k'} · λ^ι_I X^{n - k'}`. -/
theorem eulerRetractionSemiring_ofSet_mem {n : ℕ} (V : Set (Fin n → RV0 O))
    (hVd : isRVSet M₀ S V) (hnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)}) :
    𝔼₊
      ((muGammaRV M₀ S).cls (MuGammaRVObject.ofSet V hVd hnz ω hω)) ∈ homogPart χ hV n := by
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
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨I, hI, σ, hσ, -, h⟩ := (p i).cls_eq_mul hv powers defSharp
    (definable_of_isRVSet_sharp hv hs powers interpret B g agrees units clamp primitives base qe)
    laws sat pd neg hnz hω (hmono i) (himg i) (hB i) _ _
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
  have hm := homogPart_mul (χ := χ) (hV := hV)
    (phiVal_mem_homogPart (χ := χ) (hV := hV) (T := T) (separate := separate) (witness := witness)
      (ordinary := ordinary) ⟨_, hres'⟩)
    (lambdaIota_mem_homogPart (hv := hv) (hs := hs) (base := base) (χ := χ) (hV := hV)
      (interpret := interpret) (defSharp := defSharp) (witness := witness) (hmul := hmul)
      (U := MuValueObject.single I hI σ hσ))
  rwa [(p i).dim_eq] at hm

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `(φ ⊗ λ^ι) ∘ μΓD⁻¹` sends the class of an object of `μΓRV[k]` into the part of degree `k`. -/
theorem eulerRetractionSemiring_cls_mem {k : ℕ} (W : MuGammaRVObject M₀ S k) :
    𝔼₊ ((muGammaRV M₀ S).cls W) ∈ homogPart χ hV k := by
  obtain ⟨Nq, Q, hQ, hQW, hinj, -, hW⟩ := exists_injective_pieces laws sat W
  rw [hW, map_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
    (isomorphic_ofSet_imageForm laws sat _ (hinj i))]
  exact eulerRetractionSemiring_ofSet_mem hv hs powers reps interpret defSharp witness lang semi
      affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
      smooth T separate hmul omin constRank χ hV ordinary unitLine _ _ _ _ _

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- **Proposition 3.23: `𝔼` is graded**: it sends the class of an object of `μΓRV[k]` to the image
of an element of the part of degree `k` of `B`. -/
theorem prop_3_23_graded {k : ℕ} (W : MuGammaRVObject M₀ S k) :
    ∃ b ∈ homogPart χ hV k,
      𝔼 ((muGammaRV M₀ S).rcls W) = Ideal.Quotient.mk (retractionIdeal χ hV) b := by
  refine ⟨_, eulerRetractionSemiring_cls_mem hv hs powers reps interpret defSharp witness lang semi
      affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
      smooth T separate hmul omin constRank χ hV ordinary unitLine W, ?_⟩
  unfold eulerRetraction
  rw [RingHom.comp_apply, GradedScissors.ringLift_rcls]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin constRank in
/-- `𝔼` vanishes on the classes of degree at least two. -/
theorem eulerRetraction_rcls_of_two_le {k : ℕ} (hk : 2 ≤ k) (W : MuGammaRVObject M₀ S k) :
    𝔼 ((muGammaRV M₀ S).rcls W) = 0 := by
  obtain ⟨b, hb, e⟩ := prop_3_23_graded hv hs powers reps interpret defSharp witness lang semi
      affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
      smooth T separate hmul omin constRank χ hV ordinary unitLine W
  obtain ⟨f, rfl⟩ := eq_homogElt_of_mem (χ := χ) (hV := hV) (by omega : k ≠ 0) hb
  rw [e]
  exact prop_3_23_vanish χ hV hk f

end Retraction

end IntegrationTCVF.Section3
