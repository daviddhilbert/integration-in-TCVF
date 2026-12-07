module

public import TCVFSection3.Cited
public import TCVFSection3.VFFilteredUnion
public import TCVFSection3.ValueGroupoids
public import TCVFSection3.VFCategories
public import TCVFSection3.RVCategories
public import TCVFSection3.ValueCategories
public import TCVFSection3.Semirings
public import TCVFSection3.Remark35Groupoid
public import TCVFSection3.DegreeZeroCategories
public import TCVFSection3.ZeroPatterns
public import TCVFSection3.LocalBijection
public import TCVFSection3.Remark312
public import TCVFSection3.Remark312Injective
public import TCVFSection3.ProductLevels
public import TCVFSection3.Remark312Pairs
public import TCVFSection3.Remark312LogForm
public import TCVFSection3.PlainClasses
public import TCVFSection3.Lemma317
public import TCVFSection3.GammaToRV
public import TCVFSection3.FiniteInclusion
public import TCVFSection3.TensorMap
public import TCVFSection3.GradedIsomorphisms
public import TCVFSection3.SignedEuler
public import TCVFSection3.SignedFn
public import TCVFSection3.ResidueDegreeZero
public import TCVFSection3.Notation322
public import TCVFSection3.RetractionTarget
public import TCVFSection3.Proposition323
public import TCVFSection3.Remark324
public import TCVFSection3.Remark324Forcing
public import TCVFSection3.DoublyBounded
public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.LambdaDoublyBounded
public import TCVFSection3.Remark327
public import TCVFSection3.FnDoublyBounded
public import TCVFSection3.EulerBounded
public import TCVFSection3.UnsignedPhi
public import TCVFSection3.Notation330
public import TCVFSection3.Proposition331
public import TCVFSection3.ResidueRingIdentities

/-!
# Section 3 · The statements of the paper

Every numbered item 3.1–3.31 of Section 3, in order, under the paper's number (3.25 is a reserved
number without a statement). A result with a proved conclusion is given as a declaration in the
namespace `IntegrationTCVF.Section3.Paper`: an `alias` when the existing statement already has the
paper's form, otherwise a theorem restating it in that form and proved from the development.
Definitions and notations whose Lean encodings are faithful are described in section comments
naming the encoding declarations.

The standing conventions are those of the README: definable means definable over the base `S`, the
signed value group `Γ` is `SignedValueGroup O`, the unsigned value group `|Γ|` is `O.ValueGroupˣ`
with the order reversed and written multiplicatively, and the hypotheses named in the docstrings
are those of the statements they refer to.

For the items whose Lean statement takes hypotheses beyond the paper's, or proves less than the
paper states, the docstring of the declaration says which.
-/

public section

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder FirstOrder.Language
open GeneralizedEuler.Section4.Polyhedral Set Polynomial

set_option backward.isDefEq.respectTransparency false

namespace IntegrationTCVF.Section3.Paper

/-! ## 3.1 The categories of definable sets with volume forms -/

/-! ### Definition 3.1

The `RV`-fiber dimension of a definable set `A`, the maximum of the `RV`-dimensions of its
`RV`-fibers `A_a`, `a ∈ A_VF`, is the first paper's
`GeneralizedEuler.Section4.mixedRVFiberDimension`
(the supremum over the fibers, with `⊥` for an empty fiber; the possible values form a finite set,
so the supremum is a maximum). -/

/-- **Lemma 3.2** — a definable bijection `A → A'` preserves the `RV`-fiber dimension. This is the
first paper's Lemma 4.2, under its hypotheses (the dimension laws of the `RV`-sort,
`OrdinaryRVProjectionLaws`). -/
alias lemma_3_2 := _root_.IntegrationTCVF.Section3.Cited.lemma_3_2

/-! ### Definition 3.3

The category `VF[k]`, with all definable bijections as morphisms, is `VFCat` (module
`DegreeZeroCategories`), a groupoid (`VFCat.instGroupoid`); its objects are the first paper's
`FieldObject`s.

The filtered union `VF_* = ⋃_k VF[k]` is the groupoid `VFStarCat` (module `VFFilteredUnion`):
objects are the first paper's `VFObject`s (a bound `k` with an object of `VF[k]`), morphisms all
definable bijections across bounds. The inclusions `VF[k] → VF_*` (`VFCat.toStar`) and
`VF[k] → VF[k']`, `k ≤ k'` (`VFCat.raise`), are full and faithful (`VFCat.toStarFullyFaithful`,
`VFCat.raiseFullyFaithful`) and compatible (`VFCat.raiseCompToStarIso`). -/

/-! ### Definition 3.4

The categories `μVF[k]` and `μΓVF[k]`: the objects are `MuVFObject` and `MuGammaVFObject` (sets in
`VF^k × RV₀^r` with a definable `RV`- or `Γ`-volume form), the essential bijections are
`EssentialBijection`, and the morphisms `MuVFObject.Hom` and `MuGammaVFObject.Hom` are the essential
bijections satisfying `ω = σ ∘ F · rv(jcb_VF F)` (resp. with `vv`) outside a definable set of
`VF`-dimension less than `k` (module `VFCategories`). -/

/-- **Remark 3.5** — the quotients `μVF[k]/∼` and `μΓVF[k]/∼` by the congruence `∼` (agreement
outside a definable set of `VF`-dimension less than `k`) are groupoids, and two morphisms have the
same class exactly when they are congruent. The hypotheses are the inputs of the finite union law of
`VF`-dimension (`VFDimensionInputs`), the ordered field terms of the language and the generic
smoothness of definable maps of `VF`. The statement covers these two categories with volume forms
and, through the instances `RVCat.instGroupoid` and `VFCat.instGroupoid`, the categories `RV[k]` and
`VF[k]` without volume forms; it does not cover the other categories with volume forms of the
section (`μRV`, `μΓRV`, `μRES`, `μΓRES`, the categories with volumes, `μΓ`, `Γ`). -/
alias remark_3_5 := _root_.IntegrationTCVF.Section3.remark_3_5

/-- **Definition 3.6** — the categories `RV[0]` and `VF[0]` are equivalent: the inclusion
`rvToVFZero` is an equivalence of categories `RVCat M₀ S 0 ≌ VFCat M₀ S 0`, over a base of the
first paper's main theorem (`FixedBaseUnconditionalIntegration`) and with unary weak o-minimality in
`RV`. The category `RV[k]`, with all definable bijections as morphisms, is `RVCat`, a groupoid
(`RVCat.instGroupoid`), on the first paper's `RVObject`s. -/
alias definition_3_6 := _root_.IntegrationTCVF.Section3.rvZeroEquivalenceFull

/-- **Definition 3.6, with `RV`-volume forms** — `μVF[0]` and `μRV[0]` have the same isomorphism
classes. This is a bijection of the quotients by the isomorphism relation, not an equivalence of
categories `μRV[0] ≌ μVF[0]`. -/
alias definition_3_6_mu := _root_.IntegrationTCVF.Section3.muVFZeroEquiv

/-- **Definition 3.6, with `Γ`-volume forms** — `μΓVF[0]` and `μΓRV[0]` have the same isomorphism
classes. This is a bijection of the quotients by the isomorphism relation, not an equivalence of
categories `μΓRV[0] ≌ μΓVF[0]`. -/
alias definition_3_6_muGamma := _root_.IntegrationTCVF.Section3.muGammaVFZeroEquiv

/-! ### Notation 3.7

An object `(U, f)` of `RV[≤ k]` with `f : U → RV₀^k` definable and finite-to-one is an
`RVLeObject`; its summand of degree `i` is `RVLeObject.component i`, on the points where `f` has
exactly `i` nonzero coordinates. `U_{≤k}` and `[U]_{≤k}` for a coordinate projection are
`RVLeObject.ofProj` and `RVLeObject.projClass` (module `ZeroPatterns`). -/

/-- **Notation 3.7** — every object of `RV[k]` is isomorphic to the summand of degree `k` of an
object `D_{≤k}` given by a coordinate projection, whose other summands are empty. -/
alias notation_3_7 := _root_.IntegrationTCVF.Section3.RVObject.exists_proj_presentation

/-- **Notation 3.7, for objects of `RV[≤ k]`** — every family `(W_i)_{i ≤ k}` of objects of `RV[i]`
is isomorphic, summand by summand, to an object `D_{≤k}` given by a coordinate projection. -/
alias notation_3_7_family :=
  _root_.IntegrationTCVF.Section3.RVLeObject.exists_family_proj_presentation

/-! ### Definition 3.8

`RES[k]` is the full subcategory of `RV[k]` on the objects with `RVObject.IsResidue`, the first
paper's predicate that `vrv(U)` is finite. -/

/-- **Remark 3.9, the decomposition** — for a morphism `F : (U, f) → (V, g)` of `RV[k]`, the
correspondence `F†` is the union of the graphs of finitely many definable bijections. The pieces
are not stated to be differentiable at every point of a piece of full `RV`-dimension. -/
alias remark_3_9_pieces := _root_.IntegrationTCVF.Section3.exists_rvCorrespondence_pieces

/-- **Remark 3.9** — for a morphism `F` of `RV[k]`, `F†` is a local bijection outside a definable
set of `RV`-dimension less than `k`. The hypotheses are the dimension laws of the `RV`-sort, the
saturation `sat`, the hypotheses `T` and `separate` of Lemma 3.16, the first paper's induced
definability in the residue field and the o-minimal generic smoothness of the residue field. -/
alias remark_3_9 := _root_.IntegrationTCVF.Section3.rvCorrespondence_isLocalBijectionAt_of_induced

/-! ### Definition 3.10

The objects of `μRV[k]` and `μΓRV[k]` are `MuRVObject` and `MuGammaRVObject` (with the data
`FormedSet`), and the morphisms are `FormedSet.RVHom` and `FormedSet.GammaHom`: the identity with
`jcb_RV F†` (resp. `vrv(jcb_RV F†)`) outside a definable set of `RV`-dimension less than `k`, and
the identity of total weights in `|Γ|` at every point (module `RVCategories`, with the Jacobians of
module `Jacobians`). `μRES[k]` and `μΓRES[k]` are given by `MuRVObject.IsResidue` and
`MuGammaRVObject.IsResidue`. -/

/-! ### Definition 3.11

The categories `volRV[k]`, `volΓRV[k]`, `volRES[k]` and `vΓRES[k]` are the full subcategories on the
objects with `HasUnitForm`; their Grothendieck semirings are `volRV`, `volGammaRV`, `volRES` and
`volGammaRES` (module `Semirings`). -/

/-- **Remark 3.12, the isomorphism** — for `k > 0`, an object of `μΓRV[k]` with the constant volume
form `vrv(t)`, for a nonzero point `t` over the base, is isomorphic to its translate `(tU, 1)`. -/
alias remark_3_12_isomorphic := _root_.IntegrationTCVF.Section3.remark_3_12_isomorphic

/-- **Remark 3.12 for the Grothendieck rings** — for `k > 0`, `K vΓRES[*] → K μΓRES[*]` maps the
homogeneous part of degree `k` bijectively onto that of `K μΓRES[*]`. -/
alias remark_3_12_ring := _root_.IntegrationTCVF.Section3.remark_3_12_ring

section Remark312

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- **Remark 3.12** — for every `k > 0` the inclusion `vΓRES[k] ⊆ μΓRES[k]` induces an isomorphism
`K₊ vΓRES[k] ≅ K₊ μΓRES[k]` of Grothendieck semigroups, while for the other three pairs
`volΓRV ⊆ μΓRV`, `volRES ⊆ μRES` and `volRV ⊆ μRV` the induced map is not bijective (already in
degree `1`). The hypotheses are those of Lemma 3.16 (`T`, `separate`, `witness`), the dimension
laws and saturation of the `RV`-sort, the nontriviality of `Γ`, and the first paper's hypotheses on
the residue field: induced definability, o-minimality, power-boundedness, interpreted field terms,
generic smoothness and the unary calculus. -/
theorem remark_3_12 [Nontrivial O.ValueGroupˣ] (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet M₀ S D → D.Nonempty →
      ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (induced : HasInducedResidueDefinability O M₀)
    (smooth : HasOMinimalGenericSmoothness J (Residue O))
    (hom : IsOMinimal (K := Residue O) J) (hpb : IsPowerBounded (K := Residue O) J)
    {F : OrderedFieldTerms J} (hF : InterpretsOrderedFieldTerms (A := Residue O) F)
    (pure : ResidueUnaryCalculus (L := J) O) :
    (∀ k : ℕ, Function.Bijective (volToMuLevelPlus (S := S) (k + 1))) ∧
      ¬ Function.Bijective (volGammaRVToMuGammaRVLevelPlus (S := S) 1) ∧
      ¬ Function.Bijective (volRESToMuRESLevelPlus (S := S) 1) ∧
      ¬ Function.Bijective (volRVToMuRVLevelPlus (S := S) 1) :=
  ⟨fun k => remark_3_12_semigroup_of_induced T separate witness laws sat induced smooth k,
    remark_3_12_gammaRV_not_bijective T separate,
    remark_3_12_res_not_bijective induced hom hpb hF pure T separate,
    remark_3_12_rv_not_bijective T separate⟩

end Remark312

/-! ### Definition 3.13

The objects of `Γ[k]` and `Γ^c[k]` are the first paper's `ValueObject.Over` and
`ValueObject.IsFinite` (finite disjoint unions of definable subsets of `Γ^k`, given by tags).

The category `Γ[k]` is the groupoid `ValueCat` (module `ValueGroupoids`): its morphisms are the
bijections of tagged points whose graph on each pair of tags is definable (`ValueCat.Hom`), and
two objects are isomorphic in it exactly when they are in the first paper's sense
(`ValueCat.nonempty_iso_iff`). `Γ^c[k]` is its full subcategory of finite objects
(`ValueCatFinite`), again a groupoid. -/

/-! ### Definition 3.14

The objects of `μΓ[k]` are `MuValueObject` (with the data `ValueFormedSet`), and the morphisms
`ValueFormedSet.Hom` are the definable bijections with the identity of total weights in `|Γ|` at
every point and `ω = σ ∘ F · jcb_Γ F · sgn(det F)` outside a definable set of `Γ`-dimension less
than `k`, where `det F` is the determinant of the linear part `HasLinearPartAt` (module
`ValueCategories`). `μΓ^c[k]` is the full subcategory on the objects with `MuValueObject.IsFinite`;
the Grothendieck semirings are `muGamma` and `muGammaFinite`. -/

/-! ### Notation 3.15

The distinguished elements: `1_K` is `oneKClass`, `[1]` is `resOneClass`, `[T] = [K⁺]` is
`resTClass`, `[-T]` is `resNegTClass`, `[A]` is `resAClass`, `1_Γ` is `oneGammaClass`, `[e]` is
`eClass`, `[H]` is `HClass` and `[H⁻¹]` is `HinvClass` (module `PlainClasses`); `P = [1] - [RV°°]`
is `PclassRV` in `K RV[*]`, `PclassMuRV` in `K μRV[*]` and `Pclass` in `K μΓRV[*]`. With the
constant volume form `1` these are `oneObj`, `Tobj`, `RVooObj` and `Hobj` (modules `ResidueRays`,
`Remark324`, `Remark324Forcing`). -/

/-- **Lemma 3.16** — for a set `A ⊆ RV^k × Γ^l` definable over a tuple `α` of `Γ`, with `A_RV` a
residue set, there is an `α`-definable finite partition of `A_RV` on whose pieces the fibers `A_t`
are constant. This is the first paper's Lemma 4.17, under its hypotheses. -/
alias lemma_3_16 := _root_.IntegrationTCVF.Section3.Cited.lemma_3_16_parameters

/-- **Lemma 3.16, over the base** — the case without value parameters. -/
alias lemma_3_16_base := _root_.IntegrationTCVF.Section3.Cited.lemma_3_16

/-- **Lemma 3.17** — for a definable `A ⊆ RV^k × Γ^l` (with nonzero `RV`-coordinates) there are
finitely many definable injections `ρ_i : V_i → A_RV` whose images partition `A_RV`, with
`⋃_{t ∈ V_i} t × A^♯_{ρ_i(t)} = U_i × I_i^♯`, `U_i ⊆ (K⁺)^{k_i}`, `I_i ⊆ Γ^{l_i}`,
`k_i + l_i = k + l` and `k_i ≤ k` (`HasFiberedDecomposition`). -/
alias lemma_3_17 := _root_.IntegrationTCVF.Section3.lemma_3_17

/-- **Lemma 3.17, monomial form** — the same decomposition, with each injection a monomial map. -/
alias lemma_3_17_monomial := _root_.IntegrationTCVF.Section3.lemma_3_17_monomial

/-- **Remark 3.18, the lift** — the class of `(I, ω)` goes to the class of its lift
`(I^♯, id, ω ∘ vrv)` under the graded semiring homomorphism `muGammaToRV : K₊ μΓ[*] → K₊ μΓRV[*]`.
Beyond the paper's hypotheses, this map takes `pd : PowerDerivatives O P` (the derivative of the
residue powers at `1`). -/
alias remark_3_18_lift := _root_.IntegrationTCVF.Section3.muGammaToRV_cls

/-- **Remark 3.18, the restriction** — the restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` is injective. -/
alias remark_3_18_injective := _root_.IntegrationTCVF.Section3.muGammaFiniteToRES_injective

/-- **Remark 3.18, compatibility** — the restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` is the restriction
of the lift `K₊ μΓ[*] → K₊ μΓRV[*]`. Beyond the paper's hypotheses, it takes
`pd : PowerDerivatives O P` through the lift. -/
alias remark_3_18_compat := _root_.IntegrationTCVF.Section3.muGammaFiniteToRES_compat

/-- **Remark 3.18, the map `μΓD`** — `μΓD([U] ⊗ [I]) = [U] · [I^♯]` on pure tensors of
`K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*]`. Beyond the paper's hypotheses, it takes
`pd : PowerDerivatives O P` through the lift. -/
alias remark_3_18_tensor := _root_.IntegrationTCVF.Section3.muGammaD_tmul

/-- **Proposition 3.19** — `μΓD : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*] → K₊ μΓRV[*]` is an
isomorphism of graded semirings (`IsGradedIso`: bijective, and bijective from each homogeneous part
onto the part of the same degree). Beyond the paper's hypotheses, it takes
`pd : PowerDerivatives O P` (the derivative of the residue powers at `1`) and
`orient : HasPeterzilStarchenkoOrientation` (constant sign of the Jacobian of a definable bijection
of the residue field off a small set). -/
alias proposition_3_19 := _root_.IntegrationTCVF.Section3.prop_3_19_graded

/-! ## 3.2 Retractions -/

/-- **Notation 3.20** — the Euler characteristic of `Γ`, as a double cover of `|Γ|`, is the sum
`signedChi` of the Euler characteristics of the strata over the sign patterns, and it is invariant
under bijections whose graphs have definable strata. The two Euler characteristics `χ_{Γ,g}` and
`χ_{Γ,b}` come from an Euler characteristic `χ : EulerCharacteristic` of `|Γ|`, taken from the cited
literature, with `χ.rayValue = -1` or `0`. The uniqueness of the Euler characteristic `χ_K` of the
residue field is not stated. -/
alias notation_3_20 := _root_.IntegrationTCVF.Section3.signedChi_iso

/-- **Remark 3.21, generation** — `fn(Γ, ℤ)` is generated as a `ℤ`-module by the `r_±`, `p_γ`,
`q_γ`. -/
alias remark_3_21 := _root_.IntegrationTCVF.Section3.signedFn_closure_eq_top

/-- **Remark 3.21** — `r_α p_β = r_{sgn αβ}`. -/
alias remark_3_21_rp := _root_.IntegrationTCVF.Section3.signedR_mul_signedP

/-- **Remark 3.21** — `p_α p_β = p_{αβ}`. -/
alias remark_3_21_pp := _root_.IntegrationTCVF.Section3.signedP_mul_signedP

/-- **Remark 3.21** — `p_α q_β = q_{αβ}`. -/
alias remark_3_21_pq := _root_.IntegrationTCVF.Section3.signedP_mul_signedQ

/-- **Remark 3.21** — `q_α q_β = -q_{αβ}`. -/
alias remark_3_21_qq := _root_.IntegrationTCVF.Section3.signedQ_mul_signedQ

/-- **Remark 3.21, geometric case** — for `χ = χ_{Γ,g}`, `r_α r_β = -r_{sgn αβ}` and
`r_α q_β = -r_{sgn αβ}`. -/
alias remark_3_21_geometric := _root_.IntegrationTCVF.Section3.geometric_signed

/-- **Remark 3.21, bounded case** — for `χ = χ_{Γ,b}`, `r_α r_β = r_{sgn αβ}` and `r_α q_β = 0`. -/
alias remark_3_21_bounded := _root_.IntegrationTCVF.Section3.bounded_signed

/-- **Notation 3.22** — `φ : K μΓRES[*] → ℤΓ ⊕ X ℤ|Γ|[X]`, `[U] ↦ φ_U X^k`, is a ring isomorphism
(`phiRing`, corestricted to `phiTarget`). Beyond the paper's hypotheses, its injectivity takes
`orient : HasPeterzilStarchenkoOrientation` (constant sign of the Jacobian of a definable bijection
of the residue field off a small set). -/
alias notation_3_22 := _root_.IntegrationTCVF.Section3.notation_3_22

/-- **Notation 3.22, degree `0`** — `K μΓRES[0] ≅ ℤΓ`, by `[U] ↦ Σ_t χ(U_t) p_t`. -/
alias notation_3_22_muGamma_zero := _root_.IntegrationTCVF.Section3.muGammaRESLevelZeroEquiv

/-- **Notation 3.22, degree `0`** — `K vΓRES[0] ≅ ℤ`, by the number of points. -/
alias notation_3_22_volGamma_zero := _root_.IntegrationTCVF.Section3.volGammaRESLevelZeroEquiv

section Retractions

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
  (orient : HasPeterzilStarchenkoOrientation (k := Residue O) J)
  (hV : OrderedValueData JG G.toAddSubgroup)
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)
local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out
/-- The base points have value coordinates in `G`. -/
local notation "baseG" => (fun t => base_valueCoordinate hv hs t (And.left (base t)))

/-- `𝔼` for the Euler characteristic `c`, with all its arguments. -/
local notation "𝔼⟪" c "⟫" => eulerRetraction hv hs powers reps interpret defSharp witness lang
    semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin orient c hV ordinary unitLine

/-- `𝔼^db` for the Euler characteristic `c`, with all its arguments. -/
local notation "𝔼db⟪" c "⟫" => eulerRetractionDB hv hs powers reps interpret defSharp witness lang
    semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin orient c hV ordinary unitLine

/-- **Proposition 3.23** — let `χ_g`, `χ_b` be Euler characteristics of `|Γ|` with
`χ_g(0, ∞) = -1` and `χ_b(0, ∞) = 0`, `B = ℤΓ ⊕ X fn(|Γ|, ℤ)[X]` with the corresponding product, and
`I` the ideal generated by `(p₀ + 2q₀) X`. The ring homomorphisms `𝔼_g, 𝔼_b : K μΓRV[*] → B / I`
(`eulerRetraction`) kill `P`, agree with `φ / I` on `K μΓRES[*]`, satisfy
`𝔼_g(gh) = 2 p₀ X / I ≠ 0` and `𝔼_b(gh) = 0`, and are graded (the class of an object of `μΓRV[k]`
goes to the image of the part of degree `k`); `B / I` vanishes in degrees at least two. Beyond the
paper's hypotheses, the statement takes `pd : PowerDerivatives O P` (the derivative of the residue
powers at `1`) and `orient : HasPeterzilStarchenkoOrientation` (constant sign of the Jacobian of a
definable bijection of the residue field off a small set), through Proposition 3.19. -/
theorem proposition_3_23 (χg χb : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
    (hg : χg.rayValue = -1) (hb : χb.rayValue = 0) :
    (𝔼⟪χg⟫ (Pclass (S := S) neg) = 0 ∧ 𝔼⟪χb⟫ (Pclass (S := S) neg) = 0) ∧
    (∀ x : (muGammaRES M₀ S).Ring,
      𝔼⟪χg⟫ ((muGammaRES M₀ S).ringLift ((muGammaRV M₀ S).toRing.comp
          (GradedScissors.fullInclusion (muGammaRV M₀ S)
            (fun U => MuGammaRVObject.IsResidue U))) x) =
          Ideal.Quotient.mk (retractionIdeal χg hV)
          (phiRing χg hV T separate witness ordinary baseG x) ∧
        𝔼⟪χb⟫ ((muGammaRES M₀ S).ringLift ((muGammaRV M₀ S).toRing.comp
          (GradedScissors.fullInclusion (muGammaRV M₀ S)
            (fun U => MuGammaRVObject.IsResidue U))) x) =
          Ideal.Quotient.mk (retractionIdeal χb hV)
          (phiRing χb hV T separate witness ordinary baseG x)) ∧
    (𝔼⟪χg⟫ ((muGammaRV M₀ S).rcls (ghObj interpret defSharp hmul hV)) =
        Ideal.Quotient.mk (retractionIdeal χg hV) (homogElt 1 one_ne_zero (2 : EulerFn χg hV)) ∧
      Ideal.Quotient.mk (retractionIdeal χg hV) (homogElt 1 one_ne_zero (2 : EulerFn χg hV)) ≠ 0 ∧
      𝔼⟪χb⟫ ((muGammaRV M₀ S).rcls (ghObj interpret defSharp hmul hV)) = 0) ∧
    (∀ {k : ℕ} (W : MuGammaRVObject M₀ S k),
      (∃ b ∈ homogPart χg hV k,
        𝔼⟪χg⟫ ((muGammaRV M₀ S).rcls W) = Ideal.Quotient.mk (retractionIdeal χg hV) b) ∧
      ∃ b ∈ homogPart χb hV k,
        𝔼⟪χb⟫ ((muGammaRV M₀ S).rcls W) = Ideal.Quotient.mk (retractionIdeal χb hV) b) ∧
    (∀ {k : ℕ} (hk : 2 ≤ k) (f : EulerFn χg hV),
      Ideal.Quotient.mk (retractionIdeal χg hV) (homogElt k (by omega) f) = 0) ∧
    ∀ {k : ℕ} (hk : 2 ≤ k) (f : EulerFn χb hV),
      Ideal.Quotient.mk (retractionIdeal χb hV) (homogElt k (by omega) f) = 0 :=
  ⟨⟨prop_3_23_P hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g
        agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul
        omin orient χg hV ordinary unitLine,
      prop_3_23_P hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g
        agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul
        omin orient χb hV ordinary unitLine⟩,
    fun x => ⟨prop_3_23_residue_ring hv hs powers reps interpret defSharp witness lang semi affine
        laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth
        T separate hmul omin orient χg hV ordinary unitLine x,
      prop_3_23_residue_ring hv hs powers reps interpret defSharp witness lang semi affine
        laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth
        T separate hmul omin orient χb hV ordinary unitLine x⟩,
    ⟨(prop_3_23_gh_geometric hv hs powers reps interpret defSharp witness lang semi affine laws sat
        pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin orient χg hV ordinary unitLine hg).1,
      (prop_3_23_gh_geometric hv hs powers reps interpret defSharp witness lang semi affine laws sat
        pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin orient χg hV ordinary unitLine hg).2,
      prop_3_23_gh_bounded hv hs powers reps interpret defSharp witness lang semi affine laws sat
        pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin orient χb hV ordinary unitLine hb⟩,
    fun W => ⟨prop_3_23_graded hv hs powers reps interpret defSharp witness lang semi affine laws
        sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin orient χg hV ordinary unitLine W,
      prop_3_23_graded hv hs powers reps interpret defSharp witness lang semi affine laws
        sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin orient χb hV ordinary unitLine W⟩,
    fun hk f => prop_3_23_vanish χg hV hk f,
    fun hk f => prop_3_23_vanish χb hV hk f⟩

/-- **Remark 3.24** — a ring homomorphism on `K μΓRV[*]` that kills `P` sends `[H^♯]` and `[1]` to
elements of square `0`. The relation `[H]² + [H][e] = 0` behind it is stated for the lifts to `RV`
(`remark_3_24_relation`), not for the two morphisms in `μΓ[2]` and the classes in `K μΓ[*]`. -/
alias remark_3_24 := _root_.IntegrationTCVF.Section3.remark_3_24

/-- **Remark 3.24, the relation** — `[H^♯]² + [H^♯][K⁺] = 0` in `K μΓRV[*]`, for the lifts to `RV`
of the classes of `μΓ[1]`. -/
alias remark_3_24_relation := _root_.IntegrationTCVF.Section3.relation_H_sq

/-! ### 3.25

The number 3.25 is reserved; it carries no statement. -/

/-! ### Definition 3.26

Doubly bounded objects: `RVObject.IsDoublyBounded`, `MuRVObject.IsDoublyBounded`,
`MuGammaRVObject.IsDoublyBounded` (the values `|vrv|` of the coordinates of `f(U)` are bounded on
both sides) and `MuValueObject.IsDoublyBounded`; the full subcategories `RV^db[*]`, `μRV^db[*]`,
`μΓRV^db[*]` and `μΓ^db[*]` are `rvdb`, `muRVdb`, `muGammaRVdb` and `muGammaDB` (modules
`DoublyBounded`, `DoublyBoundedRV`, `LambdaDoublyBounded`). -/

/-- **Remark 3.27** — `μΓD` restricts to an isomorphism of graded semirings
`μΓD^db : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ^db[*] → K₊ μΓRV^db[*]`. Beyond the paper's hypotheses, it
takes `pd : PowerDerivatives O P` and `orient : HasPeterzilStarchenkoOrientation`, through
Proposition 3.19. -/
alias remark_3_27 := _root_.IntegrationTCVF.Section3.remark_3_27_graded

/-- **Notation 3.28** — the quotient of `B^db = ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]` (`dbTarget`) by the ideal
`P` generated by the `p_γ - p₀` and `(o_γ + p₀) X` (`dbIdeal`) is identified with `ℤ[X]`. -/
alias notation_3_28 := _root_.IntegrationTCVF.Section3.dbQuotientEquiv

/-- **Notation 3.28, the kernel** — the Euler integral of the coefficients `B^db → ℤ[X]` has kernel
exactly `P`. -/
alias notation_3_28_kernel := _root_.IntegrationTCVF.Section3.ker_dbEuler

/-- **Notation 3.29** — there is only one `λ : K μΓ^db[*] → ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]`: the maps
obtained from two Euler characteristics have the same coefficients, as functions on `|Γ|`. The
homomorphism `K μΓRES[*] → ℤ|Γ|[X]` induced by `φ` is `phiUnsigned`. -/
alias notation_3_29 := _root_.IntegrationTCVF.Section3.lambdaDB_indep_ring

/-- **Notation 3.29, the Euler characteristics** — two Euler characteristics of `|Γ|` agree on every
bounded set definable over the base. -/
alias notation_3_29_chi := _root_.IntegrationTCVF.Section3.EulerCharacteristic.chi_eq_of_bounded

/-- **Notation 3.30, in `K RV^db[*]`** — `[{t}] = [1]` for every nonzero point `t` over the base.
The element `P_γ` is `PgammaRV`, `PgammaMuRV` and `Pgamma` in the three rings; it is built from the
annulus `RV°° ∖ RV°°_{|γ|}` (`annulusObj`), and the sets `RV°°_γ` are not defined for every `γ`. -/
alias notation_3_30_rv := _root_.IntegrationTCVF.Section3.rvdb_point_eq_one

/-- **Notation 3.30, choice of `t_γ`** — `P_γ` does not depend on the choice of the point `t_γ`. -/
alias notation_3_30_congr := _root_.IntegrationTCVF.Section3.Pgamma_congr

/-- **Notation 3.30, in `K μRV^db[*]`** — for degree-one classes, `[{t_γ}] = [1]` exactly when
`|γ| = 0`. Beyond the paper's hypotheses, the statement takes `pd : PowerDerivatives O P` and
`orient : HasPeterzilStarchenkoOrientation`, used through Proposition 3.19 for the direction
`|γ| ≠ 0 → [{t_γ}] ≠ [1]`. -/
alias notation_3_30_muRV := _root_.IntegrationTCVF.Section3.muRV_point_eq_one_iff

/-- **Notation 3.30, in `K μΓRV^db[*]`** — for degree-one classes, `[{t_γ}] = [1]` exactly when
`|γ| = 0`. Beyond the paper's hypotheses, the statement takes `pd : PowerDerivatives O P` and
`orient : HasPeterzilStarchenkoOrientation`, used through Proposition 3.19 for the direction
`|γ| ≠ 0 → [{t_γ}] ≠ [1]`. -/
alias notation_3_30 := _root_.IntegrationTCVF.Section3.tpoint_eq_one_iff

/-- **Proposition 3.31** — the graded ring homomorphism `𝔼^db : K μΓRV^db[*] → ℤ[X]`
(`eulerRetractionDB`, the composite with `B^db / P ≅ ℤ[X]`) kills every `P_γ`, agrees with
`φ / P` on `K μΓRES[*]`, and sends the class of an object of `μΓRV^db[k]` to `ℤ X^k`. Beyond the
paper's hypotheses, the statement takes `pd : PowerDerivatives O P` (the derivative of the residue
powers at `1`) and `orient : HasPeterzilStarchenkoOrientation` (constant sign of the Jacobian of a
definable bijection of the residue field off a small set), through Proposition 3.19. -/
theorem proposition_3_31 (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG) :
    (∀ {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (hG : Additive.ofMul (lab t).2 ∈ G)
        (hsmall : (lab t).2 < 1),
        𝔼db⟪χ⟫ (Pgamma interpret defSharp hmul hV ht ht0 hG hsmall) = 0) ∧
      (∀ x : (muGammaRES M₀ S).Ring,
        𝔼db⟪χ⟫ ((muGammaRES M₀ S).ringLift
            ((muGammaRVdb M₀ S).toRing.comp (resToDB T separate witness)) x) =
          eulerPoly χ hV (phiRing χ hV T separate witness ordinary baseG x)) ∧
      ∀ {k : ℕ} (W : (muGammaRVdb M₀ S).Obj k),
        ∃ c : ℤ, 𝔼db⟪χ⟫ ((muGammaRVdb M₀ S).rcls W) = monomial k c :=
  ⟨fun ht ht0 hG hsmall => prop_3_31_Pgamma hv hs powers reps interpret defSharp witness lang semi
      affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
      smooth T separate hmul omin orient χ hV ordinary unitLine ht ht0 hG hsmall,
    prop_3_31_residue_ring hv hs powers reps interpret defSharp witness lang semi affine laws sat
      pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
      hmul omin orient χ hV ordinary unitLine,
    fun W => prop_3_31_graded hv hs powers reps interpret defSharp witness lang semi affine laws sat
      pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
      hmul omin orient χ hV ordinary unitLine W⟩

end Retractions

/-- **Proposition 3.31, with values in `B^db / P`** — `𝔼^db : K μΓRV^db[*] → B^db / P`
(`eulerRetractionDBQuot`), followed by the identification `B^db / P ≅ ℤ[X]` of Notation 3.28, is
`eulerRetractionDB`. -/
alias proposition_3_31_quotient :=
  _root_.IntegrationTCVF.Section3.dbQuotientEquiv_eulerRetractionDBQuot

end IntegrationTCVF.Section3.Paper
