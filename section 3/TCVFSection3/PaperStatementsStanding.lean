module

public import TCVFSection3.StandingModel
public import TCVFSection3.StandingBase
public import TCVFSection3.Cited
public import TCVFSection3.VFFilteredUnion
public import TCVFSection3.ValueGroupoids
public import TCVFSection3.VFCategories
public import TCVFSection3.RVCategories
public import TCVFSection3.ValueCategories
public import TCVFSection3.Semirings
public import TCVFSection3.Remark35Groupoid
public import TCVFSection3.Remark35Categories
public import TCVFSection3.DegreeZeroCategories
public import TCVFSection3.DegreeZeroFormed
public import TCVFSection3.DifferentiablePieces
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
public import TCVFSection3.PowerDerivativesModel

/-!
# Section 3 · The statements of §3.1 in the standing setting

The numbered items 3.1–3.19 of Section 3 (§3.1, the categories of definable sets with volume
forms), stated in the paper's standing setting: a canonical model `d` of the first paper with the
standing hypotheses of Section 2 (`std : Section2Standing d`), the literature used in Section 3
(`lit : PaperLiterature d`), and a base `S` that is `VF`-generated with nontrivial value group
(`hS : IsStandingBase S`) and small (`hsmall : IsSmallBase std S`). The items of §3.2 are in
`TCVFSection3.PaperStatements`.

Each statement takes, besides these, only the hypotheses of the paper's statement. Every other
input of the development (dimension laws, saturation, definable points, quantifier elimination,
the value section `T` and the parameter sets of the base, the residue-field inputs, ...) is
derived from them in `TCVFSection3.StandingModel` and `TCVFSection3.StandingBase`. A statement
takes only those of `std`, `lit`, `hS` and `hsmall` that it uses. In particular the derivatives
at `1` of the residue powers (Miller, `PowerDerivatives`) are `Standing.pd std lit S`, proved
from the model by `powerDerivativesOfModel`, and the constant-rank fibres of the residue field,
from which the Jacobian sign pieces of definable bijections are derived
(`hasJacobianSignPieces_of_constantRank`), are `Standing.constRank std lit`. The Euler
characteristics `χ_g` and `χ_b` of `|Γ|` used in §3.2 are `Standing.chiG lit` and
`Standing.chiB lit`, from the literature fields `PaperLiterature.eulerGeometric` and
`PaperLiterature.eulerBounded`.

In this file and in `TCVFSection3.PaperStatements` the instances of `d` are put in scope by the
macros `canonical% d`, `values% d` and `signed% d S` of `TCVFSection3.StandingBase` and by
`gamma% d std lit S` below; `M₀[d]` is the canonical structure of `d`.
-/

public section

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder FirstOrder.Language
open GeneralizedEuler.Section4.Polyhedral Set CategoryTheory
open IntegrationTCVF.Section2 (Section2Standing IsStandingBase)
open scoped IntegrationTCVF.Section3.Standing

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace IntegrationTCVF.Section3.Paper

/-! ### Notation for the standing setting -/

set_option hygiene false in
/-- `M₀[d]`: the canonical sorted structure of the canonical model `d`. -/
scoped macro "M₀[" d:term "]" : term =>
  `(canonicalStructure (L := L) ($d).ring ($d).convex ($d).rvPowers.pow)

/-- `gamma% d std lit S body`: `values% d body` with the order of `|Γ|` (a strictly ordered
`E`-vector space, densely ordered and nontrivial) and the signed structure of `Γ` over the base
`S`. -/
scoped macro "gamma% " d:term:max ppSpace std:term:max ppSpace lit:term:max ppSpace S:term:max
    ppSpace body:term : term =>
  `(values% $d
    haveI := IntegrationTCVF.Section3.Standing.isStrictOrderedModule $lit
    haveI := IntegrationTCVF.Section3.Standing.denselyOrdered $std
    haveI := IntegrationTCVF.Section3.Standing.nontrivial $std
    signed% $d $S $body)

/-! The value-group data of the base, written out once. They refer to the binders
`d std lit S hS hsmall` of the statements. -/

set_option hygiene false in
/-- The lift `K₊ μΓ[*] → K₊ μΓRV[*]`, `[I] ↦ [I^♯]`. -/
scoped notation "μΓlift" => muGammaToRV (Standing.hv d) (Standing.hs d S) (Standing.powers d)
  (Standing.reps d S) (Standing.interpret d S) (Standing.defSharp lit S) (Standing.witness std S hS)
  (Standing.lang std S) (Standing.semi lit S) (Standing.affine std lit S hsmall)
  (Standing.laws std lit) (Standing.sat std S hsmall) (Standing.pd std lit S)

set_option hygiene false in
/-- The restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]`. -/
scoped notation "μΓres" => muGammaFiniteToRES (Standing.defSharp lit S) (Standing.interpret d S)
  (Standing.laws std lit) (Standing.sat std S hsmall) (Standing.witness std S hS)
  (Standing.baseG d S) (Standing.negOne_mem d S) (Standing.hres std) (Standing.trace std S)
  (Standing.cells std lit S) (Standing.smooth std lit) (Standing.T d S) (Standing.separate std S)
  (Standing.hmul std S)

set_option hygiene false in
/-- The map `μΓD : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*] → K₊ μΓRV[*]`. -/
scoped notation "μΓD" => muGammaD (Standing.hv d) (Standing.hs d S) (Standing.powers d)
  (Standing.reps d S) (Standing.interpret d S) (Standing.defSharp lit S) (Standing.witness std S hS)
  (Standing.lang std S) (Standing.semi lit S) (Standing.affine std lit S hsmall)
  (Standing.laws std lit) (Standing.sat std S hsmall)
    (Standing.pd std lit S)
  (Standing.baseG d S)
  (Standing.negOne_mem d S) (Standing.hres std) (Standing.trace std S) (Standing.cells std lit S)
  (Standing.smooth std lit) (Standing.T d S) (Standing.separate std S) (Standing.hmul std S)

set_option hygiene false in
/-- The algebra structures over `K₊ μΓ^c[*]` used by the tensor product of Proposition 3.19. -/
scoped macro "tensor% " body:term : term =>
  `(letI := finiteValueCommSemiring E (Standing.hmul std S)
    letI := residueAlgebra (Standing.interpret d S) (Standing.defSharp lit S)
      (Standing.witness std S hS) (Standing.laws std lit) (Standing.sat std S hsmall)
      (Standing.baseG d S) (Standing.negOne_mem d S) (Standing.hres std) (Standing.trace std S)
      (Standing.cells std lit S) (Standing.smooth std lit) (Standing.T d S)
      (Standing.separate std S) (Standing.hmul std S)
    letI := valueAlgebra (A := Standing.A d S) (JS := Standing.JS d S) (F := E)
      (Standing.hmul std S)
    letI := rvAlgebra (Standing.interpret d S) (Standing.defSharp lit S)
      (Standing.witness std S hS) (Standing.laws std lit) (Standing.sat std S hsmall)
      (Standing.baseG d S) (Standing.negOne_mem d S) (Standing.hres std) (Standing.trace std S)
      (Standing.cells std lit S) (Standing.smooth std lit) (Standing.T d S)
      (Standing.separate std S) (Standing.hmul std S)
    $body)

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}

/-- **Miller's theorem in the residue field, from the model** (`powerDerivativesOfModel`): the
derivatives at `1` of the residue powers `x ↦ x^e` form an order-preserving embedding of the
exponent field `E` in the residue field. It is proved from generic smoothness in the residue field
and the monotonicity of the positive powers (`Standing.hmono`, from `PaperLiterature.hmono`). -/
noncomputable def _root_.IntegrationTCVF.Section3.Standing.pd
    {d : CanonicalQEModel T Tv F powerGraph K} (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d PowerDerivatives d.ring d.rvPowers.pow :=
  values% d powerDerivativesOfModel (Standing.hv d) (Standing.hs d S) (Standing.powers d)
    (Standing.hres std) (Standing.trace std S) (Standing.smooth std lit) (Standing.g d)
    (Standing.agrees d) (Standing.hmono lit)

/-- **The inputs of Remark 3.5 for `μRV[k]` and `μΓRV[k]` over a small base**: those of Remark 3.9
(`exists_rvCorrespondence_differentiable_pieces`), derived from the standing setting. -/
theorem _root_.IntegrationTCVF.Section3.Standing.muRVInputs
    {d : CanonicalQEModel T Tv F powerGraph K} (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hsmall : IsSmallBase std S) :
    canonical% d MuRVInputs S :=
  values% d ⟨Standing.laws std lit, Standing.sat std S hsmall, Standing.tsmooth std lit,
    Standing.induced std lit, Standing.pure std lit, Standing.hres std,
    ⟨Standing.T d S, Standing.separate std S⟩⟩

/-- **The inputs of Remark 3.5 for `μΓ[k]` over a small base**: the facts about small definable sets
in `Γ^k`, from the semilinearity of the sets definable in `|Γ|` and Lemma 2.29. -/
theorem _root_.IntegrationTCVF.Section3.Standing.muGammaInputs
    {d : CanonicalQEModel T Tv F powerGraph K} (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hsmall : IsSmallBase std S) :
    gamma% d std lit S MuGammaInputs (J := Standing.JS d S) (Standing.A d S) E :=
  gamma% d std lit S MuGammaInputs.of_semilinear (Standing.interpret d S) (Standing.lang std S)
    (Standing.semi lit S) (Standing.affine std lit S hsmall)

/-! ## 3.1 The categories of definable sets with volume forms -/

/-! ### Definition 3.1

The `RV`-fiber dimension of a definable set `A`, the maximum of the `RV`-dimensions of its
`RV`-fibers `A_a`, `a ∈ A_VF`, is the first paper's
`GeneralizedEuler.Section4.mixedRVFiberDimension`
(the supremum over the fibers, with `⊥` for an empty fiber; the possible values form a finite set,
so the supremum is a maximum). -/

/-- **Lemma 3.2** — a definable bijection `A → A'` preserves the `RV`-fiber dimension. This is the
first paper's Lemma 4.2 (`Cited.lemma_3_2`), with its hypotheses (o-minimality, monotonicity,
uniform finiteness, quantifier elimination, the dimension laws of the `RV`-sort) derived from the
standing setting. -/
theorem lemma_3_2 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d
    letI := rvOrderTopology d.ring d.convex
    ∀ {n m n' m' : ℕ}
      {A : Set (SortedAssignment (CanonicalSort d.ring) (MixedVariables n (Fin m)))}
      {B : Set (SortedAssignment (CanonicalSort d.ring) (MixedVariables n' (Fin m')))},
      MixedGraphIso M₀[d] S A B →
        mixedRVFiberDimension (mixedTuple '' A) = mixedRVFiberDimension (mixedTuple '' B) :=
  canonical% d
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  fun iso => Cited.lemma_3_2 d.ring d.convex d.rvPowers.pow F (Standing.hF d) (Standing.only std)
    (Standing.qe std) (Standing.ep std) (Standing.small std) (Standing.omin std)
    (Standing.continuity std) (Standing.uniform std) (Standing.laws std lit) iso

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

/-- **Remark 3.5** — every category of definable sets of the section is a groupoid.

* `μVF[k]` and `μΓVF[k]`: their morphisms, essential bijections, are not defined everywhere, and the
  quotients `μVF[k]/∼` and `μΓVF[k]/∼` by the congruence `∼` (agreement outside a definable set of
  `VF`-dimension less than `k`) are groupoids, in which two morphisms have the same class exactly
  when they are congruent. The congruence is taken with the inputs `Standing.muVFInputs`.
* All other categories have morphisms defined everywhere, whose fields other than the bijection are
  propositions; no quotient is needed, and each is a groupoid: `VF[k]` (`VFCat`), `VF_*`
  (`VFStarCat`), `RV[k]` (`RVCat`), `RES[k]` (`RESCat`), `RV^db[k]` (`RVdbCat`); `μRV[k]`
  (`MuRVCat`), `μRES[k]` (`MuRESCat`), `volRV[k]` (`VolRVCat`), `volRES[k]` (`VolRESCat`),
  `μRV^db[k]` (`MuRVdbCat`); `μΓRV[k]` (`MuGammaRVCat`), `μΓRES[k]` (`MuGammaRESCat`),
  `volΓRV[k]` (`VolGammaRVCat`), `volΓRES[k]` (`VolGammaRESCat`), `μΓRV^db[k]`
  (`MuGammaRVdbCat`); `Γ[k]` (`ValueCat`), `Γ^c[k]` (`ValueCatFinite`), `μΓ[k]` (`MuGammaCat`),
  `μΓ^c[k]` (`MuGammaCatFinite`), `μΓ^db[k]` (`MuGammaCatDB`). Their isomorphisms are those of
  the definitions (`MuRVCat.nonempty_iso_iff` and the like). The categories with `RV`-volume forms
  use the inputs of Remark 3.9 (`Standing.muRVInputs`), those of `μΓ` the facts about small
  definable sets in `Γ^k` (`Standing.muGammaInputs`).

The graded sums `C[≤k]` and `C[*]` are in `remark_3_5_graded`. -/
theorem remark_3_5 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) (k : ℕ) :
    gamma% d std lit S
    letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
    letI : Fact (MuRVInputs S) := ⟨Standing.muRVInputs std lit S hsmall⟩
    letI : Fact (MuGammaInputs (J := Standing.JS d S) (Standing.A d S) E) :=
      ⟨Standing.muGammaInputs std lit S hsmall⟩
    ((IsGroupoid (CategoryTheory.Quotient (muVFRel (S := S) (k := k))) ∧
      ∀ {A B : MuVFObject M₀[d] S k} (G H : A ⟶ B),
        (CategoryTheory.Quotient.functor muVFRel).map G =
            (CategoryTheory.Quotient.functor muVFRel).map H ↔
          EssentialBijection.Congruent G.toEssential H.toEssential) ∧
    (IsGroupoid (CategoryTheory.Quotient (muGammaVFRel (S := S) (k := k))) ∧
      ∀ {A B : MuGammaVFObject M₀[d] S k} (G H : A ⟶ B),
        (CategoryTheory.Quotient.functor muGammaVFRel).map G =
            (CategoryTheory.Quotient.functor muGammaVFRel).map H ↔
          EssentialBijection.Congruent G.toEssential H.toEssential)) ∧
    (IsGroupoid (VFCat M₀[d] S k) ∧ IsGroupoid (VFStarCat M₀[d] S) ∧
      IsGroupoid (RVCat M₀[d] S k) ∧ IsGroupoid (RESCat M₀[d] S k) ∧
      IsGroupoid (RVdbCat M₀[d] S k)) ∧
    (IsGroupoid (MuRVCat S k) ∧ IsGroupoid (MuRESCat S k) ∧ IsGroupoid (VolRVCat S k) ∧
      IsGroupoid (VolRESCat S k) ∧ IsGroupoid (MuRVdbCat S k)) ∧
    (IsGroupoid (MuGammaRVCat S k) ∧ IsGroupoid (MuGammaRESCat S k) ∧
      IsGroupoid (VolGammaRVCat S k) ∧ IsGroupoid (VolGammaRESCat S k) ∧
      IsGroupoid (MuGammaRVdbCat S k)) ∧
    (IsGroupoid (ValueCat (J := Standing.JS d S) (Standing.A d S) k) ∧
      IsGroupoid (ValueCatFinite (J := Standing.JS d S) (Standing.A d S) k) ∧
      IsGroupoid (MuGammaCat (J := Standing.JS d S) (Standing.A d S) E k) ∧
      IsGroupoid (MuGammaCatFinite (J := Standing.JS d S) (Standing.A d S) E k) ∧
      IsGroupoid (MuGammaCatDB (J := Standing.JS d S) (Standing.A d S) E k)) :=
  gamma% d std lit S
  letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
  letI : Fact (MuRVInputs S) := ⟨Standing.muRVInputs std lit S hsmall⟩
  letI : Fact (MuGammaInputs (J := Standing.JS d S) (Standing.A d S) E) :=
    ⟨Standing.muGammaInputs std lit S hsmall⟩
  ⟨_root_.IntegrationTCVF.Section3.remark_3_5 (Standing.vfDimensionInputs std lit S hsmall)
    (Standing.hF d) (Standing.vfGenericSmoothness std lit) k,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

/-- **Remark 3.5, the graded sums** — the paper sets `C[≤k] = ⊕_{i ≤ k} C[i]` and
`C[*] = ⊕_k C[k]` for each category `C` of the section. As categories these are the disjoint
unions `Σ i, C[i]`, whose morphisms are those of the summands, and they are groupoids whenever
every `C[k]` is (`isGroupoid_sigma`), which `remark_3_5` gives for every family of the section. -/
theorem remark_3_5_graded (C : ℕ → Type*) [∀ k, Category (C k)] [∀ k, IsGroupoid (C k)] :
    IsGroupoid (Σ k, C k) ∧ ∀ k, IsGroupoid (Σ i : Fin (k + 1), C i) :=
  ⟨inferInstance, fun _ => inferInstance⟩

/-- **Definition 3.6** — the categories `RV[0]` and `VF[0]` are equivalent: the inclusion
`rvToVFZero` is an equivalence of categories `RVCat M₀ S 0 ≌ VFCat M₀ S 0`. It uses the first
paper's integration package over `S` (`Standing.integration`) and unary weak o-minimality in `RV`
(`Standing.tame`). The category `RV[k]`, with all definable bijections as morphisms, is `RVCat`, a
groupoid (`RVCat.instGroupoid`), on the first paper's `RVObject`s. -/
def definition_3_6 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    canonical% d (RVCat M₀[d] S 0 ≌ VFCat M₀[d] S 0) :=
  canonical% d
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  rvZeroEquivalenceFull S (Standing.integration std lit S hS hsmall) (Standing.tame std)

/-- **Definition 3.6, with `RV`-volume forms** — `μRV[0] ≌ μVF[0]`: the category `MuRVZeroCat S`
of the objects of `μRV[0]` with the morphisms of Definition 3.10 is equivalent to `μVF[0]`, by the
functor `muRVZeroToVF` (on objects `MuRVObject.toVF0`, on morphisms the same bijection). The
category `μVF[0]` is formed with the inputs `Standing.muVFInputs`, as in Remark 3.5. -/
def definition_3_6_mu (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) :
    canonical% d
    letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
    (MuRVZeroCat S ≌ MuVFObject M₀[d] S 0) :=
  canonical% d
  letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
  muRVZeroEquivalenceVF S

/-- **Definition 3.6, with `RV`-volume forms, modulo `∼`** — `μRV[0] ≌ μVF[0]/∼`, by the functor
`muRVZeroToVF` followed by the quotient functor of Remark 3.5. In degree `0` the congruence `∼` is
equality (`DegreeZero.congruent_iff_eq`). -/
def definition_3_6_mu_quotient (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hsmall : IsSmallBase std S) :
    canonical% d
    letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
    (MuRVZeroCat S ≌ CategoryTheory.Quotient (muVFRel (S := S) (k := 0))) :=
  canonical% d
  letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
  muRVZeroEquivalence S

/-- **Definition 3.6, with `Γ`-volume forms** — `μΓRV[0] ≌ μΓVF[0]`, by the functor
`muGammaRVZeroToVF`. -/
def definition_3_6_muGamma (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) :
    canonical% d
    letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
    (MuGammaRVZeroCat S ≌ MuGammaVFObject M₀[d] S 0) :=
  canonical% d
  letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
  muGammaRVZeroEquivalenceVF S

/-- **Definition 3.6, with `Γ`-volume forms, modulo `∼`** — `μΓRV[0] ≌ μΓVF[0]/∼`, by the functor
`muGammaRVZeroToVF` followed by the quotient functor of Remark 3.5. -/
def definition_3_6_muGamma_quotient (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hsmall : IsSmallBase std S) :
    canonical% d
    letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
    (MuGammaRVZeroCat S ≌ CategoryTheory.Quotient (muGammaVFRel (S := S) (k := 0))) :=
  canonical% d
  letI : Fact (MuVFInputs S) := ⟨Standing.muVFInputs std lit S hsmall⟩
  muGammaRVZeroEquivalence S

/-- **Definition 3.6, with `RV`-volume forms, on isomorphism classes** — `μVF[0]` and `μRV[0]`
have the same isomorphism classes, over every base and without further inputs. -/
def definition_3_6_mu_classes (d : CanonicalQEModel T Tv F powerGraph K)
    (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d
    (Quot (MuVFObject.Isomorphic (M := M₀[d]) (S := S) (k := 0)) ≃
      Quot (MuRVObject.Isomorphic (M := M₀[d]) (S := S) (k := 0))) :=
  canonical% d muVFZeroEquiv S

/-- **Definition 3.6, with `Γ`-volume forms, on isomorphism classes** — `μΓVF[0]` and `μΓRV[0]`
have the same isomorphism classes, over every base and without further inputs. -/
def definition_3_6_muGamma_classes (d : CanonicalQEModel T Tv F powerGraph K)
    (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d
    (Quot (MuGammaVFObject.Isomorphic (M := M₀[d]) (S := S) (k := 0)) ≃
      Quot (MuGammaRVObject.Isomorphic (M := M₀[d]) (S := S) (k := 0))) :=
  canonical% d muGammaVFZeroEquiv S

/-! ### Notation 3.7

An object `(U, f)` of `RV[≤ k]` with `f : U → RV₀^k` definable and finite-to-one is an
`RVLeObject`; its summand of degree `i` is `RVLeObject.component i`, on the points where `f` has
exactly `i` nonzero coordinates. `U_{≤k}` and `[U]_{≤k}` for a coordinate projection are
`RVLeObject.ofProj` and `RVLeObject.projClass` (module `ZeroPatterns`). -/

/-- **Notation 3.7** — every object of `RV[k]` is isomorphic to the summand of degree `k` of an
object `D_{≤k}` given by a coordinate projection, whose other summands are empty. It holds over
every base. -/
theorem notation_3_7 (d : CanonicalQEModel T Tv F powerGraph K)
    (S : canonical% d SortedSubstructure M₀[d]) {k : ℕ} :
    canonical% d
    ∀ V : RVObject M₀[d] S k,
      ∃ (n : ℕ) (hk : k ≤ n) (D : Set (Fin n → RV0 d.ring)) (hD : isRVSet M₀[d] S D)
        (hfin : ∀ y : Fin k → RV0 d.ring, {x ∈ D | x ∘ Fin.castLE hk = y}.Finite),
        ((RVLeObject.ofProj hk D hD hfin).component k).Isomorphic M₀[d] S V ∧
          ∀ i ≠ k, ((RVLeObject.ofProj hk D hD hfin).component i).carrier = ∅ :=
  canonical% d fun V => RVObject.exists_proj_presentation V

/-- **Notation 3.7, for objects of `RV[≤ k]`** — every family `(W_i)_{i ≤ k}` of objects of `RV[i]`
is isomorphic, summand by summand, to an object `D_{≤k}` given by a coordinate projection. It
holds over every base. -/
theorem notation_3_7_family (d : CanonicalQEModel T Tv F powerGraph K)
    (S : canonical% d SortedSubstructure M₀[d]) {k : ℕ} :
    canonical% d
    ∀ W : (i : Fin (k + 1)) → RVObject M₀[d] S i,
      ∃ (n : ℕ) (hk : k ≤ n) (D : Set (Fin n → RV0 d.ring)) (hD : isRVSet M₀[d] S D)
        (hfin : ∀ y : Fin k → RV0 d.ring, {x ∈ D | x ∘ Fin.castLE hk = y}.Finite),
        ∀ i : Fin (k + 1), ((RVLeObject.ofProj hk D hD hfin).component i).Isomorphic M₀[d] S (W i) :=
  canonical% d fun W => RVLeObject.exists_family_proj_presentation W

/-! ### Definition 3.8

`RES[k]` is the full subcategory of `RV[k]` on the objects with `RVObject.IsResidue`, the first
paper's predicate that `vrv(U)` is finite; as a groupoid it is `RESCat` (module
`PlainSubcategories`, `RESCat.instGroupoid`). -/

/-- **Remark 3.9, the differentiable pieces** — for a morphism `Φ : (U, f) → (V, g)` of `RV[k]`,
the correspondence `Φ†` is the union of the graphs of finitely many pairwise disjoint definable
bijections, each of which is differentiable everywhere when its domain has `RV`-dimension `k`:
its domain is open, and at each point it is a local function that is differentiable in the sense
of §2.3 (`HasNormalizedDerivative`, a total derivative of the induced map between the
multiplicative translations), whose matrix is that of its normalized partial derivatives. -/
theorem remark_3_9_pieces (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) {k : ℕ} :
    canonical% d
    ∀ (U V : RVObject M₀[d] S k) (Φ : U.carrier ≃ V.carrier),
      SortedDefinableOver M₀[d] S.carrier
          (rvGraph (X := CanonicalSort d.ring) fun x : U.carrier => (Φ x).val) →
        ∃ (N : ℕ) (C : Fin N → Set ((Fin k → RV0 d.ring) × (Fin k → RV0 d.ring))),
          (∀ i, isRVSet M₀[d] S
            {w : Fin k ⊕ Fin k → RV0 d.ring | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C i}) ∧
          (∀ i, ∀ p ∈ C i, ∀ q ∈ C i, (p.1 = q.1 ↔ p.2 = q.2)) ∧
          Pairwise (fun i j => Disjoint (C i) (C j)) ∧
          rvCorrespondence U V Φ = ⋃ i, C i ∧
          ∀ i, ¬ RVDimLT d.ring (Prod.fst '' C i) k →
            IsOpen (Prod.fst '' C i) ∧ ∀ p ∈ C i, ∃ φ D,
              IsLocalFunctionAt d.ring (C i) p.1 p.2 φ ∧ HasNormalizedDerivative φ p.1 D ∧
                HasNormalizedPartials d.ring φ p.1 D :=
  values% d fun U V Φ hΦ =>
    exists_rvCorrespondence_differentiable_pieces (Standing.laws std lit)
      (Standing.sat std S hsmall) (Standing.tsmooth std lit) (Standing.induced std lit)
      (Standing.pure std lit) (Standing.T d S) (Standing.separate std S) (Standing.hres std)
      U V Φ hΦ

/-- **Remark 3.9** — for a morphism `Φ` of `RV[k]`, `Φ†` is a local bijection outside a definable
set of `RV`-dimension less than `k`. -/
theorem remark_3_9 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) {k : ℕ} :
    canonical% d
    ∀ (U V : RVObject M₀[d] S k) (Φ : U.carrier ≃ V.carrier),
      SortedDefinableOver M₀[d] S.carrier
          (rvGraph (X := CanonicalSort d.ring) fun x : U.carrier => (Φ x).val) →
        ∃ B : Set (Fin U.arity → RV0 d.ring), isRVSet M₀[d] S B ∧ RVDimLT d.ring B k ∧
          ∀ x : U.carrier, x.val ∉ B →
            IsLocalBijectionAt (rvCorrespondence U V Φ) (U.label x) (V.label (Φ x)) :=
  values% d fun U V Φ hΦ =>
    rvCorrespondence_isLocalBijectionAt_of_induced (Standing.laws std lit)
      (Standing.sat std S hsmall) (Standing.induced std lit) (Standing.smooth std lit)
      (Standing.T d S) (Standing.separate std S) U V Φ hΦ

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
theorem remark_3_12_isomorphic (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hsmall : IsSmallBase std S) :
    canonical% d
    ∀ {k : ℕ} (U : MuGammaRVObject M₀[d] S (k + 1)) {t : RV0 d.ring}
      (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0),
      (∀ x, U.form x = signedLabel d.ring d.convex t) → U.Isomorphic (U.translate t ht ht0) :=
  canonical% d fun U _ ht ht0 hform =>
    _root_.IntegrationTCVF.Section3.remark_3_12_isomorphic (Standing.laws std lit)
      (Standing.sat std S hsmall) U ht ht0 hform

/-- **Remark 3.12 for the Grothendieck rings** — for `k > 0`, `K vΓRES[*] → K μΓRES[*]` maps the
homogeneous part of degree `k` bijectively onto that of `K μΓRES[*]`. -/
theorem remark_3_12_ring (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    canonical% d
    ∀ k : ℕ, Set.BijOn (volGammaRESToMuGammaRESRing (S := S))
      ((volGammaRES M₀[d] S).ringHomogeneous (k + 1))
      ((muGammaRES M₀[d] S).ringHomogeneous (k + 1)) :=
  values% d fun k =>
    _root_.IntegrationTCVF.Section3.remark_3_12_ring (laws := Standing.laws std lit)
      (sat := Standing.sat std S hsmall) (T := Standing.T d S) (separate := Standing.separate std S)
      (witness := Standing.witness std S hS) (Standing.tsmooth std lit) k

/-- **Remark 3.12** — for every `k > 0` the inclusion `vΓRES[k] ⊆ μΓRES[k]` induces an isomorphism
`K₊ vΓRES[k] ≅ K₊ μΓRES[k]` of Grothendieck semigroups, while for the other three pairs
`volΓRV ⊆ μΓRV`, `volRES ⊆ μRES` and `volRV ⊆ μRV` the induced map is not bijective (already in
degree `1`). -/
theorem remark_3_12 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    canonical% d
    (∀ k : ℕ, Function.Bijective (volToMuLevelPlus (S := S) (k + 1))) ∧
      ¬ Function.Bijective (volGammaRVToMuGammaRVLevelPlus (S := S) 1) ∧
      ¬ Function.Bijective (volRESToMuRESLevelPlus (S := S) 1) ∧
      ¬ Function.Bijective (volRVToMuRVLevelPlus (S := S) 1) :=
  values% d
  haveI := Standing.nontrivial std
  ⟨fun k => remark_3_12_semigroup_of_induced (Standing.T d S) (Standing.separate std S)
      (Standing.witness std S hS) (Standing.laws std lit) (Standing.sat std S hsmall)
      (Standing.induced std lit) (Standing.smooth std lit) k,
    remark_3_12_gammaRV_not_bijective (Standing.T d S) (Standing.separate std S),
    remark_3_12_res_not_bijective (Standing.induced std lit) (Standing.ominRes std)
      (Standing.powerBounded std lit) (Standing.hFres std) (Standing.pure std lit) (Standing.T d S)
      (Standing.separate std S),
    remark_3_12_rv_not_bijective (Standing.T d S) (Standing.separate std S)⟩

/-! ### Definition 3.13

The objects of `Γ[k]` and `Γ^c[k]` are the first paper's `ValueObject.Over` and
`ValueObject.IsFinite` (finite disjoint unions of definable subsets of `Γ^k`, given by tags).

The category `Γ[k]` is the groupoid `ValueCat` (module `ValueGroupoids`): its morphisms are the
bijections of tagged points whose graph on each pair of tags is definable (`ValueCat.Hom`), and
two objects are isomorphic in it exactly when they are in the first paper's sense
(`ValueCat.nonempty_iso_iff`). `Γ^c[k]` is its full subcategory of finite objects
(`ValueCatFinite`), again a groupoid. Over the base `S` the language of `Γ` is `Standing.JS d S`
and the parameters are `Standing.A d S`. -/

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

/-- **Lemma 3.16** — for a set `A ⊆ RV^k × Γ^l` definable over a tuple `α` of `Γ` (its pullback
`Ã` to `RV` is definable over `S`, with the fibers over the points of `RV` above `α`), with `A_RV`
a residue set, there is an `α`-definable finite partition of `A_RV` on whose pieces the fibers
`A_t` are constant. This is the first paper's Lemma 4.17, with the residue–value separation of the
standing setting. -/
theorem lemma_3_16 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d
    ∀ {p k l : ℕ} (α : Fin p → SignedValueGroup d.ring)
      (A : Set ((Fin k → RV0 d.ring) × (Fin l → SignedValueGroup d.ring)))
      (Ã : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 d.ring)), isRVSet M₀[d] S Ã →
      (∀ w ∈ labelFiber d.ring d.convex α,
        {t | Sum.elim w t ∈ Ã} = mixedValuePullback d.ring d.convex A) →
      (Set.range fun x : {x // ∃ γ, (x, γ) ∈ A} => signedLabel d.ring d.convex ∘ x.val).Finite →
      ∃ (n : ℕ) (U : Fin n → Set (Fin k → RV0 d.ring))
        (Ũ : Fin n → Set (Fin p ⊕ Fin k → RV0 d.ring)),
        (∀ i, isRVSet M₀[d] S (Ũ i)) ∧
        (∀ i, ∀ w ∈ labelFiber d.ring d.convex α, {x | Sum.elim w x ∈ Ũ i} = U i) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) ∧ (⋃ i, U i) = {x | ∃ γ, (x, γ) ∈ A} ∧
        ∀ i, ∀ x ∈ U i, ∀ x' ∈ U i, ∀ γ, (x, γ) ∈ A ↔ (x', γ) ∈ A :=
  values% d fun α A Ã hÃ family values =>
    Cited.lemma_3_16_parameters d.ring d.convex d.rvPowers.pow S (Standing.T d S)
      (Standing.separateValue std S) α A Ã hÃ family values

/-- **Lemma 3.16, over the base** — the case without value parameters: for a definable
`A ⊆ RV^k × Γ^l` with `A_RV` a residue set, there is a definable finite partition of `A_RV` on
whose pieces the fibers `A_t` are constant. -/
theorem lemma_3_16_base (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (S : canonical% d SortedSubstructure M₀[d]) (hS : canonical% d IsStandingBase S) :
    canonical% d
    ∀ {k l : ℕ} (A : Set ((Fin k → RV0 d.ring) × (Fin l → SignedValueGroup d.ring))),
      isRVSet M₀[d] S (mixedValuePullback d.ring d.convex A) →
      (Set.range fun x : {x // ∃ γ, (x, γ) ∈ A} => signedLabel d.ring d.convex ∘ x.val).Finite →
      ∃ (n : ℕ) (U : Fin n → Set (Fin k → RV0 d.ring)), (∀ i, isRVSet M₀[d] S (U i)) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) ∧ (⋃ i, U i) = {x | ∃ γ, (x, γ) ∈ A} ∧
        ∀ i, ∀ x ∈ U i, ∀ x' ∈ U i, ∀ γ, (x, γ) ∈ A ↔ (x', γ) ∈ A :=
  values% d fun A hA values =>
    Cited.lemma_3_16 d.ring d.convex d.rvPowers.pow S (Standing.T d S) (Standing.separate std S)
      (Standing.witness std S hS) A hA values

/-- **Lemma 3.17** — for a definable `A ⊆ RV^k × Γ^l` (with nonzero `RV`-coordinates) there are
finitely many definable injections `ρ_i : V_i → A_RV` whose images partition `A_RV`, with
`⋃_{t ∈ V_i} t × A^♯_{ρ_i(t)} = U_i × I_i^♯`, `U_i ⊆ (K⁺)^{k_i}`, `I_i ⊆ Γ^{l_i}`,
`k_i + l_i = k + l` and `k_i ≤ k` (`HasFiberedDecomposition`). -/
theorem lemma_3_17 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) :
    canonical% d
    ∀ {k l : ℕ} (A : Set ((Fin k → RV0 d.ring) × (Fin l → SignedValueGroup d.ring))),
      isRVSet M₀[d] S (mixedValuePullback d.ring d.convex A) → (∀ p ∈ A, ∀ i, p.1 i ≠ 0) →
        HasFiberedDecomposition S A :=
  gamma% d std lit S fun A hA hnz =>
    _root_.IntegrationTCVF.Section3.lemma_3_17
      (G := Standing.G d S) (JG := orderedValueLanguage E) (JH := L)
      (Standing.v d) (Standing.hv d) (Standing.s d S) (Standing.hs d S) d.rvPowers.pow S
      (Standing.B d S) (Standing.g d) (Standing.agrees d) (Standing.units d) (Standing.clamp d)
      (Standing.powers d) (Standing.primitives std S) (Standing.base d S) (Standing.reps d S)
      (Standing.rvQEFin std S) (Standing.gsat std lit S hsmall) (Standing.pull lit S)
      (Standing.negOne_mem d S) A hA hnz

/-- **Lemma 3.17, monomial form** — the same decomposition, with each injection a monomial map. -/
theorem lemma_3_17_monomial (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) :
    canonical% d
    ∀ {k l : ℕ} (A : Set ((Fin k → RV0 d.ring) × (Fin l → SignedValueGroup d.ring))),
      isRVSet M₀[d] S (mixedValuePullback d.ring d.convex A) → (∀ p ∈ A, ∀ i, p.1 i ≠ 0) →
        HasFiberedDecompositionWith S A (MonomialOn S) :=
  gamma% d std lit S fun A hA hnz =>
    _root_.IntegrationTCVF.Section3.lemma_3_17_monomial
      (G := Standing.G d S) (JG := orderedValueLanguage E) (JH := L)
      (Standing.v d) (Standing.hv d) (Standing.s d S) (Standing.hs d S) d.rvPowers.pow S
      (Standing.B d S) (Standing.g d) (Standing.agrees d) (Standing.units d) (Standing.clamp d)
      (Standing.powers d) (Standing.primitives std S) (Standing.base d S) (Standing.reps d S)
      (Standing.rvQEFin std S) (Standing.gsat std lit S hsmall) (Standing.pull lit S)
      (Standing.negOne_mem d S) A hA hnz

/-- **Remark 3.18, the lift** — the class of `(I, ω)` goes to the class of its lift
`(I^♯, id, ω ∘ vrv)` under the graded semiring homomorphism `muGammaToRV : K₊ μΓ[*] → K₊ μΓRV[*]`.
The map uses the derivatives at `1` of the residue powers, `Standing.pd std lit S`
(`powerDerivativesOfModel`). -/
theorem remark_3_18_lift (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    ∀ {k : ℕ} (U : MuValueObject (J := Standing.JS d S) (Standing.A d S) k),
      μΓlift ((muGamma (J := Standing.JS d S) (Standing.A d S) E).cls U) =
        gammaValue (Standing.defSharp lit S) U :=
  gamma% d std lit S fun U => muGammaToRV_cls (Standing.hv d) (Standing.hs d S)
    (Standing.powers d) (Standing.reps d S) (Standing.interpret d S) (Standing.defSharp lit S)
    (Standing.witness std S hS) (Standing.lang std S) (Standing.semi lit S)
    (Standing.affine std lit S hsmall) (Standing.laws std lit) (Standing.sat std S hsmall)
    (Standing.pd std lit S) U

/-- **Remark 3.18, the restriction** — the restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` is injective. -/
theorem remark_3_18_injective (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S Function.Injective μΓres :=
  gamma% d std lit S muGammaFiniteToRES_injective (Standing.hmul std S)
    (Standing.interpret d S) (Standing.defSharp lit S) (Standing.witness std S hS)
    (Standing.baseG d S) (Standing.laws std lit) (Standing.sat std S hsmall)
    (Standing.negOne_mem d S) (Standing.hres std) (Standing.trace std S) (Standing.cells std lit S)
    (Standing.smooth std lit) (Standing.T d S) (Standing.separate std S)
    (Standing.ordinary std lit S) (Standing.he d S) (Standing.unitLine std lit S)

/-- **Remark 3.18, compatibility** — the restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` is the restriction
of the lift `K₊ μΓ[*] → K₊ μΓRV[*]`. -/
theorem remark_3_18_compat (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    (GradedScissors.fullInclusion (muGammaRV M₀[d] S) (fun U => MuGammaRVObject.IsResidue U)).comp
        μΓres =
      (μΓlift).comp (GradedScissors.fullInclusion (muGamma (J := Standing.JS d S) (Standing.A d S) E)
        (fun U => MuValueObject.IsFinite U)) :=
  gamma% d std lit S muGammaFiniteToRES_compat (Standing.hv d) (Standing.hs d S)
    (Standing.powers d) (Standing.reps d S) (Standing.interpret d S) (Standing.defSharp lit S)
    (Standing.witness std S hS) (Standing.lang std S) (Standing.semi lit S)
    (Standing.affine std lit S hsmall) (Standing.laws std lit) (Standing.sat std S hsmall)
    (Standing.pd std lit S)
    (Standing.baseG d S) (Standing.negOne_mem d S) (Standing.hres std) (Standing.trace std S)
    (Standing.cells std lit S) (Standing.smooth std lit) (Standing.T d S) (Standing.separate std S)
    (Standing.hmul std S)

/-- **Remark 3.18, the map `μΓD`** — `μΓD([U] ⊗ [I]) = [U] · [I^♯]` on pure tensors of
`K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*]`. -/
theorem remark_3_18_tensor (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S tensor%
    ∀ (a : (muGammaRES M₀[d] S).Semiring)
      (b : (muGamma (J := Standing.JS d S) (Standing.A d S) E).Semiring),
      μΓD (a ⊗ₜ b) =
        GradedScissors.fullInclusion (muGammaRV M₀[d] S) (fun U => MuGammaRVObject.IsResidue U) a *
          μΓlift b :=
  gamma% d std lit S fun a b => muGammaD_tmul (Standing.hv d) (Standing.hs d S)
    (Standing.powers d) (Standing.reps d S) (Standing.interpret d S) (Standing.defSharp lit S)
    (Standing.witness std S hS) (Standing.lang std S) (Standing.semi lit S)
    (Standing.affine std lit S hsmall) (Standing.laws std lit) (Standing.sat std S hsmall)
    (Standing.pd std lit S)
    (Standing.baseG d S) (Standing.negOne_mem d S) (Standing.hres std) (Standing.trace std S)
    (Standing.cells std lit S) (Standing.smooth std lit) (Standing.T d S) (Standing.separate std S)
    (Standing.hmul std S) a b

/-- **Proposition 3.19** — `μΓD : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*] → K₊ μΓRV[*]` is an
isomorphism of graded semirings (`IsGradedIso`: bijective, and bijective from each homogeneous part
onto the part of the same degree). The proof uses the derivatives at `1` of the residue powers
(`Standing.pd std lit S`, Miller's theorem proved from the model) and, for definable bijections of
the residue field, the constant sign of the Jacobian on two definable pieces off a set with empty
interior (`hasJacobianSignPieces_of_constantRank` with `Standing.constRank std lit`). -/
theorem proposition_3_19 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S tensor%
    IsGradedIso
      (tensorGrading
        (R := (muGammaFinite (J := Standing.JS d S) (Standing.A d S) E).Semiring)
        (muGammaRES M₀[d] S).homogeneous
        (muGamma (J := Standing.JS d S) (Standing.A d S) E).homogeneous)
      (muGammaRV M₀[d] S).homogeneous (μΓD).toRingHom :=
  gamma% d std lit S prop_3_19_graded (Standing.hv d) (Standing.hs d S) (Standing.powers d)
    (Standing.reps d S) (Standing.interpret d S) (Standing.defSharp lit S)
    (Standing.witness std S hS) (Standing.lang std S) (Standing.semi lit S)
    (Standing.affine std lit S hsmall) (Standing.laws std lit) (Standing.sat std S hsmall)
    (Standing.pd std lit S)
    (Standing.B d S) (Standing.g d) (Standing.agrees d) (Standing.units d) (Standing.clamp d)
    (Standing.primitives std S) (Standing.base d S) (Standing.rvQEFin std S)
    (Standing.gsat std lit S hsmall) (Standing.pull lit S) (Standing.negOne_mem d S)
    (Standing.hres std) (Standing.trace std S) (Standing.cells std lit S) (Standing.smooth std lit)
    (Standing.T d S) (Standing.separate std S) (Standing.hmul std S) (Standing.ominRes std)
    (Standing.constRank std lit)

end IntegrationTCVF.Section3.Paper
