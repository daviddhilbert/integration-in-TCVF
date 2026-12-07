module

public import TCVFSection3.Standing
public import TCVFSection3.CanonicalVFSmoothness
public import TCVFSection3.Remark35Groupoid
public import TCVFSection3.CurveDerivatives
public import TCVFSection3.ResidueRays
public import TCVFSection3.RVDimension
public import Section4.BaseAndDimension
public import Section5.CanonicalPreparation
public import Section5.CanonicalRVProjectionLaws
public import Section5.CanonicalUnconditionalIntegration
public import Section5.LiftDimensionInduction
public import Section5.SaturatedFixedBase
import all Section5.CanonicalPreparation

/-!
# The model-level inputs of Section 3 under the standing hypotheses

The statements of Section 3 take as hypotheses properties of the model (o-minimality, quantifier
elimination, the dimension laws of `RV`, generic smoothness and constant-rank fibres, the induced
structure of the residue field, ...) and of the base `S` (saturation, definable points, the
integration package of the first paper). This file derives each of them, in the exact form of
the corresponding binder of the statements, from

* the standing hypotheses of Section 2 on the canonical model `d`, `std : Section2Standing d`;
* the literature used in Section 3, `lit : PaperLiterature d`;
* for the inputs about a base `S`: the standing assumption `IsStandingBase S` and smallness
  `IsSmallBase std S`, where needed.

All declarations are in the namespace `IntegrationTCVF.Section3.Standing`. The finite union law
for definable sets of empty interior in `K^n`, needed for generic smoothness of definable maps of
`VF`, is proved here from Corollary 4.4 of Macpherson, Marker and Steinhorn (`Standing.unions`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open FirstOrder FirstOrder.Language Set Cardinal
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {d : CanonicalQEModel T Tv F powerGraph K}

namespace Standing

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

/-! ### The language and the field -/

/-- The language names the ordered-field operations of `K`. -/
theorem hF (d : CanonicalQEModel T Tv F powerGraph K) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    InterpretsOrderedFieldTerms (A := K) F :=
  d.orderedTerms

/-- The language names the ordered-field operations of the residue field. -/
theorem hFres (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    InterpretsOrderedFieldTerms (A := Residue d.ring) F :=
  d.residueOrderedTerms std.tcvf

/-- The only relation symbol of the language is the order. -/
theorem only (std : Section2Standing d) : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le :=
  std.only

/-- **Quantifier elimination in the canonical model**: every sorted formula, with free variables
of any sorts, has a quantifier-free equivalent in `d` (first paper, Theorem 2.3). -/
theorem qe (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    ∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v,
        ψ.realize (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) v ↔
          φ.realize (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) v := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  intro W φ
  obtain ⟨ψ, hψ, eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs std.qe std.qeConvex
    std.omin std.presentation std.pair std.residueModel std.powers std.pullback std.wilkie
    std.exchange φ
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact ⟨ψ, hψ, fun v =>
    (eq ⟨CanonicalSort d.ring, d.structureOn, v, fun s => by cases s <;> exact ⟨0⟩, models⟩).symm⟩

/-- The valuation of `d` is nontrivial. -/
theorem valuation_nontrivial (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    d.ring.valuation.IsNontrivial := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  exact std.tcvf.1.nontrivial

/-- There is a positive field element of valuation less than `1`. -/
theorem exists_eps (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    ∃ ε : K, 0 < ε ∧ d.ring.valuation ε < 1 := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  obtain ⟨x, hx, hs⟩ :=
    (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp (valuation_nontrivial std)
  exact ⟨|x|, abs_pos.mpr hx, by rwa [valuation_abs]⟩

/-- A positive field element of valuation less than `1` (the `ε` of Lemma 3.2). -/
def eps (std : Section2Standing d) : K := (exists_eps std).choose

/-- `ε` is positive. -/
theorem ep (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    0 < eps std :=
  (exists_eps std).choose_spec.1

/-- `ε` has valuation less than `1`. -/
theorem small (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    d.ring.valuation (eps std) < 1 :=
  (exists_eps std).choose_spec.2

/-! ### O-minimality, monotonicity and uniform finiteness -/

/-- `K` is o-minimal. -/
theorem omin (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    IsOMinimal (K := K) L := by
  letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
  letI := d.models
  exact std.omin K F d.orderedTerms

/-- The residue field of `d` is a model of `T`. -/
theorem residue_models (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    Residue d.ring ⊨ T := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  exact std.tcvf.1.residueModel

/-- The residue field of `d` is o-minimal. -/
theorem ominRes (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    IsOMinimal (K := Residue d.ring) L := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  haveI := residue_models std
  exact std.omin (Residue d.ring) F (hFres std)

/-- **Monotonicity**: a definable unary function is continuous on each of finitely many unary
cells covering `K`. -/
theorem continuity (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    letI := Preorder.topology K
    ∀ g : K → K, (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => g (v 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = Set.univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn g B := by
  letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
  exact canonical_continuity_cells d std.omin std.calculus

/-- **Uniform finiteness**: a family of finite sets defined without parameters, indexed by tuples
of any shape, has bounded size. -/
theorem uniformAll (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    ∀ {P : Type u} (U : (P → K) → Finset K),
      (∅ : Set K).Definable L {w : Option P → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N := by
  letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  obtain ⟨R, -, -, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  obtain ⟨S, hS, -⟩ := std.exists_base
  intro P
  exact canonical_uniform_finiteness d std.aleph0_le std.saturated R S hS

/-- Uniform finiteness, for families indexed by tuples of field elements indexed by `K`, the
form taken by Lemma 3.2. -/
theorem uniform (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    ∀ U : (((Set.univ : Set K) : Type u) → K) → Finset K,
      (∅ : Set K).Definable L {w : Option ((Set.univ : Set K) : Type u) → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N :=
  fun U hU => uniformAll std U hU

/-! ### The residue field -/

/-- The residue field has a theory with quantifier elimination in a language whose only relation
is the order and which names the ordered-field operations: the theory `T`. -/
theorem hres (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    ResidueFieldQE d.ring L := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  exact ⟨T, residue_models std, F, std.qe, std.only, hFres std⟩

/-- **The induced structure on the residue field** (van den Dries 1997, Theorem A): a set of
residue tuples is definable in the language of `T` exactly when its embedding in `RV` is
definable. -/
theorem induced (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasInducedResidueDefinability d.ring
      (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) :=
  (lit.geometry d std.tcvf).1

/-- **O-minimal generic smoothness in the residue field**: a definable map of the residue field
is `C^p` on a definable dense open set. -/
theorem smooth (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasOMinimalGenericSmoothness L (Residue d.ring) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  exact (lit.omCalculus (Residue d.ring) (residue_models std) (hFres std)).1

/-- **Constant rank fibres in the residue field** (the first paper's `HasConstantRankFibers`, from
`PaperLiterature.omCalculus` in the residue field, a model of `T`). With generic smoothness it
gives the Jacobian sign pieces (`hasJacobianSignPieces_of_constantRank`). -/
theorem constRank (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasConstantRankFibers L (Residue d.ring) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  exact (lit.omCalculus (Residue d.ring) (residue_models std) (hFres std)).2

/-- **Maps of residue torsors are generically smooth** (first paper, Remark 3.29). -/
theorem tsmooth (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    TorsorGenericSmoothness d.ring (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) :=
  CanonicalQEModel.torsorGenericSmoothness d std.tcvf lit.omCalculus (induced std lit)

/-- **The one-variable mean value theorem in the residue field.** -/
theorem pure (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    ResidueUnaryCalculus (L := L) d.ring :=
  CanonicalQEModel.residueUnaryCalculus d std.tcvf lit.pureCalculus

/-- **The residue field is power-bounded.** -/
theorem powerBounded (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    IsPowerBounded (K := Residue d.ring) L := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  exact lit.powerBounded (Residue d.ring) (residue_models std) (hFres std)

/-- **Cell decomposition in the residue field** over the residues of the base. -/
theorem cells (std : Section2Standing d) (lit : PaperLiterature d)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow)) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasCellDecomposition L (residueRV d.ring ⁻¹' S.carrier .rv) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro n X hX
  exact lit.residueCells (Residue d.ring) (residue_models std) (hFres std) _ X hX

/-! ### The base -/

/-- `rv(-1)` lies in every base: `-1` is a field element of every substructure. -/
theorem neg (d : CanonicalQEModel T Tv F powerGraph K)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow)) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    rv d.ring (-1) ∈ S.carrier .rv := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  let B := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
  have minus : (-1 : K) ∈ S.carrier .vf :=
    (mem_subfieldOfFieldSubstructure F d.orderedTerms B _).mp (neg_mem (one_mem _))
  rw [← canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow (L := L)]
  exact S.rvMap_mem minus

/-- **Countable saturation of `RV` over a small base**: a descending sequence of nonempty
`RV`-sets definable over `S` has a common point. -/
theorem sat (std : Section2Standing d)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
    (hsmall : IsSmallBase std S) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    RVCountableSaturation S := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := convexStructure d.ring L
  intro n D
  obtain ⟨R, _, _, _⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact realizes_descending_rv_family S
    (realizes_fixed_base_types_of_field_saturation R std.aleph0_le std.saturated S.carrier
      hsmall _) D

/-! ### Weak o-minimality and the dimension laws -/

/-- **The valued field is weakly o-minimal**: every unary set definable in the one-sorted
`T`-convex valued field, with any parameters, is a finite union of convex sets (first paper,
from the Holly normal form). -/
theorem weak (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    letI := convexStructure d.ring L
    ∀ U : Set K, (Set.univ : Set K).Definable₁ (convexLanguage L) U → FiniteConvexUnion U := by
  letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
  letI := d.residueStructure
  exact canonical_weak_of_holly d (d.canonical_unaryValuativeSet std.tcvf std.presentation
    std.residueModel std.powers std.tyne std.vanDenDries)

/-- Exchange for term closure in `K`, with arbitrary parameters. -/
theorem closureExchange (std : Section2Standing d) :
    letI := d.field; letI := d.languageStructure
    ∀ (D : Set K) (x y : K), y ∈ Substructure.closure L (insert x D) →
      y ∉ Substructure.closure L D → x ∈ Substructure.closure L (insert y D) := by
  letI := d.field; letI := d.languageStructure
  letI := d.models
  exact termClosure_exchange std.qe F.zero (std.exchange K)

/-- A field element definable over a finite set of field elements in the one-sorted valued
field lies in the term closure of that set. -/
theorem dclSub (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    letI := convexStructure d.ring L
    ∀ (Q : Finset K) (x : K), (Q : Set K).Definable₁ (convexLanguage L) {x} →
      x ∈ Substructure.closure L (Q : Set K) := by
  letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  obtain ⟨R, -, -, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact canonical_convex_dcl_subset_closure d
    (d.adjunctionInputs_of_residue_sections d std.qe std.tcvf std.tcvf std.pullback std.wilkie
      std.exchange)
    std.omin std.qe (fun φ => qe std φ) std.aleph0_le std.functions_le
    (d.residueRestrictions_of_sections std.qe std.tcvf std.pullback) (valuation_nontrivial std)
    std.saturated (detects_new_RV_of_tyne F d.orderedTerms d.ring (std.tyne d std.tcvf))
    (closureExchange std) R

/-- The one-sorted valued field has a weakly o-minimal theory and exchange for definable
closure: the hypotheses of the dimension theory of Macpherson, Marker and Steinhorn. -/
theorem weaklyOMinimal (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    letI := convexStructure d.ring L
    HasWeaklyOMinimalTheory (convexLanguage L) (M := K) (convexOrderFormula F) ∧
      HasDefinableClosureExchange (convexLanguage L) K := by
  letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  have hκ : (0 : Cardinal) < #K :=
    Cardinal.aleph0_pos.trans_le (std.aleph0_le.trans std.small.le)
  exact ⟨hasWeaklyOMinimalTheory_of_isSat (weak std)
      (convex_order_formula (O := d.ring) F d.orderedTerms) std.saturatedModel hκ,
    convex_dcl_exchange (O := d.ring) (closureExchange std) (dclSub std)⟩

/-- **The finite union law for definable sets of empty interior**: a finite union of subsets of
`K^n` definable in the one-sorted valued field, each with empty interior, has empty interior.
This is Corollary 4.4 of Macpherson, Marker and Steinhorn (the dimension of a union is the
larger of the dimensions), applied to the weakly o-minimal valued field. -/
theorem unions (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    ∀ {n k : ℕ} (D : Fin k → Set (Fin n → K)),
      (∀ i, (Set.univ : Set K).Definable (convexLanguage L) (D i)) →
      (∀ i, interior (D i) = ∅) → interior (⋃ i, D i) = ∅ := by
  letI := d.field; letI := d.order; letI := d.orderedRing; letI := d.languageStructure
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  obtain ⟨hW, hX⟩ := weaklyOMinimal std
  intro n k D hD hI
  have key : ∀ s : Finset (Fin k),
      (Set.univ : Set K).Definable (convexLanguage L) (⋃ i ∈ s, D i) ∧
        projectionDimensionWithBot (⋃ i ∈ s, D i) < (n : WithBot ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨Set.definable_empty, dimensionWithBot_lt_arity_iff.mpr interior_empty⟩
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      refine ⟨(hD a).union ih.1, ?_⟩
      rw [lit.mms44 (convexLanguage L) K (convexOrderFormula F) hW hX (D a) _ (hD a) ih.1]
      exact max_lt (dimensionWithBot_lt_arity_iff.mpr (hI a)) ih.2
  have eq : (⋃ i, D i) = ⋃ i ∈ (Finset.univ : Finset (Fin k)), D i := by simp
  rw [eq]
  exact dimensionWithBot_lt_arity_iff.mp (key _).2

/-- **The dimension laws of the `RV`-sort** (Macpherson–Marker–Steinhorn, Corollary 4.4 and
Theorem 4.7, applied to `RV` with its induced structure): a finite union of definable sets of
dimension at most `k` has dimension at most `k`, and definably bijective sets have the same
dimension. -/
theorem laws (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    OrdinaryRVProjectionLaws (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := convexStructure d.ring L
  obtain ⟨R, -, repRV, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have hκ : (0 : Cardinal) < #K :=
    Cardinal.aleph0_pos.trans_le (std.aleph0_le.trans std.small.le)
  exact ordinaryRVProjectionLaws_of_mms R repRV F d.orderedTerms std.saturatedModel hκ
    (weak std) lit.mms44 lit.mms47

/-- **Unary weak o-minimality in `RV`**: a unary `RV`-set definable with any parameters is a
finite union of convex sets. -/
theorem tame (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    letI := rvLinearOrder d.ring d.convex
    UnaryRVWeakOMinimal (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := convexStructure d.ring L
  obtain ⟨R, -, repRV, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  intro U hU
  exact canonical_label_finiteConvexUnion d.ring d.convex d.rvPowers.pow
    (⟨fun _ => Set.univ, fun _ _ _ => Set.mem_univ _⟩ :
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
    R repRV (weak std) U hU

/-- **The projection rank theorem** of Macpherson, Marker and Steinhorn for the valued field
sort (Theorem 4.12 and Corollary 4.4), in the form used by the first paper. -/
theorem rank (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI := Preorder.topology K
    HasVFProjectionRankBySingletons (L := L) (hO := d.convex) (power := d.rvPowers.pow) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  obtain ⟨R, repVF, repRV, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact hasVFProjectionRankBySingletons_of_mms lit.mms44 lit.mms412 R repVF repRV F
    d.orderedTerms std.saturatedModel (std.aleph0_le.trans std.small.le) (valuation_nontrivial std)
    (weak std) (closureExchange std) (dclSub std)

/-! ### Generic smoothness of definable maps of `VF` -/

/-- **Definable maps of `VF` are generically smooth**: a map `Kⁿ → Kⁿ` whose coordinates have
definable graphs has strict partial derivatives at some point of every nonempty open set
(`CanonicalQEModel.vfGenericSmoothness`, with the finite union law `unions`). -/
theorem vfGenericSmoothness (std : Section2Standing d) (lit : PaperLiterature d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    VFGenericSmoothness d.ring (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI := d.models
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  intro n
  exact CanonicalQEModel.vfGenericSmoothness d std.tcvf std.qe std.qeConvex std.omin
    std.presentation std.pair std.residueModel std.powers std.pullback std.wilkie std.exchange
    std.only (continuity std) (fun U hU => uniformAll std U hU) (unions std lit)
    (lit.omCalculus K d.models d.orderedTerms).1 (lit.pureCalculus K d.models d.orderedTerms)

/-! ### Inputs over a base -/

/-- **The inputs of the finite union law of `VF`-dimension over a small base**: unary recovery,
the projection rank theorem, and saturation over named `RV`-fibers. -/
theorem vfDimensionInputs (std : Section2Standing d) (lit : PaperLiterature d)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
    (hsmall : IsSmallBase std S) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    VFDimensionInputs S := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := convexStructure d.ring L
  obtain ⟨R, -, -, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have hS : #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ std.μ := hsmall
  have hSvf : #(S.carrier .vf : Type u) ≤ std.μ :=
    (Cardinal.mk_le_of_injective
      (f := fun y : S.carrier .vf => (⟨.vf, y⟩ : TaggedVar (fun s => (S.carrier s : Type u))))
      (fun _ _ h => by cases h; rfl)).trans hS
  have satMixed (n : ℕ) (I : Type) (hI : Finite I) :
      RealizesFinitelySatisfiableTypes d.structureOn
        (WithBase S.carrier (MixedVariables n I)) (BaseAssignments S.carrier (MixedVariables n I)) := by
    letI := hI
    exact realizes_fixed_base_types_of_field_saturation R std.aleph0_le std.saturated S.carrier hS
      (MixedVariables n I)
  have recovery := canonical_unary_recovery d
    (d.adjunctionInputs_of_residue_sections d std.qe std.tcvf std.tcvf std.pullback std.wilkie
      std.exchange)
    std.omin std.qe (fun φ => qe std φ) std.aleph0_le std.functions_le (valuation_nontrivial std)
    std.saturated (detects_new_RV_of_tyne F d.orderedTerms d.ring (std.tyne d std.tcvf))
    (closureExchange std) S hSvf satMixed
  refine ⟨recovery, rank std lit, ?_⟩
  intro n m y
  letI := finite_tagged_variables (RVVariables (Fin m))
  exact realizes_generated_base_types_of_field_saturation R std.aleph0_le std.saturated S hS
    (rvTermAssignment (Z := CanonicalSort d.ring) y) (MixedVariables n Empty)

/-- **The inputs of Remark 3.5 over a small base**: those of the finite union law of
`VF`-dimension and the generic regularity of essential bijections. -/
theorem muVFInputs (std : Section2Standing d) (lit : PaperLiterature d)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
    (hsmall : IsSmallBase std S) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    MuVFInputs S := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  exact MuVFInputs.of_smoothness (vfDimensionInputs std lit S hsmall) d.orderedTerms
    (vfGenericSmoothness std lit)

/-- **The base is an elementary substructure** (Remark 2.8): a base satisfying the standing
assumption satisfies the same sorted formulas as `d`. -/
theorem elementary (std : Section2Standing d)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
    (hS : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      IsStandingBase S) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → S.carrier s),
      φ.realize S.structureOn v ↔
        φ.realize (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow)
          (fun s i => (v s i).val) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := std.universal
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have proper := models_interpretedValuedTheory_of_universal_and_proper d.ring d.convex
    d.rvPowers.pow F d.orderedTerms F.minusOne d.orderedTerms.realize_minusOne
    (std.presentation.interpretation powerGraph) Tv std.universalPart std.qeConvex std.axioms models
  intro W
  exact (canonical_elementary_field_bases d std.qe _
    (fun φ => exists_qf_equivalent_of_proper_tconvex_inputs std.qe std.qeConvex std.omin
      std.presentation std.pair std.residueModel std.powers std.pullback std.wilkie std.exchange φ)
    models (valuation_nontrivial std)
    (d.residueRestrictions_of_sections std.qe std.tcvf std.pullback) proper S hS.vfGenerated
    hS.nontrivial).1

/-- **Definable `RV`-sets have points in the base**: over a base satisfying the standing
assumption, every nonempty `RV`-set definable over `S` contains a tuple of points of `S`. -/
theorem witness (std : Section2Standing d)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
    (hS : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      IsStandingBase S) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    ∀ {n} (D : Set (Fin n → RV0 d.ring)),
      isRVSet (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) S D → D.Nonempty →
      ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro n D hD hne
  exact rv_base_witness _ S S (fun _ => subset_rfl) subset_rfl
    (fun φ a => elementary std S hS φ a) hD hne

/-- The first paper's integration package with positive Fubini over a small base satisfying the
standing assumption (`canonical_fixed_base_integration_of_saturation`). -/
theorem exists_projectionIntegration (std : Section2Standing d) (lit : PaperLiterature d)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
    (hS : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      IsStandingBase S) (hsmall : IsSmallBase std S) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    letI := Preorder.topology K
    haveI : OrderTopology K := ⟨rfl⟩
    Nonempty (FixedBaseProjectionIntegration S (neg d S)) := by
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  letI := std.universal
  obtain ⟨induced, residueTame, ambientCells, -⟩ := lit.geometry d std.tcvf
  obtain ⟨_, H, -⟩ := canonical_fixed_base_integration_of_saturation d std.tcvf std.qe
    std.qeConvex std.universalPart std.axioms std.omin std.presentation std.pair std.residueModel
    std.powers std.pullback std.wilkie std.exchange std.tyne std.only std.aleph0_le
    std.functions_le std.saturated induced residueTame ambientCells
    (d.canonical_unaryValuativeSet std.tcvf std.presentation std.residueModel std.powers std.tyne
      std.vanDenDries)
    std.calculus S hsmall hS.vfGenerated hS.nontrivial
  exact H

/-- **The first paper's integration package over the base** (`FixedBaseUnconditionalIntegration`,
used by Definition 3.6), over a small base satisfying the standing assumption. -/
def integration (std : Section2Standing d) (lit : PaperLiterature d)
    (S : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
    (hS : letI := d.field; letI := d.order; letI := d.orderedRing
      letI := d.languageStructure; letI := d.residueStructure
      letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
      IsStandingBase S) (hsmall : IsSmallBase std S) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    letI := Preorder.topology K
    haveI : OrderTopology K := ⟨rfl⟩
    FixedBaseUnconditionalIntegration S (neg d S) :=
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  (exists_projectionIntegration std lit S hS hsmall).some.toUnconditional (rank std lit)
    (laws std lit)

end Standing

end IntegrationTCVF.Section3
