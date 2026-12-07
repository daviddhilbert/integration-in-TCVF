module

public import Section2.PaperTCVFBridge
public import Section2.ElementaryGenerated
public import Section2.ValueResidueOrthogonality
public import Section2.ResidueCells
public import Section2.RVInvariants
public import Section2.HollyNormalForm
public import Section3.DefinablePoints
public import Section3.FixedHolly
public import Section3.PiecewiseFunctions
public import Section3.CanonicalPureBranches
public import Section3.ClosedDiscPoints
public import Section3.MixedPartitions
public import Section3.CanonicalBoundary
public import Section3.CanonicalContraction
public import Section3.CanonicalDiscParameters
public import Section3.CanonicalDifferentialPolynomial
public import Section4.PiecewiseValueLift
public import Section4.SignedAffinePartitions
public import Section5.CanonicalValueFiberDimension
public import Section5.CanonicalPreparation
public import Section5.CanonicalHollyMonotonicity
public import Section5.CanonicalRVValuePoints
public import Section5.CanonicalClosedDiscPoints
public import Section5.DefinableBijectionSchemes
public import Section5.LiftBoundaryDimension

/-!
# The statements of Section 2 cited from the first paper

The aliases and theorems below give selected Lean forms of statements from generalized-Euler
under their Section 2 numbers. The README gives further references.
-/

public section

namespace IntegrationTCVF.Section2.Cited

/-- Theorem 2.3, quantifier elimination (first paper, Theorem 2.16). -/
alias theorem_2_3 := GeneralizedEuler.Section2.tcvfAxioms_exists_qf_equivalent

/-- Lemma 2.6 (first paper, Lemma 2.28). -/
alias lemma_2_6 := GeneralizedEuler.Section5.canonical_value_fiber_dimension

/-- Remark 2.8: a `VF`-generated base with nontrivial value group is elementary (first paper,
Corollary 2.17 and Hypothesis 5.11). -/
alias remark_2_8 := GeneralizedEuler.Section2.elementary_iff_nontrivial_of_vfGenerated

/-- Remark 2.8 in the canonical model (first paper, Hypothesis 5.11). -/
alias remark_2_8_canonical := GeneralizedEuler.Section5.canonical_elementary_field_bases

/-- Remark 2.8, RV definable closure (first paper, Lemma 3.19).
With quantifier elimination and RV closure, an RV point definable over the base lies in it. -/
alias remark_2_8_rv := GeneralizedEuler.Section3.rv_definable_point_mem

/-- Value-residue orthogonality in coordinates, Lemma 2.10 here and Lemma 2.23 of the first
paper (van den Dries, Proposition 5.8). -/
alias lemma_2_10 := GeneralizedEuler.Section2.finite_ranges_of_crossSortRVGraph

/-- Remark 2.11, the Euler characteristic of a set with one value tuple (first paper,
Remark 2.30). -/
alias remark_2_11 := GeneralizedEuler.Section2.finiteValueRVEulerCharacteristic_eq_rvNormalize

/-- Theorem 2.12 (van den Dries, *Tame topology*, 8.2.11; first paper, Theorem 2.31). -/
alias theorem_2_12 := GeneralizedEuler.Section2.rvDefinablyEquivalent_iff_projectionDimension_euler

/-- Remark 2.16, Holly normal form (first paper, Remark 2.38). -/
alias remark_2_16 := GeneralizedEuler.Section2.existsUnique_hollyDecomposition

/-- Remark 2.16, definability of the Holly pieces over the original parameters.
This form uses a one-sorted language with a relation for the field order. -/
alias remark_2_16_fixed_base := GeneralizedEuler.Section3.fixed_base_holly_components

section SortedHolly

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 FirstOrder FirstOrder.Language Set

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

-- The formula for the leftmost component follows `GeneralizedEuler.Section5.fixed_base_sorted_holly_components`.
/-- The leftmost component test in Remark 2.16 is definable over the same two-sorted base
as the original VF set. -/
private theorem definable_sorted_leftmost_component
    (S : SortedSubstructure 𝓜) (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) {A : Set K}
    (defA : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ A}) :
    SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z |
      v .vf 0 ∈ A ∧ ∀ a ∈ A, ∀ z, a ≤ z → z ≤ v .vf 0 → z ∈ A} := by
  let U := MixedVariables 1 Empty
  let W := SumVariables U (SumVariables U U)
  let left : ∀ s, U s → W s := fun _ => Sum.inr ∘ Sum.inl
  let mid : ∀ s, U s → W s := fun _ => Sum.inr ∘ Sum.inr
  have le (x y : W .vf) : SortedDefinableOver 𝓜 S.carrier
      {w : SortedAssignment Z W | w .vf x ≤ w .vf y} := by
    let names : Fin 2 → SortedTerm L E (WithBase S.carrier W) .vf := ![.var (.inr x), .var (.inr y)]
    refine ⟨.rel (.vf F.le) (expandHomogeneousArgs names), fun w => ?_⟩
    let eval : ∀ s, SortedTerm L E (WithBase S.carrier W) s → Z s :=
      fun s t => t.realize 𝓜 (fun s => Sum.elim Subtype.val (w s))
    change w .vf x ≤ w .vf y ↔
      Structure.RelMap F.le (homogeneousArgs (X := Z) (s := .vf)
        (fun i => eval _ (expandHomogeneousArgs names i)))
    rw [expandHomogeneousArgs_map eval, homogeneousArgs_expand, hF.le]
    rfl
  have test := ((defA.pullback_relabel left).inter ((le (.inr (.inl 0)) (.inr (.inr 0))).inter
    (le (.inr (.inr 0)) (.inl 0)))).compl.union (defA.pullback_relabel mid)
  have raw := defA.inter (definable_forall_assignments test)
  convert raw using 1
  ext v
  change (v .vf 0 ∈ A ∧ ∀ a ∈ A, ∀ z, a ≤ z → z ≤ v .vf 0 → z ∈ A) ↔
    v .vf 0 ∈ A ∧ ∀ w : SortedAssignment Z (SumVariables U U),
      ¬ (w .vf (.inl 0) ∈ A ∧ w .vf (.inl 0) ≤ w .vf (.inr 0) ∧ w .vf (.inr 0) ≤ v .vf 0) ∨
      w .vf (.inr 0) ∈ A
  apply and_congr_right
  intro _
  constructor
  · intro h w
    exact imp_iff_not_or.mp (fun hw => h _ hw.1 _ hw.2.1 hw.2.2)
  · intro h a ha z haz hzv
    exact imp_iff_not_or.mpr (h (appendAssignments (fieldTupleAssignment (fun _ => a))
      (fieldTupleAssignment (fun _ => z)))) ⟨ha, haz, hzv⟩

/-- Remark 2.16, Holly normal form over the fixed two-sorted base. Every piece of the
Holly decomposition of a VF set definable over `S` is itself definable over `S`. -/
theorem remark_2_16_sorted
    (S : SortedSubstructure 𝓜) (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set K} (defA : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ A})
    {cells : Finset (Set K)} (hnf : IsHollyDecomposition O A cells) :
    ∀ C ∈ cells, SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ C} := by
  classical
  induction cells using (measure Finset.card).wf.induction generalizing A with
  | h cells ih =>
    intro C hC
    have cover (x : K) : x ∈ A ↔ ∃ B : cells, x ∈ B.val := by
      rw [hnf.2.1]
      simp
    have hconn (B : cells) : B.val.OrdConnected := by
      obtain ⟨_, lo, hi, _, _, he⟩ := hnf.1 B.val B.property
      exact he ▸ valuativeInterval_ordConnected lo hi
    have : Nonempty cells := ⟨⟨C, hC⟩⟩
    choose rep hrep using fun B : cells => (hnf.1 B.val B.property).1
    obtain ⟨B, hmin⟩ := Finite.exists_min rep
    have hsub {x : K} (hx : x ∈ B.val) : x ∈ A := (cover x).mpr ⟨B, hx⟩
    have hbelow {x y : K} (hx : x ∈ B.val) (hy : y ∈ A) (hyx : y ≤ x) : y ∈ B.val := by
      rcases le_total (rep B) y with h | h
      · exact (hconn B).out (hrep B) hx ⟨h, hyx⟩
      · obtain ⟨D, hyD⟩ := (cover y).mp hy
        have hrD := (hconn D).out hyD (hrep D) ⟨h, hmin D⟩
        rw [hnf.piece_eq_component O B.property (hrep B), ← hnf.piece_eq_component O D.property hrD]
        exact hyD
    have hfirst : B.val = {x | x ∈ A ∧ ∀ a ∈ A, ∀ z, a ≤ z → z ≤ x → z ∈ A} := by
      ext x
      constructor
      · intro hx
        exact ⟨hsub hx, fun a ha z haz hzx =>
          hsub ((hconn B).out (hbelow hx ha (haz.trans hzx)) hx ⟨haz, hzx⟩)⟩
      · rintro ⟨hx, hgap⟩
        rcases le_total x (rep B) with h | h
        · exact hbelow (hrep B) hx h
        · rw [hnf.piece_eq_component O B.property (hrep B), mem_ordConnectedComponent, uIcc_of_le h]
          exact fun z hz => hgap _ (hsub (hrep B)) z hz.1 hz.2
    have defB : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ B.val} := by
      simpa only [hfirst, mem_ofPred_eq] using definable_sorted_leftmost_component S F hF defA
    by_cases hCB : C = B.val
    · exact hCB ▸ defB
    let rest := cells.erase B.val
    have hcover : A \ B.val = ⋃ D ∈ rest, D := by
      ext x
      constructor
      · rintro ⟨hx, hout⟩
        obtain ⟨D, hxD⟩ := (cover x).mp hx
        exact mem_iUnion₂.mpr ⟨D.val, Finset.mem_erase.mpr ⟨fun e => hout (e ▸ hxD), D.property⟩, hxD⟩
      · intro hx
        obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hx
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hD
        refine ⟨(cover x).mpr ⟨⟨D, hmem⟩, hxD⟩, fun hxB => hne ?_⟩
        exact (hnf.piece_eq_component O hmem hxD).trans (hnf.piece_eq_component O B.property hxB).symm
    have hrest : IsHollyDecomposition O (A \ B.val) rest :=
      ⟨fun D hD => hnf.1 D (Finset.mem_of_mem_erase hD), hcover,
        fun D hD H hH => hnf.2.2 D (Finset.mem_of_mem_erase hD) H (Finset.mem_of_mem_erase hH)⟩
    exact ih rest (Finset.card_erase_lt_of_mem B.property) (A := A \ B.val)
      (defA.inter defB.compl) hrest C (Finset.mem_erase.mpr ⟨hCB, hC⟩)

end SortedHolly

/-- Lemma 2.17 (first paper, Lemma 3.3). -/
alias lemma_2_17 := GeneralizedEuler.Section3.piecewise_field_functions_of_qe

/-- Lemma 2.17 in the canonical model (first paper, Lemma 3.3). -/
alias lemma_2_17_canonical := GeneralizedEuler.Section3.canonical_pure_branches_of_valued_definability

/-- Corollary 2.18, monotonicity (first paper, Corollary 3.4). -/
alias corollary_2_18 := GeneralizedEuler.Section5.canonical_holly_monotonicity

/-- Lemma 2.19 (first paper, Lemma 3.6). -/
alias lemma_2_19 := GeneralizedEuler.Section5.canonical_elementary_extension_rv_points_over_signed_values

/-- Lemma 2.19, the VF point assertion (first paper, Lemma 3.6).
A VF point definable over base field parameters and arbitrary RV parameters lies in the base
when automorphisms fixing the base field and all of RV can move every field point outside it. -/
alias lemma_2_19_vf := GeneralizedEuler.Section3.vf_definable_point_mem

/-- Lemma 2.20 (first paper, Lemma 3.20). -/
alias lemma_2_20 := GeneralizedEuler.Section3.definable_closed_disc_has_base_point

/-- Lemma 2.21 (first paper, Corollary 3.21). -/
alias lemma_2_21 := GeneralizedEuler.Section5.canonical_elementary_extension_disc_cut_points

/-- Lemma 2.24 (first paper, Lemma 3.24). -/
alias lemma_2_24 := GeneralizedEuler.Section3.definable_mixed_discToDisc_partition

/-- Lemma 2.26 (first paper, Lemma 3.26). -/
alias lemma_2_26 := GeneralizedEuler.Section3.canonical_rv_boundary_dimension_lt

/-- Lemma 2.28 (first paper, Lemma 3.28). -/
alias lemma_2_28 := GeneralizedEuler.Section3.canonical_almost_contraction

/-- Lemma 2.29 (first paper, Lemma 4.12). -/
alias lemma_2_29 := GeneralizedEuler.Section4.lemma_4_12

/-- Lemma 2.29, the signed affine partition before lifting to RV (first paper, Lemma 4.12).
The partition follows from the signed interpretation, the value language, semilinearity,
and realization of affine avoidance types. -/
alias lemma_2_29_partition := GeneralizedEuler.Section4.signedAffinePartitions_of_semilinearity

/-- Lemma 2.32 (first paper, Lemma 3.8). -/
alias lemma_2_32 := GeneralizedEuler.Section3.canonical_elementary_extension_disc_parameter_field_closure

/-- Lemma 2.44 (first paper, Corollary 3.32). -/
alias lemma_2_44 := GeneralizedEuler.Section3.canonical_residue_differential_polynomial

section GivenModel

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  FirstOrder FirstOrder.Language Cardinal

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] {T : L.Theory} [T.IsUniversal]
  {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- The first paper's small immediate automorphisms (Lemma 2.20) in a fully saturated
valued field. An embedding with small VF domain that fixes its RV parameters extends to
an automorphism fixing all of RV. -/
private theorem small_immediate_automorphisms_of_saturation
    (d : CanonicalQEModel T Tv terms graph K) (inputs : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u, u, u} T) (hQE : EliminatesQuantifiers T)
    (hQEv : EliminatesQuantifiers Tv)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμK : μ < #K) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.languageStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K (#K) →
    HasSmallImmediateAutomorphisms d.structureOn (#K) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := convexStructure d.ring L
  intro sat S small e he
  exact d.exists_small_immediate_automorphism inputs hOM hQE hQEv terms.valued.toFieldTerms
    (hμ.trans (le_max_left _ _)) (max_lt hμK small) (hL.trans (le_max_left _ _))
    (d.orderedTerms.valued d.ring).toInterpretsFieldTerms (fun _ h => sat.realizesFieldTypes h)
    S (le_max_right _ _) e he

set_option linter.style.haveILetI false in
/-- Lemma 2.21 in the given model. If a VF set definable over a small two-sorted base
meets an open or closed disc in a nonempty proper subset, the disc contains a point of
the base field. -/
theorem lemma_2_21_model
    (d : CanonicalQEModel T Tv terms graph K) (inputs : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u, u, u} T) (hQE : EliminatesQuantifiers T)
    (hQEv : EliminatesQuantifiers Tv)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμK : μ < #K) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.languageStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K (#K) →
    HasTyneAdjunctionProperties terms d.orderedTerms d.ring →
    CanonicalDiscCutPoints d μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := convexStructure d.ring L
  intro sat tyne
  exact canonical_disc_cut_points_of_homogeneity d inputs hOM hQE hμ hμK hL
    (small_immediate_automorphisms_of_saturation d inputs hOM hQE hQEv hμ hμK hL sat)
    (detects_new_RV_of_tyne terms d.orderedTerms d.ring tyne)

set_option linter.style.haveILetI false in
/-- Lemma 2.32 in the given model. Every VF coordinate of a tuple definable over a small
two-sorted base with finitely many extra finite-radius disc codes lies in the field-language
closure of the base's VF parameters. -/
theorem lemma_2_32_model
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u, u, u} T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u, u, u} T)
    (wilkie : OneGeneratorWilkieBounds.{u, u, u, u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμK : μ < #K) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.languageStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K (#K) →
    HasTyneAdjunctionProperties terms d.orderedTerms d.ring →
    HasDiscParameterFieldClosure d μ := by
  letI := d.field
  letI := d.order
  letI := d.languageStructure
  letI := convexStructure d.ring L
  intro sat tyne
  have inputs : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  exact disc_parameter_field_closure_of_homogeneity d hd hQE hOM pullback wilkie exchange
    hμ hμK hL (small_immediate_automorphisms_of_saturation d inputs hOM hQE hQEv hμ hμK hL sat)
    sat tyne

end GivenModel

end IntegrationTCVF.Section2.Cited
