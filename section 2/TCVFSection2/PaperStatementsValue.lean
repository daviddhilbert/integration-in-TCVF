module

public import TCVFSection2.PaperStatementsCited
public import TCVFSection2.UnfoldingsCited
public import Section2.FixedBaseResidueFormulas
public import Section2.ValueFormulaPullback
public import Section4.FiniteScissors
public import Section4.SignedAffinePartitions
public import Section5.CanonicalSmallBase
public import Mathlib.Data.Finset.DenselyOrdered

/-!
# The induced residue and value structures

Remark 2.9 identifies the definable sets of the induced residue and value sorts over the base
and gives affine formulas on a finite partition of each signed value map. Lemma 2.29 gives
invertible affine actions for signed value bijections and lifts them to the full RV pullbacks.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2.Paper

open FirstOrder FirstOrder.Language Set Cardinal
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

section CanonicalBase

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [T.IsUniversal]
  {d : CanonicalQEModel T Tv F powerGraph K}

omit [LinearOrder E] [IsStrictOrderedRing E] [T.IsUniversal] in
set_option linter.style.haveILetI false in
/-- The RV image of the field constant `-1` belongs to every base. -/
private theorem baseRvMinusOneMem :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ S : SortedSubstructure d.structureOn, rv d.ring (-1) ∈ S.carrier .rv := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S
  let D := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
  have mem : (-1 : K) ∈ S.carrier .vf :=
    (mem_subfieldOfFieldSubstructure F d.orderedTerms D _).mp (neg_mem (one_mem _))
  rw [← canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow (L := L)]
  exact S.rvMap_mem mem

end CanonicalBase

section Definability

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [T.IsUniversal]
  {d : CanonicalQEModel T Tv F powerGraph K}

local notation "O" => d.ring
local notation "g" => d.powers
local notation "P" => d.rvPowers
local notation "V" => Additive d.ring.ValueGroupˣ
local notation "JV" => orderedValueLanguage E
local notation "v" => positiveValueLinearMap O d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero d.powers.one d.powers.add d.powers.mul d.rvPowers.units
local notation "pw" => positiveRVToRV0_smul O d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero d.powers.one d.powers.add d.powers.mul
local notation "W" => fixedBaseValueSubmodule O ‹SortedSubstructure d.structureOn› v pw
local notation "A" => fixedBaseSignedParameters (S := ‹SortedSubstructure d.structureOn›) v pw
local notation "JSigned" => signedDisjointLanguage SignTypeˣ (W : Set V) JV

set_option maxHeartbeats 1000000 in
omit [IsStrictOrderedRing E] in
/-- Fixed-base coordinate separation and transfer for the residue and ordered value sorts. -/
private theorem valueCoordinateTransfers (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := positiveRVModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul
    letI := unsignedValueModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul (P).units
    ∀ S : SortedSubstructure d.structureOn, ∃ σ : RVValueSection O,
      (∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet d.structureOn S D →
        (fixedBaseResidueParameters O S).Definable L (residueTrace O D)) ∧
      (∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet d.structureOn S D →
        @SplitDefinable JV L (O).ValueGroupˣ (Residue O) (orderedValuationStructure O) d.residueStructure (W : Set V) (fixedBaseResidueParameters O S) I
          {x : SplitAssignment (O).ValueGroupˣ (Residue O) I |
            (fun i => σ.join (x.1 i) (x.2 i)) ∈ D}) ∧
      (∀ {I : Type} [Finite I] (Y : Set (I → V)), (W : Set V).Definable JV Y →
        isRVSet d.structureOn S {t | (∀ i, t i ≠ 0) ∧ (fun i => rvValue O (t i)) ∈ Y}) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := positiveRVModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul
  letI := unsignedValueModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul (P).units
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder O d.convex
  letI := residue_isOrderedRing O d.convex
  letI := Preorder.topology (Residue O)
  intro S
  let M := d.structureOn
  let Tc := interpretedValuedTheory (std.presentation.interpretation powerGraph) F.minusOne Tv
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have qe {X : TCsort → Type u} (φ : SortedFormula L E X) :
      ∃ ψ : SortedFormula L E X, ψ.IsQF ∧ ∀ w, ψ.realize M w ↔ φ.realize M w := by
    obtain ⟨ψ, q, eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs std.qe std.qeConvex
      std.omin std.presentation std.pair std.residueModel std.powers std.pullback std.wilkie
      std.exchange φ
    exact ⟨ψ, q, fun w => (eq (⟨_, M, w, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel X)).symm⟩
  have continuous : ∀ e, Continuous (fun x : PositiveField K => ((g).pow e x : K)) := by
    obtain ⟨q, hq⟩ := std.powers K d.orderedTerms d.models
    intro e
    have eq (x : PositiveField K) : ((g).pow e x : K) = q.pow e x := by
      let a : Fin 2 → K := ![x.val, (q.pow e x : K)]
      have h := ((g).defines e a).mp ((q.defines e a).mpr (totalFieldPower_positive _ x))
      exact (totalFieldPower_positive _ x).symm.trans h
    rw [funext eq]
    exact hq e
  have terms := d.residueOrderedTerms std.tcvf
  obtain ⟨q, _⟩ := std.powers (Residue O) terms std.tcvf.1.residueModel
  have primitives := fixedBaseNativeCoordinateDefinability (S := S) v pw d.orderedTerms g P rfl
    continuous std.tcvf.1.matching q terms
  have neg := baseRvMinusOneMem (d := d) S
  have hv := positiveValueLinearMap_apply O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul (P).units
  obtain ⟨σ, old, commutes⟩ := exists_rvValueSection_preserving_base_and_powers O (g).pow (P).pow
    (P).agrees (g).zero (g).one (g).add (g).mul (P).units (positiveRVBase O S pw)
  have repOld (γ : (O).ValueGroupˣ) (hγ : Additive.ofMul γ ∈ W) :
      σ.representative γ ∈ S.carrier .rv := by
    rw [representative_eq]
    exact old γ hγ
  have coordOld (t : S.carrier .rv) : Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ W :=
    valueCoordinate_mem_fixedBaseValueSubmodule O S v hv pw neg t
  have params (t : S.carrier .rv) : (σ.encode t.val).1 ∈ ((W : Set V) : Set (O).ValueGroupˣ) ∧
      (σ.encode t.val).2 ∈ fixedBaseResidueParameters O S :=
    ⟨coordOld t, (σ.encode_mem_old_coordinates S (fun t ht => repOld _ (coordOld ⟨t, ht⟩)) t).2⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro I _ D hD
    exact residue_trace_definable O d.convex (P).pow S (fixedBaseResidueParameters O S)
      ((W : Set V) : Set (O).ValueGroupˣ) σ _ primitives (g).pow (P).agrees (P).offPositive (P).units commutes
      (fun φ => qe φ) params D hD
  · intro I _ D hD
    let coords := σ.canonicalCoordinatePresentation primitives (g).pow (P).agrees (P).offPositive
      (P).units commutes
    have hencode (t : RV0 O) : coords.encode t = σ.encode t :=
      congrFun (canonicalCoordinatePresentation_encode σ primitives (g).pow (P).agrees (P).offPositive
        (P).units commutes) t
    have hdecode (x : (O).ValueGroupˣ × Residue O) : coords.decode x = σ.join x.1 x.2 :=
      canonicalCoordinatePresentation_decode σ primitives (g).pow (P).agrees (P).offPositive (P).units
        commutes x
    have hinput (i : I) : @SplitDefinable JV L (O).ValueGroupˣ (Residue O) (orderedValuationStructure O) d.residueStructure (W : Set V)
        (fixedBaseResidueParameters O S) (I ⊕ Unit)
        (splitTermGraph (fun x : SplitAssignment (O).ValueGroupˣ (Residue O) I =>
          coords.encode (coords.decode (x.1 i, x.2 i)))) := by
      simp only [hencode, hdecode]
      exact σ.separated_decoded_coordinate_graph primitives i
    have h := coords.separated_rv_pullback S hD (fun φ => qe φ)
      (fun t => by rw [hencode]; exact params t) hinput
    simpa only [hdecode] using h
  · intro I _ Y hY
    have powerPos (e : E) (t : RV0 O) (ht : IsPositiveRV O t) : IsPositiveRV O ((P).pow e t) :=
      leadingTermPower_pos O ((P).agrees e) ht
    have powerValue (e : E) (t : RV0 O) (ht : IsPositiveRV O t) :
        rvValue O ((P).pow e t) = e • rvValue O t := by
      obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ht
      have hp : positiveRVToRV0 O (e • Additive.ofMul x).toMul = (P).pow e (positiveRVToRV0 O x) :=
        pw e (Additive.ofMul x)
      rw [← hp]
      change Additive.ofMul (RVValueSection.valueCoordinate _) =
        e • Additive.ofMul (RVValueSection.valueCoordinate _)
      rw [valueCoordinate_positiveRV, valueCoordinate_positiveRV, ← hv (e • Additive.ofMul x),
        (v).map_smul, hv (Additive.ofMul x)]
      rfl
    have reps (a : V) (ha : a ∈ W) :
        ∃ t ∈ S.carrier .rv, IsPositiveRV O t ∧ rvValue O t = a := by
      refine ⟨σ.representative a.toMul, repOld _ ha, σ.representative_pos _, ?_⟩
      change Additive.ofMul _ = Additive.ofMul a.toMul
      congr 1
      apply Units.ext
      rw [RVValueSection.coe_valueCoordinate (σ.representative_ne_zero _),
        σ.unsignedValue_representative]
    exact definable_nonzero_value_pullback (C := S) powerPos powerValue reps Y hY

omit [IsStrictOrderedRing E] in
/-- **Remark 2.9, residue field.** A set of residue tuples is definable in the
structure induced over the two-sorted base exactly when it is definable in the
language of `T` over the embedded residues of the base. -/
theorem remark_2_9_residue (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn) {n : ℕ} (D : Set (Fin n → Residue O)),
      isRVSet d.structureOn S (embeddedResidueSet O D) ↔
        (fixedBaseResidueParameters O S).Definable L D := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : Residue O ⊨ T := by
    letI := residueLinearOrder O d.convex
    letI := Preorder.topology (Residue O)
    exact std.tcvf.1.residueModel
  intro S n D
  constructor
  · intro h
    obtain ⟨_, trace, _, _⟩ := valueCoordinateTransfers std S
    have eq : residueTrace O (embeddedResidueSet O D) = D := by
      ext x
      rw [residueTrace_mem_iff, embeddedResidueSet_eq_image]
      constructor
      · rintro ⟨y, hy, he⟩
        exact (funext fun i => residueRV_injective O (congrFun he i)) ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    exact eq ▸ trace _ h
  · intro h
    exact fixedBase_embedded_residue_definable O d.convex (P).pow std.qe S std.only
      (fixedBaseResidueParameters O S) (fun _ hr => hr) D h (d.residueOrderedTerms std.tcvf)

omit [IsStrictOrderedRing E] in
/-- **Remark 2.9, ordered value group.** An unsigned value set is definable in
the induced structure over the two-sorted base exactly when it is definable in the
ordered exponent-vector-space language over the unsigned values of the base. -/
theorem remark_2_9_unsigned_value (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := positiveRVModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul
    letI := unsignedValueModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul (P).units
    ∀ (S : SortedSubstructure d.structureOn) {n : ℕ} (D : Set (Fin n → V)),
      isRVSet d.structureOn S {t | (∀ i, t i ≠ 0) ∧ (fun i => rvValue O (t i)) ∈ D} ↔
        (W : Set V).Definable JV D := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := positiveRVModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul
  letI := unsignedValueModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul (P).units
  intro S n D
  obtain ⟨σ, _, split, pullback⟩ := valueCoordinateTransfers std S
  refine ⟨fun h => ?_, pullback D⟩
  let U := {t : Fin n → RV0 O | (∀ i, t i ≠ 0) ∧ (fun i => rvValue O (t i)) ∈ D}
  have hslice := SeparatedSets.slice Set.definable_empty (fun h₁ h₂ => h₁.union h₂)
    (fun _ : Fin n => (1 : Residue O)) (split U h)
  have eq : ((fun γ : Fin n → (O).ValueGroupˣ => (γ, fun _ : Fin n => (1 : Residue O))) ⁻¹'
      {x : SplitAssignment (O).ValueGroupˣ (Residue O) (Fin n) |
        (fun i => σ.join (x.1 i) (x.2 i)) ∈ U}) = D := by
    ext γ
    change ((∀ i, σ.join (γ i) 1 ≠ 0) ∧ (fun i => rvValue O (σ.join (γ i) 1)) ∈ D) ↔ γ ∈ D
    rw [and_iff_right (fun i => σ.join_ne_zero (γ i) one_ne_zero)]
    simp only [rvValue, σ.valueCoordinate_join _ one_ne_zero]
    rfl
  exact eq ▸ hslice

private theorem signedLabel_valueCoordinate
    {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (R : ValuationSubring k) (hR : IsOrderConvex R) {t : RV0 R} (ht : t ≠ 0) :
    (signedLabel R hR t).2 = RVValueSection.valueCoordinate t := by
  apply Units.ext
  exact (unsignedValue_of_signedLabel R hR t ht).symm.trans
    (RVValueSection.coe_valueCoordinate ht).symm

private theorem sign_eq_iff_eq_one_iff (a b : SignTypeˣ) :
    a = b ↔ (a = 1 ↔ b = 1) := by
  refine ⟨fun h => h ▸ Iff.rfl, fun h => ?_⟩
  have signs (a : SignTypeˣ) : a = 1 ∨ a = -1 := by
    have nz := Units.ne_zero a
    cases ha : a.val
    · exact (nz ha).elim
    · exact Or.inr (Units.ext ha)
    · exact Or.inl (Units.ext ha)
  rcases signs a with ha | ha
  · exact ha.trans (h.mp ha).symm
  · rcases signs b with hb | hb
    · have no : (-1 : SignTypeˣ) ≠ 1 := fun hn => by
        have hval := congrArg Units.val hn
        change SignType.neg = SignType.pos at hval
        cases hval
      exact (no (ha.symm.trans (h.mpr hb))).elim
    · exact ha.trans hb.symm

omit [IsStrictOrderedRing E] in
/-- **Remark 2.9, signed value group.** Definability of the RV pullback of a
signed value set is equivalent to ordered-value definability over the base on
each of the finitely many sign strata. The signed language names these strata
and the predicates of the ordered exponent vector space over the base. -/
theorem remark_2_9_signed_value (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := positiveRVModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul
    letI := unsignedValueModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul (P).units
    ∀ (S : SortedSubstructure d.structureOn) {I : Type} [Fintype I] (D : Set (I → SignedValueGroup O)),
      letI : (JSigned).Structure (SignedValueGroup O) :=
        inferInstanceAs ((JSigned).Structure (SignTypeˣ × V))
      isRVSet d.structureOn S (signedSharp O d.convex D) ↔ (A).Definable JSigned D := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := positiveRVModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul
  letI := unsignedValueModule O (g).pow (P).pow (P).agrees (g).zero (g).one (g).add (g).mul (P).units
  intro S I _ D
  letI : (JSigned).Structure (SignedValueGroup O) := inferInstanceAs ((JSigned).Structure (SignTypeˣ × V))
  let label := signedLabel O d.convex
  have sharp_iff {t : I → RV0 O} :
      t ∈ signedSharp O d.convex D ↔ (∀ i, t i ≠ 0) ∧ label ∘ t ∈ D :=
    Iff.rfl
  have interpret : SignedInterpretation (J := JV) (H := JSigned) (W : Set V) A :=
    fixedBaseSignedInterpretation v pw
  obtain ⟨σ, _, split, pullback⟩ := valueCoordinateTransfers std S
  refine (Iff.trans ?_ (interpret D).symm)
  constructor
  · intro h b
    choose r rn rl using fun i => residue_for_sign O d.convex (b i)
    have hl (γ : (O).ValueGroupˣ) (i : I) : label (σ.join γ (r i)) = (b i, γ) := by
      have rep : label (σ.representative γ) = (1, γ) := by
        refine Prod.ext ((signedLabel_pos O d.convex (σ.representative_ne_zero γ)).mpr
          (σ.representative_pos γ)) ?_
        apply Units.ext
        exact (unsignedValue_of_signedLabel O d.convex _ (σ.representative_ne_zero γ)).symm.trans
          (σ.unsignedValue_representative γ)
      have nz : residueRV O (r i) ≠ 0 :=
        fun hz => rn i (residueRV_injective O (hz.trans (residueRV_zero O).symm))
      dsimp only [label] at rep ⊢
      rw [rvValueSection_join_eq, signedLabel_mul O d.convex (σ.representative_ne_zero γ) nz,
        rep, rl i]
      exact Prod.ext (one_mul _) (mul_one _)
    have hslice := SeparatedSets.slice Set.definable_empty (fun h₁ h₂ => h₁.union h₂) r
      (split (signedSharp O d.convex D) h)
    have eq : ((fun γ : I → (O).ValueGroupˣ => (γ, r)) ⁻¹'
        {x : SplitAssignment (O).ValueGroupˣ (Residue O) (I) |
          (fun i => σ.join (x.1 i) (x.2 i)) ∈ signedSharp O d.convex D}) =
        signInsert b ⁻¹' D := by
      ext γ
      change (fun i => σ.join (γ i) (r i)) ∈ signedSharp O d.convex D ↔ signInsert b γ ∈ D
      rw [sharp_iff, and_iff_right (fun i => σ.join_ne_zero _ (rn i))]
      have values : label ∘ (fun i => σ.join (γ i) (r i)) = signInsert b γ :=
        funext fun i => (hl (γ i) i).trans (signInsert_apply b γ i).symm
      rw [values]
    exact eq ▸ hslice
  · intro h
    let signs (b : I → SignTypeˣ) : Set (I → RV0 O) :=
      {t | ∀ i, IsPositiveRV O (t i) ↔ b i = 1}
    have defSigns (b : I → SignTypeˣ) : isRVSet d.structureOn S (signs b) := by
      have pos (i : I) : isRVSet d.structureOn S {t | IsPositiveRV O (t i)} := by
        let f : ∀ s, RVVariables Unit s → RVVariables (I) s
          | .vf => PEmpty.elim
          | .rv => fun _ => i
        have hp := (definable_positive_coordinates O d.convex (P).pow S (Q := Unit)).pullback_relabel f
        obtain ⟨φ, hφ⟩ := hp
        exact ⟨φ, fun w => (show IsPositiveRV O (w .rv i) ↔
          ∀ _ : Unit, IsPositiveRV O (w .rv i) from ⟨fun h _ => h, fun h => h ()⟩).trans (hφ w)⟩
      have guard (i : I) :
          isRVSet d.structureOn S {t | IsPositiveRV O (t i) ↔ b i = 1} := by
        by_cases hb : b i = 1
        · simpa only [hb, iff_true] using pos i
        · have hn : isRVSet d.structureOn S {t | ¬IsPositiveRV O (t i)} := (pos i).compl
          simpa only [hb, iff_false] using hn
      obtain ⟨φ, hφ⟩ := SortedDefinableOver.iInter guard
      exact ⟨φ, fun w => Set.mem_iInter.symm.trans (hφ w)⟩
    let pieces (b : I → SignTypeˣ) :=
      signs b ∩ {t | (∀ i, t i ≠ 0) ∧ (fun i => rvValue O (t i)) ∈ signInsert b ⁻¹' D}
    have defPieces (b : I → SignTypeˣ) : isRVSet d.structureOn S (pieces b) :=
      (defSigns b).inter (pullback _ (h b))
    have eq : signedSharp O d.convex D = ⋃ b, pieces b := by
      ext t
      rw [sharp_iff, Set.mem_iUnion]
      have hlabel (b : I → SignTypeˣ) (hn : ∀ i, t i ≠ 0) (hs : t ∈ signs b) :
          label ∘ t = signInsert b (fun i => rvValue O (t i)) := by
        funext i
        rw [signInsert_apply]
        exact Prod.ext ((sign_eq_iff_eq_one_iff _ _).mpr
          ((signedLabel_pos O d.convex (hn i)).trans (hs i)))
          (signedLabel_valueCoordinate O d.convex (hn i))
      constructor
      · rintro ⟨hn, hd⟩
        let b : I → SignTypeˣ := fun i => (label (t i)).1
        have hs : t ∈ signs b := fun i => (signedLabel_pos O d.convex (hn i)).symm
        refine ⟨b, hs, hn, ?_⟩
        change signInsert b (fun i => rvValue O (t i)) ∈ D
        rwa [← hlabel b hn hs]
      · rintro ⟨b, hs, hn, hd⟩
        exact ⟨hn, (hlabel b hn hs).symm ▸ (show signInsert b _ ∈ D from hd)⟩
    rw [eq]
    exact isRVSet_iUnion defPieces

end Definability

section OrderedValueFormulas

variable {E V : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module E V] [IsStrictOrderedModule E V]
  (G : Submodule E V)

private abbrev ValueRow (n : ℕ) := (Fin n → E) × G

variable {G}

private def ValueRow.eval {n} (a : ValueRow G n) (x : Fin n → V) : V :=
  (∑ i, a.1 i • x i) + a.2.val

private theorem ValueRow.eval_zero {n} (x : Fin n → V) : (0 : ValueRow G n).eval x = 0 := by
  simp [ValueRow.eval]

private theorem ValueRow.eval_add {n} (a b : ValueRow G n) (x : Fin n → V) :
    (a + b).eval x = a.eval x + b.eval x := by
  simp only [ValueRow.eval, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, Submodule.coe_add]
  abel

private theorem ValueRow.eval_smul {n} (c : E) (a : ValueRow G n) (x : Fin n → V) :
    (c • a).eval x = c • a.eval x := by
  change (∑ i, (c * a.1 i) • x i) + c • a.2.val = c • a.eval x
  simp only [ValueRow.eval, smul_add, Finset.smul_sum, smul_smul]

private theorem ValueRow.eval_neg {n} (a : ValueRow G n) (x : Fin n → V) :
    (-a).eval x = -a.eval x := by
  simpa only [neg_one_smul] using a.eval_smul (-1 : E) x

private theorem ValueRow.eval_sub {n} (a b : ValueRow G n) (x : Fin n → V) :
    (a - b).eval x = a.eval x - b.eval x := by
  simp only [sub_eq_add_neg, ValueRow.eval_add, ValueRow.eval_neg]

private def ValueRow.const {n} (c : G) : ValueRow G n := (0, c)

private theorem ValueRow.eval_const {n} (c : G) (x : Fin n → V) :
    (ValueRow.const c).eval x = c.val := by
  simp [ValueRow.const, ValueRow.eval]

private def ValueRow.var {n} (i : Fin n) : ValueRow G n := (Pi.single i 1, 0)

private theorem ValueRow.eval_var {n} (i : Fin n) (x : Fin n → V) :
    (ValueRow.var (G := G) i).eval x = x i := by
  classical
  simp [ValueRow.var, ValueRow.eval, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private def ValueRow.extend {n} (a : ValueRow G n) : ValueRow G (n + 1) :=
  (Fin.snoc a.1 0, a.2)

private theorem ValueRow.eval_extend {n} (a : ValueRow G n) (x : Fin n → V) (y : V) :
    a.extend.eval (Fin.snoc x y) = a.eval x := by
  simp [ValueRow.extend, ValueRow.eval, Fin.sum_univ_castSucc]

private def ValueRow.truncate {n} (a : ValueRow G (n + 1)) : ValueRow G n :=
  (Fin.init a.1, a.2)

private theorem ValueRow.eval_snoc {n} (a : ValueRow G (n + 1)) (x : Fin n → V) (y : V) :
    a.eval (Fin.snoc x y) = a.1 (Fin.last n) • y + a.truncate.eval x := by
  simp only [ValueRow.eval, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
    ValueRow.truncate, Fin.init_def]
  abel

/-- Membership is determined by finitely many affine tests with intercepts in `G`. -/
private def AffineTested {n} (P : (Fin n → V) → Prop) : Prop :=
  ∃ s : Finset (ValueRow G n), ∀ x y, (∀ a ∈ s, 0 ≤ a.eval x ↔ 0 ≤ a.eval y) → (P x ↔ P y)

private theorem AffineTested.false {n} :
    AffineTested (G := G) (n := n) (fun _ => False) :=
  ⟨∅, fun _ _ _ => Iff.rfl⟩

private theorem AffineTested.not {n} {P : (Fin n → V) → Prop} (h : AffineTested (G := G) P) :
    AffineTested (G := G) (fun x => ¬ P x) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun x y eq => (hs x y eq).not⟩

private theorem AffineTested.imp {n} {P Q : (Fin n → V) → Prop}
    (hP : AffineTested (G := G) P) (hQ : AffineTested (G := G) Q) :
    AffineTested (G := G) (fun x => P x → Q x) := by
  classical
  obtain ⟨s, hs⟩ := hP
  obtain ⟨t, ht⟩ := hQ
  exact ⟨s ∪ t, fun x y eq => (hs x y (fun a ha => eq a (Finset.mem_union_left _ ha))).imp
    (ht x y (fun a ha => eq a (Finset.mem_union_right _ ha)))⟩

private theorem AffineTested.nonneg {n} (a : ValueRow G n) :
    AffineTested (G := G) (fun x => 0 ≤ a.eval x) :=
  ⟨{a}, fun _ _ hs => hs a (Finset.mem_singleton_self _)⟩

private theorem AffineTested.lt {n} (a b : ValueRow G n) :
    AffineTested (G := G) (fun x => a.eval x < b.eval x) := by
  simpa only [ValueRow.eval_sub, sub_nonneg, not_le] using (AffineTested.nonneg (a - b)).not

private theorem AffineTested.eq {n} (a b : ValueRow G n) :
    AffineTested (G := G) (fun x => a.eval x = b.eval x) := by
  classical
  refine ⟨{a - b, b - a}, fun x y hs => ?_⟩
  have ab := hs (a - b) (by simp)
  have ba := hs (b - a) (by simp)
  simp only [ValueRow.eval_sub, sub_nonneg] at ab ba
  exact le_antisymm_iff.trans ((ba.and ab).trans le_antisymm_iff.symm)

omit [IsOrderedAddMonoid V] in
/-- The same relative order of two finite endpoint families permits the same cut in both. -/
private theorem exists_matching_cut [DenselyOrdered V] [NoMinOrder V] [NoMaxOrder V]
    {I : Type*} [Fintype I] (a b : I → V) (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (t : V) :
    ∃ u : V, (∀ i, a i ≤ t ↔ b i ≤ u) ∧ (∀ i, t ≤ a i ↔ u ≤ b i) := by
  classical
  by_cases ht : ∃ i, a i = t
  · obtain ⟨i, rfl⟩ := ht
    exact ⟨b i, fun j => h j i, fun j => h i j⟩
  push Not at ht
  let L : Finset V := Finset.univ.filter (fun i => a i < t) |>.image b
  let U : Finset V := Finset.univ.filter (fun i => t < a i) |>.image b
  obtain ⟨u, huL, huU⟩ := Finset.exists_between' L U (by
    intro l hl r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    exact lt_of_not_ge (fun e => ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2).not_ge
      ((h j i).mpr e)))
  have hl (i) (hi : a i < t) : b i < u :=
    huL _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
  have hr (i) (hi : t < a i) : u < b i :=
    huU _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
  refine ⟨u, fun i => ?_, fun i => ?_⟩ <;>
    rcases (ht i).lt_or_gt with hi | hi
  · simp [(hl i hi).le, hi.le]
  · simp [(hr i hi).not_ge, hi.not_ge]
  · simp [(hl i hi).not_ge, hi.not_ge]
  · simp [(hr i hi).le, hi.le]

private def ValueRow.endpoint {n} (a : ValueRow G (n + 1)) : ValueRow G n :=
  (-(a.1 (Fin.last n))⁻¹) • a.truncate

private theorem ValueRow.eval_factor {n} (a : ValueRow G (n + 1)) (x : Fin n → V) (t : V)
    (ha : a.1 (Fin.last n) ≠ 0) :
    a.eval (Fin.snoc x t) = a.1 (Fin.last n) • (t - a.endpoint.eval x) := by
  rw [a.eval_snoc, ValueRow.endpoint, ValueRow.eval_smul, smul_sub, smul_smul, mul_neg,
    mul_inv_cancel₀ ha, neg_one_smul, sub_neg_eq_add]

/-- Eliminating a coordinate requires only comparisons of the affine endpoints in that
coordinate and tests independent of it. All resulting intercepts still lie in `G`. -/
private theorem AffineTested.ex [DenselyOrdered V] [NoMinOrder V] [NoMaxOrder V]
    {n} {P : (Fin (n + 1) → V) → Prop} (hp : AffineTested (G := G) P) :
    AffineTested (G := G) (fun x => ∃ t, P (Fin.snoc x t)) := by
  classical
  obtain ⟨s, hs⟩ := hp
  let rows := s.image ValueRow.truncate ∪ (s.product s).image
    (fun p => p.2.endpoint - p.1.endpoint)
  refine ⟨rows, fun x y eq => ?_⟩
  have transport (x y : Fin n → V)
      (eq : ∀ r ∈ rows, 0 ≤ r.eval x ↔ 0 ≤ r.eval y) (t : V) :
      ∃ u, ∀ a ∈ s, 0 ≤ a.eval (Fin.snoc x t) ↔ 0 ≤ a.eval (Fin.snoc y u) := by
    have endOrd (i j : s) : i.val.endpoint.eval x ≤ j.val.endpoint.eval x ↔
        i.val.endpoint.eval y ≤ j.val.endpoint.eval y := by
      simpa only [ValueRow.eval_sub, sub_nonneg] using eq (j.val.endpoint - i.val.endpoint)
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i.val, j.val), Finset.mem_product.mpr ⟨i.property, j.property⟩, rfl⟩))
    obtain ⟨u, hlu, hul⟩ := exists_matching_cut (fun i : s => i.val.endpoint.eval x)
      (fun i : s => i.val.endpoint.eval y) endOrd t
    refine ⟨u, fun a ha => ?_⟩
    rcases lt_trichotomy (a.1 (Fin.last n)) 0 with h | h | h
    · rw [a.eval_factor x t h.ne, a.eval_factor y u h.ne]
      simpa only [smul_nonneg_iff, h.not_ge, h.le, false_and, true_and, false_or, sub_nonpos] using hul ⟨a, ha⟩
    · simp only [ValueRow.eval_snoc, h, zero_smul, zero_add]
      exact eq a.truncate (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    · rw [a.eval_factor x t h.ne', a.eval_factor y u h.ne']
      simpa only [smul_nonneg_iff_nonneg_of_pos_left h, sub_nonneg] using hlu ⟨a, ha⟩
  exact ⟨fun ⟨t, ht⟩ => let ⟨u, hu⟩ := transport x y eq t; ⟨u, (hs _ _ hu).mp ht⟩,
    fun ⟨u, hu⟩ => let ⟨t, ht⟩ := transport y x (fun r hr => (eq r hr).symm) u
      ⟨t, (hs _ _ ht).mp hu⟩⟩

private def valueTermRow {I : Type*} {n} (a : I → ValueRow G n) :
    (orderedValueLanguage E).Term I → ValueRow G n
  | .var i => a i
  | .func (.zero : ValueFunction E 0) _ => 0
  | .func (.add : ValueFunction E 2) t => valueTermRow a (t 0) + valueTermRow a (t 1)
  | .func (.neg : ValueFunction E 1) t => -valueTermRow a (t 0)
  | .func (.smul c : ValueFunction E 1) t => c • valueTermRow a (t 0)

private theorem valueTermRow_eval {I : Type*} {n} (a : I → ValueRow G n)
    (t : (orderedValueLanguage E).Term I) (x : Fin n → V) :
    (valueTermRow a t).eval x = t.realize (fun i => (a i).eval x) := by
  induction t with
  | var => rfl
  | func f t ih =>
    change ValueFunction E _ at f
    cases f with
    | zero => exact ValueRow.eval_zero x
    | add => rw [valueTermRow, ValueRow.eval_add, ih, ih]; rfl
    | neg => rw [valueTermRow, ValueRow.eval_neg, ih]; rfl
    | smul => rw [valueTermRow, ValueRow.eval_smul, ih]; rfl

private theorem valueFormula_affineTested [DenselyOrdered V] [NoMinOrder V] [NoMaxOrder V]
    {I : Type*} {m : ℕ} (φ : (orderedValueLanguage E).BoundedFormula I m) :
    ∀ {n : ℕ} (a : I → ValueRow G n) (b : Fin m → ValueRow G n),
      AffineTested (G := G) (fun x => φ.Realize (fun i => (a i).eval x) (fun i => (b i).eval x)) := by
  induction φ with
  | falsum => exact fun _ _ => AffineTested.false
  | equal t s =>
    intro n a b
    have he (t : (orderedValueLanguage E).Term _) (x : Fin n → V) :
        (valueTermRow (Sum.elim a b) t).eval x =
          t.realize (Sum.elim (fun i => (a i).eval x) (fun i => (b i).eval x)) := by
      rw [valueTermRow_eval]
      congr 1
      funext i
      cases i <;> rfl
    change AffineTested (fun x => t.realize _ = s.realize _)
    simp_rw [← he]
    exact AffineTested.eq _ _
  | rel r t =>
    intro n a b
    change ValueRelation _ at r
    cases r
    have he (j : Fin 2) (x : Fin n → V) :
        (valueTermRow (Sum.elim a b) (t j)).eval x =
          (t j).realize (Sum.elim (fun i => (a i).eval x) (fun i => (b i).eval x)) := by
      rw [valueTermRow_eval]
      congr 1
      funext i
      cases i <;> rfl
    change AffineTested (fun x => (t 0).realize _ < (t 1).realize _)
    simp_rw [← he]
    exact AffineTested.lt _ _
  | imp φ ψ ihφ ihψ => exact fun a b => (ihφ a b).imp (ihψ a b)
  | @all m φ ih =>
    intro n a b
    let a' (i : I) := (a i).extend
    let b' : Fin (m + 1) → ValueRow G (n + 1) :=
      Fin.snoc (fun i => (b i).extend) (ValueRow.var (G := G) (Fin.last n))
    have law (x : Fin n → V) (y : V) :
        (fun i => (b' i).eval (Fin.snoc x y)) =
          Fin.snoc (fun i => (b i).eval x) y := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [b', ValueRow.eval_var]
      · simp [b', ValueRow.eval_extend]
    have hs := ((ih a' b').not.ex).not
    simp only [law, a', ValueRow.eval_extend, not_exists, Classical.not_not] at hs
    exact hs

set_option linter.style.haveILetI false in
/-- A Boolean combination of affine row inequalities with intercepts in the base is
semilinear over that base. -/
private theorem semilinearOver_of_affine_tests {F V : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
    [Module F V] [IsStrictOrderedModule F V] {G : Submodule F V} {k n : ℕ}
    {D : Set (Fin k → V)} (a : Fin n → Fin k → F) (b : Fin n → G)
    (accept : (Fin n → Bool) → Prop)
    (h : ∀ x, x ∈ D ↔ accept (fun i => decide (0 ≤ (∑ j, a i j • x j) + (b i : V)))) :
    Polyhedral.SemilinearOver G D := by
  classical
  letI : DecidableEq (Fin k ⊕ Fin n) := Classical.decEq _
  let c (i : Fin n) : (Fin k ⊕ Fin n → F) →ₗ[F] F :=
    ∑ j, (Sum.elim (a i) (Pi.single i 1) j) • LinearMap.proj j
  let r (i : Fin n) : Polyhedral.PairSpace (Fin k) (Fin n) F →ₗ[F] F :=
    (c i).comp Polyhedral.packLinear.toLinearMap
  have comp (i : Fin n) : (r i).comp (Polyhedral.packLinear.symm.toLinearMap) = c i := by
    ext x
    simp [r]
  have coeff (i : Fin n) (j : Fin k ⊕ Fin n) :
      c i (Pi.single j 1) = Sum.elim (a i) (Pi.single i 1) j := by
    simp only [c, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine semilinearOver_iff.mpr ⟨n, b, n, r, accept, fun x => (h x).trans ?_⟩
  apply iff_of_eq
  congr 1
  funext i
  rw [polyhedralSigns_apply]
  apply Bool.decide_congr
  rw [comp]
  simp only [coeff, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The ordered value language defines semilinear sets over each value submodule, in the
parameter form of Theorem B used for the affine partitions in Remark 2.9 and Lemma 2.29. -/
private theorem orderedValue_semilinearOver [DenselyOrdered V] [NoMinOrder V] [NoMaxOrder V]
    {n : ℕ} {D : Set (Fin n → V)} (hd : (G : Set V).Definable (orderedValueLanguage E) D) :
    Polyhedral.SemilinearOver G D := by
  classical
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hd
  let a : G ⊕ Fin n → ValueRow G n := Sum.elim ValueRow.const (ValueRow.var (G := G))
  have hs := valueFormula_affineTested (G := G) φ a Fin.elim0
  obtain ⟨s, hs⟩ := hs
  let e := (Fintype.equivFin s).symm
  let signs (x : Fin n → V) (i : Fin (Fintype.card s)) := decide (0 ≤ (e i).val.eval x)
  let accept (b : Fin (Fintype.card s) → Bool) :=
    ∃ y : Fin n → V, φ.Realize (Sum.elim Subtype.val y) ∧ signs y = b
  apply semilinearOver_of_affine_tests (fun i => (e i).val.1) (fun i => (e i).val.2) accept
  intro x
  change φ.Realize (Sum.elim Subtype.val x) ↔ accept (signs x)
  refine ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, he⟩
  have h (x : Fin n → V) : (fun i => (a i).eval x) = Sum.elim Subtype.val x := by
    funext i
    cases i <;> simp [a, ValueRow.eval_const, ValueRow.eval_var]
  have i₀ (x : Fin n → V) : φ.Realize (Sum.elim Subtype.val x) ↔
      FirstOrder.Language.BoundedFormula.Realize φ (fun i => (a i).eval x)
        (fun i => (Fin.elim0 i : ValueRow G n).eval x) := by
    change FirstOrder.Language.BoundedFormula.Realize φ (Sum.elim Subtype.val x) Fin.elim0 ↔ _
    have hz : (fun i : Fin 0 => (Fin.elim0 i : ValueRow G n).eval x) = (Fin.elim0 : Fin 0 → V) :=
      funext (fun i => i.elim0)
    exact Iff.of_eq (congrArg₂ (FirstOrder.Language.BoundedFormula.Realize φ) (h x).symm hz.symm)
  apply (i₀ x).mpr ((hs y x ?_).mp ((i₀ y).mp hy))
  intro r hr
  let j : s := ⟨r, hr⟩
  have hm := congrFun he (e.symm j)
  change decide (0 ≤ (e (e.symm j)).val.eval y) = decide (0 ≤ (e (e.symm j)).val.eval x) at hm
  rw [e.apply_symm_apply] at hm
  exact ⟨fun h => of_decide_eq_true (hm.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (hm.trans (decide_eq_true h))⟩

end OrderedValueFormulas

/-- A finite partition for a value map modulo signs, with a rectangular coefficient matrix
and intercepts in the base value submodule. -/
structure RectangularSignedAffinePartition {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {JG : Language} [JG.Structure V] (G : Submodule F V) {n m : ℕ}
    {D : Set (Fin n → SignTypeˣ × V)} (f : D → Fin m → SignTypeˣ × V) where
  count : ℕ
  inputSign : Fin count → Fin n → SignTypeˣ
  outputSign : Fin count → Fin m → SignTypeˣ
  domain : Fin count → Set (Fin n → V)
  definable : ∀ i, (G : Set V).Definable JG (domain i)
  matrix : Fin count → Matrix (Fin m) (Fin n) F
  intercept : Fin count → Fin m → G
  cover : (⋃ i, signInsert (inputSign i) '' domain i) = D
  disjoint : Pairwise fun i j =>
    Disjoint (signInsert (inputSign i) '' domain i) (signInsert (inputSign j) '' domain j)
  action : ∀ i (a : Fin n → V), a ∈ domain i → ∀ x : D, signInsert (inputSign i) a = x.val →
    ∀ j, f x j = (outputSign i j, (∑ k, matrix i j k • a k) + (intercept i j).val)

section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {JG JS : Language} [JG.Structure V] [JS.Structure (SignTypeˣ × V)]
  {G : Submodule F V} {A : Set (SignTypeˣ × V)}

/-- Pad the input with signed identities and pair each output with its input. The resulting
bijection has a square affine partition, whose restriction to the padded slice gives
rectangular affine formulas for the original map. -/
private theorem rectangularSignedAffinePartition (baseOne : (1, (0 : V)) ∈ A)
    (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
    {n m : ℕ} {D : Set (Fin n → SignTypeˣ × V)} (f : D → Fin m → SignTypeˣ × V)
    (hf : A.Definable JS {w : Fin n ⊕ Fin m → SignTypeˣ × V |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ f x = w ∘ Sum.inr}) :
    Nonempty (RectangularSignedAffinePartition (JG := JG) G f) := by
  classical
  let c : SignTypeˣ × V := (1, 0)
  let q : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  let l : Fin n → Fin (n + m) := q ∘ Sum.inl
  let r : Fin m → Fin (n + m) := q ∘ Sum.inr
  let pack {X : Type _} (a : Fin n → X) (b : Fin m → X) : Fin (n + m) → X :=
    Sum.elim a b ∘ q.symm
  have pack_l {X : Type _} (a : Fin n → X) (b : Fin m → X) : pack a b ∘ l = a := by
    funext i
    simp [pack, l]
  have pack_r {X : Type _} (a : Fin n → X) (b : Fin m → X) : pack a b ∘ r = b := by
    funext i
    simp [pack, r]
  have pack_eta {X : Type _} (w : Fin (n + m) → X) : pack (w ∘ l) (w ∘ r) = w := by
    funext j
    obtain ⟨i, rfl⟩ := q.surjective j
    cases i <;> simp [pack, l, r]
  let pad (x : Fin n → SignTypeˣ × V) := pack x (fun _ => c)
  let B : Set (Fin (n + m) → SignTypeˣ × V) :=
    {w | w ∘ l ∈ D ∧ w ∘ r = fun _ => c}
  let C : Set (Fin (n + m) → SignTypeˣ × V) :=
    {w | ∃ x : D, x.val = w ∘ l ∧ f x = w ∘ r}
  have defD : A.Definable JS D := by
    convert hf.image_comp Sum.inl using 1
    ext x
    constructor
    · intro hx
      exact ⟨Sum.elim x (f ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, _⟩, rfl⟩
      change _ ∘ Sum.inl ∈ D
      rw [← hy]
      exact y.property
  have defB : A.Definable JS B := by
    have defConst := Set.definable_iInter_of_finite
      (fun j : Fin m => (Set.DefinableFun.proj (i := r j) JS).ofPred_eq_const baseOne)
    convert (defD.preimage_comp l).inter defConst using 1
    ext w
    simp [B, funext_iff, c, Function.comp_apply]
  have defC : A.Definable JS C := hf.preimage_comp q
  let e : B ≃ C :=
    { toFun := fun x =>
        ⟨pack (x.val ∘ l) (f ⟨_, x.property.1⟩), ⟨⟨_, x.property.1⟩,
          (pack_l _ _).symm, (pack_r _ _).symm⟩⟩
      invFun := fun y =>
        ⟨pad (y.val ∘ l), by
          obtain ⟨x, hl, hr⟩ := y.property
          exact ⟨(pack_l _ _).symm ▸ hl ▸ x.property, pack_r _ _⟩⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change pack (pack (x.val ∘ l) (f ⟨_, x.property.1⟩) ∘ l) (fun _ => c) = x.val
        rw [pack_l, ← x.property.2, pack_eta]
      right_inv := by
        intro y
        obtain ⟨x, hl, hr⟩ := y.property
        apply Subtype.ext
        have hD : pad (y.val ∘ l) ∘ l ∈ D := by
          unfold pad
          rw [pack_l, ← hl]
          exact x.property
        change pack (pad (y.val ∘ l) ∘ l) (f ⟨pad (y.val ∘ l) ∘ l, hD⟩) = y.val
        have hx : (⟨pad (y.val ∘ l) ∘ l, hD⟩ : D) = x :=
          Subtype.ext ((pack_l _ _).trans hl.symm)
        rw [hx, hr]
        unfold pad
        rw [pack_l, pack_eta] }
  have squareGraph (w : Fin (n + m) ⊕ Fin (n + m) → SignTypeˣ × V) :
      (∃ x : B, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr) ↔
        w ∘ Sum.inr ∈ C ∧
        (∀ j, w (Sum.inl (l j)) = w (Sum.inr (l j))) ∧
        (∀ j, w (Sum.inl (r j)) = c) := by
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨hy ▸ (e x).property, ?_, ?_⟩
      · intro j
        change (w ∘ Sum.inl) (l j) = (w ∘ Sum.inr) (l j)
        rw [← congrFun hx (l j), ← congrFun hy (l j)]
        change (x.val ∘ l) j = (pack (x.val ∘ l) (f ⟨_, x.property.1⟩) ∘ l) j
        rw [pack_l]
      · intro j
        change (w ∘ Sum.inl) (r j) = c
        rw [← congrFun hx (r j)]
        exact congrFun x.property.2 j
    · rintro ⟨hy, hs, hc⟩
      obtain ⟨y, hl, hr⟩ := hy
      have hsame : (w ∘ Sum.inl) ∘ l = (w ∘ Sum.inr) ∘ l := funext hs
      let x : B := ⟨w ∘ Sum.inl, ⟨hsame.symm ▸ hl ▸ y.property, funext hc⟩⟩
      have hxy : (⟨x.val ∘ l, x.property.1⟩ : D) = y :=
        Subtype.ext (hsame.trans hl.symm)
      refine ⟨x, rfl, ?_⟩
      change pack (x.val ∘ l) (f ⟨x.val ∘ l, x.property.1⟩) = w ∘ Sum.inr
      rw [hxy, hr]
      change pack ((w ∘ Sum.inl) ∘ l) ((w ∘ Sum.inr) ∘ r) = w ∘ Sum.inr
      rw [hsame, pack_eta]
  have de : A.Definable JS {w : Fin (n + m) ⊕ Fin (n + m) → SignTypeˣ × V |
      ∃ x : B, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} := by
    have defEqual := Set.definable_iInter_of_finite fun j : Fin n =>
      (Set.DefinableFun.proj (A := A) (i := Sum.inl (l j)) JS).ofPred_eq
        (Set.DefinableFun.proj (i := Sum.inr (l j)) JS)
    have defConst := Set.definable_iInter_of_finite fun j : Fin m =>
      have proj := Set.DefinableFun.proj (i := (Sum.inl (r j) : Fin (n + m) ⊕ Fin (n + m))) JS
      proj.ofPred_eq_const baseOne
    convert (defC.preimage_comp Sum.inr).inter (defEqual.inter defConst) using 1
    ext w
    simpa only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter] using squareGraph w
  obtain ⟨p⟩ := HasSignedAffinePartitions.partition affine defB defC e de
  let pad0 (a : Fin n → V) := pack a (fun _ => 0)
  let Q (i : Fin p.count) : Set (Fin n → V) :=
    {a | pad0 a ∈ p.domain i ∧ ∀ j, p.inputSign i (r j) = 1}
  let piece (i : Fin p.count) := signInsert (p.inputSign i ∘ l) '' Q i
  have defQ (i) : (G : Set V).Definable JG (Q i) := by
    by_cases h : ∀ j, p.inputSign i (r j) = 1
    · have hpad : (G : Set V).DefinableMap JG pad0 := by
        intro j
        obtain ⟨a, rfl⟩ := q.surjective j
        cases a with
        | inl s =>
          simpa [pad0, pack] using
            (Set.DefinableFun.proj (A := (G : Set V)) (α := Fin n) (i := s) JG)
        | inr t =>
          simpa [pad0, pack] using
            (definableFun_const JG (Fin n) (G.zero_mem : (0 : V) ∈ (G : Set V)))
      convert Set.Definable.preimage_map hpad (p.definable i) using 1
      ext a
      simp [Q, h]
    · simp [Q, h]
  have lifted (i) (a : Fin n → V) (ha : a ∈ Q i) :
      signInsert (p.inputSign i) (pad0 a) = pad (signInsert (p.inputSign i ∘ l) a) := by
    funext j
    obtain ⟨k, rfl⟩ := q.surjective j
    cases k with
    | inl s => simp [pad, pad0, pack, l, signInsert_apply]
    | inr t =>
      have hsign : p.inputSign i (q (Sum.inr t)) = 1 := ha.2 t
      simp [pad, pad0, pack, c, signInsert_apply, hsign]
  have piece_iff (i) (x : Fin n → SignTypeˣ × V) :
      x ∈ piece i ↔ pad x ∈ signInsert (p.inputSign i) '' p.domain i := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨pad0 a, ha.1, lifted i a ha⟩
    · rintro ⟨b, hb, heq⟩
      have hl (j) : (p.inputSign i (l j), b (l j)) = x j := by
        simpa only [signInsert_apply, ← Function.comp_apply (f := pad x) (g := l),
          show pad x ∘ l = x from pack_l _ _] using congrFun heq (l j)
      have hr (j) : (p.inputSign i (r j), b (r j)) = c := by
        simpa only [signInsert_apply, ← Function.comp_apply (f := pad x) (g := r),
          show pad x ∘ r = fun _ => c from pack_r _ _] using congrFun heq (r j)
      have hpad0 : pad0 (b ∘ l) = b := by
        change pack (b ∘ l) (fun _ => 0) = b
        rw [show (fun (_ : Fin m) => (0 : V)) = b ∘ r from
          funext fun j => (congrArg Prod.snd (hr j)).symm]
        exact pack_eta _
      exact ⟨b ∘ l, ⟨hpad0.symm ▸ hb, fun j => congrArg Prod.fst (hr j)⟩,
        funext fun j => (signInsert_apply _ _ _).trans (hl j)⟩
  refine ⟨⟨p.count, fun i => p.inputSign i ∘ l, fun i => p.outputSign i ∘ r, Q, defQ,
    fun i j k => (p.matrix i).val (r j) (l k), fun i j => p.intercept i (r j), ?_, ?_, ?_⟩⟩
  · ext x
    change x ∈ (⋃ i, piece i) ↔ x ∈ D
    simp only [mem_iUnion, piece_iff]
    rw [← Set.mem_iUnion, p.cover]
    change (pad x ∘ l ∈ D ∧ pad x ∘ r = fun _ => c) ↔ x ∈ D
    simp [show pad x ∘ l = x from pack_l _ _, show pad x ∘ r = fun _ => c from pack_r _ _]
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    exact disjoint_left.mp (p.disjoint hij) ((piece_iff i x).mp hi) ((piece_iff j x).mp hj)
  · intro i a ha x hx j
    let y : B := ⟨pad x.val, ⟨(pack_l _ _).symm ▸ x.property, pack_r _ _⟩⟩
    have ey : (e y).val (r j) = f x j := by
      have hxy : (⟨y.val ∘ l, y.property.1⟩ : D) = x := Subtype.ext (pack_l _ _)
      change pack (y.val ∘ l) (f ⟨y.val ∘ l, y.property.1⟩) (r j) = f x j
      rw [hxy]
      exact congrFun (pack_r _ _) j
    have action := congrFun (p.action i (pad0 a) ha.1 y
      ((lifted i a ha).trans (congrArg pad hx))) (r j)
    rw [ey, signInsert_apply, affineLift_apply] at action
    rw [action]
    congr 2
    calc
      _ = ∑ k : Fin n ⊕ Fin m, (p.matrix i).val (r j) (q k) • pad0 a (q k) :=
        (Fintype.sum_equiv q _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp [l, pad0, pack]

end

section ValueMaps

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [T.IsUniversal]
  {d : CanonicalQEModel T Tv F powerGraph K}

set_option linter.style.haveILetI false in
/-- Value types over the base are realized by transferring their pullbacks to the RV sort. This
supplies the affine partition of square value graphs used in Remark 2.9 and Lemma 2.29. -/
private theorem canonicalSignedAffinePartitions (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    let O := d.ring
    let g := d.powers
    let P := d.rvPowers
    letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    ∀ (S : SortedSubstructure d.structureOn),
      #(TaggedVar (fun s => (S.carrier s : Type u))) < #K →
      rv O (-1) ∈ S.carrier .rv →
      let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
      let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
      let G := fixedBaseValueSubmodule O S v pw
      let A := fixedBaseSignedParameters (S := S) v pw
      let JS := signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) (orderedValueLanguage E)
      letI : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
        inferInstanceAs ((signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) (orderedValueLanguage E)).Structure
          (SignTypeˣ × Additive O.ValueGroupˣ))
      HasSignedAffinePartitions (JG := orderedValueLanguage E) (JS := JS) G A := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := convexStructure d.ring L
  intro O g P
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := CanonicalQEModel.unsignedValueModule_isStrictOrderedModule std.valueGroup.powerMono d
  intro S hsmall neg v pw G A JS
  let J := orderedValueLanguage E
  letI signedAdd : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
    inferInstanceAs ((signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) J).Structure
      (SignTypeˣ × Additive O.ValueGroupˣ))
  letI : JS.Structure (SignedValueGroup O) := signedAdd
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have interpret : SignedInterpretation (J := J) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation v pw
  have lang : ValueLanguage (J := J) G := by
    constructor
    · exact (Set.DefinableFun.fun_symbol (L := J) ValueFunction.add).of_empty
    · intro e
      exact (Term.func (L := J) (ValueFunction.smul e) (fun _ => .var ()))
        |>.definableFun_realize.of_empty
  let μ := max ℵ₀ #(TaggedVar (fun s => (S.carrier s : Type u)))
  have hμ : μ < #K := max_lt (std.aleph0_le.trans_lt std.small) hsmall
  obtain ⟨R, _, _, _⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have rvSat k := realizes_fixed_base_types_of_field_saturation R (μ := μ) (le_max_left _ _)
    (fun _ h => std.saturatedModel.realizesFieldTypes (h.trans_lt hμ))
    S.carrier (le_max_right _ _) (RVVariables (Fin k))
  have nd : O.valuation.IsNontrivial := by
    letI := residueLinearOrder O d.convex
    letI := Preorder.topology (Residue O)
    exact std.tcvf.1.nontrivial
  obtain ⟨x, hx, small⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp nd
  let t := Units.mk0 (O.valuation x) ((map_ne_zero O.valuation).mpr hx)
  letI : Nontrivial O.ValueGroupˣ := ⟨⟨t, 1, fun e => small.ne (congrArg Units.val e)⟩⟩
  letI : DenselyOrdered O.ValueGroupˣ := denselyOrdered_units_iff.mpr (g.value_denselyOrdered O nd)
  letI : DenselyOrdered (Additive O.ValueGroupˣ) := inferInstanceAs (DenselyOrdered O.ValueGroupˣ)
  have semi {n} (D : Set (Fin n → Additive O.ValueGroupˣ))
      (hD : (G : Set (Additive O.ValueGroupˣ)).Definable J D) : Polyhedral.SemilinearOver G D :=
    orderedValue_semilinearOver hD
  have saturation := lang.avoidance (fun k =>
    realizes_unsigned_value_types_of_rv_saturation S (G : Set (Additive O.ValueGroupˣ)) A interpret
      (fixedBaseSharpDefinable v hv pw neg A interpret @semi) k (rvSat k))
  exact signedAffinePartitions_of_semilinearity interpret lang @semi saturation

/-- The signed pullback of Notation 2.13 agrees with the first paper's sharp construction. -/
private theorem signedSharp_eq_sharp :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {k : ℕ} (D : Set (Fin k → SignedValueGroup d.ring)),
      signedSharp d.ring d.convex D = sharp d.structureOn (signedLabel d.ring d.convex) D := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro k D
  ext x
  rw [sharp_mem_iff]
  rfl

/-- **Remark 2.9, piecewise affine value maps.** A map between finite powers of the signed
value group whose graph is definable over the base has a finite definable partition on which
the ordered coordinates are affine functions with intercepts in the base value group and the
output signs are fixed. -/
theorem remark_2_9_piecewise_affine (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    let O := d.ring
    let g := d.powers
    let P := d.rvPowers
    letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    ∀ (S : SortedSubstructure d.structureOn),
      #(TaggedVar (fun s => (S.carrier s : Type u))) < #K →
      let G := fixedBaseValueSubmodule O S v pw
      ∀ {n m : ℕ} {D : Set (Fin n → SignedValueGroup O)} (f : D → Fin m → SignedValueGroup O),
        isRVSet d.structureOn S (signedSharp O d.convex
          {w : Fin n ⊕ Fin m → SignedValueGroup O |
            ∃ x : D, x.val = w ∘ Sum.inl ∧ f x = w ∘ Sum.inr}) →
        ∃ p : RectangularSignedAffinePartition (JG := orderedValueLanguage E) G f,
          ∀ i, isRVSet d.structureOn S (signedSharp O d.convex
            (signInsert (p.inputSign i) '' p.domain i)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro O g P
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  intro v pw S hsmall G n m D f hf
  let A := fixedBaseSignedParameters (S := S) v pw
  let J := orderedValueLanguage E
  let H : Language.{u, u} := signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) J
  letI signedAdd : H.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
    inferInstanceAs ((signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) J).Structure
      (SignTypeˣ × Additive O.ValueGroupˣ))
  letI : H.Structure (SignedValueGroup O) := signedAdd
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have neg := baseRvMinusOneMem (d := d) S
  have baseOne : (1, (0 : Additive O.ValueGroupˣ)) ∈ A := by
    change ((1, 1) : SignedValueGroup O) ∈ fixedBaseSignedParameters (S := S) v pw
    rw [fixedBaseSignedParameters_eq_image v hv pw neg]
    obtain ⟨t, ht, he⟩ := exists_old_signed_unit O d.convex S neg 1
    exact ⟨t.val, ⟨t.property, ht⟩, he⟩
  have affine := canonicalSignedAffinePartitions std S hsmall neg
  obtain ⟨p⟩ := rectangularSignedAffinePartition baseOne affine f
    ((remark_2_9_signed_value std S _).mp hf)
  have interpret : SignedInterpretation (J := J) (H := H) (G : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation v pw
  refine ⟨p, fun i => ?_⟩
  apply (remark_2_9_signed_value std S _).mpr
  exact signed_stratum_definable _ _ interpret _ _ (p.definable i)

/-- **Lemma 2.29.** Over a small base with nontrivial value group, a definable bijection in the
signed value group admits a finite definable partition by sign strata with invertible affine
actions over the exponent field and intercepts in the base value group. It is the signed-value
contraction of a definable bijection of the full RV pullbacks. -/
theorem lemma_2_29 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    let O := d.ring
    let g := d.powers
    let P := d.rvPowers
    letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    ∀ (S : SortedSubstructure d.structureOn),
      #(TaggedVar (fun s => (S.carrier s : Type u))) < #K →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue O t.val ≠ 1) →
      ∀ {k : ℕ} (D C : Set (Fin k → SignedValueGroup O)) (e : D ≃ C),
      isRVSet d.structureOn S (signedSharp O d.convex D) →
      isRVSet d.structureOn S (signedSharp O d.convex C) →
      isRVSet d.structureOn S (signedSharp O d.convex
        {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}) →
      ∃ p : SignedAffinePartition (JG := orderedValueLanguage E)
          (fixedBaseValueSubmodule O S v pw) e,
        (∀ i, isRVSet d.structureOn S (signedSharp O d.convex
          (signInsert (p.inputSign i) '' p.domain i))) ∧
        ∃ f : signedSharp O d.convex D ≃ signedSharp O d.convex C,
          SortedDefinableOver d.structureOn S.carrier (rvGraph fun x => (f x).val) ∧
          ∀ x, signedLabel O d.convex ∘ (f x).val =
            (e ⟨signedLabel O d.convex ∘ x.val, x.property.2⟩).val := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  let O := d.ring
  let g := d.powers
  let P := d.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := CanonicalQEModel.unsignedValueModule_isStrictOrderedModule std.valueGroup.powerMono d
  letI := convexStructure O L
  haveI := std.universal
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  dsimp only
  intro S hsmall hnontrivial k D C e hD hC he
  let V := Additive O.ValueGroupˣ
  let G := fixedBaseValueSubmodule O S v pw
  let A := fixedBaseSignedParameters (S := S) v pw
  let J := orderedValueLanguage E
  let H : Language.{u, u} := signedDisjointLanguage SignTypeˣ (G : Set V) J
  letI : H.Structure (SignedValueGroup O) := inferInstanceAs (H.Structure (SignTypeˣ × V))
  let lab := signedLabel O d.convex
  let sh := fun {n : ℕ} => sharp d.structureOn (k := n) lab
  let μ := max ℵ₀ #(TaggedVar (fun s => (S.carrier s : Type u)))
  have hμ : μ < #K := max_lt (std.aleph0_le.trans_lt std.small) hsmall
  obtain ⟨neg, rv, _⟩ := canonical_small_base_rv_inputs_of_saturation d std.tcvf std.qe std.qeConvex
    std.universalPart std.axioms std.omin std.presentation std.pair std.residueModel std.powers
    std.pullback std.wilkie std.exchange (μ := μ) (le_max_left _ _)
    (fun _ h => std.saturatedModel.realizesFieldTypes (h.trans_lt hμ))
    S (le_max_right _ _) hnontrivial
  have interp : SignedInterpretation (J := J) (H := H) (G : Set V) A :=
    fixedBaseSignedInterpretation v pw
  let partitions := canonicalSignedAffinePartitions std S hsmall neg
  have pure {I : Type} [Fintype I] (U : Set (I → SignedValueGroup O))
      (hU : isRVSet d.structureOn S (signedSharp O d.convex U)) : A.Definable H U :=
    (remark_2_9_signed_value std S U).mp hU
  have defSharp {n} {U : Set (Fin n → SignedValueGroup O)} (hU : A.Definable H U) :
      isRVSet d.structureOn S (sh U) := by
    change isRVSet d.structureOn S (sharp d.structureOn (signedLabel O d.convex) U)
    rw [← signedSharp_eq_sharp (d := d)]
    exact (remark_2_9_signed_value std S U).mpr hU
  obtain ⟨p⟩ :=
    HasSignedAffinePartitions.partition partitions (pure D hD) (pure C hC) e (pure _ he)
  obtain ⟨s, hs, reps, _⟩ := exists_fixedBase_linearValueSection O S v hv pw neg
  obtain ⟨f, hf, commutes⟩ := lemma_4_12 O d.convex P.pow S v hv s hs pw G A reps
    interp @defSharp @rv.rvPoint e p
  have piece (i : Fin p.count) :
      isRVSet d.structureOn S (signedSharp O d.convex (signInsert (p.inputSign i) '' p.domain i)) := by
    rw [signedSharp_eq_sharp (d := d)]
    exact defSharp (signed_stratum_definable (G : Set V) A interp _ _ (p.definable i))
  let toSharp (B : Set (Fin k → SignedValueGroup O)) : signedSharp O d.convex B ≃ sh B :=
    Set.equivOfEq (signedSharp_eq_sharp (d := d) B)
  let lift : signedSharp O d.convex D ≃ signedSharp O d.convex C :=
    (toSharp D).trans (f.trans (toSharp C).symm)
  refine ⟨p, piece, lift, ?_, ?_⟩
  · have graphs :
        rvGraph (X := CanonicalSort O) (fun x => (lift x).val) =
          rvGraph (X := CanonicalSort O) (fun x => (f x).val) := by
      ext a
      change (∃ x : signedSharp O d.convex D,
        x.val = a .rv ∘ Sum.inl ∧ (f (toSharp D x)).val = a .rv ∘ Sum.inr) ↔
        ∃ x : sh D, x.val = a .rv ∘ Sum.inl ∧ (f x).val = a .rv ∘ Sum.inr
      constructor
      · rintro ⟨x, h₁, h₂⟩
        exact ⟨toSharp D x, h₁, h₂⟩
      · rintro ⟨x, h₁, h₂⟩
        exact ⟨(toSharp D).symm x, h₁, by rwa [Equiv.apply_symm_apply]⟩
    rw [graphs]
    exact hf
  · intro x
    exact commutes (toSharp D x)

end ValueMaps

end IntegrationTCVF.Section2.Paper
