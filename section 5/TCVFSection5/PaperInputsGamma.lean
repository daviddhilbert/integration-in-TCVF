module

public import TCVFSection5.PaperInputsRV
public import TCVFSection4.GammaFormLifts
import all Section2.ContinuousDefinitions
import all Section2.FieldCellTransfer
import all Section5.CanonicalTensorPresentation
import Section5.CanonicalValueModuleOrder
import Section5.ResidueRatioCharts
import Section4.BaseAndDimension
import all Section4.SignedRectangleFactors

/-!
# Signed value-form lifts over small bases

A compatible value section and the induced residue and value structures give the
coordinate data for lifting signed value-group forms to `RV`.
-/

noncomputable section

namespace IntegrationTCVF.Section5.TCVFModel

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section4.ValueObject GeneralizedEuler.Section5 IntegrationTCVF.Section4
  FirstOrder FirstOrder.Language Cardinal Filter Set
open scoped Topology

universe u

private def liftValueLanguage (J : Language.{u, 0}) : Language.{u, u} where
  Functions := J.Functions
  Relations n := ULift.{u} (J.Relations n)

private def liftValueSymbols (J : Language.{u, 0}) : J →ᴸ liftValueLanguage J :=
  ⟨fun _ => id, fun _ => ULift.up⟩

private def lowerValueSymbols (J : Language.{u, 0}) : liftValueLanguage J →ᴸ J :=
  ⟨fun _ => id, fun _ => ULift.down⟩

local instance liftedValueStructure {J : Language.{u, 0}} {V : Type u} [J.Structure V] :
    (liftValueLanguage J).Structure V :=
  (lowerValueSymbols J).reduct V

local instance valueSymbolLowerExpansion {J : Language.{u, 0}} {V : Type u} [J.Structure V] :
    (lowerValueSymbols J).IsExpansionOn V :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

local instance valueSymbolLiftExpansion {J : Language.{u, 0}} {V : Type u} [J.Structure V] :
    (liftValueSymbols J).IsExpansionOn V :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Lifting the universe of the relation symbols preserves definability over the same parameters. -/
private theorem definable_liftValueLanguage_iff {J : Language.{u, 0}} {V : Type u} [J.Structure V]
    {B : Set V} {I : Type*} {D : Set (I → V)} :
    B.Definable (liftValueLanguage J) D ↔ B.Definable J D :=
  ⟨fun h => h.map_expansion (lowerValueSymbols J), fun h => h.map_expansion (liftValueSymbols J)⟩

variable {L : Language.{u, u}} {E : Type u} [Field E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}

/-- A continuous named power that sends one element above one to a value above one
is strictly increasing on the positive field elements. -/
private theorem strictMono_of_power_above_one [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [L.Structure K] [TopologicalSpace K] [OrderTopology K]
    (terms : InterpretsOrderedFieldTerms (A := K) F) (omin : IsOMinimal (K := K) L)
    (g : NamedFieldPowers K powerGraph) (a : PositiveField K) (ha : 1 < (a : K)) (e : E)
    (he : 1 < (g.pow e a : K)) (continuous : Continuous (fun x : PositiveField K => (g.pow e x : K))) :
    StrictMono (g.pow e) := by
  have e_ne : e ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (1 : K)) (by simpa only [g.zero, Positive.val_one] using he)
  have injective : Function.Injective (g.pow e) := by
    apply Function.LeftInverse.injective (g := g.pow e⁻¹)
    intro x
    rw [← g.mul, inv_mul_cancel₀ e_ne, g.one]
  let f := totalFieldPower (g.pow e)
  have contOn : ContinuousOn f (Ioi (0 : K)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : PositiveField K => f x)
    rw [show (fun x : PositiveField K => f x) = _ from funext (totalFieldPower_positive (g.pow e))]
    exact continuous
  let Y : Set K := {x | 1 < f x}
  have dGraph : (univ : Set K).Definable L (coordinateTermGraph (fun x : Fin 1 → K => f (x 0))) := by
    apply Set.definable_iff_exists_formula_sum.mpr
    let index : Fin 2 → Fin 1 ⊕ Unit := ![.inl 0, .inr ()]
    refine ⟨(powerGraph e).relabel (Sum.inr ∘ index), ?_⟩
    ext x
    change (x (.inr ()) = f (x (.inl 0))) ↔
      ((powerGraph e).relabel (Sum.inr ∘ index)).Realize (Sum.elim Subtype.val x)
    rw [Formula.realize_relabel, g.defines]
    exact eq_comm
  have dY : (univ : Set K).Definable₁ L Y :=
    definable_lt_of_definableFunctions F terms (L.definableFun_const _ (Set.mem_univ (1 : K)))
      (definableFun_of_graph dGraph)
  have contAt (x : K) (hx : x ∈ Ioi (1 : K)) : ContinuousAt f x :=
    contOn.continuousAt (Ioi_mem_nhds (zero_lt_one.trans hx))
  have inside (x : K) (hx : x ∈ Ioi (1 : K)) (hy : x ∈ Y) : ∀ᶠ y in nhds x, y ∈ Y :=
    (contAt x hx).eventually (Ioi_mem_nhds hy)
  have outside (x : K) (hx : x ∈ Ioi (1 : K)) (hy : x ∉ Y) : ∀ᶠ y in nhds x, y ∉ Y := by
    let xPos : PositiveField K := ⟨x, zero_lt_one.trans hx⟩
    have ne : f x ≠ 1 := by
      intro h
      have eq : g.pow e xPos = g.pow e 1 := by
        rw [map_one]
        exact Subtype.ext ((totalFieldPower_positive (g.pow e) xPos).symm.trans h)
      exact hx.ne' (congrArg Subtype.val (injective eq))
    have below : f x < 1 := lt_of_le_of_ne (le_of_not_gt hy) ne
    exact ((contAt x hx).eventually (Iio_mem_nhds below)).mono (fun _ h => h.not_gt)
  have aY : (a : K) ∈ Y := by
    change 1 < totalFieldPower (g.pow e) (a : K)
    rwa [totalFieldPower_positive]
  have above (x : PositiveField K) (hx : (1 : K) < x) : (1 : K) < g.pow e x := by
    have h : (x : K) ∈ Y :=
      definable_clopen_constant omin Set.ordConnected_Ioi dY inside outside ha hx aY
    change 1 < totalFieldPower (g.pow e) (x : K) at h
    rwa [totalFieldPower_positive] at h
  intro x y hxy
  let ratio : PositiveField K := ⟨(y : K) / x, div_pos y.property x.property⟩
  have ratio_one : (1 : K) < ratio := (one_lt_div₀ x.property).mpr hxy
  have mul_eq : ratio * x = y := Subtype.ext (div_mul_cancel₀ _ x.property.ne')
  change (g.pow e x : K) < (g.pow e y : K)
  rw [← mul_eq, map_mul, Positive.val_mul]
  simpa only [one_mul] using mul_lt_mul_of_pos_right (above ratio ratio_one) (g.pow e x).property

set_option linter.style.haveILetI false in
/-- Evaluating the named powers at a fixed element above one orders the exponent field
when the powers that increase that element are strictly increasing. -/
private theorem exists_orderedExponents [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [L.Structure K] (g : NamedFieldPowers K powerGraph)
    (a : PositiveField K) (ha : 1 < (a : K))
    (mono : ∀ e, (1 : K) < (g.pow e a : K) → StrictMono (g.pow e)) :
    ∃ order : LinearOrder E, letI := order
      IsStrictOrderedRing E ∧ ∀ e > 0, StrictMono (g.pow e) := by
  let eval (e : E) : Additive (PositiveField K) := Additive.ofMul (g.pow e a)
  have evalZero : eval 0 = 0 := g.zero a
  have evalOne : eval 1 = Additive.ofMul a := g.one a
  have evalAdd (b c : E) : eval (b + c) = eval b + eval c := g.add b c a
  have evalInj : Function.Injective eval := by
    intro b c he
    by_contra hne
    have hd : eval (b - c) = 0 := by
      apply add_right_cancel (b := eval c)
      rw [← evalAdd, sub_add_cancel, zero_add, he]
    have hp : g.pow (b - c) a = 1 := hd
    have heq := g.mul (b - c)⁻¹ (b - c) a
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), g.one, hp, map_one] at heq
    exact ha.ne' (congrArg Subtype.val heq)
  letI instExponentOrder := LinearOrder.lift' eval evalInj
  letI instExponentAdd : IsOrderedAddMonoid E :=
    Function.Injective.isOrderedAddMonoid eval evalAdd Iff.rfl
  letI instExponentZeroOne : ZeroLEOneClass E := ⟨by
    change eval 0 ≤ eval 1
    rw [evalZero, evalOne]
    exact ha.le⟩
  have hmono (e : E) (he : 0 < e) : StrictMono (g.pow e) := by
    change eval 0 < eval e at he
    rw [evalZero] at he
    exact mono e he
  refine ⟨instExponentOrder, IsStrictOrderedRing.of_mul_pos ?_, hmono⟩
  intro b c hb hc
  change eval 0 < eval (b * c)
  rw [evalZero]
  change (1 : PositiveField K) < g.pow (b * c) a
  rw [g.mul, ← map_one (g.pow b)]
  change eval 0 < eval c at hc
  rw [evalZero] at hc
  exact hmono b hb hc

public section

variable [LinearOrder E]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1000000 in
/-- Over an admissible base, the canonical exponent action and residue coordinates,
semilinearity, and saturation give the inputs for lifting signed value-group forms to `RV`. -/
theorem gammaLiftInputs (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → GammaLiftInputs S := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure
  letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let d := M.d
  let O := d.ring
  let g := d.powers
  let P := d.rvPowers
  letI instTopology := Preorder.topology K
  letI instOrderTopology : OrderTopology K := ⟨rfl⟩
  letI instModel := d.models
  letI instValued := convexStructure O L
  letI instResidueOrder := residueLinearOrder O d.convex
  letI instResidueOrderedRing := residue_isOrderedRing O d.convex
  letI instResidueTopology := Preorder.topology (Residue O)
  letI instRVModule := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI instValueModule := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let G := fixedBaseValueSubmodule O S v powers
  let A := fixedBaseSignedParameters (S := S) v powers
  let B := fixedBaseResidueParameters O S
  let J := orderedValueLanguage E
  let JG := liftValueLanguage J
  letI instValue : JG.Structure (Additive O.ValueGroupˣ) :=
    inferInstanceAs ((liftValueLanguage (orderedValueLanguage E)).Structure (Additive O.ValueGroupˣ))
  letI instValueMul : JG.Structure O.ValueGroupˣ := instValue
  let JS : Language.{u, u} := signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) JG
  letI instSignedProduct : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
    inferInstanceAs ((signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) JG).Structure
      (SignTypeˣ × Additive O.ValueGroupˣ))
  letI instSigned : JS.Structure (SignedValueGroup O) := instSignedProduct

  have neg : rv O (-1) ∈ S.carrier .rv := by
    let D := vfReductOfSortedSubstructure O d.convex P.pow S
    have mem : (-1 : K) ∈ S.carrier .vf :=
      (mem_subfieldOfFieldSubstructure F d.orderedTerms D _).mp (neg_mem (one_mem _))
    rw [← canonicalStructure_rvMap O d.convex P.pow (L := L)]
    exact S.rvMap_mem mem
  obtain ⟨s, hs, reps, base⟩ := exists_fixedBase_linearValueSection O S v hv powers neg
  have interpret : ValueObject.SignedInterpretation (J := JG) (H := JS)
      (G : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation (S := S) (JG := JG) v powers
  have literature := M.euler d M.tcvf S
  unfold CanonicalEulerGeometryLiterature at literature
  have semi {k} (D : Set (Fin k → Additive O.ValueGroupˣ)) (hD : (G : Set _).Definable JG D) :
      Polyhedral.SemilinearOver G D :=
    literature.1 D (definable_liftValueLanguage_iff.mp hD)

  obtain ⟨R, _, _, _⟩ := d.realizes_interpretedTheory M.tcvf M.presentation
  have rvSat (k : ℕ) :=
    realizes_fixed_base_types_of_field_saturation R M.aleph0_le M.saturated S.carrier hS.2
      (RVVariables (Fin k))
  have elementary {W : TCsort → Type u} (φ : SortedFormula L E W) (x : ∀ s, W s → S.carrier s) :=
    (canonical_elementary_field_bases d M.qe M.Tc M.qeSorted M.model M.nontrivial
      M.residues M.bases S hS.1.vfGenerated hS.1.nontrivial).1 φ x
  have witness {k} (D : Set (Fin k → RV0 O)) (hD : isRVSet d.structureOn S D) (hne : D.Nonempty) :=
    rv_base_witness d.structureOn S S (fun _ => Set.Subset.rfl) Set.Subset.rfl @elementary hD hne
  have qe {k} (φ : SortedFormula L E (FullRVVariables S (Fin k))) :
      ∃ q : SortedFormula L E (FullRVVariables S (Fin k)), q.IsQF ∧
        ∀ x, q.realize d.structureOn x ↔ φ.realize d.structureOn x := by
    obtain ⟨q, hq, he⟩ := M.qeSorted φ
    refine ⟨q, hq, fun x => ?_⟩
    exact (he (⟨CanonicalSort O, d.structureOn, x,
      fun a => by cases a <;> exact ⟨0⟩, M.model⟩ : M.Tc.PointedModel _)).symm

  have continuous := canonical_powers_continuous d M.powers
  have residueTerms := d.residueOrderedTerms M.tcvf
  obtain ⟨residuePowers, _⟩ := M.powers (Residue O) residueTerms M.tcvf.1.residueModel
  have native := fixedBaseNativeCoordinateDefinability (S := S) v powers d.orderedTerms g P rfl
    continuous M.tcvf.1.matching residuePowers residueTerms
  have primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := L) d.convex
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P.pow := { native with
    value_mul := definable_liftValueLanguage_iff.mpr native.value_mul
    value_inv := definable_liftValueLanguage_iff.mpr native.value_inv
    value_lt := definable_liftValueLanguage_iff.mpr native.value_lt
    value_power := fun e => definable_liftValueLanguage_iff.mpr (native.value_power e) }
  obtain ⟨x, hx, hsmall⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp M.nontrivial
  let t := Units.mk0 (O.valuation x) ((map_ne_zero O.valuation).mpr hx)
  have ht : t ≠ 1 := fun h => hsmall.ne (congrArg Units.val h)
  letI instNontrivial : Nontrivial (Additive O.ValueGroupˣ) := ⟨⟨Additive.ofMul t, 0, ht⟩⟩

  let two : PositiveField K := ⟨2, zero_lt_two⟩
  obtain ⟨exponentOrder, exponentRing, increasing⟩ :=
    exists_orderedExponents g two one_lt_two (fun e he =>
      strictMono_of_power_above_one d.orderedTerms (M.omin K F d.orderedTerms)
        g two one_lt_two e he (continuous e))
  letI instExponentOrder := exponentOrder
  letI instExponentRing := exponentRing
  letI instOrderedModule :=
    unsignedValueModule_isStrictOrderedModule O d.convex g.pow P.pow P.agrees
      g.zero g.one g.add g.mul P.units increasing
  let defSharp {k} {D : Set (Fin k → SignedValueGroup O)} (hD : A.Definable JS D) :=
    fixedBaseSharpDefinable v hv powers neg A interpret @semi hD
  have gsat (k : ℕ) :=
    realizes_unsigned_value_types_of_rv_saturation S (G : Set _) A interpret @defSharp k (rvSat k)
  let box := fixedBaseValueBoxes v powers primitives
  have affine := signedAffinePartitions_of_semilinearity interpret box.arithmetic @semi
    (box.arithmetic.avoidance gsat)

  refine ⟨⟨‹Field E›, instRVModule, instValueModule, JG, JS, L, instValueMul, instSigned, instResidue,
    v, s, G, A, B, g.pow, ?_⟩, neg⟩
  exact {
    hv := hv
    hs := hs
    powers := powers
    reps := reps
    interpret := interpret
    defSharp := @defSharp
    witness := @witness
    affine := affine
    agrees := P.agrees
    units := P.units
    clamp := P.offPositive
    primitives := primitives
    base := base
    qe := @qe
    gsat := gsat
    pull := fun {r} {D} hD => by
      rw [← signed_sharp_positive (J := L) O d.convex v hv P.pow D]
      exact defSharp (positiveStratum_definable v powers A interpret hD) }

end

end IntegrationTCVF.Section5.TCVFModel
