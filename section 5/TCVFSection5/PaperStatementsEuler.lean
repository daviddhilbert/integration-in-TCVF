module

public import TCVFSection5.PaperStatements
public import TCVFSection5.MainTheoremsEuler
public import TCVFSection5.JvarIdeals
public import TCVFSection5.JvarGammaIdeals
public import TCVFSection3.PaperStatements
public import TCVFSection3.StandingBase
public import TCVFSection3.StandingModel
public import TCVFSection3.Standing
import all TCVFSection4.PaperSetting

/-!
# Euler integration and the annular blowup ideal

The Euler evaluations of the ordinary and proper Γ-form integrals over a small standing base.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5.Paper

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4
  IntegrationTCVF.Section5 FirstOrder FirstOrder.Language Set Polynomial
open scoped IntegrationTCVF.Section3.Standing IntegrationTCVF.Section3.Paper

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)} {T : L.Theory}
  [T.IsUniversal] {Tv : (convexLanguage L).Theory}

set_option hygiene false in
local macro "euler% " f:ident ppSpace χ:term:max : term =>
  `($f (Standing.hv d) (Standing.hs d S) (Standing.powers d) (Standing.reps d S)
    (Standing.interpret d S) (Standing.defSharp M.literature S) (Standing.witness std S _hStanding)
    (Standing.lang std S) (Standing.semi M.literature S) (Standing.affine std M.literature S _hsmall)
    (Standing.laws std M.literature) (Standing.sat std S _hsmall) (Standing.pd std M.literature S) (Standing.B d S)
    (Standing.g d) (Standing.agrees d) (Standing.units d) (Standing.clamp d)
    (Standing.primitives std S) (Standing.base d S) (Standing.rvQEFin std S)
    (Standing.gsat std M.literature S _hsmall) (Standing.pull M.literature S) (Standing.negOne_mem d S)
    (Standing.hres std) (Standing.trace std S) (Standing.cells std M.literature S) (Standing.smooth std M.literature)
    (Standing.T d S) (Standing.separate std S) (Standing.hmul std S) (Standing.ominRes std)
    (Standing.constRank std M.literature) $χ (Standing.hV std S) (Standing.ordinary std M.literature S)
    (Standing.unitLine std M.literature S))

set_option hygiene false in
local macro "strict% " f:ident ppSpace χ:term:max : term =>
  `($f (Standing.laws std M.literature) (Standing.sat std S _hsmall) (Standing.negOne_mem d S)
    (Standing.interpret d S) (Standing.defSharp M.literature S) (Standing.hmul std S) (Standing.hV std S)
    (Standing.hv d) (Standing.hs d S) (Standing.powers d) (Standing.reps d S)
    (Standing.witness std S _hStanding) (Standing.lang std S) (Standing.semi M.literature S)
    (Standing.affine std M.literature S _hsmall) (Standing.pd std M.literature S) (Standing.B d S)
    (Standing.g d) (Standing.agrees d) (Standing.units d) (Standing.clamp d)
    (Standing.primitives std S) (Standing.base d S) (Standing.rvQEFin std S)
    (Standing.gsat std M.literature S _hsmall) (Standing.pull M.literature S) (Standing.hres std)
    (Standing.trace std S) (Standing.cells std M.literature S) (Standing.smooth std M.literature)
    (Standing.T d S) (Standing.separate std S) (Standing.ominRes std) (Standing.constRank std M.literature)
    $χ (Standing.ordinary std M.literature S) (Standing.unitLine std M.literature S))

/-- **Theorem 5.29.** The geometric and bounded Euler integrals on `K μΓVF[*]`, for the Euler
characteristics `χ_g = Standing.chiG M.literature` and `χ_b = Standing.chiB M.literature` of `|Γ|` (ray values `-1`
and `0`), factor through
the quotient by `P` and take each degree into the corresponding part of `B / I`. The proper
integral factors through the quotient by the image of `J_var` and evaluates degree `k` in
`ℤ X^k`. Both the proper quotient evaluation and its composite on VF are independent of the
Euler characteristic. -/
theorem theorem_5_29 (M : TCVFModel T Tv F powerGraph K) :
    canonical% M.d
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (hS : M.IsPaperBase S),
    let d := M.d
    let std := M.toPaperModel.toSection2Standing
    have _hStanding : IntegrationTCVF.Section2.IsStandingBase S := hS.1
    let _hsmall : IsSmallBase std S := by exact hS.2
    gamma% d std M.literature S
    let M₀ := canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow
    let C := M.context hS
    let Γ := M.gammaLiftInputs hS
    let c := vanishingRingCon {Pclass (S := S) (Standing.negOne_mem d S)}
    let V := muGammaVF S
    let R := muGammaRV M₀ S
    let factorizes := fun χ : EulerCharacteristic (Additive d.ring.ValueGroupˣ)
        (orderedValueLanguage E) =>
      ∃ (integral : V.Ring →+* c.Quotient)
        (eval : c.Quotient →+* lambdaTarget χ (Standing.hV std S) ⧸
          retractionIdeal χ (Standing.hV std S)),
        eval.comp c.mk' = (euler% eulerRetraction χ) ∧
        (∀ {k} (U : R.Obj k),
          integral (V.rcls (MuGammaRVObject.lift U)) = c.mk' (R.rcls U) ∧
          (eval.comp integral) (V.rcls (MuGammaRVObject.lift U)) =
            (euler% eulerRetraction χ) (R.rcls U)) ∧
        ∀ k, integral '' (V.ringHomogeneous k : Set _) =
            c.mk' '' (R.ringHomogeneous k : Set _) ∧
          Set.MapsTo eval (c.mk' '' (R.ringHomogeneous k : Set _))
            (Ideal.Quotient.mk (retractionIdeal χ (Standing.hV std S)) ''
              (homogPart χ (Standing.hV std S) k : Set _))
    let cdb := vanishingRingCon (muRVdbToGamma S '' (Jvar S : Set (muRVdb M₀ S).Ring))
    let Vdb := muGammaVFDiamond S
    let Rdb := muGammaRVdb M₀ S
    factorizes (Standing.chiG M.literature) ∧ factorizes (Standing.chiB M.literature) ∧
      ∃ (eval : cdb.Quotient →+* ℤ[X]) (proper : Vdb.Ring →+* ℤ[X]),
        ∀ χ : EulerCharacteristic (Additive d.ring.ValueGroupˣ) (orderedValueLanguage E),
          ∃ integral : Vdb.Ring →+* cdb.Quotient,
            eval.comp cdb.mk' = (euler% eulerRetractionDB χ) ∧
            eval.comp integral = proper ∧
            (∀ {k} (U : Rdb.Obj k),
              let lift := Vdb.toRing (Vdb.levelPlusToSemiring k
                (gammaDiamondLiftLevel C.base C.cov Γ k (Rdb.lpcls U)))
              integral lift = cdb.mk' (Rdb.rcls U) ∧
              proper lift = (euler% eulerRetractionDB χ) (Rdb.rcls U)) ∧
            ∀ k, integral '' (Vdb.ringHomogeneous k : Set _) =
                cdb.mk' '' (Rdb.ringHomogeneous k : Set _) ∧
              Set.MapsTo eval (cdb.mk' '' (Rdb.ringHomogeneous k : Set _))
                (Set.range (Polynomial.monomial k : ℤ → ℤ[X])) := by
    letI instField := M.d.field
    letI instOrder := M.d.order
    letI instOrderedRing := M.d.orderedRing
    letI instLanguage := M.d.languageStructure
    letI instResidue := M.d.residueStructure
    letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    intro S hS
    let χg := Standing.chiG M.literature
    let χb := Standing.chiB M.literature
    let d := M.d
    let std := M.toPaperModel.toSection2Standing
    have _hStanding : IntegrationTCVF.Section2.IsStandingBase S := hS.1
    have _hsmall : IsSmallBase std S := hS.2
    exact gamma% d std M.literature S by
      let C := M.context hS
      let Γ := M.gammaLiftInputs hS
      refine ⟨?_, ?_, ?_⟩
      · let factorization := (euler% IntegrationTCVF.Section5.theorem_5_29 χg)
          C.base C.fibers C.cov Γ
        exact ⟨factorization.choose, factorization.choose_spec.choose,
          factorization.choose_spec.choose_spec.1, factorization.choose_spec.choose_spec.2,
          (euler% theorem_5_29_homogeneous χg) C.base C.fibers C.cov Γ⟩
      · let factorization := (euler% IntegrationTCVF.Section5.theorem_5_29 χb)
          C.base C.fibers C.cov Γ
        exact ⟨factorization.choose, factorization.choose_spec.choose,
          factorization.choose_spec.choose_spec.1, factorization.choose_spec.choose_spec.2,
          (euler% theorem_5_29_homogeneous χb) C.base C.fibers C.cov Γ⟩
      · let geometric := (euler% theorem_5_29_diamond χg) C.base C.fibers C.cov Γ
        let eval := geometric.choose_spec.choose
        let proper := eval.comp geometric.choose
        refine ⟨eval, proper, fun χ => ?_⟩
        let factorization := (euler% theorem_5_29_diamond χ) C.base C.fibers C.cov Γ
        have he := (euler% theorem_5_29_diamond_independent χg) C.base C.fibers C.cov Γ χ
        change eval = factorization.choose_spec.choose ∧
          proper = factorization.choose_spec.choose.comp factorization.choose at he
        refine ⟨factorization.choose, ?_, ?_, ?_, ?_⟩
        · rw [he.1]
          exact factorization.choose_spec.choose_spec.1
        · exact (congrArg (fun f => f.comp factorization.choose) he.1).trans he.2.symm
        · intro k U
          rw [he.2]
          exact factorization.choose_spec.choose_spec.2 U
        · rw [he.1]
          exact (euler% theorem_5_29_diamond_homogeneous χ) C.base C.fibers C.cov Γ

/-- **Remark 5.27.** The constant-aperture two-sided ideal is strictly contained in `J_var`,
both in the doubly bounded RV ring and after passing to Γ-forms. The proper Euler retraction
vanishes on the image of `J_var`. -/
theorem remark_5_27_strict (M : TCVFModel T Tv F powerGraph K) :
    canonical% M.d
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (hS : M.IsPaperBase S),
    let d := M.d
    let std := M.toPaperModel.toSection2Standing
    have _hStanding : IntegrationTCVF.Section2.IsStandingBase S := hS.1
    let _hsmall : IsSmallBase std S := by exact hS.2
    gamma% d std M.literature S
    let M₀ := canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow
    let neg := Standing.negOne_mem d S
    let hmul := Standing.hmul std S
    let hV := Standing.hV std S
    pGammaTwoSided (Standing.laws std M.literature) (Standing.sat std S _hsmall) neg
        (Standing.interpret d S) (Standing.defSharp M.literature S) hmul hV <
      jvarTwoSided S (Standing.laws std M.literature) (Standing.sat std S _hsmall) neg ∧
    TwoSidedIdeal.span (muRVdbToGamma S '' (↑(PGammaIdeal (S := S) (Standing.interpret d S)
        (Standing.defSharp M.literature S) hmul hV) : Set (muRVdb M₀ S).Ring)) <
      TwoSidedIdeal.span (muRVdbToGamma S '' (Jvar S : Set (muRVdb M₀ S).Ring)) ∧
    ∀ χ : EulerCharacteristic (Additive d.ring.ValueGroupˣ) (orderedValueLanguage E),
      ∀ x ∈ Jvar S, (euler% eulerRetractionDB χ) (muRVdbToGamma S x) = 0 := by
    letI instField := M.d.field
    letI instOrder := M.d.order
    letI instOrderedRing := M.d.orderedRing
    letI instLanguage := M.d.languageStructure
    letI instResidue := M.d.residueStructure
    letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    intro S hS
    let χ := Standing.chiG M.literature
    let d := M.d
    let std := M.toPaperModel.toSection2Standing
    have _hStanding : IntegrationTCVF.Section2.IsStandingBase S := hS.1
    have _hsmall : IsSmallBase std S := hS.2
    obtain ⟨t, ht, ht0, hlt⟩ : ∃ t ∈ S.carrier .rv, t ≠ 0 ∧ unsignedValue d.ring t < 1 := by
      obtain ⟨t, ht0, ht1⟩ := _hStanding.nontrivial
      rcases lt_or_gt_of_ne ht1 with hlt | hgt
      · exact ⟨t.val, t.property, ht0, hlt⟩
      · let args : SortedArgs (CanonicalSort d.ring) [.rv] := Fin.cases t.val (fun i => i.elim0)
        have hinv : t.val⁻¹ ∈ S.carrier .rv :=
          S.closed .rvInv args (fun i => Fin.cases t.property (fun j => j.elim0) i)
        refine ⟨t.val⁻¹, hinv, inv_ne_zero (G₀ := RV0 d.ring) ht0, ?_⟩
        rw [unsignedValue_inv]
        exact inv_lt_one_of_one_lt₀ hgt
    exact gamma% d std M.literature S ⟨(strict% remark_5_27_Jvar_gt_twoSided χ) ht ht0 hlt,
      (strict% remark_5_27_Jvar_gt_gamma_twoSided χ) ht ht0 hlt,
      fun χ' => (euler% remark_5_27_eulerDB χ')⟩

end IntegrationTCVF.Section5.Paper
