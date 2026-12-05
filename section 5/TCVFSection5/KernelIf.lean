module

public import TCVFSection5.LiftBlowups

/-!
# Proposition 5.25, the "if" direction

Objects of `μRV[k]` with isomorphic blowups have lifts with the same class in `K₊ μVF[k]`
(Lemma 5.12 and Section 4's Lemma 4.24); likewise in `μRV^db[k]` and `K₊ μVF^◇[k]`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- **Proposition 5.25, "if"**: `([U], [V]) ∈ μI_sp` implies `[μL U] = [μL V]` in `K₊ μVF[k]`. -/
theorem prop_5_25_if (I : RVAlgebraInputs S) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S) {k : ℕ}
    {U V : MuRVObject M₀ S k} (h : Isp U V) :
    (muVFLevels O L P S).lpcls (MuRVObject.lift U) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift V) := by
  obtain ⟨U', V', m, n, hU, hV, hiso⟩ := h
  exact (lemma_5_12 I Idim Pin Lin hU).symm.trans
    ((MuRVObject.lpcls_lift_eq Idim Pin Lin I.laws I.tsmooth I.section_ I.separate
      I.rdi I.interpret U' V' hiso).trans (lemma_5_12 I Idim Pin Lin hV))

/-- **Proposition 5.25, "if"**, doubly bounded: `([U], [V]) ∈ μD_sp` implies `[μL U] = [μL V]`
in `K₊ μVF^◇[k]`. -/
theorem prop_5_25_if_db (I : RVAlgebraInputs S) (Icov : CovarianceInputs (L := L) O P I.terms)
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    {k : ℕ} {U V : (muRVdb M₀ S).Obj k} (h : IspDb U V) :
    diamondLiftClass I Icov U = diamondLiftClass I Icov V := by
  obtain ⟨U', V', m, n, hU, hV, hiso⟩ := h
  obtain ⟨f, hf, -⟩ := corollary_4_28_diamond Icov Idim Pin Lin I.laws I.tsmooth I.section_
    I.separate I.rdi k
  have hclass (W : (muRVdb M₀ S).Obj k) :
      f ((muRVdb M₀ S).lpcls W) = diamondLiftClass I Icov W := by
    let r := exists_diamond_recoding I.interpret I.laws I.sat W.1 W.2
    let R : (muRVdb M₀ S).Obj k := ⟨r.choose, r.choose_spec.choose_spec.1⟩
    have hr : (muRVdb M₀ S).lpcls W = (muRVdb M₀ S).lpcls R :=
      GradedScissors.lpcls_eq_of_iso r.choose_spec.choose_spec.2.2.2.2.2
    exact (congrArg f hr).trans (hf R r.choose_spec.choose_spec.2.1)
  calc
    diamondLiftClass I Icov U = diamondLiftClass I Icov U' :=
      (lemma_5_12_db I Icov Idim Pin Lin hU).symm
    _ = diamondLiftClass I Icov V' := by
      rw [← hclass U', ← hclass V']
      exact congrArg f (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) hiso)
    _ = diamondLiftClass I Icov V :=
      lemma_5_12_db I Icov Idim Pin Lin hV

end IntegrationTCVF.Section5
