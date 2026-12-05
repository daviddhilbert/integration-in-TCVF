module

public import TCVFSection4.Remark429
public import Mathlib.Algebra.DirectSum.Basic

/-!
# Definition 4.16 · The measured lifting maps over all degrees

`measuredLift_directSum`: the measured lifting maps assembled over all degrees,
`μL = ⨁ₖ μL_k : ⨁ₖ K₊ μRV[k] → ⨁ₖ K₊ μVF[k]` and `μΓL = ⨁ₖ μΓL_k`, additive, surjective, and
`[U] ↦ [L U]` in each degree.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set DirectSum

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Definition 4.16**: the measured lifting maps over all degrees, on Grothendieck semigroups. -/
theorem measuredLift_directSum {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Gin : GammaLiftInputs S) :
    ∃ (μL : (⨁ k, (muRV M₀ S).LevelPlus k) →+ (⨁ k, (muVFLevels O L P S).LevelPlus k))
      (μΓL : (⨁ k, (muGammaRV M₀ S).LevelPlus k) →+
        (⨁ k, (muGammaVFLevels O L P S).LevelPlus k)),
      (∀ k U, μL (DirectSum.of _ k ((muRV M₀ S).lpcls U)) =
        DirectSum.of _ k ((muVFLevels O L P S).lpcls (MuRVObject.lift U))) ∧
      (∀ k U, μΓL (DirectSum.of _ k ((muGammaRV M₀ S).lpcls U)) =
        DirectSum.of _ k ((muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U))) ∧
      Function.Surjective μL ∧ Function.Surjective μΓL := by
  choose μL μΓL hμL hμΓL hμLs hμΓLs _ using
    fun k => IntegrationTCVF.Section4.remark_4_29 Idim Pin Lin laws tsmooth T separate rdi hF Gin k
  refine ⟨DirectSum.map μL, DirectSum.map μΓL, ?_, ?_,
    (DirectSum.map_surjective μL).2 hμLs, (DirectSum.map_surjective μΓL).2 hμΓLs⟩
  · intro k U
    rw [DirectSum.map_of, hμL k U]
  · intro k U
    rw [DirectSum.map_of, hμΓL k U]


/-- **Definition 4.16 on graded objects**: `μL` applied degree by degree to a graded object of
`⨁ₖ μRV[k]`, a finite family of homogeneous objects. -/
def muLiftGraded {S : SortedSubstructure M₀} (l : List (Σ k, MuRVObject M₀ S k)) :
    List (Σ k, MuVFObject M₀ S k) :=
  l.map fun U => ⟨U.1, MuRVObject.lift U.2⟩

/-- **Definition 4.16 on graded objects** for `Γ`-valued forms: `μΓL` degree by degree. -/
def muGammaLiftGraded {S : SortedSubstructure M₀} (l : List (Σ k, MuGammaRVObject M₀ S k)) :
    List (Σ k, MuGammaVFObject M₀ S k) :=
  l.map fun U => ⟨U.1, MuGammaRVObject.lift U.2⟩

/-- The measured lifting maps over all degrees are induced by `μL` on graded objects: the class of
the lift of a graded object is the image of its class. -/
theorem measuredLift_graded {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Gin : GammaLiftInputs S) :
    ∃ (μL : (⨁ k, (muRV M₀ S).LevelPlus k) →+ (⨁ k, (muVFLevels O L P S).LevelPlus k))
      (μΓL : (⨁ k, (muGammaRV M₀ S).LevelPlus k) →+
        (⨁ k, (muGammaVFLevels O L P S).LevelPlus k)),
      (∀ l : List (Σ k, MuRVObject M₀ S k),
        μL (l.map fun U => DirectSum.of _ U.1 ((muRV M₀ S).lpcls U.2)).sum =
          ((muLiftGraded l).map fun A =>
            DirectSum.of _ A.1 ((muVFLevels O L P S).lpcls A.2)).sum) ∧
      (∀ l : List (Σ k, MuGammaRVObject M₀ S k),
        μΓL (l.map fun U => DirectSum.of _ U.1 ((muGammaRV M₀ S).lpcls U.2)).sum =
          ((muGammaLiftGraded l).map fun A =>
            DirectSum.of _ A.1 ((muGammaVFLevels O L P S).lpcls A.2)).sum) ∧
      Function.Surjective μL ∧ Function.Surjective μΓL := by
  obtain ⟨μL, μΓL, hμL, hμΓL, hsurj, hΓsurj⟩ :=
    IntegrationTCVF.Section4.measuredLift_directSum Idim Pin Lin laws tsmooth T separate rdi hF Gin
  refine ⟨μL, μΓL, ?_, ?_, hsurj, hΓsurj⟩
  · intro l
    induction l with
    | nil => simp [IntegrationTCVF.Section4.muLiftGraded]
    | cons U l ih =>
      simp only [IntegrationTCVF.Section4.muLiftGraded, List.map_cons, List.sum_cons, map_add, ih]
      exact congrArg (fun c => c + _) (hμL U.1 U.2)
  · intro l
    induction l with
    | nil => simp [IntegrationTCVF.Section4.muGammaLiftGraded]
    | cons U l ih =>
      simp only [IntegrationTCVF.Section4.muGammaLiftGraded, List.map_cons, List.sum_cons,
        map_add, ih]
      exact congrArg (fun c => c + _) (hμΓL U.1 U.2)

end IntegrationTCVF.Section4
