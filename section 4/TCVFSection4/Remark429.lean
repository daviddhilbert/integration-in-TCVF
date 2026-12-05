module

public import TCVFSection4.GammaLiftIso
public import TCVFSection4.GammaLiftSurjective
public import TCVFSection4.IsoLift

/-!
# Remark 4.29 · The square of lifting maps

* `remark_4_29`: there are surjective homomorphisms `μL : K₊ μRV[k] → K₊ μVF[k]` and
  `μΓL : K₊ μΓRV[k] → K₊ μΓVF[k]` (`[U] ↦ [L U]`), the forgetful maps `F` on both sides are
  surjective, and `F ∘ μL = μΓL ∘ F`. `remark_4_29_of_rv` takes the identity-label case of
  Lemma 4.24 (`IntegrationTCVF.Section4.MuRVObject.lpcls_lift_eq_ofSet`) as a hypothesis.
* `MuGammaRVObject.lpcls_lift_eq`: Lemma 4.24 for `μΓRV[k]`, at the level of classes.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- Identity-label RV lift invariance implies signed lift invariance for arbitrary labels. -/
private theorem gamma_lift_invariance_of_rv {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (_Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Gin : GammaLiftInputs S) {k : ℕ} (hRV : RVLiftInvariance (L := L) (P := P) S k)
    (U V : MuGammaRVObject M₀ S k) (h : U.Isomorphic V) :
    (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U) =
      (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift V) :=
  Section4.MuGammaRVObject.lpcls_lift_eq_of_identity Idim laws tsmooth T separate
    (Section4.MuGammaRVObject.lpcls_lift_eq_ofSet_of_rv Idim Lin laws tsmooth T separate rdi hF
      Gin hRV) U V h

/-- **Remark 4.29** (the `μ`-square), given the lifting of isomorphisms of `μRV[k]` with the
identity labels. -/
theorem remark_4_29_of_rv {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Gin : GammaLiftInputs S) (k : ℕ) (hRV : RVLiftInvariance (L := L) (P := P) S k) :
    ∃ (μL : (muRV M₀ S).LevelPlus k →+ (muVFLevels O L P S).LevelPlus k)
      (μΓL : (muGammaRV M₀ S).LevelPlus k →+ (muGammaVFLevels O L P S).LevelPlus k),
      (∀ U, μL ((muRV M₀ S).lpcls U) = (muVFLevels O L P S).lpcls (MuRVObject.lift U)) ∧
      (∀ U, μΓL ((muGammaRV M₀ S).lpcls U) =
        (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U)) ∧
      Function.Surjective μL ∧ Function.Surjective μΓL ∧
      Function.Surjective (muRVToGammaLevel S k) ∧
      Function.Surjective (muVFToGammaLevel O L P S k) ∧
      (muVFToGammaLevel O L P S k).comp μL = μΓL.comp (muRVToGammaLevel S k) := by
  -- `μL` (Corollary 4.28)
  obtain ⟨μL, hμL, hμLs⟩ := exists_liftLevel_of_iso hF Idim Pin fun U V h =>
    MuRVObject.lpcls_lift_eq_of_identity Idim laws tsmooth T separate hRV U V h
  -- `μΓL`
  have hΓ := gamma_lift_invariance_of_rv Idim Pin Lin laws tsmooth T separate rdi hF Gin hRV
  let μΓL : (muGammaRV M₀ S).LevelPlus k →+ (muGammaVFLevels O L P S).LevelPlus k :=
    GradedScissors.LevelPlus.lift
      (fun U => (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U))
      hΓ (fun U V W h => by
        obtain ⟨A, B, hA, hB, hAU, hBU, hdisj, hunion, hV, hW⟩ := h
        rw [MuGammaRVObject.lpcls_lift_split Idim U hA hB hAU hBU hdisj hunion, hΓ _ _ hV,
          hΓ _ _ hW])
      (fun U h => GradedScissors.lpcls_eq_zero (C := muGammaVFLevels O L P S)
        (MuGammaRVObject.lift_carrier_eq_empty U h))
  have hμΓL : ∀ U, μΓL ((muGammaRV M₀ S).lpcls U) =
      (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U) :=
    GradedScissors.LevelPlus.lift_lpcls (C := muGammaRV M₀ S) _ _ _ _
  -- the square
  have hsq : (muVFToGammaLevel O L P S k).comp μL = μΓL.comp (muRVToGammaLevel S k) :=
    GradedScissors.LevelPlus.addHom_ext fun (U : MuRVObject M₀ S k) =>
      (congrArg (muVFToGammaLevel O L P S k) (hμL U)).trans
        ((muVFToGammaLevel_lpcls S (MuRVObject.lift U)).trans
          ((hμΓL (MuRVObject.toGamma U)).symm.trans
            (congrArg μΓL (muRVToGammaLevel_lpcls S U).symm)))
  have hΓs : Function.Surjective μΓL := levelPlus_surjective _ fun 𝒜 => by
    obtain ⟨U, hU⟩ := MuGammaVFObject.exists_isomorphic_lift hF Idim Pin 𝒜
    exact ⟨_, (hμΓL U).trans (GradedScissors.lpcls_eq_of_iso hU).symm⟩
  have hFRV := muRVToGammaLevel_surjective S Gin k
  refine ⟨μL, μΓL, hμL, hμΓL, hμLs, hΓs, hFRV, fun y => ?_, hsq⟩
  obtain ⟨x, rfl⟩ := hΓs y
  obtain ⟨z, rfl⟩ := hFRV x
  exact ⟨μL z, DFunLike.congr_fun hsq z⟩

/-- **Remark 4.29** (the `μ`-square): surjective homomorphisms `μL : K₊ μRV[k] → K₊ μVF[k]` and
`μΓL : K₊ μΓRV[k] → K₊ μΓVF[k]` (`[U] ↦ [L U]`), surjective forgetful maps `F` on both sides, and
`F ∘ μL = μΓL ∘ F`. -/
theorem remark_4_29 {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Gin : GammaLiftInputs S) (k : ℕ) :
    ∃ (μL : (muRV M₀ S).LevelPlus k →+ (muVFLevels O L P S).LevelPlus k)
      (μΓL : (muGammaRV M₀ S).LevelPlus k →+ (muGammaVFLevels O L P S).LevelPlus k),
      (∀ U, μL ((muRV M₀ S).lpcls U) = (muVFLevels O L P S).lpcls (MuRVObject.lift U)) ∧
      (∀ U, μΓL ((muGammaRV M₀ S).lpcls U) =
        (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U)) ∧
      Function.Surjective μL ∧ Function.Surjective μΓL ∧
      Function.Surjective (muRVToGammaLevel S k) ∧
      Function.Surjective (muVFToGammaLevel O L P S k) ∧
      (muVFToGammaLevel O L P S k).comp μL = μΓL.comp (muRVToGammaLevel S k) :=
  remark_4_29_of_rv Idim Pin Lin laws tsmooth T separate rdi hF Gin k
    fun U V hU hV hUnz hVnz ω σ hωnz hσnz hω hσ h =>
      MuRVObject.lpcls_lift_eq_ofSet Idim Pin Lin laws tsmooth T separate rdi hF U V hU hV
        hUnz hVnz ω σ hωnz hσnz hω hσ h

/-- **Lemma 4.24 for `μΓRV[k]`** (without the relatively unary and proper parts): isomorphic
objects of `μΓRV[k]` have lifts with the same class in `K₊ μΓVF[k]`. -/
theorem MuGammaRVObject.lpcls_lift_eq {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Gin : GammaLiftInputs S) {k : ℕ} (U V : MuGammaRVObject M₀ S k) (h : U.Isomorphic V) :
    (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U) =
      (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift V) :=
  gamma_lift_invariance_of_rv Idim Pin Lin laws tsmooth T separate rdi hF Gin
    (fun U V hU hV hUnz hVnz ω σ hωnz hσnz hω hσ h =>
      Section4.MuRVObject.lpcls_lift_eq_ofSet Idim Pin Lin laws tsmooth T separate rdi hF
        U V hU hV hUnz hVnz ω σ hωnz hσnz hω hσ h) U V h

end IntegrationTCVF.Section4
