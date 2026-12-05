module

public import TCVFSection4.DiamondSemigroup
public import TCVFSection4.Remark429
public import TCVFSection4.GammaDiamond

/-!
# Remark 4.29 · The square for the doubly bounded and proper invariant categories

`muGammaVFDiamondLevels`: the presentation of `K₊ μΓVF^◇[k]` (proper invariant objects of `μΓVF[k]`,
a diamond step as isomorphism, cuts), as `muVFDiamondLevels` for `μVF^◇[k]`. `remark_4_29_diamond`:
surjective homomorphisms `μL : K₊ μRV^db[k] → K₊ μVF^◇[k]` and `μΓL : K₊ μΓRV^db[k] → K₊ μΓVF^◇[k]`
(`[U] ↦ [L U]` on objects with doubly bounded coordinates), surjective forgetful maps
`F : K₊ μRV^db[k] → K₊ μΓRV^db[k]` and `F : K₊ μVF^◇[k] → K₊ μΓVF^◇[k]`, and `F ∘ μL = μΓL ∘ F`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  [hO : Fact (IsOrderConvex O)] (L : Language.{u, u}) [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} (P : E → RV0 O → RV0 O)

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Definition 4.26** for `Γ`-valued forms: the presentation of `K₊ μΓVF^◇[k]`. -/
@[expose]
def muGammaVFDiamondLevels (S : SortedSubstructure M₀) : GradedScissors where
  Obj k := {𝒜 : MuGammaVFObject M₀ S k //
    IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject 𝒜}
  Iso 𝒜 ℬ := Nonempty (GammaDiamondStep 𝒜.1 ℬ.1)
  IsEmpty 𝒜 := 𝒜.1.carrier = ∅
  IsUnit 𝒜 := ∃ x, 𝒜.1.carrier = {x} ∧ ∀ y, 𝒜.1.form y = 1
  IsCut 𝒜 ℬ 𝒞 := ∃ (D₁ D₂ : Set (SortedAssignment (CanonicalSort O)
      (MixedVariables _ (Fin 𝒜.1.rvArity))))
    (h₁ : SortedDefinableOver M₀ S.carrier D₁) (h₂ : SortedDefinableOver M₀ S.carrier D₂)
    (h₁A : D₁ ⊆ 𝒜.1.carrier) (h₂A : D₂ ⊆ 𝒜.1.carrier), Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = 𝒜.1.carrier ∧
      Nonempty (GammaDiamondStep (MuGammaVFObject.restrict 𝒜.1 D₁ h₁ h₁A) ℬ.1) ∧
        Nonempty (GammaDiamondStep (MuGammaVFObject.restrict 𝒜.1 D₂ h₂ h₂A) 𝒞.1)
  IsProduct _ _ _ := False

variable {O L P}

attribute [local instance] Preorder.topology

private def diamondRVToGammaObj {S : SortedSubstructure M₀} {k : ℕ}
    (U : (muRVdb M₀ S).Obj k) : (muGammaRVdb M₀ S).Obj k :=
  ⟨MuRVObject.toGamma U.1, MuRVObject.isDoublyBounded_toGamma U.2⟩

private def diamondRVToGammaLevel {S : SortedSubstructure M₀} (k : ℕ) :
    (muRVdb M₀ S).LevelPlus k →+ (muGammaRVdb M₀ S).LevelPlus k :=
  GradedScissors.levelPlusMap (muGammaRVdb M₀ S) IntegrationTCVF.Section4.diamondRVToGammaObj
    (fun _ _ h => MuRVObject.isomorphic_toGamma h)
    (fun _ _ _ ⟨A, B, hA, hB, hAU, hBU, hd, hc, hV, hW⟩ =>
      ⟨A, B, hA, hB, hAU, hBU, hd, hc, MuRVObject.isomorphic_toGamma hV,
        MuRVObject.isomorphic_toGamma hW⟩)
    (fun _ h => h)

private theorem diamondRVToGammaLevel_lpcls {S : SortedSubstructure M₀} {k : ℕ}
    (U : (muRVdb M₀ S).Obj k) :
    IntegrationTCVF.Section4.diamondRVToGammaLevel k ((muRVdb M₀ S).lpcls U) =
      (muGammaRVdb M₀ S).lpcls (IntegrationTCVF.Section4.diamondRVToGammaObj U) :=
  GradedScissors.levelPlusMap_lpcls (C := muRVdb M₀ S) _ _ _ _ _ U

private theorem exists_diamondRVToGammaObj_eq {S : SortedSubstructure M₀}
    (Gin : GammaLiftInputs S) {k : ℕ} (U : (muGammaRVdb M₀ S).Obj k) :
    ∃ V : (muRVdb M₀ S).Obj k, IntegrationTCVF.Section4.diamondRVToGammaObj V = U := by
  obtain ⟨V, hV⟩ := IntegrationTCVF.Section4.MuGammaRVObject.exists_toGamma_eq Gin U.1
  have hdb : V.toGamma.IsDoublyBounded := hV ▸ U.2
  exact ⟨⟨V, hdb⟩, Subtype.ext hV⟩

-- Transport the second RV form along the same recoding of the underlying RV object.
private theorem exists_common_diamond_recoding {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} (U V : (muRVdb M₀ S).Obj k) (h : U.1.toGamma = V.1.toGamma) :
    ∃ U' V' : (muRVdb M₀ S).Obj k,
      U.1.Isomorphic U'.1 ∧ V.1.Isomorphic V'.1 ∧ U'.1.toGamma = V'.1.toGamma ∧
        IsDoublyBoundedRV O U'.1.carrier ∧ IsDoublyBoundedRV O V'.1.carrier := by
  obtain ⟨⟨R, f, hf, hfg⟩, hU⟩ := U
  obtain ⟨⟨T, g, hg, hgg⟩, hV⟩ := V
  have hR : R = T := congrArg MuGammaRVObject.toRVObject h
  subst T
  let A : MuRVObject M₀ S k := ⟨R, f, hf, hfg⟩
  let B : MuRVObject M₀ S k := ⟨R, g, hg, hgg⟩
  have hform (x : R.carrier) : A.toGamma.form x = B.toGamma.form x := by
    exact congrFun (eq_of_heq (MuGammaRVObject.mk.inj h).2) x
  obtain ⟨A', e, hA', hc, he, hel, hef, hiso⟩ :=
    IntegrationTCVF.Section4.exists_diamond_recoding hF laws sat A hU
  let g₀ (x : R.carrier) : (univ : Set (Fin 1 → RV0 O)) := ⟨fun _ => g x, mem_univ _⟩
  let B' : MuRVObject M₀ S k :=
    ⟨A'.toRVObject, g ∘ e.symm, fun x => hg (e.symm x),
      definable_rvGraph_comp e.symm g₀ (definable_rvGraph_inverse e he) hgg⟩
  have hB' : B.Isomorphic B' := IntegrationTCVF.Section4.isomorphic_of_diamond_recoding laws sat
    e he hel (fun x => congrArg g (e.symm_apply_apply x))
  refine ⟨⟨A', hA'⟩, ⟨B', hA'⟩, hiso, hB', ?_, hc, hc⟩
  change MuGammaRVObject.mk A'.toRVObject A'.toGamma.form _ =
    MuGammaRVObject.mk A'.toRVObject B'.toGamma.form _
  congr 1
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change signedLabel O hO.out (A'.form (e x)) = signedLabel O hO.out (g (e.symm (e x)))
  rw [hef, e.symm_apply_apply]
  exact hform x

private def diamondVFToGammaObj {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} (A : (muVFDiamondLevels O L P S).Obj k) :
    (muGammaVFDiamondLevels O L P S).Obj k :=
  ⟨IntegrationTCVF.Section4.MuVFObject.toGamma A.1,
    IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject.toGamma I A.2⟩

private def diamondVFToGammaLevel {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (k : ℕ) :
    (muVFDiamondLevels O L P S).LevelPlus k →+ (muGammaVFDiamondLevels O L P S).LevelPlus k :=
  GradedScissors.levelPlusMap (muGammaVFDiamondLevels O L P S)
    (IntegrationTCVF.Section4.diamondVFToGammaObj I)
    (fun _ _ ⟨f⟩ => ⟨IntegrationTCVF.Section4.DiamondStep.toGamma f⟩)
    (fun _ _ _ ⟨A, B, hA, hB, hAU, hBU, hd, hc, ⟨f⟩, ⟨g⟩⟩ =>
      ⟨A, B, hA, hB, hAU, hBU, hd, hc, ⟨IntegrationTCVF.Section4.DiamondStep.toGamma f⟩,
        ⟨IntegrationTCVF.Section4.DiamondStep.toGamma g⟩⟩)
    (fun _ h => h)

private theorem diamondVFToGammaLevel_lpcls {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {k : ℕ}
    (A : (muVFDiamondLevels O L P S).Obj k) :
    IntegrationTCVF.Section4.diamondVFToGammaLevel I k ((muVFDiamondLevels O L P S).lpcls A) =
      (muGammaVFDiamondLevels O L P S).lpcls (IntegrationTCVF.Section4.diamondVFToGammaObj I A) :=
  GradedScissors.levelPlusMap_lpcls (C := muVFDiamondLevels O L P S) _ _ _ _ _ A

/-- **Remark 4.29 for the doubly bounded and proper invariant categories.** -/
theorem remark_4_29_diamond {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P) (Gin : GammaLiftInputs S) (k : ℕ) :
    ∃ (μL : (muRVdb M₀ S).LevelPlus k →+ (muVFDiamondLevels O L P S).LevelPlus k)
      (μΓL : (muGammaRVdb M₀ S).LevelPlus k →+ (muGammaVFDiamondLevels O L P S).LevelPlus k)
      (FR : (muRVdb M₀ S).LevelPlus k →+ (muGammaRVdb M₀ S).LevelPlus k)
      (FV : (muVFDiamondLevels O L P S).LevelPlus k →+
        (muGammaVFDiamondLevels O L P S).LevelPlus k),
      (∀ (U : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O U.1.carrier),
        μL ((muRVdb M₀ S).lpcls U) = (muVFDiamondLevels O L P S).lpcls
          ⟨MuRVObject.lift U.1,
            IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I U.1 U.2 hc⟩) ∧
      (∀ (U : (muGammaRVdb M₀ S).Obj k), IsDoublyBoundedRV O U.1.carrier →
        ∃ h, μΓL ((muGammaRVdb M₀ S).lpcls U) =
          (muGammaVFDiamondLevels O L P S).lpcls ⟨MuGammaRVObject.lift U.1, h⟩) ∧
      (∀ U : (muRVdb M₀ S).Obj k, ∃ h, FR ((muRVdb M₀ S).lpcls U) =
        (muGammaRVdb M₀ S).lpcls ⟨MuRVObject.toGamma U.1, h⟩) ∧
      (∀ 𝒜 : (muVFDiamondLevels O L P S).Obj k, ∃ h, FV ((muVFDiamondLevels O L P S).lpcls 𝒜) =
        (muGammaVFDiamondLevels O L P S).lpcls ⟨MuVFObject.toGamma 𝒜.1, h⟩) ∧
      Function.Surjective μL ∧ Function.Surjective μΓL ∧ Function.Surjective FR ∧
      Function.Surjective FV ∧ FV.comp μL = μΓL.comp FR := by
  classical
  let R := muRVdb M₀ S
  let G := muGammaRVdb M₀ S
  let D := muVFDiamondLevels O L P S
  let H := IntegrationTCVF.Section4.muGammaVFDiamondLevels O L P S
  have sat : RVCountableSaturation S :=
    IntegrationTCVF.Section4.LiftInputs.rvCountableSaturation Lin
  obtain ⟨μL, hμL, hμLs⟩ := IntegrationTCVF.Section4.corollary_4_28_diamond
    I Idim Pin Lin laws tsmooth T separate rdi k
  let FR := IntegrationTCVF.Section4.diamondRVToGammaLevel (S := S) k
  let FV := IntegrationTCVF.Section4.diamondVFToGammaLevel I (S := S) k
  let forget := IntegrationTCVF.Section4.diamondRVToGammaObj (S := S) (k := k)
  have hFR (U : R.Obj k) : FR (R.lpcls U) = G.lpcls (forget U) :=
    IntegrationTCVF.Section4.diamondRVToGammaLevel_lpcls U
  have hFV (A : D.Obj k) : FV (D.lpcls A) =
      H.lpcls (IntegrationTCVF.Section4.diamondVFToGammaObj I A) :=
    IntegrationTCVF.Section4.diamondVFToGammaLevel_lpcls I A
  choose liftForm hliftForm using
    fun U : G.Obj k => IntegrationTCVF.Section4.exists_diamondRVToGammaObj_eq Gin U
  change ∀ U, forget (liftForm U) = U at hliftForm
  let value (U : R.Obj k) := FV (μL (R.lpcls U))
  have hgood (U : R.Obj k) (hc : IsDoublyBoundedRV O U.1.carrier) :
      ∃ h, value U = H.lpcls ⟨IntegrationTCVF.Section4.MuGammaRVObject.lift (forget U).1, h⟩ :=
    ⟨_, (congrArg FV (hμL U hc)).trans (hFV _)⟩
  have hrecoded (U V : R.Obj k) (h : R.Iso U V) : value U = value V :=
    congrArg (fun x => FV (μL x)) (GradedScissors.lpcls_eq_of_iso h)
  -- Once the carrier coordinates are doubly bounded, the signed class depends only on the
  -- signed form. A common recoding of the two carriers gives the same conclusion in general.
  have hsame (U V : R.Obj k) (h : forget U = forget V) : value U = value V := by
    obtain ⟨U', V', hu, hv, he, hcU, hcV⟩ :=
      IntegrationTCVF.Section4.exists_common_diamond_recoding I.section2.terms laws sat U V
        (congrArg Subtype.val h)
    obtain ⟨_, hU'⟩ := hgood U' hcU
    obtain ⟨_, hV'⟩ := hgood V' hcV
    have hl : IntegrationTCVF.Section4.MuGammaRVObject.lift (forget U').1 =
        IntegrationTCVF.Section4.MuGammaRVObject.lift (forget V').1 :=
      congrArg IntegrationTCVF.Section4.MuGammaRVObject.lift he
    exact (hrecoded U U' hu).trans (hU'.trans ((congrArg H.lpcls (Subtype.ext hl)).trans
      (hV'.symm.trans (hrecoded V V' hv).symm)))
  let b (U : G.Obj k) := value (liftForm U)
  have hb (U : R.Obj k) : b (forget U) = value U :=
    hsame _ _ (hliftForm (forget U))
  have hiso (U V : G.Obj k) (h : G.Iso U V) : b U = b V := by
    obtain ⟨U', V', hu, hv, hiso⟩ :=
      IntegrationTCVF.Section4.MuGammaRVObject.exists_isomorphic_toGamma_eq
        laws sat tsmooth T separate I.section2.terms Gin U.1 V.1 h
    let U'' : R.Obj k := ⟨U', show U'.toGamma.IsDoublyBounded from hu ▸ U.2⟩
    let V'' : R.Obj k := ⟨V', show V'.toGamma.IsDoublyBounded from hv ▸ V.2⟩
    have hU : forget U'' = U := Subtype.ext hu
    have hV : forget V'' = V := Subtype.ext hv
    exact (hsame _ _ ((hliftForm U).trans hU.symm)).trans
      ((hrecoded U'' V'' hiso).trans (hsame _ _ (hV.trans (hliftForm V).symm)))
  have hcut (U V W : G.Obj k) (h : G.IsCut U V W) : b U = b V + b W := by
    have hU : forget (liftForm U) = U := hliftForm U
    rw [← hU] at h ⊢
    obtain ⟨A, B, hA, hB, hAU, hBU, hd, hc, hV, hW⟩ := h
    let U' := liftForm U
    let V' : R.Obj k :=
      ⟨U'.1.restrict A hA hAU, MuRVObject.restrict_isDoublyBounded U'.2 A hA hAU⟩
    let W' : R.Obj k :=
      ⟨U'.1.restrict B hB hBU, MuRVObject.restrict_isDoublyBounded U'.2 B hB hBU⟩
    have hR : R.IsCut U' V' W' := ⟨A, B, hA, hB, hAU, hBU, hd, hc,
      MuRVObject.isomorphic_refl laws sat V'.1, MuRVObject.isomorphic_refl laws sat W'.1⟩
    rw [← hiso (forget V') V hV, ← hiso (forget W') W hW, hb, hb, hb]
    exact (congrArg (fun z => FV (μL z)) (GradedScissors.lpcls_eq_add hR)).trans
      (by rw [map_add, map_add])
  have hzero (U : G.Obj k) (h : G.IsEmpty U) : b U = 0 := by
    have he : R.IsEmpty (liftForm U) := by
      change G.IsEmpty (forget (liftForm U))
      rwa [hliftForm]
    simp only [b, value, GradedScissors.lpcls_eq_zero he, map_zero]
  let μΓL := GradedScissors.LevelPlus.lift b hiso hcut hzero
  have hμΓL (U : G.Obj k) : μΓL (G.lpcls U) = b U :=
    GradedScissors.LevelPlus.lift_lpcls b hiso hcut hzero U
  have hsq : FV.comp μL = μΓL.comp FR := GradedScissors.LevelPlus.addHom_ext fun U => by
    change value U = μΓL (FR (R.lpcls U))
    rw [hFR, hμΓL, hb]
  have hFRs : Function.Surjective FR := IntegrationTCVF.Section4.levelPlus_surjective FR fun U =>
    ⟨R.lpcls (liftForm U), (hFR _).trans (congrArg G.lpcls (hliftForm U))⟩
  have hFVs : Function.Surjective FV := IntegrationTCVF.Section4.levelPlus_surjective FV fun A => by
    obtain ⟨B, hB, he⟩ := IntegrationTCVF.Section4.MuGammaVFObject.exists_proper_toGamma
      I Pin (IntegrationTCVF.Section4.LiftInputs.baseVFPoints Lin) Gin A.1 A.2
    exact ⟨D.lpcls ⟨B, hB⟩, (hFV _).trans (congrArg H.lpcls (Subtype.ext he))⟩
  have hμΓLs : Function.Surjective μΓL := by
    intro y
    obtain ⟨z, rfl⟩ := hFVs y
    obtain ⟨x, rfl⟩ := hμLs z
    exact ⟨FR x, (DFunLike.congr_fun hsq x).symm⟩
  refine ⟨μL, μΓL, FR, FV, hμL, ?_, fun U => ⟨_, hFR U⟩, fun A => ⟨_, hFV A⟩,
    hμLs, hμΓLs, hFRs, hFVs, hsq⟩
  intro U hc
  rw [hμΓL, ← hliftForm U, hb]
  have he : IsDoublyBoundedRV O (liftForm U).1.carrier := by
    change IsDoublyBoundedRV O (forget (liftForm U)).1.carrier
    rwa [hliftForm]
  exact hgood (liftForm U) he

end IntegrationTCVF.Section4
