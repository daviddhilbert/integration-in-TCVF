module

public import TCVFSection4.PaperSetting
public import TCVFSection4.CentripetalGeometry
public import TCVFSection4.CentripetalImage
public import TCVFSection4.DiamondSquare
public import TCVFSection4.DifferentiableLift
public import TCVFSection4.DiamondHomCovariance
public import TCVFSection4.DiamondNontrivial
public import TCVFSection4.DiamondPreparationPaper
public import TCVFSection4.FormGraph
public import TCVFSection4.LiftCompletion
public import TCVFSection4.LiftFactorizationPaper
public import TCVFSection4.MeasuredLift
public import TCVFSection4.PaperForms
public import TCVFSection4.PaperProperObjects
public import TCVFSection4.PrescribedDerivative
public import TCVFSection4.RelativePaperRecoding
public import TCVFSection4.Remark412Paper
public import TCVFSection4.Remark49SingleRadius
public import TCVFSection4.Lemma431PaperPseudo
public import TCVFSection4.Lemma431Paper
public import TCVFSection4.PaperSettingCharts
public import TCVFSection4.ValuativeComposition
import all TCVFSection4.DiamondHomCovariance
import all TCVFSection4.DiamondMorphisms
import all TCVFSection4.FormGraph
import all Section4.Objects

/-!
# Paper statements for Section 4

* Definition 4.1 is encoded by `SameClass`, `IsCovariant`, `IsInvariant`, `isInvariant_iff`,
  `fiberDom`, `fiberMap`, and `fiberRan`.
* Terminology 4.2 is encoded by `IsProperCovariantOver` and `IsProperInvariantOver`.
* Convention 4.7 is encoded by `regularize`, `regularize_injective`, and
  `IsProperInvariant.regularize`.
* Definition 4.8 uses `IsLiftedSpecialChain`, `IsPaperSpecialCovariant`,
  `IsPaperSpecialCovariantOfLength`, `Centripetal.DescendsOn`, and `unliftPoint`.
  The flexible certificate `IsDescendingSpecialOfLength` gives a lifted chain via
  `IsDescendingSpecialOfLength.exists_liftedChain`. `IsPaperProperSpecialCovariant` allows
  finite preparation, and `IsPaperSpecialCovariantZero` gives the identity in degree zero.
* Terminology 4.14 names finite-disc modification (FMT), used in `CenterReplacement` and
  `exists_continuous_centers`.
* Definition 4.16 is encoded by `liftFieldObject`, `liftGradedLE`, `liftGraded`,
  `MuRVObject.lift`, `MuGammaRVObject.lift`, `muLiftGraded`, and `muGammaLiftGraded`.
* Definition 4.21 uses `IsRelativelyPaperProperSpecialOn` and
  `IsRelativelyPaperPseudoSpecialOn` on unary fibers over the base with the fixed coordinates
  adjoined. A descending pseudo certificate allows initial regularization on each fiber,
  and `IsRelativelyPaperPseudoSpecialOn.exists_fiber_liftedChain` gives the alternating form
  on the regularized fiber up to RV recoding. `IsRelativelyPaperSpecialChain`,
  `IsRelativelyPaperProperSpecialChain`, and `IsRelativelyPaperPseudoSpecialChain` encode
  compositions of definable relative steps.
* Definition 4.26 is encoded by `DiamondStep`, `GammaDiamondStep`, `DiamondHom`, and
  `GammaDiamondHom`, with proper invariant objects in the two diamond presentations.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4.Paper

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  FirstOrder FirstOrder.Language Set

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

section Graphs

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pts[" n ", " r "]" => (Fin n → K) × (Fin r → RV0 O)

/-- Extending a map by zero preserves definability over the base. -/
private theorem totalize_graph {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n m n' m' : ℕ}
    {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']}
    (hf : MixedPred (J := L) S (GraphOn A f)) :
    ∃ g : Pts[n, m] → Pts[n', m'], EqOn g f A ∧
      MixedPred (J := L) S (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m')
        (fun v t => g (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  classical
  let g := fun x => if x ∈ A then f x else (0, 0)
  have hA := IntegrationTCVF.Section4.mixedPred_graph_domain hf
  have hzv := MixedPred.iInter fun i : Fin n' => MixedPred.eq_zero hF (S := S)
    (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (.inr i)
  have hzr := MixedPred.iInter fun j : Fin m' =>
    IntegrationTCVF.Section4.mixedPred_rv_eq_param (S := S)
      (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (.inr j) 0 zero_mem_base
  refine ⟨g, fun _ hx => ite_eq_left hx,
    (hf.or ((hA.comap Sum.inl Sum.inl).not.and (hzv.and hzr))).congr fun v t => ?_⟩
  by_cases hx : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A
  · simp [GraphOn, g, hx]
  · simp [GraphOn, g, hx, Prod.ext_iff, funext_iff, eq_comm]

/-- Agreement on the domain preserves scalar covariance. -/
private theorem scalar_covariance_congr {n m n' m' : ℕ}
    {A : Set Pts[n, m]} {f g : Pts[n, m] → Pts[n', m']}
    (he : EqOn f g A) (hf : IsProperCovariant (L := L) O P A f) :
    IsProperCovariant (L := L) O P A g := by
  have hd s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).1
  have hm s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.1
  have hr s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.2
  have hi : fiberIndex A f = fiberIndex A g := by ext u; simp only [fiberIndex, hd]
  obtain ⟨α, β, hα, hβ, h⟩ := hf.radii
  refine ⟨hf.bounded_dom, he.image_eq ▸ hf.bounded_ran, hf.doublyBounded_dom,
    he.image_eq ▸ hf.doublyBounded_ran, α, β, hi ▸ hα, hi ▸ hβ, fun u hu => ?_⟩
  obtain ⟨hαu, hβu, hcov, hD, hR⟩ := h u (hi.symm ▸ hu)
  rw [hd] at hcov hD
  rw [hr] at hR
  refine ⟨hαu, hβu, ?_, hD, hR⟩
  intro a ha b hb hab
  rw [← hm _ _ ha, ← hm _ _ hb]
  exact hcov a ha b hb hab

/-- The graph embedding and its inverse are definable on their respective domains. -/
private theorem form_graph_definable {S : SortedSubstructure M₀} {n m : ℕ}
    {A : Set Pts[n, m]} {ω : Pts[n, m] → RV0 O}
    (hω : MixedPred (J := L) S (I := Fin n) (R := Fin m ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ A ∧ t (Sum.inr 0) = ω (v, t ∘ Sum.inl))) :
    MixedPred (J := L) S (GraphOn A (formGraph ω)) ∧
      MixedPred (J := L) S (GraphOn (formGraph ω '' A) dropLast) := by
  have hω' := hω.comap (Sum.inl : Fin n → Fin n ⊕ Fin n)
    (Sum.elim Sum.inl (fun _ => Sum.inr (Fin.last m)))
  have hfield : MixedPred (J := L) S (I := Fin n ⊕ Fin n) (R := Fin m ⊕ Fin (m + 1))
      (fun v _ => ∀ i : Fin n, v (Sum.inl i) = v (Sum.inr i)) :=
    MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)
  have htags : MixedPred (J := L) S (I := Fin n ⊕ Fin n) (R := Fin m ⊕ Fin (m + 1))
      (fun _ t => ∀ j : Fin m, t (Sum.inl j) = t (Sum.inr j.castSucc)) :=
    MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j.castSucc)
  have hforward : MixedPred (J := L) S (GraphOn A (formGraph ω)) := by
    refine (hω'.and (hfield.and htags)).congr fun v t => ?_
    change (((v ∘ Sum.inl, t ∘ Sum.inl) ∈ A ∧
        t (Sum.inr (Fin.last m)) = ω (v ∘ Sum.inl, t ∘ Sum.inl)) ∧
        (∀ i, v (Sum.inl i) = v (Sum.inr i)) ∧
        (∀ j : Fin m, t (Sum.inl j) = t (Sum.inr j.castSucc))) ↔ _
    constructor
    · rintro ⟨⟨ha, hlast⟩, hv, ht⟩
      refine ⟨ha, Prod.ext (funext hv) (funext fun j => ?_)⟩
      change Fin.snoc (α := fun _ => RV0 O) (t ∘ Sum.inl)
        (ω (v ∘ Sum.inl, t ∘ Sum.inl)) j = t (Sum.inr j)
      exact Fin.lastCases (by simpa using hlast.symm) (fun i => by simpa using ht i) j
    · rintro ⟨ha, he⟩
      have ht := congrArg Prod.snd he
      exact ⟨⟨ha, by simpa [formGraph] using (congrFun ht (Fin.last m)).symm⟩,
        fun i => congrFun (congrArg Prod.fst he) i,
        fun j => by simpa [formGraph] using congrFun ht j.castSucc⟩
  refine ⟨hforward, (hforward.comap Sum.swap Sum.swap).congr fun v t => ?_⟩
  let x := (v ∘ Sum.inr, t ∘ Sum.inr)
  let y := (v ∘ Sum.inl, t ∘ Sum.inl)
  change (x ∈ A ∧ formGraph ω x = y) ↔ y ∈ formGraph ω '' A ∧ dropLast y = x
  constructor
  · rintro ⟨hx, hxy⟩
    rw [← hxy]
    exact ⟨mem_image_of_mem _ hx, IntegrationTCVF.Section4.dropLast_formGraph ω x⟩
  · rintro ⟨⟨z, hz, hzy⟩, he⟩
    rw [← hzy, IntegrationTCVF.Section4.dropLast_formGraph] at he
    exact ⟨he ▸ hz, (congrArg (formGraph ω) he.symm).trans hzy⟩

end Graphs

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}

variable (M : PaperModel T Tv F powerGraph K)

local notation "𝒪" => M.d.ring
local notation "𝒫" => M.d.rvPowers.pow
local notation "M₀" => canonicalStructure (L := L) 𝒪 M.d.convex 𝒫
local notation "Pts[" n ", " r "]" => (Fin n → K) × (Fin r → RV0 𝒪)

/-- Terminology 4.2. A proper covariant map has one base-definable source radius that
makes both sides of every field fiber invariant. Covariance uses the target radius tuple. -/
theorem terminology_4_2_uniform :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m n' m' : ℕ} {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']},
      IsProperCovariantOver S A f →
      ∃ γ : (𝒪).ValueGroup, γ ≠ 0 ∧ ValueDefinableOver S γ ∧
        ∀ w ∈ fiberIndex A f, ∃ (α : Fin n → (𝒪).ValueGroup)
            (β : Fin n' → (𝒪).ValueGroup),
          (∀ i, ValueDefinableOver (rvTupleBase S w) (α i)) ∧
          (∀ j, ValueDefinableOver (rvTupleBase S w) (β j)) ∧ FiberRadii A f w α β ∧
          IsCovariant 𝒪 (fun _ => γ) β
            (fiberDom A f (leftPart w) (rightPart w)) (fiberMap f (leftPart w)) ∧
          IsInvariant 𝒪 (fun _ => γ) (fiberDom A f (leftPart w) (rightPart w)) ∧
          IsInvariant 𝒪 (fun _ => γ) (fiberRan A f (leftPart w) (rightPart w)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S hS n m n' m' A f h
  exact IntegrationTCVF.Section4.IsProperCovariantOver.exists_uniform
    M.covarianceInputs (M.baseVFPoints hS) h

/-- Terminology 4.2. Closed source fibers and nonzero output RV-coordinates imply that
the output RV-projection is doubly bounded under the other proper covariance conditions. -/
theorem terminology_4_2_closed :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m n' m' : ℕ} {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']},
      MixedPred (J := L) S (GraphOn A f) →
      IsBoundedVF 𝒪 (Prod.fst '' A) → IsBoundedVF 𝒪 (Prod.fst '' (f '' A)) →
      IsDoublyBoundedRV 𝒪 (Prod.snd '' A) →
      (∀ u ∈ fiberIndex A f, ∃ α β,
        (∀ i, ValueDefinableOver (rvTupleBase S u) (α i)) ∧
        (∀ j, ValueDefinableOver (rvTupleBase S u) (β j)) ∧ FiberRadii A f u α β) →
      (∀ t, IsClosed (vfFiber A t)) → (∀ x ∈ A, ∀ j, (f x).2 j ≠ 0) →
      IsDoublyBoundedRV 𝒪 (Prod.snd '' (f '' A)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS n m n' m' A f hf hbA hbB hdbA hr hclosed hnz
  exact IntegrationTCVF.Section4.doublyBounded_ran_of_isClosed_over
    M.covarianceInputs (M.baseVFPoints hS) hf hbA hbB hdbA hr hclosed hnz

/-- Terminology 4.2. A proper invariant set has a common threshold below which every
positive radius gives invariance of all field fibers. -/
theorem terminology_4_2_invariant :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m : ℕ} {A : Set Pts[n, m]}, IsProperInvariantOver S A →
      ∃ δ : (𝒪).ValueGroup, δ ≠ 0 ∧ ∀ γ, 0 < γ → γ ≤ δ →
        ∀ t, IsInvariant 𝒪 (fun _ : Fin n => γ) (vfFiber A t) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S hS n m A h
  exact IntegrationTCVF.Section4.IsProperInvariantOver.invariant_of_le
    M.covarianceInputs (M.baseVFPoints hS) h

/-- Lemma 4.3. With the stated bounds, clopen field fibers are equivalent to proper invariance
over the base. -/
theorem lemma_4_3 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S → ∀ {n m : ℕ} {A : Set Pts[n, m]},
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
      IsBoundedVF 𝒪 (Prod.fst '' A) → IsDoublyBoundedRV 𝒪 (Prod.snd '' A) →
      (IsProperInvariantOver S A ↔ ∀ t, IsClopen (vfFiber A t)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS n m A hA hb hdb
  exact ((IntegrationTCVF.Section4.isProperInvariantOver_iff M.covarianceInputs
    (M.baseVFPoints hS)).trans (and_iff_right hA)).trans
      (IntegrationTCVF.Section4.isProperInvariant_iff_isClopen M.covarianceInputs
        (IntegrationTCVF.Section4.MixedPred.toTop hA) hb hdb)

/-- Lemma 4.4. Proper invariance is preserved by intersection, difference, and complement
inside the RV-hull. -/
theorem lemma_4_4 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S → ∀ {n m : ℕ} {A B : Set Pts[n, m]},
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
      MixedPred (J := L) S (fun v t => (v, t) ∈ B) →
      IsProperInvariantOver S A → IsProperInvariantOver S B →
      IsProperInvariantOver S (A ∩ B) ∧ IsProperInvariantOver S (rvHull 𝒪 A \ A) ∧
        IsProperInvariantOver S (B \ A) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S hS n m A B hAd hBd hA hB
  have hiff {C : Set Pts[n, m]} :=
    IntegrationTCVF.Section4.isProperInvariantOver_iff (A := C)
      M.covarianceInputs (M.baseVFPoints hS)
  have ha := (hiff.mp hA).2
  have hb := (hiff.mp hB).2
  exact ⟨hiff.mpr ⟨hAd.and hBd, IntegrationTCVF.Section4.IsProperInvariant.inter ha hb⟩,
    hiff.mpr ⟨(IntegrationTCVF.Section4.mixedPred_rvHull hAd).and hAd.not,
      IntegrationTCVF.Section4.IsProperInvariant.rvHull_diff ha⟩,
    hiff.mpr ⟨hBd.and hAd.not, IntegrationTCVF.Section4.IsProperInvariant.diff ha hb⟩⟩


/-- Lemma 4.5. A definable continuous surjection of proper invariant sets with open fiber
domains and clopen fiber ranges is proper covariant. For a bijection, open fiber ranges suffice. -/
theorem lemma_4_5 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m n' m' : ℕ} {A : Set Pts[n, m]} {B : Set Pts[n', m']} {f : Pts[n, m] → Pts[n', m']},
      MixedPred (J := L) S (GraphOn A f) → IsProperInvariantOver S A → IsProperInvariantOver S B →
      f '' A = B → (∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t)) →
      (∀ s t, IsOpen (fiberDom A f s t)) →
      ((∀ s t, IsClopen (fiberRan A f s t)) ∨ (InjOn f A ∧ ∀ s t, IsOpen (fiberRan A f s t))) →
      IsProperCovariantOver S A f := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS n m n' m' A B f hf hA hB hfB hcont hdom hran
  have I := M.covarianceInputs
  obtain ⟨g, he, hg⟩ := totalize_graph M.d.orderedTerms hf
  have hAt := IntegrationTCVF.Section4.MixedPred.toTop
    (IntegrationTCVF.Section4.mixedPred_graph_domain hf)
  have hgt := IntegrationTCVF.Section4.MixedPred.toTop hg
  have hGB := he.image_eq.trans hfB
  have hd s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).1
  have hr s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.2
  have hc s t : ContinuousOn (fiberMap g s) (fiberDom A g s t) :=
    (hd s t).symm ▸ (hcont s t).congr
      (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.1
  have ho s t := (hd s t).symm ▸ hdom s t
  have ha := ((IntegrationTCVF.Section4.isProperInvariantOver_iff
    I (M.baseVFPoints hS)).mp hA).2
  have hb := ((IntegrationTCVF.Section4.isProperInvariantOver_iff
    I (M.baseVFPoints hS)).mp hB).2
  apply (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
    I (M.baseVFPoints hS) hf hcont).mpr
  apply scalar_covariance_congr he
  rcases hran with h | ⟨hi, h⟩
  · exact IntegrationTCVF.Section4.isProperCovariant_of_continuous I hAt hgt ha hb hGB hc ho
      (fun s t => (hr s t).symm ▸ h s t)
  · exact IntegrationTCVF.Section4.isProperCovariant_of_bijective I hAt hgt ha hb hGB
      (fun x hx y hy hxy => hi hx hy (by simpa only [he hx, he hy] using hxy)) hc ho
      (fun s t => (hr s t).symm ▸ h s t)

/-- Corollary 4.6. A definable continuous proper covariant bijection restricts to a proper
covariant map on any definable proper invariant subset, with its actual image as range. -/
theorem corollary_4_6 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m n' m' : ℕ} {A A' : Set Pts[n, m]} {B : Set Pts[n', m']}
      {f : Pts[n, m] → Pts[n', m']},
      MixedPred (J := L) S (GraphOn A f) → BijOn f A B →
      IsProperCovariantOver S A f →
      (∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t)) →
      MixedPred (J := L) S (fun v t => (v, t) ∈ A') → A' ⊆ A → IsProperInvariantOver S A' →
      IsProperCovariantOver S A' f := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS n m n' m' A A' B f hf hbij hproper hcont hA' hsub hAi'
  have I := M.covarianceInputs
  obtain ⟨g, he, hg⟩ := totalize_graph M.d.orderedTerms hf
  have hAt := IntegrationTCVF.Section4.MixedPred.toTop
    (IntegrationTCVF.Section4.mixedPred_graph_domain hf)
  have hgt := IntegrationTCVF.Section4.MixedPred.toTop hg
  have hc s t : ContinuousOn (fiberMap g s) (fiberDom A g s t) := by
    obtain ⟨hd, hm, _⟩ := IntegrationTCVF.Section4.diamond_fiber_eqOn he s t
    exact hd.symm ▸ (hcont s t).congr hm
  have hcov := scalar_covariance_congr he.symm
    ((IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
      I (M.baseVFPoints hS) hf hcont).mp hproper)
  have hAi' := ((IntegrationTCVF.Section4.isProperInvariantOver_iff
    I (M.baseVFPoints hS)).mp hAi').2
  have hcov' : IsProperCovariant (L := L) 𝒪 𝒫 A' f :=
    scalar_covariance_congr (he.mono hsub) (IntegrationTCVF.Section4.IsProperCovariant.restrict
      I hAt (IntegrationTCVF.Section4.MixedPred.toTop hA') hgt hcov
      (fun x hx y hy hxy => hbij.injOn hx hy (by simpa only [he hx, he hy] using hxy))
      hc hAi' hsub)
  have hf' : MixedPred (J := L) S (GraphOn A' f) :=
    ((hA'.comap Sum.inl Sum.inl).and hf).congr fun _ _ =>
      ⟨fun ⟨ha', _, e⟩ => ⟨ha', e⟩, fun ⟨ha', e⟩ => ⟨ha', hsub ha', e⟩⟩
  exact (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
    I (M.baseVFPoints hS) hf'
    (fun s t => (hcont s t).mono fun _ h => ⟨hsub h.1, h.2⟩)).mpr hcov'

/-- The piece of the origin-disc replacement indexed by its moved coordinates is definable
over the base of the original set and the chosen radius. -/
private theorem bounded_piece_definable :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀} {n r : ℕ} {A : Set Pts[n, r]} {b : K},
      b ∈ S.carrier .vf → MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
      ∀ J : Set (Fin n), MixedPred (J := L) S
        (fun v t => (v, t) ∈ IntegrationTCVF.Section4.boundedPreparation_unliftedPiece
          (S := S) b J A) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S n r A b hb hA J
  classical
  let X := {i // i ∉ J}
  let Y := Fin r ⊕ {i // i ∈ J}
  have hbRV : rv 𝒪 b ∈ S.carrier .rv := by
    rw [← canonicalStructure_rvMap (L := L) 𝒪 M.d.convex 𝒫]
    exact S.rvMap_mem hb
  have hval (i : Fin n) : MixedPred (J := L) S (I := X ⊕ Fin n) (R := Y)
      (fun v _ => (𝒪).valuation (v (Sum.inr i)) < (𝒪).valuation b) := by
    have hb' : ({b} : Set K) ⊆ S.carrier .vf := singleton_subset_iff.mpr hb
    let q : ({b} : Set K) := ⟨b, by simp⟩
    refine ((IntegrationTCVF.Section4.mixedPredS_val_le M.d.orderedTerms hb'
      (.var (.inl q)) (.var (.inr 0)) (fun _ : Fin 1 => Sum.inr i)).not).congr
      fun _ _ => ?_
    simp [q, not_le]
  have hpattern (i : Fin n) : MixedPred (J := L) S (I := X ⊕ Fin n) (R := Y)
      (fun v _ => (𝒪).valuation (v (Sum.inr i)) < (𝒪).valuation b ↔ i ∈ J) := by
    by_cases hi : i ∈ J
    · exact (hval i).congr fun _ _ => by simp [hi]
    · exact (hval i).not.congr fun _ _ => by simp [hi]
  have hret : MixedPred (J := L) S (I := X ⊕ Fin n) (R := Y)
      (fun v _ => ∀ i : X, v (Sum.inr i.val) = v (Sum.inl i)) :=
    MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inr i.val) (Sum.inl i)
  have htag : MixedPred (J := L) S (I := X ⊕ Fin n) (R := Y)
      (fun _ t => ∀ i : {i // i ∈ J}, t (Sum.inr i) = rv 𝒪 b) :=
    MixedPred.iInter fun i =>
      IntegrationTCVF.Section4.mixedPred_rv_eq_param (Sum.inr i) _ hbRV
  refine (((hA.comap Sum.inr Sum.inl).and ((MixedPred.iInter hpattern).and
    (hret.and htag))).exists_vf (I := X) (Y := Fin n)).congr fun v t => ?_
  constructor
  · rintro ⟨a, ha, hpat, hv, ht⟩
    refine ⟨(a, t ∘ Sum.inl), ⟨ha, hpat⟩, Prod.ext (funext hv) ?_⟩
    exact funext (Sum.rec (fun _ => rfl) (fun i => (ht i).symm))
  · rintro ⟨⟨a, s⟩, ⟨ha, hpat⟩, he⟩
    have hs : s = t ∘ Sum.inl := funext fun i => congrFun (congrArg Prod.snd he) (Sum.inl i)
    exact ⟨a, hs ▸ ha, hpat, fun i => congrFun (congrArg Prod.fst he) i,
      fun i => (congrFun (congrArg Prod.snd he) (Sum.inr i)).symm⟩

/-- Definition 4.8. The lifted chain induces a map on unlifted points by preserving
equality of their live coordinate sets and their unlifted representatives. -/
theorem definition_4_8 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      ∀ {kind : SpecialKind} {n ℓ r r' : ℕ}
        {A : Set Pts[n + 1, r]} {J : Pts[n + 1, r] → Finset (Fin (n + 1))}
        {f : Pts[n + 1, r] → Pts[n + 1, r']} {J' : Pts[n + 1, r'] → Finset (Fin (n + 1))},
      IsLiftedSpecialChain S kind ℓ A J f J' →
      ∀ {x y : Pts[n + 1, r]}, x ∈ A → y ∈ A →
        J x = J y → unliftPoint (J x) x = unliftPoint (J y) y →
        J' (f x) = J' (f y) ∧ unliftPoint (J' (f x)) (f x) = unliftPoint (J' (f y)) (f y) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S _ kind n ℓ r r' A J f J' h x y hx hy hJ hu
  exact IntegrationTCVF.Section4.IsLiftedSpecialChain.unliftPoint_eq h hx hy hJ hu

/-- Remark 4.9. A definable proper invariant set admits a preparation partition.
For any such partition, preparation is definable and injective, gives doubly bounded
invariant images, and replaces the moved field coordinates by RV points on each unlifted
piece. The lifted translations have derivative one. -/
theorem remark_4_9_partition :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      (∀ {k r : ℕ} {A : Set Pts[k, r]}, IsProperInvariantOver S A →
        Nonempty (ProperPreparationPartition (S := S) A 1)) ∧
      (∀ {k r N : ℕ} {A : Set Pts[k, r]} (D : ProperPreparationPartition (S := S) A N),
        let p := partitionPreparation D
        InjOn p A ∧ MixedPred (J := L) S (GraphOn A p) ∧
        IsProperInvariant 𝒪 (p '' A) ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' (p '' A)) ∧
        IsDoublyBoundedRV 𝒪 (Prod.snd '' (p '' A)) ∧
        ∀ i,
          let b := D.point i
          MixedPred (J := L) S (fun v t => (v, t) ∈ p '' D.piece i) ∧
          IsProperInvariant 𝒪 (p '' D.piece i) ∧
          IsDoublyBoundedVF 𝒪 (Prod.fst '' (p '' D.piece i)) ∧
          (∀ t, IsInvariant 𝒪 (fun _ : Fin k => (𝒪).valuation b)
            (vfFiber (p '' D.piece i) t)) ∧
          (∀ y ∈ D.piece i, p '' {w ∈ D.piece i | w.2 = y.2 ∧ ∀ j,
              if (𝒪).valuation (y.1 j) < (𝒪).valuation b
              then (𝒪).valuation (w.1 j) < (𝒪).valuation b else w.1 j = y.1 j} =
            {z | z.2 = (p y).2 ∧ ∀ j,
              if (𝒪).valuation (y.1 j) < (𝒪).valuation b
              then rv 𝒪 (z.1 j) = rv 𝒪 b else z.1 j = y.1 j}) ∧
          (∀ J : Set (Fin k),
            let B := boundedPreparation_unliftedPiece (S := S) b J (D.piece i)
            MixedPred (J := L) S (fun v t => (v, t) ∈ B) ∧
            IsDoublyBoundedVF 𝒪 (Prod.fst '' B) ∧ IsDoublyBoundedRV 𝒪 (Prod.snd '' B) ∧
            ∀ t, IsInvariant 𝒪
              (fun _ : {j // j ∉ J} => (𝒪).valuation b) (vfFiber B t)) ∧
          (∀ (J : Set (Fin k)) (y : Pts[k, r]), y ∈ D.piece i →
            (∀ j, (𝒪).valuation (y.1 j) < (𝒪).valuation b ↔ j ∈ J) →
            ∃ z ∈ boundedPreparation_unliftedPiece
                (S := S) b J (D.piece i),
              (∀ j : {j // j ∉ J}, (p y).1 j = z.1 j) ∧
              (∀ l : Fin r, (p y).2 (Fin.castAdd k l).castSucc = z.2 (Sum.inl l)) ∧
              ∀ j : {j // j ∈ J},
                rv 𝒪 ((p y).1 j) = z.2 (Sum.inr j) ∧ z.2 (Sum.inr j) = rv 𝒪 b) ∧
          Set.BijOn (fun a : K => a + b) {a | (𝒪).valuation a < (𝒪).valuation b}
            {a | rv 𝒪 a = rv 𝒪 b} ∧
          ∀ a, HasOrderDerivativeAt (fun x : K => x + b) a 1) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS
  refine ⟨?_, fun D => IntegrationTCVF.Section4.remark_4_9_partition M.d.orderedTerms D⟩
  intro k r A hA
  obtain ⟨hdef, hproper⟩ :=
    (IntegrationTCVF.Section4.isProperInvariantOver_iff
      M.covarianceInputs (M.baseVFPoints hS)).mp hA
  exact IntegrationTCVF.Section4.ProperPreparationPartition.nonempty_of_baseVFPoints
    M.d.orderedTerms (M.baseVFPoints hS) hproper hdef

/-- Remark 4.9, the case of one piece. Replacing origin discs yields doubly bounded invariant
pieces indexed by the moved coordinates. Each moved disc lifts by a translation of derivative
one. -/
theorem remark_4_9 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      ∀ {n r : ℕ} {A : Set Pts[n, r]},
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
      ∀ {b : K}, b ∈ S.carrier .vf → b ≠ 0 → IsProperInvariantOver S A →
      (∀ t, IsInvariant 𝒪 (fun _ : Fin n => (𝒪).valuation b) (vfFiber A t)) →
      (∀ J : Set (Fin n),
        let B := IntegrationTCVF.Section4.boundedPreparation_unliftedPiece (S := S) b J A
        MixedPred (J := L) S (fun v t => (v, t) ∈ B) ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' B) ∧ IsDoublyBoundedRV 𝒪 (Prod.snd '' B) ∧
          ∀ t, IsInvariant 𝒪 (fun _ : {i // i ∉ J} => (𝒪).valuation b) (vfFiber B t)) ∧
      (∀ (J : Set (Fin n)) (y : Pts[n, r]), y ∈ A →
        (∀ i, (𝒪).valuation (y.1 i) < (𝒪).valuation b ↔ i ∈ J) →
        let p := IntegrationTCVF.Section4.boundedPreparation 𝒪 b y
        ∃ z ∈ IntegrationTCVF.Section4.boundedPreparation_unliftedPiece (S := S) b J A,
          (∀ i : {i // i ∉ J}, p.1 i = z.1 i) ∧
          (∀ j : Fin r, p.2 (Fin.castAdd n j) = z.2 (Sum.inl j)) ∧
          ∀ i : {i // i ∈ J}, rv 𝒪 (p.1 i) = z.2 (Sum.inr i) ∧ z.2 (Sum.inr i) = rv 𝒪 b) ∧
      BijOn (fun a : K => a + b) {a | (𝒪).valuation a < (𝒪).valuation b}
        {a | rv 𝒪 a = rv 𝒪 b} ∧ ∀ a, HasOrderDerivativeAt (fun x : K => x + b) a 1 := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S hS n r A hAdef b hbS hb hA hinv
  have hA := ((IntegrationTCVF.Section4.isProperInvariantOver_iff M.covarianceInputs
    (M.baseVFPoints hS)).mp hA).2
  refine ⟨fun J => ?_, fun J y hy hJ =>
    IntegrationTCVF.Section4.boundedPreparation_unliftedPiece_lift (S := S) hy hJ, ?_, ?_⟩
  · obtain ⟨hVF, hRV⟩ :=
      IntegrationTCVF.Section4.boundedPreparation_unliftedPiece_doublyBounded (S := S) hb J hA
    exact ⟨bounded_piece_definable M hbS hAdef J, hVF, hRV,
      IntegrationTCVF.Section4.boundedPreparation_unliftedPiece_invariant (S := S) hb J hinv⟩
  · refine ⟨?_, fun _ _ _ _ h => add_right_cancel h, ?_⟩
    · intro a ha
      exact (rv_eq_rv_iff_valuation 𝒪 hb).mpr (by simpa using ha)
    · intro a ha
      exact ⟨a - b, (rv_eq_rv_iff_valuation 𝒪 hb).mp ha, sub_add_cancel _ _⟩
  · intro a
    rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
    intro ε hε
    refine ⟨1, one_pos, fun h hh _ => ?_⟩
    have he : (a + h + b - (a + b)) / h = 1 := by
      rw [show a + h + b - (a + b) = h by ring, div_self hh]
    change |(a + h + b - (a + b)) / h - 1| < ε
    simpa only [he, sub_self, abs_zero] using hε

section CentripetalBranches

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pts[" n ", " r "]" => (Fin n → K) × (Fin r → RV0 O)

/-- Both unlifted centripetal branches are definable by projecting the tagged lift image. -/
private theorem centripetal_branches_definable {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n r : ℕ}
    {A : Set Pts[n + 1, r]} {η : Centripetal O n r}
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A))
    (hη : η.Valid .proper A) (hd : CentripetalDefinable S η) :
    MixedPred (J := L) S (fun v t => Sum.inl (v, t) ∈ η.transform '' A) ∧
      MixedPred (J := L) S (fun v t => Sum.inr (v, t) ∈ η.transform '' A) := by
  classical
  have hg : MixedPred (J := L) S (GraphOn A η.lift) :=
    (hA.comap Sum.inl Sum.inl).and
      (IntegrationTCVF.Section4.Centripetal.mixedPred_lift_graph hF hη hd)
  have himg := IntegrationTCVF.Section4.mixedPred_image hg
  have htag (y : Pts[n + 1, r]) :
      (η.lift y).2 (Fin.last r) = 1 ↔ ¬ η.Collapsed y := by
    by_cases hc : η.Collapsed y
    · simpa [Centripetal.lift, hc] using
        IntegrationTCVF.Section4.rv_two_ne_rv_one O
    · simp [Centripetal.lift, hc]
  constructor
  · have h := (himg.comap (I' := Fin (n + 1) ⊕ Empty) Sum.inl
        (Fin.lastCases (Sum.inr ()) fun i => Sum.inl i)).and
      (IntegrationTCVF.Section4.mixedPred_rv_eq_param (Sum.inr ()) 1 one_mem_base)
    refine h.exists_mixed.congr fun v t => ?_
    change (∃ a : Empty → K, ∃ b : Unit → RV0 O,
      (v, fun j => Sum.elim t b (Fin.lastCases (.inr ()) (fun i => .inl i) j)) ∈
        η.lift '' A ∧ b () = 1) ↔ _
    have eq (b : Unit → RV0 O) : (fun j => Sum.elim t b
        (Fin.lastCases (.inr ()) (fun i => .inl i) j)) = Fin.snoc t (b ()) :=
      funext (Fin.lastCases (by simp) (fun _ => by simp))
    constructor
    · rintro ⟨_, b, ⟨y, hy, ey⟩, hb⟩
      rw [eq, hb, ← map_one (rv O)] at ey
      exact ⟨y, hy, IntegrationTCVF.Section4.Centripetal.transform_eq_inl_iff.mpr
        ⟨(htag y).mp (by rw [ey]; simp), ey⟩⟩
    · rintro ⟨y, hy, ey⟩
      refine ⟨Empty.elim, fun _ => 1, ⟨y, hy, ?_⟩, rfl⟩
      rw [eq, ← map_one (rv O)]
      exact (IntegrationTCVF.Section4.Centripetal.transform_eq_inl_iff.mp ey).2
  · let I := Fin n ⊕ Fin (n + 1)
    let R := Fin (r + 1) ⊕ (Fin (r + 1) ⊕ Unit)
    let j (i : Fin (r + 1)) : R := .inr (.inl i)
    let c : R := .inr (.inr ())
    have he := (MixedPred.iInter fun i : Fin n =>
      MixedPred.eq_vf (S := S) (R := R) (Sum.inl i : I) (Sum.inr (η.coord.succAbove i)))
    have ht := (MixedPred.iInter fun i : Fin r =>
      MixedPred.eq_rv (S := S) (I := I) (Sum.inl i.castSucc : R) (j i.castSucc))
    have hc := IntegrationTCVF.Section4.mixedPred_rv_eq_param (I := I) c η.center hd.center
    have hmul := IntegrationTCVF.Section4.mixedPred_of_isRVSet (I := I)
      (isRVSet_mul (S := S) c (j η.lead.castSucc) (Sum.inl (Fin.last r))) (id : R → R)
    have htagged := (IntegrationTCVF.Section4.mixedPred_rv_eq_param
      (S := S) (I := I) (j (Fin.last r)) 1 one_mem_base).not
    have h := ((himg.comap (I' := I) Sum.inr j).and
      (htagged.and (he.and (ht.and (hc.and hmul))))).exists_mixed
    refine h.congr fun v t => ?_
    have hrem (y : Pts[n + 1, r]) :
        η.coord.removeNth (η.lift y).1 = η.coord.removeNth y.1 := by
      funext i
      simp [Centripetal.lift, Fin.removeNth]
    change (∃ w : Fin (n + 1) → K, ∃ s : Fin (r + 1) ⊕ Unit → RV0 O,
      (w, s ∘ Sum.inl) ∈ η.lift '' A ∧ s (.inl (Fin.last r)) ≠ 1 ∧
      (∀ i, v i = w (η.coord.succAbove i)) ∧
      (∀ i : Fin r, t i.castSucc = s (.inl i.castSucc)) ∧ s (.inr ()) = η.center ∧
      t (Fin.last r) = s (.inr ()) * s (.inl η.lead.castSucc)) ↔ _
    constructor
    · rintro ⟨w, s, ⟨y, hy, ey⟩, hne, hv, ht, hb, hm⟩
      have hfield : (η.lift y).1 = w := congrArg Prod.fst ey
      have htags (i : Fin (r + 1)) : s (.inl i) = (η.lift y).2 i :=
        (congrFun (congrArg Prod.snd ey) i).symm
      rw [← hfield] at hv
      simp only [htags] at hne ht hm
      have hc : η.Collapsed y := not_not.mp (fun h => hne ((htag y).mpr h))
      have hcoords : η.coord.removeNth y.1 = v :=
        (hrem y).symm.trans (funext fun i => (hv i).symm)
      have hrv : Fin.snoc y.2 (η.center * rv O (y.1 η.coord)) = t := by
        apply funext
        refine Fin.lastCases ?_ (fun i => ?_)
        · simpa only [Fin.snoc_last, hb, Centripetal.lift, Fin.snoc_castSucc,
            hη.regular y hy] using hm.symm
        · simpa only [Centripetal.lift, Fin.snoc_castSucc] using (ht i).symm
      exact ⟨y, hy, by simp only [Centripetal.transform, ite_eq_left hc, hcoords, hrv]⟩
    · rintro ⟨y, hy, ey⟩
      have hc : η.Collapsed y := by
        by_contra hn
        by_cases hl : η.InLocus y <;> simp [Centripetal.transform, hn, hl] at ey
      simp only [Centripetal.transform, ite_eq_left hc, Sum.inr.injEq] at ey
      refine ⟨(η.lift y).1, Sum.elim (η.lift y).2 (fun _ => η.center), ⟨y, hy, rfl⟩,
        fun he => (htag y).mp he hc, ?_, ?_, rfl, ?_⟩
      · intro i
        exact congrFun ((congrArg Prod.fst ey).symm.trans (hrem y).symm) i
      · intro i
        simpa only [Sum.elim_inl, Centripetal.lift, Fin.snoc_castSucc] using
          (congrFun (congrArg Prod.snd ey) i.castSucc).symm
      · simpa only [Sum.elim_inl, Sum.elim_inr, Centripetal.lift, Fin.snoc_castSucc,
          Fin.snoc_last, hη.regular y hy] using
          (congrFun (congrArg Prod.snd ey) (Fin.last r)).symm

end CentripetalBranches

/-- Remark 4.10. A proper centripetal image has doubly bounded proper invariant branches.
This also gives the collapsed disc, the annulus and new tag that replace it under a larger
aperture, and the criterion for the image to stay equal. -/
theorem remark_4_10 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      ∀ {n r : ℕ} {A : Set Pts[n + 1, r]} (η : Centripetal 𝒪 n r),
        MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
        η.Valid .proper A → CentripetalDefinable S η →
      (∃ ε : (𝒪).ValueGroup, ε ≠ 0 ∧ ∀ u ∈ η.locus,
        ε ≤ η.radiusOther u ∧ ε ≤ η.radiusFocus u ∧
          ε ≤ unsignedValue 𝒪 (u.1 η.coord) * η.aperture) ∧
      (let B := {z | Sum.inl z ∈ η.transform '' A}
       IsProperInvariantOver S B ∧ IsDoublyBoundedVF 𝒪 (Prod.fst '' B)) ∧
      (let B := {z | Sum.inr z ∈ η.transform '' A}
       IsProperInvariantOver S B ∧ IsDoublyBoundedVF 𝒪 (Prod.fst '' B)) ∧
      (∀ y ∈ A, η.InLocus y → ¬ η.Collapsed y →
        η.collapseRadius y ≤ (𝒪).valuation (y.1 η.coord - η.focus y) ∧
          (𝒪).valuation (y.1 η.coord - η.focus y) < (𝒪).valuation (y.1 η.coord)) ∧
      (∀ y ∈ A, η.Collapsed y →
        {a : K | let w := (Function.update y.1 η.coord a, y.2)
                 w ∈ A ∧ η.transform w = η.transform y} =
          {a : K | (𝒪).valuation (a - η.focus y) < η.collapseRadius y}) ∧
      ∀ {γ' : (𝒪).ValueGroup} {t' : RV0 𝒪} {c' : K},
        let η' := η.withAperture γ' t' c'
        η'.Valid .proper A → CentripetalDefinable S η' → γ' < η.aperture →
        (let old := fun y : Pts[n + 1, r] =>
           Sum.inr (η.coord.removeNth y.1, Fin.snoc y.2 (η.center * rv 𝒪 (y.1 η.coord)))
         let replacement := fun y : Pts[n + 1, r] =>
           insert (Sum.inr (η.coord.removeNth y.1, Fin.snoc y.2 (t' * rv 𝒪 (y.1 η.coord))))
             ((fun d : K => Sum.inl (Function.update y.1 η.coord d, y.2)) ''
               {d | (𝒪).valuation d < η.collapseRadius y ∧ η'.collapseRadius y ≤ (𝒪).valuation d})
         η.transform '' A \ η'.transform '' A = old '' {y ∈ A | η.Collapsed y} ∧
           (∀ y ∈ A, η.Collapsed y →
             η'.transform '' {w ∈ A | η.transform w = η.transform y} = replacement y) ∧
           η'.transform '' A \ η.transform '' A = ⋃ y ∈ {y ∈ A | η.Collapsed y}, replacement y ∧
           (η'.transform '' A = η.transform '' A ↔ ∀ y ∈ A, ¬ η.Collapsed y)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S hS n r A η hA hη hd
  have I := M.covarianceInputs
  have pts : BaseVFPoints S := M.baseVFPoints hS
  obtain ⟨hLeft, hRight⟩ := centripetal_branches_definable M.d.orderedTerms hA hη hd
  obtain ⟨hLi, hLb⟩ := IntegrationTCVF.Section4.Centripetal.isProperInvariant_transform_inl
    I hη hd
  obtain ⟨hRi, hRb⟩ := IntegrationTCVF.Section4.Centripetal.isProperInvariant_transform_inr
    I hη hd
  obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hη.kind_spec.2.2.2
  have hfield : ∀ y ∈ A, δ ≤ (𝒪).valuation (y.1 η.coord) :=
    fun y hy => (hbound _ ⟨y, hy, rfl⟩ η.coord).1
  have hnz : ∀ y ∈ A, y.1 η.coord ≠ 0 := fun y hy =>
    (map_ne_zero _).mp ((zero_lt_iff.mpr hδ).trans_le (hfield y hy)).ne'
  refine ⟨?_,
    ⟨(IntegrationTCVF.Section4.isProperInvariantOver_iff I pts).mpr ⟨hLeft, hLi⟩, hLb⟩,
    ⟨(IntegrationTCVF.Section4.isProperInvariantOver_iff I pts).mpr ⟨hRight, hRi⟩, hRb⟩, ?_,
    fun y hy hc => IntegrationTCVF.Section4.Centripetal.collapsed_fiber_eq_openDisc
      (S := S) hη hy hc, ?_⟩
  · obtain ⟨ε, hε, hrad⟩ := IntegrationTCVF.Section4.Centripetal.exists_radius_bound I hη hd
    refine ⟨min ε (δ * η.aperture),
      (lt_min (zero_lt_iff.mpr hε) (zero_lt_iff.mpr (mul_ne_zero hδ hη.kind_spec.1))).ne',
      fun u hu => ⟨(min_le_left _ _).trans (hrad u hu).1,
        (min_le_left _ _).trans (hrad u hu).2, ?_⟩⟩
    obtain ⟨y, hy, rfl⟩ := hη.locus_subset hu
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa [polydiscRVMap, unsignedValue_rv] using hfield y hy) zero_le)
  · intro y hy hl hc
    refine ⟨le_of_not_gt fun h => hc ⟨hl, ?_⟩, ?_⟩
    · exact (IntegrationTCVF.Section4.sameClass_iff
        (mul_ne_zero (map_ne_zero _ |>.mpr (hnz y hy)) hη.kind_spec.1)).mpr h
    · rw [← neg_sub, Valuation.map_neg]
      exact (rv_eq_rv_iff_valuation 𝒪 (hnz y hy)).mp (hη.focus_rv y hy hl)
  · intro γ' t' c'
    dsimp only
    intro hη' _ hlt
    refine ⟨IntegrationTCVF.Section4.Centripetal.transform_image_diff_withAperture
      (S := S) hη hη' hlt, ?_,
      IntegrationTCVF.Section4.Centripetal.transform_withAperture_image_diff (S := S) hη hη' hlt,
      IntegrationTCVF.Section4.Centripetal.transform_image_eq_iff hη hη' hlt hnz⟩
    intro y hy hc
    exact IntegrationTCVF.Section4.Centripetal.transform_withAperture_collapsed_fiber_image
      (S := S) hη hη' hlt hy hc


/-- Lemma 4.11. A definable map into RV becomes constant on the RV-polydiscs of its
prepared domain, which is an RV-pullback. The steps of the preparation are definable over the
base. -/
theorem lemma_4_11 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {n : ℕ} {I J : Type} [Finite I] [Finite J]
        (A : Set ((Fin n → K) × (I → RV0 𝒪)))
        (f : (Fin n → K) × (I → RV0 𝒪) → J → RV0 𝒪),
      PointTestsDefinable M₀ S {q | q.1 ∈ A ∧ q.2 = f q.1} →
      ∃ (τ : Type) (_ : Finite τ) (R : (Fin n → K) × (I → RV0 𝒪) → (Fin n → K) × (τ → RV0 𝒪)),
        SpecialChain 𝒪 (Fin n) A R ∧
        (∃ len, DefinableSpecialChainOfLength 𝒪 M.d.convex 𝒫 S n len A R) ∧
        PointMapDefinable M₀ S R ∧ Function.Injective R ∧
        (∀ p ∈ A, ∀ y, preparationLabel y = preparationLabel (R p) → ∃ q ∈ A, R q = y) ∧
        ∀ p ∈ A, ∀ q ∈ A, preparationLabel (R p) = preparationLabel (R q) → f p = f q := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S hS hSmall n I J _ _ A f hG
  have dim := M.vfDimensionInputs lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  obtain ⟨tags, finiteTags, R, hchain, hsteps, _, hdef, hinj, hwhole, hconst⟩ :=
    IntegrationTCVF.Section4.lemma_4_11 Pin dim (M.muVFInputs lit dim).reg A f hG
  exact ⟨tags, finiteTags, R, hchain, hsteps, hdef, hinj, hwhole, hconst⟩

/-- Remark 4.12. A descending pseudo special covariant preparation of the RV-hull
makes a definable set an RV-pullback and makes its definable labels constant on the resulting
polydiscs. The lift has Jacobian one generically on the hull. -/
theorem remark_4_12 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {n r : ℕ} {R : Type} [Finite R]
        (A : Set Pts[n + 1, r]) (label : Pts[n + 1, r] → R → RV0 𝒪),
      PointTestsDefinable M₀ S {q | q.1 ∈ A ∧ q.2 = label q.1} →
      ∃ (s len : ℕ) (T : Pts[n + 1, r] → Pts[n + 1, s])
          (J : Pts[n + 1, s] → Finset (Fin (n + 1))),
        IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) len (rvHull 𝒪 A)
            (fun _ => Finset.univ) T J ∧
          IsUnimodularOn S (rvHull 𝒪 A) T ∧ rvHull 𝒪 (T '' A) = T '' A ∧
          ∀ x ∈ A, ∀ y ∈ A, preparationLabel (T x) = preparationLabel (T y) →
            label x = label y := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall n r R _ A label hG
  have dim := M.vfDimensionInputs lit hS hSmall
  exact IntegrationTCVF.Section4.remark_4_12_pseudo M.d.orderedTerms
    (M.preparationInputs hS hSmall) dim (vfRegularity dim M.d.orderedTerms (M.smooth lit))
    A label hG

/-- Remark 4.12 in field arity zero. The identity is a special covariant bijection on the
RV-hull. The set is already an RV-pullback, and the labels are constant on its singleton
RV-polydiscs. -/
theorem remark_4_12_zero :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀} {r : ℕ} {R : Type} [Finite R]
      (A : Set Pts[0, r]) (label : Pts[0, r] → R → RV0 𝒪),
      PointTestsDefinable M₀ S {q | q.1 ∈ A ∧ q.2 = label q.1} →
      let T : Pts[0, r] → Pts[0, r] := _root_.id
      IsPaperSpecialCovariantZero (S := S) (rvHull 𝒪 A) T ∧
      rvHull 𝒪 (T '' A) = T '' A ∧
      ∀ x ∈ A, ∀ y ∈ A, preparationLabel (T x) = preparationLabel (T y) →
        label x = label y := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S r R _ A label _
  dsimp only
  rw [image_id]
  have hlabel : Function.Injective (preparationLabel (O := 𝒪) (F := Fin 0) (R := Fin r)) := by
    intro x y h
    have ht := congrArg Prod.snd h
    exact Prod.ext (Subsingleton.elim x.1 y.1) ht
  refine ⟨fun _ _ => rfl, le_antisymm ?_ (subset_rvHull 𝒪 A), ?_⟩
  · rintro x ⟨y, hy, h⟩
    exact (hlabel h) ▸ hy
  · intro x _ y _ h
    exact congrArg label (hlabel h)

/-- Remark 4.12 in one field coordinate. A finite definable proper invariant cover
of an RV-pullback has a common proper special covariant preparation. On the centripetal loci
the collapse radius and resulting RV point come from the same base element. Every prepared
piece is a doubly bounded RV-pullback. -/
theorem remark_4_12_unary :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {r : ℕ} {ι : Type*} [Finite ι] {H : Set Pts[1, r]}, rvHull 𝒪 H = H →
      ∀ (A : ι → Set Pts[1, r]), (∀ i, MixedPred (J := L) S (fun v t => (v, t) ∈ A i)) →
        (∀ i, IsProperInvariant 𝒪 (A i)) → (⋃ i, A i = H) →
      ∃ (b : K) (_ : b ∈ S.carrier .vf) (_ : b ≠ 0) (s : ℕ) (f : Pts[1, r] → Pts[1, s]),
        (𝒪).valuation b ≠ 0 ∧ rv 𝒪 b ∈ S.carrier .rv ∧
        IsPaperProperSpecialCovariant S
          (fun T B => ∀ y ∈ B, T.InLocus y → T.collapseRadius y = (𝒪).valuation b ∧
            T.center * rv 𝒪 (y.1 T.coord) = rv 𝒪 b) H f ∧
        ∀ i, rvHull 𝒪 (f '' A i) = f '' A i ∧
          IsDoublyBoundedVF 𝒪 (Prod.fst '' (f '' A i)) ∧
          IsDoublyBoundedRV 𝒪 (Prod.snd '' (f '' A i)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall r ι _ H hH A hA hAi hcov
  exact IntegrationTCVF.Section4.remark_4_12_unary_proper M.covarianceInputs
    (M.preparationInputs hS hSmall) (M.baseVFPoints hS) hH A hA hAi hcov

/-- Proposition 4.13 in positive field arity. A finite definable cover of an RV-pullback
into proper invariant sets admits a common proper special covariant bijection with continuous
foci and continuous field fibers. Its restrictions are proper special covariant bijections onto
doubly bounded RV-pullbacks. -/
theorem proposition_4_13 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {n r : ℕ} {ι : Type*} [Finite ι] {H : Set Pts[n + 1, r]}, rvHull 𝒪 H = H →
      ∀ (A : ι → Set Pts[n + 1, r]), (∀ i, MixedPred (J := L) S (fun v t => (v, t) ∈ A i)) →
        (∀ i, IntegrationTCVF.Section4.IsProperInvariant 𝒪 (A i)) → (⋃ i, A i = H) →
      ∃ (r' : ℕ) (f : Pts[n + 1, r] → Pts[n + 1, r']),
        IsPaperProperSpecialCovariant S
          (fun {_} T B => IntegrationTCVF.Section4.Centripetal.FocusContinuousOn T B) H f ∧
        (∀ s t, ContinuousOn (IntegrationTCVF.Section4.fiberMap f s)
          (IntegrationTCVF.Section4.fiberDom H f s t)) ∧
        (∀ i, IsPaperProperSpecialCovariant S
          (fun {_} T B => IntegrationTCVF.Section4.Centripetal.FocusContinuousOn T B) (A i) f) ∧
        ∀ i, rvHull 𝒪 (f '' A i) = f '' A i ∧
          IsDoublyBoundedVF 𝒪 (Prod.fst '' (f '' A i)) ∧
          IsDoublyBoundedRV 𝒪 (Prod.snd '' (f '' A i)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall n r ι _ H hH A hA hAi hcover
  exact IntegrationTCVF.Section4.proposition_4_13_paper M.covarianceInputs
    (M.preparationInputs hS hSmall) (M.baseVFPoints hS) hH A hA hAi hcover

/-- Proposition 4.13 in field arity zero. The identity is special covariant on the domain and
each proper invariant piece. Its field fibers are continuous and the pieces are doubly bounded
RV-pullbacks. -/
theorem proposition_4_13_zero :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀} {r : ℕ} {ι : Type*} {H : Set Pts[0, r]}
      (A : ι → Set Pts[0, r]), (∀ i, IntegrationTCVF.Section4.IsProperInvariant 𝒪 (A i)) →
      let f : Pts[0, r] → Pts[0, r] := _root_.id
      IsPaperSpecialCovariantZero (S := S) H f ∧
      (∀ s t, ContinuousOn (IntegrationTCVF.Section4.fiberMap f s)
        (IntegrationTCVF.Section4.fiberDom H f s t)) ∧
      (∀ i, IsPaperSpecialCovariantZero (S := S) (A i) f) ∧
      ∀ i, rvHull 𝒪 (f '' A i) = f '' A i ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' (f '' A i)) ∧
        IsDoublyBoundedRV 𝒪 (Prod.snd '' (f '' A i)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S r ι H A hAi
  exact IntegrationTCVF.Section4.proposition_4_13_paper_zero A hAi

/-- Question 4.15 asks whether the differentiable analogue of Lemma 2.38 holds. This definition
states the open question. The proposed application is differentiable preparation in Proposition
4.13. -/
@[expose]
def question_4_15 : Prop :=
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  let differentiableOn := fun {d : ℕ} (f : (Fin d → K) → K) (A : Set (Fin d → K)) =>
    ∀ x ∈ A, ∃ D : Fin d → K, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ A, (∀ i, |y i - x i| < δ) →
      |f y - f x - ∑ i, D i * (y i - x i)| ≤ ε * ∑ i, |y i - x i|
  ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n : ℕ} {A : Set (Fin (n + 1) → K)} (f : (Fin (n + 1) → K) → K),
      MixedPred (J := L) S (I := Fin (n + 1) ⊕ Unit) (R := Empty)
        (fun v _ => v ∘ Sum.inl ∈ A ∧ f (v ∘ Sum.inl) = v (Sum.inr ())) →
      (∀ a, IsOpen {z : Fin n → K | Fin.cons a z ∈ A}) →
      (∀ a, differentiableOn (fun z : Fin n → K => f (Fin.cons a z)) {z | Fin.cons a z ∈ A}) →
      ∃ B : Set K, B.Finite ∧ B ⊆ {a | ∃ z : Fin n → K, Fin.cons a z ∈ A} ∧
        differentiableOn f {x | x ∈ A ∧ x 0 ∉ B}

/-- Definition 4.16 on unmeasured classes. Lifting the finite graded sum agrees with the sum
of the homogeneous lifts, including the filtered presentation in each bound on the degree. -/
theorem definition_4_16_unmeasured_classes (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀},
      ∀ (hS : IsStandingBase S) (hSmall : IsSmallBase M.toSection2Standing S),
      let liftIso : LiftsRVIsomorphisms M₀ S := M.liftsRVIsomorphisms lit hS hSmall
      (∀ U : List (GradedObject M₀ S),
        IntegrationTCVF.Section4.unmeasuredLiftClassHom liftIso
          (U.map fun W => (IntegrationTCVF.Section3.rvScissors M₀ S).cls W.2).sum =
        IntegrationTCVF.Section4.liftGradedClass U) ∧
      ∀ {k : ℕ} (U : (i : Fin (k + 1)) → RVObject M₀ S i),
        fieldClass M₀ S ⟨k, IntegrationTCVF.Section4.liftGradedLE U⟩ =
          liftClassHom liftIso (∑ i : Fin (k + 1), objectClass M₀ S ⟨(i : ℕ), U i⟩) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall
  dsimp only
  have liftIso : LiftsRVIsomorphisms M₀ S := M.liftsRVIsomorphisms lit hS hSmall
  exact ⟨IntegrationTCVF.Section4.unmeasuredLiftClassHom_class liftIso,
    fun {_} => IntegrationTCVF.Section4.liftGradedLE_class liftIso⟩

open scoped DirectSum in
/-- Definition 4.16 on measured classes. The direct-sum lift maps the class of a finite
family of homogeneous objects to the sum of the classes of their lifts, for both volume forms. -/
theorem definition_4_16_measured_classes (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      let R := muRV M₀ S
      let V := muVFLevels 𝒪 L 𝒫 S
      let RG := muGammaRV M₀ S
      let VG := muGammaVFLevels 𝒪 L 𝒫 S
      ∃ (lift : (⨁ k, R.LevelPlus k) →+ (⨁ k, V.LevelPlus k))
        (liftG : (⨁ k, RG.LevelPlus k) →+ (⨁ k, VG.LevelPlus k)),
        (∀ l : List (Σ k, R.Obj k),
          lift (l.map fun U => DirectSum.of _ U.1 (R.lpcls U.2)).sum =
            ((IntegrationTCVF.Section4.muLiftGraded l).map fun A =>
              DirectSum.of _ A.1 (V.lpcls A.2)).sum) ∧
        (∀ l : List (Σ k, RG.Obj k),
          liftG (l.map fun U => DirectSum.of _ U.1 (RG.lpcls U.2)).sum =
            ((IntegrationTCVF.Section4.muGammaLiftGraded l).map fun A =>
              DirectSum.of _ A.1 (VG.lpcls A.2)).sum) ∧
        Function.Surjective lift ∧ Function.Surjective liftG := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall
  have dim := M.vfDimensionInputs lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  have Lin := M.liftInputs lit hS hSmall
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  have Gin := M.gammaLiftInputs lit hS hSmall
  exact IntegrationTCVF.Section4.measuredLift_graded (M.muVFInputs lit dim)
    Pin Lin laws smooth τ separate rdi M.d.orderedTerms Gin

/-- The note after Definition 4.16. The lift of a doubly bounded RV object with nonzero carrier
coordinates is proper invariant and doubly bounded. -/
theorem definition_4_16_bounded (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} (U : RVObject M₀ S k),
        RVObject.IsDoublyBounded U → (∀ t ∈ U.carrier, ∀ j, t j ≠ 0) →
      IsProperInvariantOver S (fromSorted (liftFieldObject U).carrier) ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' fromSorted (liftFieldObject U).carrier) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k U hU hnz
  have Lin := M.liftInputs lit hS hSmall
  obtain ⟨hInv, hDb⟩ := IntegrationTCVF.Section4.RVObject.isProperInvariant_lift_of_nonzero
    M.covarianceInputs (IntegrationTCVF.Section4.LiftInputs.rvCountableSaturation Lin) U hU hnz
  exact ⟨(IntegrationTCVF.Section4.isProperInvariantOver_iff M.covarianceInputs
    (M.baseVFPoints hS)).mpr ⟨IntegrationTCVF.Section4.mixedPred_of_sorted
      IntegrationTCVF.Section4.mem_fromSorted_iff (liftFieldObject U).definable, hInv⟩, hDb⟩

/-- The note after Definition 4.16. A doubly bounded RV object admits an isomorphic
representative whose carrier coordinates are nonzero. -/
theorem definition_4_16_nonzero_representative
    (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} (U : RVObject M₀ S k), RVObject.IsDoublyBounded U →
      ∃ V : RVObject M₀ S k, RVObject.IsDoublyBounded V ∧
        U.Isomorphic M₀ S V ∧ ∀ t ∈ V.carrier, ∀ j, t j ≠ 0 := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k U hU
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have sat : RVCountableSaturation S := M.rvCountableSaturation hS hSmall
  obtain ⟨V, e, hV, hc, he, _, _, _⟩ := IntegrationTCVF.Section4.exists_diamond_recoding
    M.d.orderedTerms laws sat (RVObject.withUnitForm U) hU
  refine ⟨V.toRVObject, hV, ⟨e, he⟩, fun t ht j hz => ?_⟩
  obtain ⟨d, hd, hbound⟩ := (isDoublyBoundedRV_iff _).mp hc
  have h := (hbound t ht j).1
  rw [hz, map_zero] at h
  exact hd (le_antisymm h zero_le)

/-- Remark 4.17. For a nonzero form on a proper invariant set, the invariant field fiber
domains with definable radii already force the form image to be doubly bounded. -/
theorem remark_4_17_form_bound :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m : ℕ} {A : Set Pts[n, m]} {ω : Pts[n, m] → RV0 𝒪},
      MixedPred (J := L) S (I := Fin n) (R := Fin m ⊕ Fin 1)
        (fun v t => (v, t ∘ Sum.inl) ∈ A ∧ t (Sum.inr 0) = ω (v, t ∘ Sum.inl)) →
      IsProperInvariantOver S A → (∀ x ∈ A, ω x ≠ 0) →
      ∀ α : (Fin (m + 1) → RV0 𝒪) → (𝒪).ValueGroup,
        isRVSet M₀ S {w : Fin (m + 1 + 1) → RV0 𝒪 |
          Fin.init w ∈ fiberIndex A (formValue ω) ∧
            unsignedValue 𝒪 (w (Fin.last (m + 1))) = α (Fin.init w)} →
        (∀ u ∈ fiberIndex A (formValue ω), α u ≠ 0 ∧
          IsInvariant 𝒪 (fun _ => α u)
            (fiberDom A (formValue ω) (leftPart u) (rightPart u))) →
      IsDoublyBoundedRV 𝒪 (Prod.snd '' (formValue ω '' A)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  intro S hS n m A ω hω hAi hnz α hα hr
  have I := M.covarianceInputs
  have hAi := ((IntegrationTCVF.Section4.isProperInvariantOver_iff
    I (M.baseVFPoints hS)).mp hAi).2
  have hG : MixedPred (J := L) S (GraphOn A (formValue ω)) :=
    IntegrationTCVF.Section4.mixedPred_graph_formValue hω
  obtain ⟨g, he, hg⟩ := totalize_graph M.d.orderedTerms hG
  have hAt := IntegrationTCVF.Section4.MixedPred.toTop
    (IntegrationTCVF.Section4.mixedPred_graph_domain hG)
  have hd s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).1
  have hidx : fiberIndex A g = fiberIndex A (formValue ω) := by
    ext u
    simp only [fiberIndex, hd]
  have hα' : ValueGraphDefinable (L := L) 𝒪 𝒫 (fiberIndex A (formValue ω)) α :=
    SortedDefinableOver.mono hα fun _ => subset_univ _
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨δ, hδ, hδA⟩ := hAi.radius
  rw [← he.image_eq]
  refine IntegrationTCVF.Section4.doublyBounded_ran_of_isClosed I hAt
    (IntegrationTCVF.Section4.MixedPred.toTop hg) hAi.bounded hAi.doublyBounded
    (fun t => IntegrationTCVF.Section4.IsInvariant.isClosed
      M.d.convex hc0 hc hδ (hδA t)) (fun x hx _ => ?_) (hidx.symm ▸ hα') (fun u hu => ?_)
  · rw [he hx]
    exact hnz x hx
  · obtain ⟨h0, hi⟩ := hr u (hidx ▸ hu)
    exact ⟨h0, (hd _ _).symm ▸ hi⟩

/-- Remark 4.17. The image of a proper covariant form is doubly bounded, and adjoining the
form as an RV-coordinate preserves proper invariance. The graph bijection and its inverse
are proper covariant. -/
theorem remark_4_17 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m : ℕ} {A : Set Pts[n, m]} {ω : Pts[n, m] → RV0 𝒪},
      MixedPred (J := L) S (I := Fin n) (R := Fin m ⊕ Fin 1)
        (fun v t => (v, t ∘ Sum.inl) ∈ A ∧ t (Sum.inr 0) = ω (v, t ∘ Sum.inl)) →
      IsProperInvariantPairOver S A ω →
      let B := formGraph ω '' A
      IsDoublyBoundedRV 𝒪 (Prod.snd '' (formValue ω '' A)) ∧
        IsProperInvariantPairOver S B (fun y => y.2 (Fin.last m)) ∧
        BijOn (formGraph ω) A B ∧ (∀ x ∈ A, dropLast (formGraph ω x) = x) ∧
        MixedPred (J := L) S (GraphOn A (formGraph ω)) ∧
        MixedPred (J := L) S (GraphOn B dropLast) ∧
        IsProperCovariantOver S A (formGraph ω) ∧ IsProperCovariantOver S B dropLast := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS n m A ω hω h
  dsimp only
  have I := M.covarianceInputs
  have hG : MixedPred (J := L) S (GraphOn A (formValue ω)) :=
    IntegrationTCVF.Section4.mixedPred_graph_formValue hω
  obtain ⟨g, he, hg⟩ := totalize_graph M.d.orderedTerms hG
  let ω' (x : Pts[n, m]) := (g x).2 0
  have heω : EqOn ω' ω A := fun x hx => congrFun (congrArg Prod.snd (he hx)) 0
  have hG' : MixedPred (J := L) S (I := Fin n) (R := Fin m ⊕ Fin 1)
      (fun v t => t (Sum.inr 0) = ω' (v, t ∘ Sum.inl)) := by
    refine (hg.comap (Sum.elim id Fin.elim0) id).congr fun v t => ?_
    exact ⟨fun h => (congrFun (congrArg Prod.snd h) 0).symm, fun he =>
      Prod.ext (Subsingleton.elim _ _) (funext fun j => by
        rw [Fin.fin_one_eq_zero j]
        exact he.symm)⟩
  have hEqValue : EqOn (formValue ω) (formValue ω') A :=
    fun x hx => Prod.ext rfl (funext fun _ => (heω hx).symm)
  have hEqGraph : EqOn (formGraph ω') (formGraph ω) A := fun x hx => by
    change (x.1, Fin.snoc (α := fun _ => RV0 𝒪) x.2 (ω' x)) =
      (x.1, Fin.snoc (α := fun _ => RV0 𝒪) x.2 (ω x))
    rw [heω hx]
  have hA := IntegrationTCVF.Section4.mixedPred_graph_domain hG
  have pts : BaseVFPoints S := M.baseVFPoints hS
  have hscalar := (IntegrationTCVF.Section4.isProperInvariantPairOver_iff I pts hA hG).mp h
  have h' : IsProperInvariantPair (L := L) (P := 𝒫) A ω' :=
    ⟨hscalar.1, scalar_covariance_congr hEqValue hscalar.2⟩
  obtain ⟨hcov, hinv⟩ := IntegrationTCVF.Section4.IsProperInvariantPair.isProperCovariant_formGraph
    I h' (IntegrationTCVF.Section4.MixedPred.toTop hA)
      (IntegrationTCVF.Section4.MixedPred.toTop hG')
  have hcov' : IsProperCovariant (L := L) 𝒪 𝒫 A (formGraph ω) :=
    scalar_covariance_congr hEqGraph hcov
  have hinv' : IsProperCovariant (L := L) 𝒪 𝒫 (formGraph ω '' A) dropLast :=
    hEqGraph.image_eq ▸ hinv
  obtain ⟨hforward, hback⟩ := form_graph_definable hω
  refine ⟨h.2.doublyBounded_ran,
    ?_,
    (IntegrationTCVF.Section4.formGraph_injective ω).injOn.bijOn_image,
    fun x _ => IntegrationTCVF.Section4.dropLast_formGraph ω x,
    hforward, hback, ?_, ?_⟩
  · have hB := IntegrationTCVF.Section4.mixedPred_image hforward
    have hlast : MixedPred (J := L) S (I := Fin n) (R := Fin (m + 1) ⊕ Fin 1)
        (fun v t => (v, t ∘ Sum.inl) ∈ formGraph ω '' A ∧
          t (Sum.inr 0) = t (Sum.inl (Fin.last m))) :=
      (hB.comap id Sum.inl).and
        (MixedPred.eq_rv (Sum.inr 0 : Fin (m + 1) ⊕ Fin 1) (Sum.inl (Fin.last m)))
    exact (IntegrationTCVF.Section4.isProperInvariantPairOver_iff I pts hB
      (IntegrationTCVF.Section4.mixedPred_graph_formValue hlast)).mpr
      (IntegrationTCVF.Section4.IsProperInvariantPair.isProperInvariantPair_formGraph I hscalar hω)
  · exact (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
      I pts hforward (fun _ _ => continuous_id.continuousOn)).mpr hcov'
  · exact (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
      I pts hback (fun _ _ => continuous_id.continuousOn)).mpr hinv'

/-- Remark 4.17 for measured objects. Adjoining the volume form gives an isomorphic object.
Proper invariance also passes to the form graph. -/
theorem remark_4_17_measured (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} (A : MuVFObject M₀ S k),
      Nonempty (A.Hom (IntegrationTCVF.Section4.MuVFObject.formGraphObject A)) ∧
        (IsProperInvariantPairOver S (fromSorted A.carrier)
          (IntegrationTCVF.Section4.MuVFObject.formExt A) →
          let B := IntegrationTCVF.Section4.MuVFObject.formGraphObject A
          IsProperInvariantPairOver S (fromSorted B.carrier)
            (IntegrationTCVF.Section4.MuVFObject.formExt B)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A
  have dim := M.vfDimensionInputs lit hS hSmall
  have hiff {B : MuVFObject M₀ S k} :=
    IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver
      M.covarianceInputs (M.baseVFPoints hS) (A := B)
  exact ⟨⟨IntegrationTCVF.Section4.MuVFObject.formGraphHom (M.muVFInputs lit dim) A⟩, fun h =>
    hiff.mp (IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_formGraphObject
      M.covarianceInputs A (hiff.mpr h))⟩

/-- Lemma 4.18 in positive degree. One descending pseudo special covariant bijection
on the form-graph hull induces the morphisms from the pieces to measured RV lifts.
For a proper invariant partition, one proper special covariant bijection with continuous foci
and continuous field fibers gives doubly bounded RV-pullback images and measured RV lifts.
The proper morphisms preserve the diamond classes. -/
theorem lemma_4_18 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {n : ℕ} (𝒜 : MuVFObject M₀ S (n + 1)) {ι : Type} [Finite ι]
        (D : ι → Set
          (SortedAssignment (CanonicalSort 𝒪) (MixedVariables (n + 1) (Fin 𝒜.rvArity))))
        (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier),
      let G := IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜
      let H := rvHull 𝒪 (fromSorted G.carrier)
      let graph := formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜)
      (∃ (r len : ℕ) (T : Pts[n + 1, 𝒜.rvArity + 1] → Pts[n + 1, r])
          (J : Pts[n + 1, r] → Finset (Fin (n + 1))),
        IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) len H
          (fun _ => Finset.univ) T J ∧
        IsUnimodularOn S H T ∧
        ∀ i, ∃ (U : MuRVObject M₀ S (n + 1))
          (Φ : (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
            (IntegrationTCVF.Section4.MuRVObject.lift U))
          (g : (Fin (n + 1) → RV0 𝒪) × (Fin r → RV0 𝒪) → Fin U.arity → RV0 𝒪),
          ∀ x (hx : x ∈ Φ.toEssential.domain),
            let y := T (graph (x .vf, x .rv))
            (Φ.toEssential.equiv ⟨x, hx⟩).val .vf = y.1 ∧
            (Φ.toEssential.equiv ⟨x, hx⟩).val .rv = g (preparationLabel y)) ∧
      (Pairwise (Function.onFun Disjoint D) → (⋃ i, D i) = 𝒜.carrier →
        ∀ (hprop : ∀ i, IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject
          (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i))),
        ∃ (r : ℕ) (T : Pts[n + 1, 𝒜.rvArity + 1] → Pts[n + 1, r]),
          IsPaperProperSpecialCovariant S
            (fun {_} t B => IntegrationTCVF.Section4.Centripetal.FocusContinuousOn t B) H T ∧
          (∀ s t, ContinuousOn (IntegrationTCVF.Section4.fiberMap T s)
            (IntegrationTCVF.Section4.fiberDom H T s t)) ∧
          ∀ i, let Ai := graph '' fromSorted (D i)
            IsPaperProperSpecialCovariant S
              (fun {_} t B => IntegrationTCVF.Section4.Centripetal.FocusContinuousOn t B) Ai T ∧
            rvHull 𝒪 (T '' Ai) = T '' Ai ∧
            IsDoublyBoundedVF 𝒪 (Prod.fst '' (T '' Ai)) ∧
            IsDoublyBoundedRV 𝒪 (Prod.snd '' (T '' Ai)) ∧
            ∃ (U : MuRVObject M₀ S (n + 1)) (hU : MuRVObject.IsDoublyBounded U)
              (hc : IsDoublyBoundedRV 𝒪 U.carrier)
              (Φ : (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
                (IntegrationTCVF.Section4.MuRVObject.lift U))
              (g : (Fin (n + 1) → RV0 𝒪) × (Fin r → RV0 𝒪) → Fin U.arity → RV0 𝒪),
              (∀ x (hx : x ∈ Φ.toEssential.domain),
                let y := T (graph (x .vf, x .rv))
                (Φ.toEssential.equiv ⟨x, hx⟩).val .vf = y.1 ∧
                (Φ.toEssential.equiv ⟨x, hx⟩).val .rv = g (preparationLabel y)) ∧
              (muVFDiamondLevels 𝒪 L 𝒫 S).lpcls ⟨_, hprop i⟩ =
                (muVFDiamondLevels 𝒪 L 𝒫 S).lpcls
                  ⟨IntegrationTCVF.Section4.MuRVObject.lift U,
                    IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift
                      M.covarianceInputs U hU hc⟩) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall n 𝒜 ι _ D hD hDA
  have dim := M.muVFInputs_of_standing lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  refine ⟨IntegrationTCVF.Section4.MuVFObject.exists_pseudo_lift_pieces_hull_paper
    M.d.orderedTerms dim Pin 𝒜 D hD hDA, fun hdisj hcover hprop => ?_⟩
  have hUnion : (⋃ i, fromSorted (D i)) = fromSorted 𝒜.carrier := by
    ext x
    change (x ∈ ⋃ i, fromSorted (D i)) ↔ mixedPoint x.1 x.2 ∈ 𝒜.carrier
    rw [← hcover, Set.mem_iUnion, Set.mem_iUnion]
    rfl
  have hgraph :
      (⋃ i, formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) '' fromSorted (D i)) =
        fromSorted (IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜).carrier := by
    rw [← Set.image_iUnion, hUnion]
    rfl
  have hp := IntegrationTCVF.Section4.MuVFObject.exists_proper_lift_pieces_map_paper
    M.covarianceInputs dim Pin (M.baseVFPoints hS) 𝒜 D hD hDA hdisj hprop
  dsimp only at hp ⊢
  rw [hgraph] at hp
  exact hp

/-- Lemma 4.18, the ordinary part in degree zero. The identity on the form-graph hull is
a definable special chain of length zero and is unimodular. The morphisms from the pieces
to measured RV lifts read their output coordinates from the unchanged form-graph labels. -/
theorem lemma_4_18_zero_ordinary (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ (𝒜 : MuVFObject M₀ S 0) {ι : Type} [Finite ι]
        (D : ι → Set (SortedAssignment (CanonicalSort 𝒪) (MixedVariables 0 (Fin 𝒜.rvArity))))
        (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier),
      let H := rvHull 𝒪
        (fromSorted (IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜).carrier)
      let T : Pts[0, 𝒜.rvArity + 1] → Pts[0, 𝒜.rvArity + 1] := _root_.id
      let graph := formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜)
      IsPaperSpecialCovariantZero (S := S) H T ∧
      SpecialChain 𝒪 (Fin 0) H T ∧
      DefinableSpecialChainOfLength 𝒪 M.d.convex 𝒫 S 0 0 H T ∧
      IntegrationTCVF.Section4.PrepUnimodularOn S univ T ∧
      ∀ i, ∃ (U : MuRVObject M₀ S 0)
        (Φ : (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
          (IntegrationTCVF.Section4.MuRVObject.lift U))
        (g : (Fin 0 → RV0 𝒪) × (Fin (𝒜.rvArity + 1) → RV0 𝒪) → Fin U.arity → RV0 𝒪),
        ∀ x (hx : x ∈ Φ.toEssential.domain),
          let y := T (graph (x .vf, x .rv))
          (Φ.toEssential.equiv ⟨x, hx⟩).val .vf = y.1 ∧
          (Φ.toEssential.equiv ⟨x, hx⟩).val .rv = g (preparationLabel y) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall 𝒜 ι _ D hD hDA
  exact ⟨fun _ _ => rfl, IntegrationTCVF.Section4.MuVFObject.exists_lift_pieces_hull_zero
    M.d.orderedTerms (M.muVFInputs_of_standing lit hS hSmall)
    (M.preparationInputs hS hSmall) 𝒜 D hD hDA⟩

/-- Lemma 4.18, the proper part in degree zero. The identity on the form-graph hull
gives doubly bounded RV-pullback images for the pieces. The induced morphisms to doubly bounded
lifts read the RV-coordinates from the form-graph labels and preserve the diamond classes. -/
theorem lemma_4_18_zero (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ (𝒜 : MuVFObject M₀ S 0) {ι : Type} [Finite ι]
        (D : ι → Set (SortedAssignment (CanonicalSort 𝒪) (MixedVariables 0 (Fin 𝒜.rvArity))))
        (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier),
      Pairwise (Function.onFun Disjoint D) →
      ∀ (hprop : ∀ i, IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject
        (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i))),
      let T : Pts[0, 𝒜.rvArity + 1] → Pts[0, 𝒜.rvArity + 1] := _root_.id
      let H := IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜
      let graph := formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜)
      IsPaperSpecialCovariantZero (S := S) (rvHull 𝒪 (fromSorted H.carrier)) T ∧
      ∀ i, let Ai := graph '' fromSorted (D i)
        IsPaperSpecialCovariantZero (S := S) Ai T ∧ rvHull 𝒪 (T '' Ai) = T '' Ai ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' (T '' Ai)) ∧
        IsDoublyBoundedRV 𝒪 (Prod.snd '' (T '' Ai)) ∧
        ∃ (U : MuRVObject M₀ S 0) (hU : MuRVObject.IsDoublyBounded U)
          (hc : IsDoublyBoundedRV 𝒪 U.carrier)
          (Φ : (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
            (IntegrationTCVF.Section4.MuRVObject.lift U))
          (g : (Fin 0 → RV0 𝒪) × (Fin (𝒜.rvArity + 1) → RV0 𝒪) → Fin U.arity → RV0 𝒪),
          (∀ x (hx : x ∈ Φ.toEssential.domain),
            let y := T (graph (x .vf, x .rv))
            (Φ.toEssential.equiv ⟨x, hx⟩).val .vf = y.1 ∧
            (Φ.toEssential.equiv ⟨x, hx⟩).val .rv = g (preparationLabel y)) ∧
          (muVFDiamondLevels 𝒪 L 𝒫 S).lpcls ⟨_, hprop i⟩ =
            (muVFDiamondLevels 𝒪 L 𝒫 S).lpcls
              ⟨IntegrationTCVF.Section4.MuRVObject.lift U,
                IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift
                  M.covarianceInputs U hU hc⟩ := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall 𝒜 ι _ D hD hDA hdisj hprop
  exact IntegrationTCVF.Section4.MuVFObject.exists_proper_lift_pieces_map_zero
    M.covarianceInputs (M.muVFInputs_of_standing lit hS hSmall) 𝒜 D hD hDA hdisj hprop

/-- Lemma 4.19. A definable surjection of RV-sets lifts to a definable differentiable map of
their sharp sets. In equal arity a bijection admits a bijective differentiable lift. -/
theorem lemma_4_19 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
    ((∀ {d m : ℕ} {U : Set (Fin d → RV0 𝒪)} {V : Set (Fin m → RV0 𝒪)},
      isRVSet M₀ S U → (∀ u ∈ U, ∀ i, u i ≠ 0) →
      ∀ f : (Fin d → RV0 𝒪) → Fin m → RV0 𝒪, SurjOn f U V → MapsTo f U V →
      isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 𝒪 |
        w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = f (w ∘ Sum.inl)} →
      ∃ g : (Fin d → K) → Fin m → K,
        MixedPred (J := L) S (I := Fin d ⊕ Fin m) (R := Empty)
          (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl)) ∧
        (∀ a, rv 𝒪 ∘ a ∈ U → rv 𝒪 ∘ g a = f (rv 𝒪 ∘ a)) ∧
        MapsTo g {a | rv 𝒪 ∘ a ∈ U} {b | rv 𝒪 ∘ b ∈ V} ∧
        ∀ a, rv 𝒪 ∘ a ∈ U → ∃ D, HasStrictPartialsAt g a D) ∧
     (∀ {k : ℕ} {U V : Set (Fin k → RV0 𝒪)},
      isRVSet M₀ S U → isRVSet M₀ S V →
      (∀ u ∈ U, ∀ i, u i ≠ 0) → (∀ v ∈ V, ∀ i, v i ≠ 0) →
      ∀ e : U ≃ V, SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort 𝒪) fun x : U => (e x).val) →
      ∃ g : (Fin k → K) → Fin k → K,
        MixedPred (J := L) S (I := Fin k ⊕ Fin k) (R := Empty)
          (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl)) ∧
        (∀ (a : Fin k → K) (h : rv 𝒪 ∘ a ∈ U), rv 𝒪 ∘ g a = (e ⟨rv 𝒪 ∘ a, h⟩).val) ∧
        BijOn g {a | rv 𝒪 ∘ a ∈ U} {b | rv 𝒪 ∘ b ∈ V} ∧
        ∀ a, rv 𝒪 ∘ a ∈ U → ∃ D, HasStrictPartialsAt g a D)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall
  have dim := M.vfDimensionInputs lit hS hSmall
  have Lin := M.liftInputs lit hS hSmall
  refine ⟨?_, ?_⟩
  · intro d m U V hU hnz f _ hmaps hf
    obtain ⟨g, hg, hrv, hdiff⟩ :=
      IntegrationTCVF.Section4.exists_strict_completion Lin (M.muVFInputs lit dim) hU hnz f hf
    refine ⟨g, hg, hrv, fun a ha => ?_, hdiff⟩
    change rv 𝒪 ∘ g a ∈ V
    rw [hrv a ha]
    exact hmaps ha
  · intro k U V hU hV hUnz hVnz e he
    exact IntegrationTCVF.Section4.exists_strict_lift Lin (M.muVFInputs lit dim)
      ⟨F.minusOne, M.d.orderedTerms.realize_minusOne⟩
      ⟨fieldTermsToConvex F.toFieldTerms,
        interpretsFieldTerms_toConvex M.d.orderedTerms.toInterpretsFieldTerms 𝒪⟩
      hU hV hUnz hVnz e he

/-- Lemma 4.20. Outside a definable RV-set of dimension less than the degree, the RV of the
field determinant of a lift equals the normalized RV Jacobian on the entire sharp polydisc. -/
theorem lemma_4_20 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} {U : Set (Fin k → RV0 𝒪)}, isRVSet M₀ S U → (∀ u ∈ U, ∀ i, u i ≠ 0) →
      ∀ (f : (Fin k → RV0 𝒪) → Fin k → RV0 𝒪),
        isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 𝒪 |
          w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = f (w ∘ Sum.inl)} →
        InjOn f U → (∀ u ∈ U, ∀ i, f u i ≠ 0) →
      ∀ g : (Fin k → K) → Fin k → K,
        MixedPred (J := L) S (I := Fin k ⊕ Fin k) (R := Empty)
          (fun v _ => v ∘ Sum.inl ∈ {a | rv 𝒪 ∘ a ∈ U} ∧ v ∘ Sum.inr = g (v ∘ Sum.inl)) →
        (∀ a, rv 𝒪 ∘ a ∈ U → rv 𝒪 ∘ g a = f (rv 𝒪 ∘ a)) →
        BijOn g {a | rv 𝒪 ∘ a ∈ U} {b | rv 𝒪 ∘ b ∈ f '' U} →
      ∃ B : Set (Fin k → RV0 𝒪), isRVSet M₀ S B ∧ RVDimLT 𝒪 B k ∧
        ∀ u ∈ U, u ∉ B → ∃ Jr : Residue 𝒪,
          HasNormalizedJacobian 𝒪 (range fun x : U => (x.val, f x.val)) u (f u) Jr ∧
          ∀ a : Fin k → K, rv 𝒪 ∘ a = u →
            ∃ J : K, HasVFJacobianAt g a J ∧ rv 𝒪 J = rvJacobian 𝒪 u (f u) Jr := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k U hU hUnz f hf hinj hfnz g hg hlift _
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have sat : RVCountableSaturation S := M.rvCountableSaturation hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  have pure : ResidueUnaryCalculus (L := L) 𝒪 := M.residueUnaryCalculus lit hS hSmall
  let A : Set Pts[k, 0] := {x | rv 𝒪 ∘ x.1 ∈ U}
  let G (x : Pts[k, 0]) : Pts[k, 0] := (g x.1, Fin.elim0)
  have hG : MixedPred (J := L) S (GraphOn A G) := by
    refine (hg.comap id Empty.elim).congr fun v t => ?_
    exact and_congr_right fun _ =>
      ⟨fun h => Prod.ext h.symm (Subsingleton.elim _ _), fun h => (congrArg Prod.fst h).symm⟩
  obtain ⟨G', he, hG'⟩ := totalize_graph M.d.orderedTerms hG
  let g' (a : Fin k → K) := (G' (a, Fin.elim0)).1
  have hg' : MixedPred (J := L) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = g' (v ∘ Sum.inl)) := by
    refine (hG'.comap id (Sum.elim Fin.elim0 Fin.elim0)).congr fun v t => ?_
    have h₁ : (t ∘ Sum.elim Fin.elim0 Fin.elim0) ∘ Sum.inl = Fin.elim0 :=
      Subsingleton.elim _ _
    have h₂ : (t ∘ Sum.elim Fin.elim0 Fin.elim0) ∘ Sum.inr = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [h₁, h₂]
    exact ⟨fun h => (congrArg Prod.fst h).symm, fun h => Prod.ext h.symm (Subsingleton.elim _ _)⟩
  have heq : EqOn g' g {a | rv 𝒪 ∘ a ∈ U} := fun a ha =>
    congrArg Prod.fst (he (x := (a, Fin.elim0)) ha)
  obtain ⟨B, hB, hdim, hJac⟩ := IntegrationTCVF.Section4.lemma_4_20_bijection
    laws sat smooth τ separate rdi pure M.d.orderedTerms hU hUnz f hf hinj hfnz g' hg'
    (fun a ha => (congrArg (fun b => rv 𝒪 ∘ b) (heq ha)).trans (hlift a ha))
  refine ⟨B, hB, hdim, fun u hu huB => ?_⟩
  obtain ⟨Jr, hJr, hJ⟩ := hJac u hu huB
  refine ⟨Jr, hJr, fun a ha => ?_⟩
  obtain ⟨J, ⟨D, hD, rfl⟩, heJ⟩ := hJ a ha
  have hopen : IsOpen {b : Fin k → K | rv 𝒪 ∘ b = u} := by
    haveI : OrderTopology K := ⟨rfl⟩
    obtain ⟨c, hc0, hc⟩ := M.section2.nontrivial
    exact (IntegrationTCVF.Section4.isClopen_rv_tuple_fiber hc0 hc (hUnz u hu)).2
  exact ⟨D.det, ⟨D, fun i j => hasOrderDerivativeAt_partial_congr (f := g') (g := g) hopen ha
    (fun x hx => heq (by change rv 𝒪 ∘ x ∈ U; rw [show rv 𝒪 ∘ x = u from hx]; exact hu))
    (hD i j), rfl⟩, heJ⟩

/-- Definition 4.21. Descending proper special covariant lifts decompose into definable
relatively proper special steps. In one field coordinate the decomposition also applies to
proper special covariant maps with initial preparation and to pseudo special covariant maps. -/
theorem definition_4_21_exact :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      (∀ {n r r' ℓ : ℕ} {good : ∀ {s}, Centripetal 𝒪 n s → Set Pts[n + 1, s] → Prop}
          {A : Set Pts[n + 1, r]} {f : Pts[n + 1, r] → Pts[n + 1, r']}
          {J : Pts[n + 1, r] → Finset (Fin (n + 1))}
          {J' : Pts[n + 1, r'] → Finset (Fin (n + 1))},
        IsDescendingSpecialOfLength S .proper (@good) ℓ A J f J' →
        MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
        IsRelativelyPaperProperSpecialChain (S := S) A f) ∧
      (∀ {r r' : ℕ} {good : ∀ {s}, Centripetal 𝒪 0 s → Set Pts[1, s] → Prop}
          {A : Set Pts[1, r]} {f : Pts[1, r] → Pts[1, r']},
        IsPaperProperSpecialCovariant S (@good) A f →
        MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
        IsRelativelyPaperProperSpecialChain (S := S) A f) ∧
      (∀ {r r' : ℕ} {A : Set Pts[1, r]} {f : Pts[1, r] → Pts[1, r']},
        IsPaperSpecialCovariant S .pseudo A f →
        MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
        IsRelativelyPaperPseudoSpecialChain (S := S) A f) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S _
  refine ⟨?_, ?_, ?_⟩
  · intro n r r' ℓ good A f J J' hf hA
    exact Section4.IsDescendingSpecialOfLength.exists_relativelyPaperProperSpecialChain
      M.d.orderedTerms hf hA
  · intro r r' good A f hf hA
    exact Section4.IsPaperProperSpecialCovariant.exists_relativelyPaperProperSpecialChain_unary
      M.d.orderedTerms hf hA
  · intro r r' A f hf hA
    exact Section4.IsPaperSpecialCovariant.exists_relativelyPaperPseudoSpecialChain_exact
      M.d.orderedTerms hf hA

/-- Definition 4.21. Proper and pseudo special covariant bijections decompose into
relative chains up to RV recoding. The pseudo chain starts on the regularized domain. -/
theorem definition_4_21 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      (∀ {n r r' : ℕ} {good : ∀ {s}, Centripetal 𝒪 n s → Set Pts[n + 1, s] → Prop}
          {A : Set Pts[n + 1, r]} {f : Pts[n + 1, r] → Pts[n + 1, r']},
        IsPaperProperSpecialCovariant S (@good) A f →
        MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
        ∃ (q : ℕ) (g : Pts[n + 1, r] → Pts[n + 1, q])
          (ρ : ((Fin (n + 1) → RV0 𝒪) × (Fin q → RV0 𝒪)) → Fin r' → RV0 𝒪),
          IsRelativelyPaperProperSpecialChain (S := S) A g ∧
          ∀ x ∈ A, f x = ((g x).1, ρ (polydiscRVMap 𝒪 (g x)))) ∧
      (∀ {n r r' : ℕ} {A : Set Pts[n + 1, r]} {f : Pts[n + 1, r] → Pts[n + 1, r']},
        IsPaperSpecialCovariant S .pseudo A f →
        MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
        ∃ (q : ℕ) (g : Pts[n + 1, n + 1 + r] → Pts[n + 1, q])
          (ρ : ((Fin (n + 1) → RV0 𝒪) × (Fin q → RV0 𝒪)) → Fin r' → RV0 𝒪),
          IsRelativelyPaperPseudoSpecialChain (S := S) (Section4.regularize 𝒪 '' A) g ∧
          ∀ x ∈ A, let y := g (Section4.regularize 𝒪 x)
            f x = (y.1, ρ (polydiscRVMap 𝒪 y))) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S _
  refine ⟨?_, ?_⟩
  · intro n r r' good A f hf hA
    exact Section4.IsPaperProperSpecialCovariant.exists_relativelyPaperProperSpecialChain
      M.d.orderedTerms hf hA
  · intro n r r' A f hf hA
    exact Section4.IsPaperSpecialCovariant.exists_relativelyPaperPseudoSpecialChain
      M.d.orderedTerms hf hA

/-- Lemma 4.22 for RV, measured RV and measured VF. Each morphism factors into relatively
unary morphisms. In `μVF[k]` a morphism is an essential bijection (Definition 3.4), defined
outside definable sets of `VF`-dimension less than `k`. Composites are defined only off such
sets. The factorization holds up to agreement off a definable set of smaller `VF`-dimension
(`UnaryChain.congr`), which expresses equality of these morphisms as in Remark 3.5. -/
theorem lemma_4_22 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀} (hS : IsStandingBase S)
      (hSmall : IsSmallBase M.toSection2Standing S) {k : ℕ},
      let dim := M.muVFInputs_of_standing lit hS hSmall
      (∀ {U V : RVObject M₀ S k} (f : RVCat.Hom M₀ S U V),
        IntegrationTCVF.Section4.RVObject.UnaryChain (fun _ => True) U V f.toEquiv) ∧
      (∀ {U V : MuRVObject M₀ S k} (f : U.Hom V),
        IntegrationTCVF.Section4.MuRVObject.UnaryChain (fun _ => True) U V f.toEquiv) ∧
      (∀ {A B : MuVFObject M₀ S k} (f : A.Hom B),
        IntegrationTCVF.Section4.MuVFObject.UnaryChain dim A B f) ∧
      (∀ {r r' : ℕ}
        {D : Set (SortedAssignment (CanonicalSort 𝒪) (MixedVariables k (Fin r)))}
        {D' : Set (SortedAssignment (CanonicalSort 𝒪) (MixedVariables k (Fin r')))}
        (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
        (f : EssentialBijection (M := M₀) (S := S) k D D'),
        IntegrationTCVF.Section4.EssentialBijection.UnaryChain
          dim.toVFDimensionInputs D D' hD hD' f) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  have sat : RVCountableSaturation S := M.rvCountableSaturation hS hSmall
  have tame := IntegrationTCVF.Section3.Standing.tame M.toSection2Standing
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  have pure := M.residueUnaryCalculus lit hS hSmall
  have dim := M.muVFInputs_of_standing lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U V f
    exact IntegrationTCVF.Section4.lemma_4_22_rv sat tame f.toEquiv f.definable
  · intro U V f
    exact IntegrationTCVF.Section4.lemma_4_22_muRV
      M.d.orderedTerms laws sat smooth τ separate rdi tame pure f
  · intro A B f
    exact IntegrationTCVF.Section4.lemma_4_22_muVF M.d.orderedTerms dim Pin f
  · intro r r' D D' hD hD' f
    exact IntegrationTCVF.Section4.lemma_4_22_vf M.d.orderedTerms dim Pin hD hD' f

/-- Lemma 4.22 for doubly bounded RV and measured RV. The relatively unary factorizations
have doubly bounded labels throughout. -/
theorem lemma_4_22_rv_db (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S → ∀ {k : ℕ},
      (∀ {U V : RVObject M₀ S k}, RVObject.IsDoublyBounded U → RVObject.IsDoublyBounded V →
        ∀ (f : RVCat.Hom M₀ S U V),
          IntegrationTCVF.Section4.RVObject.UnaryChain RVObject.IsDoublyBounded U V f.toEquiv) ∧
      (∀ {U V : MuRVObject M₀ S k},
        MuRVObject.IsDoublyBounded U → MuRVObject.IsDoublyBounded V →
        ∀ (f : U.Hom V),
          IntegrationTCVF.Section4.MuRVObject.UnaryChain
            MuRVObject.IsDoublyBounded U V f.toEquiv) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  have sat : RVCountableSaturation S := M.rvCountableSaturation hS hSmall
  have tame := IntegrationTCVF.Section3.Standing.tame M.toSection2Standing
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  have pure := M.residueUnaryCalculus lit hS hSmall
  refine ⟨?_, ?_⟩
  · intro U V hU hV f
    exact IntegrationTCVF.Section4.lemma_4_22_rvdb sat tame hU hV f.toEquiv f.definable
  · intro U V hU hV f
    exact IntegrationTCVF.Section4.lemma_4_22_muRVdb
      M.d.orderedTerms laws sat smooth τ separate rdi tame pure hU hV f

/-- Lemma 4.22 for unmeasured VF. A definable bijection factors on the whole carrier
precisely when its endpoints have the same ambient field arity. Zero padding along the
supplied embeddings gives such a factorization in a common ambient presentation. -/
theorem lemma_4_22_vf_unmeasured (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} {A B : FieldObject M₀ S k} (f : VFCat.Hom M₀ S A B),
        (IntegrationTCVF.Section4.VFCat.Hom.UnaryChain f ↔ A.vfArity = B.vfArity) ∧
        (∀ {n : ℕ} (i : Fin A.vfArity ↪ Fin n) (j : Fin B.vfArity ↪ Fin n),
          ∃ (A' B' : FieldObject M₀ S k) (ha : A'.vfArity = n) (hb : B'.vfArity = n)
            (p : VFCat.Hom M₀ S A A') (q : VFCat.Hom M₀ S B B') (g : VFCat.Hom M₀ S A' B'),
            IntegrationTCVF.Section4.VFCat.Hom.UnaryChain g ∧
            p.toEquiv.trans g.toEquiv = f.toEquiv.trans q.toEquiv ∧
            (∀ x : A.carrier, let a := (p.toEquiv x).val .vf ∘ Fin.cast ha.symm
              a ∘ i = x.val .vf ∧ ∀ l ∉ Set.range i, a l = 0) ∧
            (∀ y : B.carrier, let b := (q.toEquiv y).val .vf ∘ Fin.cast hb.symm
              b ∘ j = y.val .vf ∧ ∀ l ∉ Set.range j, b l = 0)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A B f
  have dim := M.muVFInputs_of_standing lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  exact ⟨⟨IntegrationTCVF.Section4.VFCat.Hom.UnaryChain.vfArity_eq,
    IntegrationTCVF.Section4.lemma_4_22_vf_unmeasured M.d.orderedTerms dim Pin f⟩,
    fun i j => IntegrationTCVF.Section4.lemma_4_22_vf_unmeasured_padded
      M.d.orderedTerms dim Pin f i j⟩

/-- Remark 4.23. Two definable RV-discs admit a definable affine bijection whose derivative
is the prescribed signed field element of the required value. -/
theorem remark_4_23 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S → ∀ {t s : RV0 𝒪},
      t ∈ S.carrier .rv → s ∈ S.carrier .rv → t ≠ 0 → s ≠ 0 →
      ∀ {c : K}, c ∈ S.carrier .vf → (𝒪).valuation c * unsignedValue 𝒪 t = unsignedValue 𝒪 s →
      ∃ f : K → K,
        MixedPred (J := L) S (fun (v : Fin 2 → K) (_ : Fin 0 → RV0 𝒪) => f (v 0) = v 1) ∧
        BijOn f {x | rv 𝒪 x = t} {x | rv 𝒪 x = s} ∧ ∀ x, HasOrderDerivativeAt f x c := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S hS t s ht hs ht0 hs0 c hc hcv
  exact IntegrationTCVF.Section4.remark_4_23 M.d.orderedTerms (M.baseVFPoints hS)
    ht hs ht0 hs0 hc hcv

section MeasuredLifts

local notation "μL" => IntegrationTCVF.Section4.MuRVObject.lift
local notation "SortedPts[" k ", " r "]" =>
  SortedAssignment (CanonicalSort 𝒪) (MixedVariables k (Fin r))

/-- Lemma 4.24. A measured RV morphism lifts to a definable bijection of the whole carriers.
On each piece of a finite definable partition, the lift is a composite of differentiable
relatively unary bijections with the restricted lifted volume forms at the endpoints. -/
theorem lemma_4_24 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} {U V : MuRVObject M₀ S k} (Φ : U.Hom V),
        ∃ G : Pts[k, U.arity] → Pts[k, V.arity],
          BijOn G (fromSorted (μL U).carrier) (fromSorted (μL V).carrier) ∧
          (∀ x ∈ (μL U).carrier, ∃ hu : x .rv ∈ U.carrier,
            (G (x .vf, x .rv)).2 = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
          DefinableRelation M₀ S.carrier
            (fun (x : SortedPts[k, U.arity]) (y : SortedPts[k, V.arity]) =>
              x ∈ (μL U).carrier ∧ G (x .vf, x .rv) = (y .vf, y .rv)) ∧
          ∃ (ι : Type) (_ : Finite ι) (D : ι → Set SortedPts[k, U.arity])
            (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDμ : ∀ i, D i ⊆ (μL U).carrier),
            Pairwise (Function.onFun Disjoint D) ∧ (⋃ i, D i) = (μL U).carrier ∧
            ∀ i, ∃ (E : Set SortedPts[k, V.arity]) (hE : SortedDefinableOver M₀ S.carrier E)
              (hEμ : E ⊆ (μL V).carrier) (g : Pts[k, U.arity] → Pts[k, V.arity]),
              PointwiseUnaryPath
                (IntegrationTCVF.Section4.MuVFObject.restrict (μL U) (D i) (hD i) (hDμ i))
                (IntegrationTCVF.Section4.MuVFObject.restrict (μL V) E hE hEμ) g ∧
              EqOn G g (fromSorted (D i)) ∧ G '' fromSorted (D i) = fromSorted E := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k U V Φ
  have dim := M.muVFInputs_of_standing lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  have Lin := M.liftInputs lit hS hSmall
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  exact IntegrationTCVF.Section4.MuRVObject.lemma_4_24_pointwise
    dim Pin Lin laws smooth τ separate rdi M.d.orderedTerms Φ

/-- Lemma 4.24 for the doubly bounded representatives with nonzero carrier coordinates
from the note after Definition 4.16. On a finite definable partition, the lift is a
composite of differentiable, continuous, proper covariant relatively unary steps.
The source and target of each composite carry the restricted lifted volume forms. -/
theorem lemma_4_24_proper (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} {U V : MuRVObject M₀ S k},
        MuRVObject.IsDoublyBounded U → MuRVObject.IsDoublyBounded V →
        (∀ t ∈ U.carrier, ∀ j, t j ≠ 0) → (∀ t ∈ V.carrier, ∀ j, t j ≠ 0) →
        ∀ (Φ : U.Hom V),
          ∃ G : Pts[k, U.arity] → Pts[k, V.arity],
            BijOn G (fromSorted (μL U).carrier) (fromSorted (μL V).carrier) ∧
            (∀ x ∈ (μL U).carrier, ∃ hu : x .rv ∈ U.carrier,
              (G (x .vf, x .rv)).2 = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
            DefinableRelation M₀ S.carrier
              (fun (x : SortedPts[k, U.arity]) (y : SortedPts[k, V.arity]) =>
                x ∈ (μL U).carrier ∧ G (x .vf, x .rv) = (y .vf, y .rv)) ∧
            ∃ (ι : Type) (_ : Finite ι) (D : ι → Set SortedPts[k, U.arity])
              (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i))
              (hDμ : ∀ i, D i ⊆ (μL U).carrier),
              Pairwise (Function.onFun Disjoint D) ∧ (⋃ i, D i) = (μL U).carrier ∧
              ∀ i, ∃ (C : MuVFObject M₀ S k) (hC : C.rvArity = V.arity)
                (g : Pts[k, U.arity] → Pts[k, C.rvArity]),
                let recode := fun y : Pts[k, C.rvArity] =>
                  (y.1, fun j => y.2 (Fin.cast hC.symm j))
                DiamondPath
                  (IntegrationTCVF.Section4.MuVFObject.restrict (μL U) (D i) (hD i) (hDμ i)) C g ∧
                (∀ x ∈ fromSorted (D i), G x = recode (g x)) ∧
                recode '' fromSorted C.carrier = G '' fromSorted (D i) ∧
                ∀ y ∈ fromSorted C.carrier, IntegrationTCVF.Section4.MuVFObject.formExt C y =
                  IntegrationTCVF.Section4.MuVFObject.formExt (μL V) (recode y) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k U V hU hV hUnz hVnz Φ
  have dim := M.muVFInputs_of_standing lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  have Lin := M.liftInputs lit hS hSmall
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  exact IntegrationTCVF.Section4.MuRVObject.lemma_4_24_db_of_nonzero
    M.covarianceInputs dim Pin Lin laws smooth τ separate rdi hU hV hUnz hVnz Φ

end MeasuredLifts

/-- Definition 4.26 for RV volume forms. A continuous proper covariant relatively unary
bijection gives a diamond step precisely when it preserves the volume forms as a measured
morphism. -/
theorem definition_4_26 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} {A B : MuVFObject M₀ S k},
        IsProperInvariantPairOver S (fromSorted A.carrier)
          (IntegrationTCVF.Section4.MuVFObject.formExt A) →
        IsProperInvariantPairOver S (fromSorted B.carrier)
          (IntegrationTCVF.Section4.MuVFObject.formExt B) →
      ∀ (f : Pts[k, A.rvArity] → Pts[k, B.rvArity]),
        IsUnaryStepOn (O := 𝒪) (fromSorted A.carrier) f →
        (∀ s t, ContinuousOn (fiberMap f s) (fiberDom (fromSorted A.carrier) f s t)) →
      ∀ (hi : InjOn f (fromSorted A.carrier))
        (himg : f '' fromSorted A.carrier = fromSorted B.carrier)
        (hf : MixedPred (J := L) S (GraphOn (fromSorted A.carrier) f)),
      (∃ step : DiamondStep A B, step.map = f) ↔
        IsProperCovariantOver S (fromSorted A.carrier) f ∧
        (IntegrationTCVF.Section4.EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
          A.definable B.definable hi himg hf).Preserves (rv 𝒪)
          (fun x => IntegrationTCVF.Section4.MuVFObject.formExt A (x.val .vf, x.val .rv))
          (fun y => IntegrationTCVF.Section4.MuVFObject.formExt B (y.val .vf, y.val .rv)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A B _ _ f hun hcont hi himg hf
  have dim := M.vfDimensionInputs lit hS hSmall
  have hJ := IntegrationTCVF.Section4.diamond_jacobian_iff_preserves (M.muVFInputs lit dim) (rv 𝒪)
    A.definable B.definable hi himg hf (IntegrationTCVF.Section4.MuVFObject.formExt A)
    (IntegrationTCVF.Section4.MuVFObject.formExt B)
  have hiff := IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
    M.covarianceInputs (M.baseVFPoints hS) hf hcont
  refine ⟨?_, fun ⟨hcov, h⟩ => ⟨⟨f, hun, hi, himg, hf, hcont, hiff.mp hcov, hJ.mpr h⟩, rfl⟩⟩
  rintro ⟨step, rfl⟩
  exact ⟨hiff.mpr step.covariant, hJ.mp step.jacobian⟩

/-- Definition 4.26 for signed value group volume forms. The Jacobian condition on a diamond
step agrees with preservation of the signed volume forms by the measured morphism. -/
theorem definition_4_26_gamma (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} {A B : MuGammaVFObject M₀ S k},
        IsProperInvariantGammaPairOver S (fromSorted A.carrier)
          (IntegrationTCVF.Section4.MuGammaVFObject.formExt A) →
        IsProperInvariantGammaPairOver S (fromSorted B.carrier)
          (IntegrationTCVF.Section4.MuGammaVFObject.formExt B) →
      ∀ (f : Pts[k, A.rvArity] → Pts[k, B.rvArity]),
        IsUnaryStepOn (O := 𝒪) (fromSorted A.carrier) f →
        (∀ s t, ContinuousOn (fiberMap f s) (fiberDom (fromSorted A.carrier) f s t)) →
      ∀ (hi : InjOn f (fromSorted A.carrier))
        (himg : f '' fromSorted A.carrier = fromSorted B.carrier)
        (hf : MixedPred (J := L) S (GraphOn (fromSorted A.carrier) f)),
      (∃ step : GammaDiamondStep A B, step.map = f) ↔
        IsProperCovariantOver S (fromSorted A.carrier) f ∧
        (IntegrationTCVF.Section4.EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
          A.definable B.definable hi himg hf).Preserves (signedValuation 𝒪 M.d.convex)
          (fun x => IntegrationTCVF.Section4.MuGammaVFObject.formExt A (x.val .vf, x.val .rv))
          (fun y => IntegrationTCVF.Section4.MuGammaVFObject.formExt B (y.val .vf, y.val .rv)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A B _ _ f hun hcont hi himg hf
  have dim := M.vfDimensionInputs lit hS hSmall
  have hJ := IntegrationTCVF.Section4.diamond_jacobian_iff_preserves (M.muVFInputs lit dim)
    (signedValuation 𝒪 M.d.convex) A.definable B.definable hi himg hf
    (IntegrationTCVF.Section4.MuGammaVFObject.formExt A)
    (IntegrationTCVF.Section4.MuGammaVFObject.formExt B)
  have hiff := IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
    M.covarianceInputs (M.baseVFPoints hS) hf hcont
  refine ⟨?_, fun ⟨hcov, h⟩ => ⟨⟨f, hun, hi, himg, hf, hcont, hiff.mp hcov, hJ.mpr h⟩, rfl⟩⟩
  rintro ⟨step, rfl⟩
  exact ⟨hiff.mpr step.covariant, hJ.mp step.jacobian⟩

/-- Corollary 4.28. The measured lifts induce surjections in every degree in the ordinary and
doubly bounded categories. Every proper class formula can be evaluated on an isomorphic
representative with doubly bounded carrier coordinates. -/
theorem corollary_4_28 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀} (hS : IsStandingBase S),
      IsSmallBase M.toSection2Standing S →
       ∀ k : ℕ,
      let R := muRV M₀ S
      let V := muVFLevels 𝒪 L 𝒫 S
      let Rdb := muRVdb M₀ S
      let Vd := muVFDiamondLevels 𝒪 L 𝒫 S
      let proper {A : MuVFObject M₀ S k} :=
        IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver
          M.covarianceInputs (M.baseVFPoints hS) (A := A)
      ∃ (lift : R.LevelPlus k →+ V.LevelPlus k) (liftDb : Rdb.LevelPlus k →+ Vd.LevelPlus k),
        Function.Surjective lift ∧ Function.Surjective liftDb ∧
        (∀ U : R.Obj k, lift (R.lpcls U) = V.lpcls (IntegrationTCVF.Section4.MuRVObject.lift U)) ∧
        (∀ U W : Rdb.Obj k, Rdb.Iso U W → IsDoublyBoundedRV 𝒪 W.1.carrier →
          let A := IntegrationTCVF.Section4.MuRVObject.lift W.1
          ∃ h : IsProperInvariantPairOver S (fromSorted A.carrier)
              (IntegrationTCVF.Section4.MuVFObject.formExt A),
            liftDb (Rdb.lpcls U) = Vd.lpcls ⟨A, proper.mpr h⟩) ∧
        ∀ U : Rdb.Obj k, ∃ W : Rdb.Obj k, Rdb.Iso U W ∧ IsDoublyBoundedRV 𝒪 W.1.carrier := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  have dim := M.vfDimensionInputs lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  have Lin := M.liftInputs lit hS hSmall
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  dsimp only
  have I := M.covarianceInputs
  have Idim := M.muVFInputs lit dim
  obtain ⟨lift, hlift, hsurj⟩ := IntegrationTCVF.Section4.corollary_4_28
    Idim Pin Lin laws smooth τ separate rdi M.d.orderedTerms k
  obtain ⟨liftDb, hliftDb, hsurjDb⟩ := IntegrationTCVF.Section4.corollary_4_28_diamond
    I Idim Pin Lin laws smooth τ separate rdi k
  refine ⟨lift, liftDb, hsurj, hsurjDb, hlift, ?_, ?_⟩
  · intro U W hiso hW
    have hA := IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I W.1 W.2 hW
    have hA := (IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver
      I (M.baseVFPoints hS) _).mp hA
    exact ⟨hA, (congrArg liftDb (GradedScissors.lpcls_eq_of_iso hiso)).trans (hliftDb W hW)⟩
  · intro U
    obtain ⟨W, _, hW, hc, _, _, _, hi⟩ := IntegrationTCVF.Section4.exists_diamond_recoding
      M.d.orderedTerms laws (IntegrationTCVF.Section4.LiftInputs.rvCountableSaturation Lin) U.1 U.2
    exact ⟨⟨W, hW⟩, hi, hc⟩

/-- Remark 4.29. The ordinary measured lifting maps commute with forgetting to signed forms.
Both lifts and both forgetful maps are surjective. -/
theorem remark_4_29 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ k : ℕ,
      let R := muRV M₀ S
      let V := muVFLevels 𝒪 L 𝒫 S
      let RG := muGammaRV M₀ S
      let VG := muGammaVFLevels 𝒪 L 𝒫 S
      let FR := muRVToGammaLevel S k
      let FV := muVFToGammaLevel 𝒪 L 𝒫 S k
      ∃ (lift : R.LevelPlus k →+ V.LevelPlus k) (liftG : RG.LevelPlus k →+ VG.LevelPlus k),
        (∀ U : R.Obj k, lift (R.lpcls U) = V.lpcls (IntegrationTCVF.Section4.MuRVObject.lift U)) ∧
        (∀ U : RG.Obj k,
          liftG (RG.lpcls U) = VG.lpcls (IntegrationTCVF.Section4.MuGammaRVObject.lift U)) ∧
        Function.Surjective lift ∧ Function.Surjective liftG ∧
        Function.Surjective FR ∧ Function.Surjective FV ∧ FV.comp lift = liftG.comp FR := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  have dim := M.vfDimensionInputs lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  have Lin := M.liftInputs lit hS hSmall
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  have Gin := M.gammaLiftInputs lit hS hSmall
  exact IntegrationTCVF.Section4.remark_4_29 (M.muVFInputs lit dim)
    Pin Lin laws smooth τ separate rdi M.d.orderedTerms Gin k

/-- Remark 4.29 for the doubly bounded and proper invariant categories. All four maps are
surjective and commute, with the lifts evaluated on any isomorphic representative with
doubly bounded carrier coordinates. -/
theorem remark_4_29_diamond (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀} (hS : IsStandingBase S),
      IsSmallBase M.toSection2Standing S →
      ∀ k : ℕ,
      let R := muRVdb M₀ S
      let V := muVFDiamondLevels 𝒪 L 𝒫 S
      let RG := muGammaRVdb M₀ S
      let VG := muGammaVFDiamondLevels 𝒪 L 𝒫 S
      let proper {A : MuVFObject M₀ S k} :=
        IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver
          M.covarianceInputs (M.baseVFPoints hS) (A := A)
      let properG {A : MuGammaVFObject M₀ S k} :=
        IntegrationTCVF.Section4.MuGammaVFObject.isProperInvariantObject_iff_pairOver
          M.covarianceInputs (M.baseVFPoints hS) (A := A)
      ∃ (lift : R.LevelPlus k →+ V.LevelPlus k) (liftG : RG.LevelPlus k →+ VG.LevelPlus k)
        (FR : R.LevelPlus k →+ RG.LevelPlus k) (FV : V.LevelPlus k →+ VG.LevelPlus k),
        (∀ U W : R.Obj k, R.Iso U W → IsDoublyBoundedRV 𝒪 W.1.carrier →
          let A := IntegrationTCVF.Section4.MuRVObject.lift W.1
          ∃ h : IsProperInvariantPairOver S (fromSorted A.carrier)
              (IntegrationTCVF.Section4.MuVFObject.formExt A),
            lift (R.lpcls U) = V.lpcls ⟨A, proper.mpr h⟩) ∧
        (∀ U W : RG.Obj k, RG.Iso U W → IsDoublyBoundedRV 𝒪 W.1.carrier →
          let A := IntegrationTCVF.Section4.MuGammaRVObject.lift W.1
          ∃ h : IsProperInvariantGammaPairOver S (fromSorted A.carrier)
              (IntegrationTCVF.Section4.MuGammaVFObject.formExt A),
            liftG (RG.lpcls U) = VG.lpcls ⟨A, properG.mpr h⟩) ∧
        (∀ U : R.Obj k, ∃ h, FR (R.lpcls U) = RG.lpcls ⟨MuRVObject.toGamma U.1, h⟩) ∧
        (∀ A : V.Obj k,
          let B := IntegrationTCVF.Section4.MuVFObject.toGamma A.1
          ∃ h : IsProperInvariantGammaPairOver S (fromSorted B.carrier)
              (IntegrationTCVF.Section4.MuGammaVFObject.formExt B),
            FV (V.lpcls A) = VG.lpcls ⟨B, properG.mpr h⟩) ∧
        Function.Surjective lift ∧ Function.Surjective liftG ∧
        Function.Surjective FR ∧ Function.Surjective FV ∧ FV.comp lift = liftG.comp FR ∧
        (∀ U : R.Obj k, ∃ W : R.Obj k, R.Iso U W ∧ IsDoublyBoundedRV 𝒪 W.1.carrier) ∧
        ∀ U : RG.Obj k, ∃ W : RG.Obj k, RG.Iso U W ∧ IsDoublyBoundedRV 𝒪 W.1.carrier := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  have dim := M.vfDimensionInputs lit hS hSmall
  have Pin := M.preparationInputs hS hSmall
  have Lin := M.liftInputs lit hS hSmall
  have laws := M.ordinaryRVProjectionLaws lit hS hSmall
  have smooth : TorsorGenericSmoothness 𝒪 M₀ := M.torsorGenericSmoothness lit hS hSmall
  obtain ⟨τ, separate⟩ := M.exists_valueSection hS hSmall
  have rdi := M.residueDifferentialInputs lit hS hSmall
  have Gin := M.gammaLiftInputs lit hS hSmall
  dsimp only
  obtain ⟨lift, liftG, FR, FV, hL, hG, hFR, hFV, hsL, hsG, hsFR, hsFV, hsq⟩ :=
    IntegrationTCVF.Section4.remark_4_29_diamond M.covarianceInputs (M.muVFInputs lit dim)
      Pin Lin laws smooth τ separate rdi Gin k
  have hrep (U : (muRVdb M₀ S).Obj k) :
      ∃ W : (muRVdb M₀ S).Obj k, (muRVdb M₀ S).Iso U W ∧ IsDoublyBoundedRV 𝒪 W.1.carrier := by
    obtain ⟨W, _, hW, hc, _, _, _, hi⟩ := IntegrationTCVF.Section4.exists_diamond_recoding
      M.d.orderedTerms laws (IntegrationTCVF.Section4.LiftInputs.rvCountableSaturation Lin) U.1 U.2
    exact ⟨⟨W, hW⟩, hi, hc⟩
  have properG {A : MuGammaVFObject M₀ S k} :=
    IntegrationTCVF.Section4.MuGammaVFObject.isProperInvariantObject_iff_pairOver
      M.covarianceInputs (M.baseVFPoints hS) (A := A)
  refine ⟨lift, liftG, FR, FV, ?_, ?_, hFR, ?_, hsL, hsG, hsFR, hsFV, hsq, hrep, ?_⟩
  · intro U W hi hc
    have hA := IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift
      M.covarianceInputs W.1 W.2 hc
    have hA := (IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver
      M.covarianceInputs (M.baseVFPoints hS) _).mp hA
    exact ⟨hA, (congrArg lift (GradedScissors.lpcls_eq_of_iso hi)).trans (hL W hc)⟩
  · intro U W hi hc
    obtain ⟨hW, h⟩ := hG W hc
    exact ⟨properG.mp hW, (congrArg liftG (GradedScissors.lpcls_eq_of_iso hi)).trans h⟩
  · intro A
    obtain ⟨h, he⟩ := hFV A
    exact ⟨properG.mp h, he⟩
  · intro U
    obtain ⟨V, hV⟩ := IntegrationTCVF.Section4.MuGammaRVObject.exists_toGamma_eq Gin U.1
    have hdb : V.toGamma.IsDoublyBounded := hV ▸ U.2
    obtain ⟨W, hi, hc⟩ := hrep ⟨V, hdb⟩
    refine ⟨⟨MuRVObject.toGamma W.1, W.2⟩, ?_, hc⟩
    change U.1.Isomorphic (MuRVObject.toGamma W.1)
    rw [← hV]
    exact MuRVObject.isomorphic_toGamma hi

/-- Lemma 4.30. A signed diamond arrow out of the signed image of a proper invariant RV-form
object gives a diamond arrow to an RV-form object over its target. -/
theorem lemma_4_30 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ {k : ℕ} {A B : MuGammaVFObject M₀ S k}, GammaDiamondHom A B →
      ∀ A' : MuVFObject M₀ S k,
      IsProperInvariantPairOver S (fromSorted A'.carrier)
        (IntegrationTCVF.Section4.MuVFObject.formExt A') →
      IntegrationTCVF.Section4.MuVFObject.toGamma A' = A →
      ∃ B' : MuVFObject M₀ S k,
        IsProperInvariantPairOver S (fromSorted B'.carrier)
          (IntegrationTCVF.Section4.MuVFObject.formExt B') ∧
        IntegrationTCVF.Section4.MuVFObject.toGamma B' = B ∧ Nonempty (DiamondHom A' B') := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A B f A' hA' hover
  have dim := M.vfDimensionInputs lit hS hSmall
  have hiff {X : MuVFObject M₀ S k} :=
    IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver
      M.covarianceInputs (M.baseVFPoints hS) (A := X)
  obtain ⟨B', hB', hforget, hg⟩ := IntegrationTCVF.Section4.lemma_4_30_hom
    M.covarianceInputs (M.muVFInputs lit dim) (M.baseVFPoints hS) f A' (hiff.mpr hA') hover
  exact ⟨B', hiff.mp hB', hforget, hg⟩

/-- **Lemma 4.31**, first part. For a definable bijection `f : A → B` between objects of `VF[1]`
(one field coordinate, finite `RV`-fibers) there are special covariant bijections `T_A`, `T_B`
in the sense of Definition 4.8 (pseudo, descending) such that `T_A(A)`, `T_B(B)` are
`RV`-pullbacks and the induced map `f^♭_↓` of their `RV`-polydisc labels is a definable
bijection commuting with `f`, a degree-preserving isomorphism of the objects of `RV[≤1]`. -/
theorem lemma_4_31 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S → IsSmallBase M.toSection2Standing S →
    ∀ {r q : ℕ} {A : Set Pts[1, r]} {B : Set Pts[1, q]},
      (∀ a : Fin 1 → K, {t | (a, t) ∈ A}.Finite) →
      (∀ b : Fin 1 → K, {t | (b, t) ∈ B}.Finite) →
      ∀ {f : Pts[1, r] → Pts[1, q]}, InjOn f A → f '' A = B →
      MixedPred (J := L) S (GraphOn A f) →
      ∃ (ra rb : ℕ) (TA : Pts[1, r] → Pts[1, ra]) (TB : Pts[1, q] → Pts[1, rb]),
        (∃ len J, IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True)
          len A (fun _ => Finset.univ) TA J) ∧
        (∃ len J, IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True)
          len B (fun _ => Finset.univ) TB J) ∧
        rvHull 𝒪 (TA '' A) = TA '' A ∧ rvHull 𝒪 (TB '' B) = TB '' B ∧
        ∃ (hU : isRVSet M₀ S (polydiscTuple '' (TA '' A)))
          (hV : isRVSet M₀ S (polydiscTuple '' (TB '' B)))
          (hUfin : ∀ s : Fin 1 → RV0 𝒪,
            {z ∈ polydiscTuple '' (TA '' A) | z ∘ Fin.castAdd ra = s}.Finite)
          (hVfin : ∀ s : Fin 1 → RV0 𝒪,
            {z ∈ polydiscTuple '' (TB '' B) | z ∘ Fin.castAdd rb = s}.Finite),
          let U := RVLeObject.ofProj (Nat.le_add_right 1 ra) _ hU hUfin
          let V := RVLeObject.ofProj (Nat.le_add_right 1 rb) _ hV hVfin
          ∃ φ : U.carrier ≃ V.carrier,
            SortedDefinableOver M₀ S.carrier (rvGraph (fun x => (φ x).val)) ∧
            (∀ u, {v | ∃ x : U.carrier, U.label x = u ∧ V.label (φ x) = v}.Finite) ∧
            (∀ v, {u | ∃ x : U.carrier, U.label x = u ∧ V.label (φ x) = v}.Finite) ∧
            (∀ x, U.label x 0 = 0 ↔ V.label (φ x) 0 = 0) ∧
            RVTaggedObject.Iso U.toTagged V.toTagged ∧
            ∀ x (hx : x ∈ A),
              (φ ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
                polydiscTuple (TB (f x)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S hS hSmall r q A B hAfin hBfin f hinj himg hf
  exact IntegrationTCVF.Section4.lemma_4_31_paper_rvLabels M.d.orderedTerms
    (M.preparationInputs hS hSmall) (M.positioningCharts lit hSmall) hAfin hBfin hinj himg hf

/-- **Lemma 4.31**, second part, for `μVF^◇[1]`. For a morphism between proper invariant
objects, the special bijections may be taken proper, with continuous foci, proper covariant,
with doubly bounded `RV`-pullbacks as images, and `f` induces a bijection of their labels. -/
theorem lemma_4_31_proper (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S → IsSmallBase M.toSection2Standing S →
    ∀ {𝒜 ℬ : MuVFObject M₀ S 1},
      IsProperInvariantPairOver S (fromSorted 𝒜.carrier)
        (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) →
      IsProperInvariantPairOver S (fromSorted ℬ.carrier)
        (IntegrationTCVF.Section4.MuVFObject.formExt ℬ) →
      ∀ f : DiamondHom 𝒜 ℬ,
      let A := fromSorted 𝒜.carrier
      let B := fromSorted ℬ.carrier
      ∃ (ra rb : ℕ) (TA : Pts[1, 𝒜.rvArity] → Pts[1, ra])
        (TB : Pts[1, ℬ.rvArity] → Pts[1, rb]),
        IsPaperProperSpecialCovariant S
          (fun {_} T D => IntegrationTCVF.Section4.Centripetal.FocusContinuousOn T D) A TA ∧
        IsPaperProperSpecialCovariant S
          (fun {_} T D => IntegrationTCVF.Section4.Centripetal.FocusContinuousOn T D) B TB ∧
        rvHull 𝒪 (TA '' A) = TA '' A ∧ rvHull 𝒪 (TB '' B) = TB '' B ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' (TA '' A)) ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' (TB '' B)) ∧
        IsDoublyBoundedRV 𝒪 (Prod.snd '' (TA '' A)) ∧
        IsDoublyBoundedRV 𝒪 (Prod.snd '' (TB '' B)) ∧
        IsProperCovariantOver S A TA ∧ IsProperCovariantOver S B TB ∧
        ∃ φ : polydiscRVMap 𝒪 '' (TA '' A) ≃ polydiscRVMap 𝒪 '' (TB '' B),
          ∀ x (hx : x ∈ A),
            (φ ⟨polydiscRVMap 𝒪 (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
              polydiscRVMap 𝒪 (TB (f.map x)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall 𝒜 ℬ h𝒜 hℬ f
  have I := M.covarianceInputs
  have pts : BaseVFPoints S := M.baseVFPoints hS
  exact IntegrationTCVF.Section4.lemma_4_31_paper_diamond I (M.muVFInputs_of_standing lit hS hSmall)
    (M.preparationInputs hS hSmall) (M.positioningCharts lit hSmall) pts
    ((IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver I pts 𝒜).mpr h𝒜)
    ((IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver I pts ℬ).mpr hℬ) f

/-- **Lemma 4.31**, second part, for `μΓVF^◇[1]`. -/
theorem lemma_4_31_proper_gamma (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S → IsSmallBase M.toSection2Standing S →
    ∀ {𝒜 ℬ : MuGammaVFObject M₀ S 1},
      IsProperInvariantGammaPairOver S (fromSorted 𝒜.carrier)
        (IntegrationTCVF.Section4.MuGammaVFObject.formExt 𝒜) →
      IsProperInvariantGammaPairOver S (fromSorted ℬ.carrier)
        (IntegrationTCVF.Section4.MuGammaVFObject.formExt ℬ) →
      ∀ f : GammaDiamondHom 𝒜 ℬ,
      let A := fromSorted 𝒜.carrier
      let B := fromSorted ℬ.carrier
      ∃ (ra rb : ℕ) (TA : Pts[1, 𝒜.rvArity] → Pts[1, ra])
        (TB : Pts[1, ℬ.rvArity] → Pts[1, rb]),
        IsPaperProperSpecialCovariant S
          (fun {_} T D => IntegrationTCVF.Section4.Centripetal.FocusContinuousOn T D) A TA ∧
        IsPaperProperSpecialCovariant S
          (fun {_} T D => IntegrationTCVF.Section4.Centripetal.FocusContinuousOn T D) B TB ∧
        rvHull 𝒪 (TA '' A) = TA '' A ∧ rvHull 𝒪 (TB '' B) = TB '' B ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' (TA '' A)) ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' (TB '' B)) ∧
        IsDoublyBoundedRV 𝒪 (Prod.snd '' (TA '' A)) ∧
        IsDoublyBoundedRV 𝒪 (Prod.snd '' (TB '' B)) ∧
        IsProperCovariantOver S A TA ∧ IsProperCovariantOver S B TB ∧
        ∃ φ : polydiscRVMap 𝒪 '' (TA '' A) ≃ polydiscRVMap 𝒪 '' (TB '' B),
          ∀ x (hx : x ∈ A),
            (φ ⟨polydiscRVMap 𝒪 (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
              polydiscRVMap 𝒪 (TB (f.map x)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall 𝒜 ℬ h𝒜 hℬ f
  have I := M.covarianceInputs
  have pts : BaseVFPoints S := M.baseVFPoints hS
  exact IntegrationTCVF.Section4.lemma_4_31_paper_gammaDiamond I
    (M.muVFInputs_of_standing lit hS hSmall)
    (M.preparationInputs hS hSmall) (M.positioningCharts lit hSmall) pts
    ((IntegrationTCVF.Section4.MuGammaVFObject.isProperInvariantObject_iff_pairOver I pts
      𝒜).mpr h𝒜)
    ((IntegrationTCVF.Section4.MuGammaVFObject.isProperInvariantObject_iff_pairOver I pts
      ℬ).mpr hℬ) f

section StandingBase

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- A standing base contains a nonzero field element of value less than one, as used in
Remark 4.27 to construct nonidentity morphisms. -/
theorem exists_small_base_element {S : SortedSubstructure M₀} (hS : IsStandingBase S) :
    ∃ c ∈ S.carrier .vf, c ≠ 0 ∧ O.valuation c < 1 := by
  obtain ⟨t, ht0, ht1⟩ := IntegrationTCVF.Section4.IsStandingBase.nontrivial hS
  obtain ⟨s, hs0, hs⟩ : ∃ s : S.carrier .rv, s.val ≠ 0 ∧ unsignedValue O s.val < 1 := by
    rcases lt_or_gt_of_ne ht1 with ht | ht
    · exact ⟨t, ht0, ht⟩
    · let args : SortedArgs (CanonicalSort O) [.rv] := Fin.cases t.val (fun i => i.elim0)
      have hinv : t.val⁻¹ ∈ S.carrier .rv :=
        S.closed .rvInv args (fun i => Fin.cases t.property (fun j => j.elim0) i)
      refine ⟨⟨t.val⁻¹, hinv⟩, ?_, ?_⟩
      · change (t.val : RV0 O)⁻¹ ≠ 0
        exact inv_ne_zero (G₀ := RV0 O) ht0
      · change unsignedValue O (t.val⁻¹) < 1
        rw [unsignedValue_inv]
        exact inv_lt_one_of_one_lt₀ ht
  obtain ⟨c, hc⟩ := IntegrationTCVF.Section4.IsStandingBase.vfGenerated hS s
  have hmap := S.inclusion.map_rv c
  rw [SortedSubstructure.inclusion_apply, SortedSubstructure.inclusion_apply,
    canonicalStructure_rvMap] at hmap
  have hr : rv O c.val = s.val := hmap.symm.trans (congrArg Subtype.val hc)
  refine ⟨c.val, c.property, fun hc0 => hs0 ?_, ?_⟩
  · rw [← hr, hc0, map_zero]
  · simpa only [← hr, unsignedValue_rv] using hs

end StandingBase

/-- Remark 4.9. Preparing the pieces for simultaneous conjugation can require different radii:
a proper covariant bijection that scales two tagged discs by different values has no pair of
single-radius preparations that makes it descend to the prepared polydisc labels. -/
theorem remark_4_9_single_radius :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      ∃ (A B : Set Pts[1, 1]) (f : Pts[1, 1] → Pts[1, 1]),
        IsProperInvariant 𝒪 A ∧ IsProperInvariant 𝒪 B ∧
        MixedPred (J := L) S (fun v t => (v, t) ∈ A) ∧
        MixedPred (J := L) S (fun v t => (v, t) ∈ B) ∧
        BijOn f A B ∧ RelativelyUnaryOn 0 A f ∧
        (∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t)) ∧ IsProperCovariantOver S A f ∧
        ¬ ∃ (qA qB : ℕ) (TA : Pts[1, 1] → Pts[1, qA]) (TB : Pts[1, 1] → Pts[1, qB]),
          IsSingleRadiusProperSpecial (S := S) A TA ∧ IsSingleRadiusProperSpecial (S := S) B TB ∧
          ∀ x ∈ A, ∀ y ∈ A, polydiscRVMap 𝒪 (TA x) = polydiscRVMap 𝒪 (TA y) ↔
            polydiscRVMap 𝒪 (TB (f x)) = polydiscRVMap 𝒪 (TB (f y)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS
  obtain ⟨c, hcS, hc0, hc⟩ := exists_small_base_element hS
  have hccS : c * c ∈ S.carrier .vf := by
    have hm := Term.realize_mem
      (S := vfReductOfSortedSubstructure 𝒪 M.d.convex 𝒫 S) F.mul
        (fun _ => c) (fun _ => hcS)
    rwa [M.d.orderedTerms.mul] at hm
  have hcpos : 0 < (𝒪).valuation c := zero_lt_iff.mpr ((map_ne_zero _).mpr hc0)
  have hcc : (𝒪).valuation (c * c) < (𝒪).valuation c := by
    rw [map_mul]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hc hcpos
  exact IntegrationTCVF.Section4.remark_4_9_single_radius_counterexample M.d.orderedTerms
    hcS hccS hc0 (mul_ne_zero hc0 hc0) hc (hcc.trans hc) hcc.ne'

/-- Remark 4.25. Proper covariant measured morphisms have proper invariant essential domains
and ranges given by the interiors of the carrier fibers. Composition matches the middle
essential sets, retains the outer ones, and preserves proper covariance and fiberwise
continuity or valuative differentiability in the sense of Definition 2.39. -/
theorem remark_4_25 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀},
      ∀ (hS : IsStandingBase S) (hSmall : IsSmallBase M.toSection2Standing S), ∀ k : ℕ,
      let dim := M.vfDimensionInputs lit hS hSmall
      (∀ {A B : MuVFObject M₀ S k} (f : A.Hom B),
        let e := f.toEssential
        let m := IntegrationTCVF.Section4.EssentialBijection.mapExt e
        IsProperCovariantOver S (fromSorted e.domain) m →
        IsProperInvariantOver S (fromSorted e.domain) ∧
          IsProperInvariantOver S (fromSorted e.range) ∧
          (∀ s, vfFiber (fromSorted e.domain) s = interior (vfFiber (fromSorted A.carrier) s)) ∧
          (∀ t, vfFiber (fromSorted e.range) t = interior (vfFiber (fromSorted B.carrier) t))) ∧
      (∀ {A B C : MuVFObject M₀ S k} (f : A.Hom B) (g : B.Hom C),
        let e := f.toEssential
        let e' := g.toEssential
        let h := (f.comp (M.muVFInputs lit dim) g).toEssential
        let mf := IntegrationTCVF.Section4.EssentialBijection.mapExt e
        let mg := IntegrationTCVF.Section4.EssentialBijection.mapExt e'
        let mh := IntegrationTCVF.Section4.EssentialBijection.mapExt h
        let Df := fromSorted e.domain
        let Dg := fromSorted e'.domain
        let Dh := fromSorted h.domain
        let endpoints := e.range = e'.domain ∧ h.domain = e.domain ∧ h.range = e'.range
        let covariance := IsProperCovariantOver S Dh mh
        IsProperCovariantOver S Df mf → IsProperCovariantOver S Dg mg →
        ((∀ s t, ContinuousOn (fiberMap mf s) (fiberDom Df mf s t)) →
          (∀ t u, ContinuousOn (fiberMap mg t) (fiberDom Dg mg t u)) →
          endpoints ∧ (∀ s u, ContinuousOn (fiberMap mh s) (fiberDom Dh mh s u)) ∧ covariance) ∧
        ((∀ s t, ∀ a ∈ fiberDom Df mf s t, ∃ l, HasValDerivAt 𝒪 (fiberMap mf s) l a) →
          (∀ t u, ∀ b ∈ fiberDom Dg mg t u, ∃ l, HasValDerivAt 𝒪 (fiberMap mg t) l b) →
          endpoints ∧
            (∀ s u, ∀ a ∈ fiberDom Dh mh s u, ∃ l, HasValDerivAt 𝒪 (fiberMap mh s) l a) ∧
            covariance)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  intro S hS hSmall k
  dsimp only
  have dim := M.vfDimensionInputs lit hS hSmall
  have I := M.covarianceInputs
  have pts : BaseVFPoints S := M.baseVFPoints hS
  refine ⟨?_, ?_⟩
  · intro A B f hf
    let e := f.toEssential
    let D := fromSorted e.domain
    let m := IntegrationTCVF.Section4.EssentialBijection.mapExt e
    have himg := (IntegrationTCVF.Section4.measured_mapExt_bijOn e).image_eq
    obtain ⟨γ, hγ, _, hrad⟩ := IntegrationTCVF.Section4.IsProperCovariantOver.exists_uniform
      I pts hf
    have fibers {s t} {a : Fin k → K} (ha : a ∈ fiberDom D m s t) :
        IsInvariant 𝒪 (fun _ => γ) (fiberDom D m s t) ∧
          IsInvariant 𝒪 (fun _ => γ) (fiberRan D m s t) := by
      have hw : Fin.append s t ∈ fiberIndex D m := by
        simpa [fiberIndex] using ⟨a, ha⟩
      obtain ⟨_, _, _, _, _, _, hd, hr⟩ := hrad _ hw
      simpa only [leftPart_append, rightPart_append] using And.intro hd hr
    have hD : IsProperInvariant 𝒪 D :=
      ⟨hf.bounded_dom, hf.doublyBounded_dom, γ, hγ, fun s =>
        (IntegrationTCVF.Section4.isInvariant_const_iff hγ).mpr fun a ha b hb => by
          have ha' : a ∈ fiberDom D m s (m (a, s)).2 := ⟨ha, rfl⟩
          exact ((IntegrationTCVF.Section4.isInvariant_const_iff hγ).mp
            (fibers ha').1 a ha' hb).1⟩
    have hR : IsProperInvariant 𝒪 (m '' D) :=
      ⟨hf.bounded_ran, hf.doublyBounded_ran, γ, hγ, fun t =>
        (IntegrationTCVF.Section4.isInvariant_const_iff hγ).mpr (by
          rintro b ⟨⟨a, s⟩, ha, hab⟩ c hc
          have ha' : a ∈ fiberDom D m s t := ⟨ha, congrArg Prod.snd hab⟩
          have hb' : b ∈ fiberRan D m s t := ⟨a, ha', congrArg Prod.fst hab⟩
          obtain ⟨a', ha', he⟩ :=
            (IntegrationTCVF.Section4.isInvariant_const_iff hγ).mp (fibers ha').2 b hb' hc
          exact ⟨(a', s), ha'.1, Prod.ext he ha'.2⟩)⟩
    exact ⟨(IntegrationTCVF.Section4.isProperInvariantOver_iff I pts).mpr
        ⟨IntegrationTCVF.Section4.mixedPred_graph_domain hf.definable, hD⟩,
      himg ▸ (IntegrationTCVF.Section4.isProperInvariantOver_iff I pts).mpr
        ⟨IntegrationTCVF.Section4.mixedPred_image hf.definable, hR⟩,
      IntegrationTCVF.Section4.measured_eq_interior I e hD,
      IntegrationTCVF.Section4.measured_eq_interior I e.symm (himg ▸ hR)⟩
  · intro A B C f g hf hg
    have hgraph := IntegrationTCVF.Section4.measured_mapExt_graph
      (f.comp (M.muVFInputs lit dim) g).toEssential
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    have hcont {r r' : ℕ} {D : Set Pts[k, r]} {m : Pts[k, r] → Pts[k, r']}
        (h : ∀ s t, ∀ a ∈ fiberDom D m s t, ∃ l, HasValDerivAt 𝒪 (fiberMap m s) l a) :
        ∀ s t, ContinuousOn (fiberMap m s) (fiberDom D m s t) := by
      intro s t a ha
      obtain ⟨l, hl⟩ := h s t a ha
      exact (IntegrationTCVF.Section4.HasValDerivAt.continuousAt hc0 hc hl).continuousWithinAt
    constructor
    · intro hfc hgc
      have hf' := (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
        I pts hf.definable hfc).mp hf
      have hg' := (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
        I pts hg.definable hgc).mp hg
      obtain ⟨hmid, hd, hr, hc, hcov⟩ :=
        IntegrationTCVF.Section4.EssentialBijection.comp_continuous_properCovariant
          I dim A.definable B.definable C.definable f.toEssential g.toEssential hf' hg' hfc hgc
      exact ⟨⟨hmid, hd, hr⟩, hc,
        (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
          I pts hgraph hc).mpr hcov⟩
    · intro hfd hgd
      have hf' := (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
        I pts hf.definable (hcont hfd)).mp hf
      have hg' := (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
        I pts hg.definable (hcont hgd)).mp hg
      obtain ⟨hmid, hd, hr, hderiv, hcov⟩ :=
        IntegrationTCVF.Section4.EssentialBijection.comp_valuativelyDifferentiable_properCovariant
          I dim A.definable B.definable C.definable f.toEssential g.toEssential hf' hg' hfd hgd
      exact ⟨⟨hmid, hd, hr⟩, hderiv,
        (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
          I pts hgraph (hcont hderiv)).mpr hcov⟩

/-- Remark 4.27 for `μVF^◇[k]`. Diamond morphisms are continuous proper covariant
bijections of the carriers and have inverse diamond morphisms. The carrier maps satisfy
the groupoid laws, and in every degree there is a nonidentity endomorphism. -/
theorem remark_4_27 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀},
      ∀ (hS : IsStandingBase S) (hSmall : IsSmallBase M.toSection2Standing S), ∀ k : ℕ,
      let dim := M.vfDimensionInputs lit hS hSmall
      let proper {A : MuVFObject M₀ S k} :=
        IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver
          M.covarianceInputs (M.baseVFPoints hS) (A := A)
      (∀ {A B : MuVFObject M₀ S k},
        IsProperInvariantPairOver S (fromSorted B.carrier)
          (IntegrationTCVF.Section4.MuVFObject.formExt B) →
        ∀ f : DiamondHom A B,
          let D := fromSorted A.carrier
          let R := fromSorted B.carrier
          BijOn f.map D R ∧
            (∀ s t, ContinuousOn (fiberMap f.map s) (fiberDom D f.map s t)) ∧
            IsProperCovariantOver S D f.map ∧
            ∃ g : DiamondHom B A,
              (∀ x ∈ D, g.map (f.map x) = x) ∧ ∀ y ∈ R, f.map (g.map y) = y) ∧
      (∀ {A B C D : MuVFObject M₀ S k} (f : DiamondMor A B)
        (g : DiamondMor B C) (h : DiamondMor C D),
        IntegrationTCVF.Section4.DiamondMor.comp
            (IntegrationTCVF.Section4.DiamondMor.comp f g) h =
          IntegrationTCVF.Section4.DiamondMor.comp f
            (IntegrationTCVF.Section4.DiamondMor.comp g h)) ∧
      (∀ {A B : MuVFObject M₀ S k}
        (hA : IsProperInvariantPairOver S (fromSorted A.carrier)
          (IntegrationTCVF.Section4.MuVFObject.formExt A))
        (hB : IsProperInvariantPairOver S (fromSorted B.carrier)
          (IntegrationTCVF.Section4.MuVFObject.formExt B))
        (f : DiamondMor A B),
        let idA := IntegrationTCVF.Section4.DiamondMor.id A (proper.mpr hA)
        let idB := IntegrationTCVF.Section4.DiamondMor.id B (proper.mpr hB)
        let g := IntegrationTCVF.Section4.DiamondMor.symm
          M.covarianceInputs (M.muVFInputs lit dim) (proper.mpr hB) f
        IntegrationTCVF.Section4.DiamondMor.comp idA f = f ∧
          IntegrationTCVF.Section4.DiamondMor.comp f idB = f ∧
          IntegrationTCVF.Section4.DiamondMor.comp f g = idA ∧
          IntegrationTCVF.Section4.DiamondMor.comp g f = idB) ∧
      (∃ (A : MuVFObject M₀ S k)
        (hA : IsProperInvariantPairOver S (fromSorted A.carrier)
          (IntegrationTCVF.Section4.MuVFObject.formExt A))
        (f : DiamondMor A A), f ≠ IntegrationTCVF.Section4.DiamondMor.id A (proper.mpr hA)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  dsimp only
  have dim := M.vfDimensionInputs lit hS hSmall
  have I := M.covarianceInputs
  have Idim := M.muVFInputs lit dim
  have proper {A : MuVFObject M₀ S k} :=
    IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_iff_pairOver
      I (M.baseVFPoints hS) (A := A)
  refine ⟨?_, fun f g h => IntegrationTCVF.Section4.DiamondMor.comp_assoc f g h, ?_, ?_⟩
  · intro A B hB f
    have hgraph : MixedPred (J := L) S (GraphOn (fromSorted A.carrier) f.map) := by
      clear hB
      rcases f with ⟨_, p⟩
      induction p with
      | refl A hA =>
        exact (IntegrationTCVF.Section4.diamond_identity_properties I
          (IntegrationTCVF.Section4.mixedPred_of_sorted
            IntegrationTCVF.Section4.mem_fromSorted_iff A.definable) hA.1).1
      | @cons A _ _ g _ step _ ih =>
        have hg : MixedPred (J := L) S (GraphOn (step.map '' fromSorted A.carrier) g) :=
          step.image.symm ▸ ih
        exact IntegrationTCVF.Section4.mixedPred_graph_comp (f := step.map) (g := g) step.graph hg
    obtain ⟨hc, hcov⟩ :=
      IntegrationTCVF.Section4.DiamondHom.continuous_properCovariant I f
    have hB := proper.mpr hB
    exact ⟨IntegrationTCVF.Section4.DiamondHom.bijOn f, hc,
      (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
        I (M.baseVFPoints hS) hgraph hc).mpr hcov,
      IntegrationTCVF.Section4.DiamondHom.symm I Idim hB f,
      IntegrationTCVF.Section4.DiamondHom.symm_map I Idim hB f⟩
  · intro A B hA hB f
    have hA := proper.mpr hA
    have hB := proper.mpr hB
    exact ⟨IntegrationTCVF.Section4.DiamondMor.id_comp hA f,
      IntegrationTCVF.Section4.DiamondMor.comp_id hB f,
      IntegrationTCVF.Section4.DiamondMor.comp_symm I Idim hA hB f,
      IntegrationTCVF.Section4.DiamondMor.symm_comp I Idim hB f⟩
  · obtain ⟨A, hA, f, x, hx, hne⟩ :
        ∃ (A : MuVFObject M₀ S k) (_ : MuVFObject.IsProperInvariantObject A)
          (f : DiamondHom A A), ∃ x ∈ fromSorted A.carrier, f.map x ≠ x := by
      cases k with
      | zero => exact IntegrationTCVF.Section4.exists_nontrivial_diamondHom_zero I
      | succ k =>
        obtain ⟨c, hcS, hc0, hc⟩ := exists_small_base_element hS
        exact IntegrationTCVF.Section4.exists_nontrivial_diamondHom I (Nat.succ_pos k) hcS hc0 hc
    refine ⟨A, proper.mp hA, IntegrationTCVF.Section4.DiamondMor.mk f, fun h => ?_⟩
    have he : (IntegrationTCVF.Section4.DiamondHom.setoid A A).r f
        (IntegrationTCVF.Section4.DiamondHom.id A hA) := Quotient.exact h
    exact hne (he hx)

/-- Remark 4.27 for `μΓVF^◇[k]`. Diamond morphisms are continuous proper covariant
bijections of the carriers and have inverse diamond morphisms. The carrier maps satisfy
the groupoid laws, and in every degree there is a nonidentity endomorphism. -/
theorem remark_4_27_gamma (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀},
      ∀ (hS : IsStandingBase S) (hSmall : IsSmallBase M.toSection2Standing S), ∀ k : ℕ,
      let dim := M.vfDimensionInputs lit hS hSmall
      let proper {A : MuGammaVFObject M₀ S k} :=
        IntegrationTCVF.Section4.MuGammaVFObject.isProperInvariantObject_iff_pairOver
          M.covarianceInputs (M.baseVFPoints hS) (A := A)
      (∀ {A B : MuGammaVFObject M₀ S k},
        IsProperInvariantGammaPairOver S (fromSorted B.carrier)
          (IntegrationTCVF.Section4.MuGammaVFObject.formExt B) →
        ∀ f : GammaDiamondHom A B,
          let D := fromSorted A.carrier
          let R := fromSorted B.carrier
          BijOn f.map D R ∧
            (∀ s t, ContinuousOn (fiberMap f.map s) (fiberDom D f.map s t)) ∧
            IsProperCovariantOver S D f.map ∧
            ∃ g : GammaDiamondHom B A,
              (∀ x ∈ D, g.map (f.map x) = x) ∧ ∀ y ∈ R, f.map (g.map y) = y) ∧
      (∀ {A B C D : MuGammaVFObject M₀ S k} (f : GammaDiamondMor A B)
        (g : GammaDiamondMor B C) (h : GammaDiamondMor C D),
        IntegrationTCVF.Section4.GammaDiamondMor.comp
            (IntegrationTCVF.Section4.GammaDiamondMor.comp f g) h =
          IntegrationTCVF.Section4.GammaDiamondMor.comp f
            (IntegrationTCVF.Section4.GammaDiamondMor.comp g h)) ∧
      (∀ {A B : MuGammaVFObject M₀ S k}
        (hA : IsProperInvariantGammaPairOver S (fromSorted A.carrier)
          (IntegrationTCVF.Section4.MuGammaVFObject.formExt A))
        (hB : IsProperInvariantGammaPairOver S (fromSorted B.carrier)
          (IntegrationTCVF.Section4.MuGammaVFObject.formExt B))
        (f : GammaDiamondMor A B),
        let idA := IntegrationTCVF.Section4.GammaDiamondMor.id A (proper.mpr hA)
        let idB := IntegrationTCVF.Section4.GammaDiamondMor.id B (proper.mpr hB)
        let g := IntegrationTCVF.Section4.GammaDiamondMor.symm
          M.covarianceInputs (M.muVFInputs lit dim) (proper.mpr hB) f
        IntegrationTCVF.Section4.GammaDiamondMor.comp idA f = f ∧
          IntegrationTCVF.Section4.GammaDiamondMor.comp f idB = f ∧
          IntegrationTCVF.Section4.GammaDiamondMor.comp f g = idA ∧
          IntegrationTCVF.Section4.GammaDiamondMor.comp g f = idB) ∧
      (∃ (A : MuGammaVFObject M₀ S k)
        (hA : IsProperInvariantGammaPairOver S (fromSorted A.carrier)
          (IntegrationTCVF.Section4.MuGammaVFObject.formExt A))
        (f : GammaDiamondMor A A),
        f ≠ IntegrationTCVF.Section4.GammaDiamondMor.id A (proper.mpr hA)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  dsimp only
  have dim := M.vfDimensionInputs lit hS hSmall
  have I := M.covarianceInputs
  have Idim := M.muVFInputs lit dim
  have proper {A : MuGammaVFObject M₀ S k} :=
    IntegrationTCVF.Section4.MuGammaVFObject.isProperInvariantObject_iff_pairOver
      I (M.baseVFPoints hS) (A := A)
  refine ⟨?_, fun f g h => IntegrationTCVF.Section4.GammaDiamondMor.comp_assoc f g h, ?_, ?_⟩
  · intro A B hB f
    have hgraph : MixedPred (J := L) S (GraphOn (fromSorted A.carrier) f.map) := by
      clear hB
      rcases f with ⟨_, p⟩
      induction p with
      | refl A hA =>
        exact (IntegrationTCVF.Section4.diamond_identity_properties I
          (IntegrationTCVF.Section4.mixedPred_of_sorted
            IntegrationTCVF.Section4.mem_fromSorted_iff A.definable) hA.1).1
      | @cons A _ _ g _ step _ ih =>
        have hg : MixedPred (J := L) S (GraphOn (step.map '' fromSorted A.carrier) g) :=
          step.image.symm ▸ ih
        exact IntegrationTCVF.Section4.mixedPred_graph_comp (f := step.map) (g := g) step.graph hg
    obtain ⟨hc, hcov⟩ :=
      IntegrationTCVF.Section4.GammaDiamondHom.continuous_properCovariant I f
    have hB := proper.mpr hB
    exact ⟨IntegrationTCVF.Section4.GammaDiamondHom.bijOn f, hc,
      (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant
        I (M.baseVFPoints hS) hgraph hc).mpr hcov,
      IntegrationTCVF.Section4.GammaDiamondHom.symm I Idim hB f,
      IntegrationTCVF.Section4.GammaDiamondHom.symm_map I Idim hB f⟩
  · intro A B hA hB f
    have hA := proper.mpr hA
    have hB := proper.mpr hB
    exact ⟨IntegrationTCVF.Section4.GammaDiamondMor.id_comp hA f,
      IntegrationTCVF.Section4.GammaDiamondMor.comp_id hB f,
      IntegrationTCVF.Section4.GammaDiamondMor.comp_symm I Idim hA hB f,
      IntegrationTCVF.Section4.GammaDiamondMor.symm_comp I Idim hB f⟩
  · obtain ⟨A, hA, f, x, hx, hne⟩ :
        ∃ (A : MuGammaVFObject M₀ S k) (_ : MuGammaVFObject.IsProperInvariantObject A)
          (f : GammaDiamondHom A A), ∃ x ∈ fromSorted A.carrier, f.map x ≠ x := by
      cases k with
      | zero => exact IntegrationTCVF.Section4.exists_nontrivial_gammaDiamondHom_zero I
      | succ k =>
        obtain ⟨c, hcS, hc0, hc⟩ := exists_small_base_element hS
        exact IntegrationTCVF.Section4.exists_nontrivial_gammaDiamondHom I
          (Nat.succ_pos k) hcS hc0 hc
    refine ⟨A, proper.mp hA, IntegrationTCVF.Section4.GammaDiamondMor.mk f, fun h => ?_⟩
    have he : (IntegrationTCVF.Section4.GammaDiamondHom.setoid A A).r f
        (IntegrationTCVF.Section4.GammaDiamondHom.id A hA) := Quotient.exact h
    exact hne (he hx)

end IntegrationTCVF.Section4.Paper
