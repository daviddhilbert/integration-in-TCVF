module

public import TCVFSection4.PaperSetting
public import TCVFSection4.CentripetalGeometry
public import TCVFSection4.CentripetalImage
public import TCVFSection4.DiamondSquare
public import TCVFSection4.DifferentiableLift
public import TCVFSection4.DiamondHomCovariance
public import TCVFSection4.DiamondNontrivial
public import TCVFSection4.FormGraph
public import TCVFSection4.LiftCompletion
public import TCVFSection4.MeasuredLift
public import TCVFSection4.PaperForms
public import TCVFSection4.PrescribedDerivative
public import TCVFSection4.ValuativeComposition
import all TCVFSection4.DiamondHomCovariance
import all TCVFSection4.DiamondMorphisms
import all TCVFSection4.FormGraph
import all Section4.Objects

/-!
# Paper statements for Section 4

* Definition 4.1 is encoded by `SameClass`, `IsCovariant`, `IsInvariant`, `isInvariant_iff`,
  `fiberDom`, `fiberMap`, and `fiberRan`.
* Convention 4.7 is encoded by `regularize`, `regularize_injective`, and
  `IsProperInvariant.regularize`.
* Terminology 4.14 names finite-disc modification (FMT), used in `CenterReplacement` and
  `exists_continuous_centers`.
* Definition 4.16 is encoded by `liftFieldObject`, `liftGradedLE`, `liftGraded`,
  `MuRVObject.lift`, `MuGammaRVObject.lift`, `muLiftGraded`, and `muGammaLiftGraded`.
* Definition 4.26 is encoded by `DiamondStep`, `GammaDiamondStep`, `DiamondHom`, and
  `GammaDiamondHom`, with proper invariant objects in the two diamond presentations.

Items 4.2, 4.8, 4.12, 4.13, 4.18, 4.21, 4.22, 4.24, and 4.31 are stated elsewhere later.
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

/-- For maps agreeing on their domain, the tuple radii satisfy the same conditions. -/
private theorem tuple_covariance_congr {n m n' m' : ℕ}
    {A : Set Pts[n, m]} {f g : Pts[n, m] → Pts[n', m']}
    (he : EqOn f g A) (hf : IsProperCovariantTuple (L := L) O P A f) :
    IsProperCovariantTuple (L := L) O P A g := by
  have hd s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).1
  have hm s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.1
  have hr s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.2
  have hi : fiberIndex A f = fiberIndex A g := by ext u; simp only [fiberIndex, hd]
  obtain ⟨α, β, hα, hβ, h⟩ := hf.radii
  refine ⟨hf.bounded_dom, he.image_eq ▸ hf.bounded_ran, hf.doublyBounded_dom,
    he.image_eq ▸ hf.doublyBounded_ran, α, β, fun i => hi ▸ hα i, fun j => hi ▸ hβ j,
    fun u hu => ?_⟩
  obtain ⟨hαu, hβu, hcov, hD, hR⟩ := h u (hi.symm ▸ hu)
  rw [hd] at hcov hD
  rw [hr] at hR
  refine ⟨hαu, hβu, ?_, hD, hR⟩
  intro a ha b hb hab
  rw [← hm _ _ ha, ← hm _ _ hb]
  exact hcov a ha b hb hab

/-- A finite family of positive radii has a common positive lower bound. -/
private theorem finite_radius_bound {I : Type} [Fintype I] (d : I → O.ValueGroup)
    (hd : ∀ i, 0 < d i) : ∃ δ > 0, ∀ i, δ ≤ d i := by
  classical
  let e : Option I → O.ValueGroup := fun i => i.elim 1 d
  have hn : (Finset.univ : Finset (Option I)).Nonempty := ⟨none, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hn e, ?_, fun i => Finset.inf'_le _ (Finset.mem_univ (some i))⟩
  apply Finset.inf'_induction hn e (p := fun x : O.ValueGroup => 0 < x)
  · intro a ha b hb
    exact lt_min ha hb
  · rintro (_ | i) _
    · exact zero_lt_one
    · exact hd i

/-- The projections to source and image of tuple covariance have uniform invariance radii. -/
private theorem tuple_covariance_endpoints
    (I : CovarianceInputs (L := L) O P F) {n m n' m' : ℕ}
    {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']}
    (h : IsProperCovariantTuple (L := L) O P A f) :
    IsProperInvariant O A ∧ IsProperInvariant O (f '' A) := by
  classical
  obtain ⟨α, β, hα, hβ, hr⟩ := h.radii
  have hU := IntegrationTCVF.Section4.isDoublyBoundedRV_fiberIndex
    h.doublyBounded_dom h.doublyBounded_ran
  have bound {k : ℕ} (r : (Fin (m + m') → RV0 O) → Fin k → O.ValueGroup)
      (hdef : ∀ j, ValueGraphDefinable (L := L) O P (fiberIndex A f) (fun u => r u j))
      (hnz : ∀ u ∈ fiberIndex A f, ∀ j, r u j ≠ 0) :
      ∃ δ > 0, ∀ u ∈ fiberIndex A f, ∀ j, δ ≤ r u j := by
    have hb (j : Fin k) : ∃ d > 0, ∀ u ∈ fiberIndex A f, d ≤ r u j := by
      obtain ⟨d, hd, hbound⟩ := I.value_bound _ _ hU (fun u hu => hnz u hu j) (hdef j)
      exact ⟨d, zero_lt_iff.mpr hd, fun u hu => (hbound _ ⟨u, hu, rfl⟩ ()).1⟩
    choose d hd hbound using hb
    obtain ⟨δ, hδ, hδd⟩ := finite_radius_bound d hd
    exact ⟨δ, hδ, fun u hu j => (hδd j).trans (hbound j u hu)⟩
  obtain ⟨a, ha, hab⟩ := bound α hα (fun u hu => (hr u hu).1)
  obtain ⟨b, hb, hbb⟩ := bound β hβ (fun u hu => (hr u hu).2.1)
  have fibers {s : Fin m → RV0 O} {t : Fin m' → RV0 O} {x : Fin n → K}
      (hx : x ∈ fiberDom A f s t) :
      IsInvariant O (fun _ => a) (fiberDom A f s t) ∧
        IsInvariant O (fun _ => b) (fiberRan A f s t) := by
    have hu : Fin.append s t ∈ fiberIndex A f := by simpa [fiberIndex] using ⟨x, hx⟩
    obtain ⟨_, _, _, hD, hR⟩ := hr _ hu
    rw [leftPart_append, rightPart_append] at hD hR
    exact ⟨IntegrationTCVF.Section4.IsInvariant.mono hD (hab _ hu),
      IntegrationTCVF.Section4.IsInvariant.mono hR (hbb _ hu)⟩
  refine ⟨⟨h.bounded_dom, h.doublyBounded_dom, a, ha.ne', fun s => ?_⟩,
    ⟨h.bounded_ran, h.doublyBounded_ran, b, hb.ne', fun t => ?_⟩⟩
  · apply (IntegrationTCVF.Section4.isInvariant_const_iff ha.ne').mpr
    intro x hx y hy
    have hxD : x ∈ fiberDom A f s (f (x, s)).2 := ⟨hx, rfl⟩
    exact ((IntegrationTCVF.Section4.isInvariant_const_iff ha.ne').mp (fibers hxD).1
      x hxD hy).1
  · apply (IntegrationTCVF.Section4.isInvariant_const_iff hb.ne').mpr
    rintro y ⟨⟨x, s⟩, hx, hxy⟩ z hz
    have hxD : x ∈ fiberDom A f s t := ⟨hx, congrArg Prod.snd hxy⟩
    have hyR : y ∈ fiberRan A f s t := ⟨x, hxD, congrArg Prod.fst hxy⟩
    obtain ⟨w, hw, hwz⟩ :=
      (IntegrationTCVF.Section4.isInvariant_const_iff hb.ne').mp (fibers hxD).2 y hyR hz
    exact ⟨(w, s), hw.1, Prod.ext hwz hw.2⟩

/-- The continuous tuple-to-scalar comparison applies to a definable graph on its domain. -/
private theorem scalar_covariance_of_tuple {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {n m n' m' : ℕ}
    {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']}
    (hf : MixedPred (J := L) S (GraphOn A f))
    (hc : letI := Preorder.topology K
      ∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t))
    (ht : IsProperCovariantTuple (L := L) O P A f) :
    IsProperCovariant (L := L) O P A f := by
  letI := Preorder.topology K
  obtain ⟨g, he, hg⟩ := totalize_graph I.section2.terms hf
  have hAt := IntegrationTCVF.Section4.MixedPred.toTop
    (IntegrationTCVF.Section4.mixedPred_graph_domain hf)
  have hgt := IntegrationTCVF.Section4.MixedPred.toTop hg
  have ht' := tuple_covariance_congr he.symm ht
  obtain ⟨hAi, hBi⟩ := tuple_covariance_endpoints I ht'
  have hc' s t : ContinuousOn (fiberMap g s) (fiberDom A g s t) := by
    obtain ⟨hd, hm, _⟩ := IntegrationTCVF.Section4.diamond_fiber_eqOn he s t
    exact hd.symm ▸ (hc s t).congr hm
  exact scalar_covariance_congr he
    ((IntegrationTCVF.Section4.isProperCovariant_iff_tuple I hAt hgt hAi hBi hc').mpr ht')

/-- The form graph on its domain, expressed as a mixed map with zero field output arity. -/
private theorem form_value_graph {S : SortedSubstructure M₀} {n m : ℕ}
    {A : Set Pts[n, m]} {ω : Pts[n, m] → RV0 O}
    (hω : MixedPred (J := L) S (I := Fin n) (R := Fin m ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ A ∧ t (Sum.inr 0) = ω (v, t ∘ Sum.inl))) :
    MixedPred (J := L) S (GraphOn A (formValue ω)) := by
  refine (hω.comap Sum.inl id).congr fun v t => ?_
  exact and_congr_right fun _ =>
    ⟨fun he => Prod.ext (Subsingleton.elim _ _) (funext fun j => by
      rw [Fin.fin_one_eq_zero j]
      exact he.symm), fun he => (congrFun (congrArg Prod.snd he) 0).symm⟩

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

set_option quotPrecheck false in
local notation "BaseRadii[" S ", " A ", " f "]" =>
  (∃ a ∈ SortedSubstructure.carrier S TCsort.vf, ∃ b ∈ SortedSubstructure.carrier S TCsort.vf,
    a ≠ 0 ∧ b ≠ 0 ∧ ∀ s t,
    IsInvariant 𝒪 (fun _ => (𝒪).valuation a) (fiberDom A f s t) ∧
    IsInvariant 𝒪 (fun _ => (𝒪).valuation b) (fiberRan A f s t) ∧
    IsCovariant 𝒪 (fun _ => (𝒪).valuation a) (fun _ => (𝒪).valuation b)
      (fiberDom A f s t) (fiberMap f s))

/-- Lemma 4.3. With the stated bounds, clopen field fibers are equivalent to proper invariance
with a radius represented in the base. -/
theorem lemma_4_3 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S → ∀ {n m : ℕ} {A : Set Pts[n, m]},
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
      IsBoundedVF 𝒪 (Prod.fst '' A) → IsDoublyBoundedRV 𝒪 (Prod.snd '' A) →
      ((∃ c ∈ S.carrier .vf, c ≠ 0 ∧
        ∀ t, IsInvariant 𝒪 (fun _ : Fin n => (𝒪).valuation c) (vfFiber A t)) ↔
        ∀ t, IsClopen (vfFiber A t)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS n m A hA hb hdb
  have h := IntegrationTCVF.Section4.isProperInvariant_iff_isClopen M.covarianceInputs
    (IntegrationTCVF.Section4.MixedPred.toTop hA) hb hdb
  refine ⟨?_, ?_⟩
  · rintro ⟨c, _, hc, hinv⟩
    exact h.mp ⟨hb, hdb, (𝒪).valuation c, (map_ne_zero _).mpr hc, hinv⟩
  · intro hcl
    obtain ⟨γ, hγ, hinv⟩ := (h.mpr hcl).radius
    obtain ⟨c, hc⟩ := (𝒪).valuation_surjective γ
    exact IntegrationTCVF.Section4.exists_base_point_ne_zero (M.baseVFPoints hS)
      M.d.orderedTerms (IntegrationTCVF.Section4.mixedPred_isInvariant_radius M.d.orderedTerms hA)
      ⟨c, (map_ne_zero _).mp (hc.symm ▸ hγ), hc.symm ▸ hinv⟩

/-- Lemma 4.4. Proper invariance is preserved by intersection, difference, and complement
inside the RV-hull. -/
theorem lemma_4_4 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S → ∀ {n m : ℕ} {A B : Set Pts[n, m]},
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
      MixedPred (J := L) S (fun v t => (v, t) ∈ B) →
      IsProperInvariant 𝒪 A → IsProperInvariant 𝒪 B →
      IsProperInvariant 𝒪 (A ∩ B) ∧ IsProperInvariant 𝒪 (rvHull 𝒪 A \ A) ∧
        IsProperInvariant 𝒪 (B \ A) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S _ n m A B _ _ hA hB
  exact ⟨IntegrationTCVF.Section4.IsProperInvariant.inter hA hB,
      IntegrationTCVF.Section4.IsProperInvariant.rvHull_diff hA,
      IntegrationTCVF.Section4.IsProperInvariant.diff hA hB⟩


/-- A continuous proper covariant map with definable graph admits common source and target
radii represented in the base. -/
private theorem base_covariance_radii :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m n' m' : ℕ} {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']},
      MixedPred (J := L) S (GraphOn A f) →
      (∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t)) →
      IsProperCovariant (L := L) 𝒪 𝒫 A f →
      BaseRadii[S, A, f] := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  intro S hS n m n' m' A f hf hc h
  have I := M.covarianceInputs
  have hF := M.d.orderedTerms
  have hcl := IntegrationTCVF.Section4.diamond_fibers_clopen I h
  have hidx := IntegrationTCVF.Section4.isDoublyBoundedRV_fiberIndex
    h.doublyBounded_dom h.doublyBounded_ran
  let R : Set Pts[n', m + m'] :=
    {x | x.1 ∈ fiberRan A f (leftPart x.2) (rightPart x.2)}
  let join : Fin m ⊕ Fin m' → Fin (m + m') := Sum.elim (Fin.castAdd m') (Fin.natAdd m)
  have hR : MixedPred (J := L) S (fun v t => (v, t) ∈ R) := by
    have hh := (hf.comap (Sum.elim Sum.inr Sum.inl) join).exists_vf (I := Fin n') (Y := Fin n)
    refine hh.congr fun v t => ?_
    change (∃ a, (a, leftPart t) ∈ A ∧ f (a, leftPart t) = (v, rightPart t)) ↔ _
    exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ⟨ha, congrArg Prod.snd e⟩, congrArg Prod.fst e⟩,
      fun ⟨a, ha, e⟩ => ⟨a, ha.1, Prod.ext e ha.2⟩⟩
  have hRbd : IsBoundedVF 𝒪 (Prod.fst '' R) := by
    obtain ⟨d, hd, hb⟩ := (isBoundedVF_iff _).mp h.bounded_ran
    refine (isBoundedVF_iff _).mpr ⟨d, hd, ?_⟩
    rintro v ⟨⟨w, t⟩, hw, e⟩ j
    change w = v at e
    obtain ⟨a, ha, hae⟩ := hw
    change fiberMap f (leftPart t) a = w at hae
    rw [← e, ← hae]
    exact hb _ ⟨_, ⟨_, ha.1, rfl⟩, rfl⟩ j
  have hRdb : IsDoublyBoundedRV 𝒪 (Prod.snd '' R) := by
    obtain ⟨d, hd, hb⟩ := (isDoublyBoundedRV_iff _).mp hidx
    refine (isDoublyBoundedRV_iff _).mpr ⟨d, hd, ?_⟩
    rintro t ⟨⟨w, z⟩, ⟨a, ha, _⟩, e⟩ j
    change z = t at e
    subst t
    exact hb z ⟨a, ha⟩ j
  obtain ⟨b, hbS, hb, hbR⟩ :=
    (lemma_4_3 M hS hR hRbd hRdb).mpr (fun u => (hcl (leftPart u) (rightPart u)).2)
  let take (v : Fin (n + n) → K) := v ∘ Fin.castAdd n
  let drop (v : Fin (n + n) → K) := v ∘ Fin.natAdd n
  let C : Set Pts[n + n, m + m'] := {x |
    take x.1 ∈ fiberDom A f (leftPart x.2) (rightPart x.2) ∧
    drop x.1 ∈ fiberDom A f (leftPart x.2) (rightPart x.2) ∧
      ∀ j, (𝒪).valuation ((fiberMap f (leftPart x.2) (take x.1)) j -
        (fiberMap f (leftPart x.2) (drop x.1)) j) < (𝒪).valuation b}
  have hC : MixedPred (J := L) S (fun v t => (v, t) ∈ C) := by
    let Y := Fin n' ⊕ (Fin n' ⊕ Unit)
    let U := Fin (n + n) ⊕ Y
    let i : Fin n' → U := Sum.inr ∘ Sum.inl
    let j : Fin n' → U := Sum.inr ∘ Sum.inr ∘ Sum.inl
    let p : U := Sum.inr (Sum.inr (Sum.inr ()))
    have hp : MixedPred (J := L) S (I := U) (R := Fin (m + m'))
        (fun v _ => v p = b) :=
      SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
        (Var := VRVars U (Fin (m + m'))) .vf p ⟨b, hbS⟩
    have hv := MixedPred.iInter fun l : Fin n' =>
      IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (S := S)
        (R := Fin (m + m')) (i l) (j l) p
    have hx := hf.comap (Sum.elim (Sum.inl ∘ Fin.castAdd n) i) join
    have hy := hf.comap (Sum.elim (Sum.inl ∘ Fin.natAdd n) j) join
    refine ((hx.and (hy.and (hp.and hv))).exists_vf (I := Fin (n + n)) (Y := Y)).congr
      fun v t => ?_
    constructor
    · rintro ⟨w, ⟨hx, ex⟩, ⟨hy, ey⟩, ep, hv⟩
      change f (take v, leftPart t) = (w ∘ Sum.inl, rightPart t) at ex
      change f (drop v, leftPart t) = (w ∘ Sum.inr ∘ Sum.inl, rightPart t) at ey
      refine ⟨⟨hx, congrArg Prod.snd ex⟩, ⟨hy, congrArg Prod.snd ey⟩, fun l => ?_⟩
      change w (Sum.inr (Sum.inr ())) = b at ep
      have he := hv l
      change (𝒪).valuation (w (Sum.inl l) - w (Sum.inr (Sum.inl l))) <
        (𝒪).valuation (w (Sum.inr (Sum.inr ()))) at he
      simpa only [fiberMap, congrArg Prod.fst ex, congrArg Prod.fst ey, ep, Function.comp_apply]
        using he
    · rintro ⟨hx, hy, hv⟩
      exact ⟨Sum.elim (fiberMap f (leftPart t) (take v))
        (Sum.elim (fiberMap f (leftPart t) (drop v)) (fun _ => b)),
        ⟨hx.1, Prod.ext rfl hx.2⟩, ⟨hy.1, Prod.ext rfl hy.2⟩, rfl, hv⟩
  have hCbd : IsBoundedVF 𝒪 (Prod.fst '' C) := by
    obtain ⟨d, hd, hb⟩ := (isBoundedVF_iff _).mp h.bounded_dom
    refine (isBoundedVF_iff _).mpr ⟨d, hd, ?_⟩
    rintro v ⟨⟨w, t⟩, ⟨hx, hy, _⟩, e⟩
    change w = v at e
    subst v
    exact Fin.addCases (fun j => hb _ ⟨_, hx.1, rfl⟩ j) (fun j => hb _ ⟨_, hy.1, rfl⟩ j)
  have hCdb : IsDoublyBoundedRV 𝒪 (Prod.snd '' C) := by
    obtain ⟨d, hd, hb⟩ := (isDoublyBoundedRV_iff _).mp hidx
    refine (isDoublyBoundedRV_iff _).mpr ⟨d, hd, ?_⟩
    rintro t ⟨⟨w, z⟩, ⟨hx, _, _⟩, e⟩ j
    change z = t at e
    subst t
    exact hb z ⟨_, hx⟩ j
  have hβ := (map_ne_zero (𝒪).valuation).mpr hb
  have hCcl t : IsClopen (vfFiber C t) := by
    let D := fiberDom A f (leftPart t) (rightPart t)
    let W : Set (Fin (n + n) → K) := take ⁻¹' D ∩ drop ⁻¹' D
    let g : (Fin (n + n) → K) → Fin n' → K := fun v =>
      fiberMap f (leftPart t) (take v) - fiberMap f (leftPart t) (drop v)
    have hl : Continuous take :=
      continuous_pi fun i => continuous_apply (Fin.castAdd n i)
    have hr : Continuous drop :=
      continuous_pi fun i => continuous_apply (Fin.natAdd n i)
    have hD := (hcl (leftPart t) (rightPart t)).1
    have hW : IsClopen W := (hD.preimage hl).inter (hD.preimage hr)
    have hg : ContinuousOn g W :=
      ((hc _ _).comp hl.continuousOn (fun _ hx => hx.1)).sub
        ((hc _ _).comp hr.continuousOn (fun _ hx => hx.2))
    obtain ⟨c, hc0, hcv⟩ := I.section2.nontrivial
    have hP : IsClopen (openPolydisc 𝒪 (0 : Fin n' → K) ((𝒪).valuation b)) := by
      refine ⟨?_, IntegrationTCVF.Section4.isOpen_openPolydisc hc0 hcv _ hβ⟩
      rw [openPolydisc_eq_pi]
      exact isClosed_set_pi fun j _ => isClosed_openDisc M.d.convex hc0 hcv _ hβ
    have he : vfFiber C t = W ∩ g ⁻¹' openPolydisc 𝒪 0 ((𝒪).valuation b) := by
      ext v
      simp only [vfFiber, C, W, D, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_openPolydisc, g,
        Pi.sub_apply, Pi.zero_apply, sub_zero, and_assoc]
    rw [he]
    exact ⟨hg.preimage_isClosed_of_isClosed hW.isClosed hP.isClosed,
      hg.isOpen_inter_preimage hW.isOpen hP.isOpen⟩
  obtain ⟨a, haS, ha, haC⟩ := (lemma_4_3 M hS hC hCbd hCdb).mpr hCcl
  have hα := (map_ne_zero (𝒪).valuation).mpr ha
  have take_append (x y : Fin n → K) : take (Fin.append x y) = x :=
    funext fun i => Fin.append_left x y i
  have drop_append (x y : Fin n → K) : drop (Fin.append x y) = y :=
    funext fun i => Fin.append_right x y i
  refine ⟨a, haS, b, hbS, ha, hb, fun s t => ?_⟩
  have hstep (x : Fin n → K) (hx : x ∈ fiberDom A f s t) (y : Fin n → K)
      (hxy : ∀ i, SameClass 𝒪 ((𝒪).valuation a) (x i) (y i)) :
      y ∈ fiberDom A f s t ∧
        ∀ j, SameClass 𝒪 ((𝒪).valuation b) (fiberMap f s x j) (fiberMap f s y j) := by
    let u := Fin.append s t
    have hxx : Fin.append x x ∈ vfFiber C u := by
      simpa [vfFiber, C, u, take_append, drop_append, sub_self, map_zero, zero_lt_iff.mpr hβ]
        using hx
    have hsame : ∀ i, SameClass 𝒪 ((𝒪).valuation a) (Fin.append x x i) (Fin.append x y i) :=
      Fin.addCases
        (fun j => by
          simpa only [Fin.append_left] using IntegrationTCVF.Section4.sameClass_refl _ (x j))
        (fun j => by simpa only [Fin.append_right] using hxy j)
    have hmem := (IntegrationTCVF.Section4.isInvariant_iff.mp (haC u) _ _ hsame).mp hxx
    simp only [vfFiber, C, mem_ofPred_eq, u, take_append, drop_append, leftPart_append,
      rightPart_append] at hmem
    exact ⟨hmem.2.1, fun j => Or.inl (hmem.2.2 j)⟩
  refine ⟨(IntegrationTCVF.Section4.isInvariant_const_iff hα).mpr (fun x hx y hy =>
    (hstep x hx y ((IntegrationTCVF.Section4.forall_sameClass_iff hα).mpr hy)).1), ?_,
    fun x hx y _ hxy => (hstep x hx y hxy).2⟩
  simpa [vfFiber, R] using hbR (Fin.append s t)

/-- Base representatives for common radii give scalar proper covariance with definable graphs. -/
private theorem scalar_covariance_of_base_radii :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀} {n m n' m' : ℕ} {A : Set Pts[n, m]}
      {f : Pts[n, m] → Pts[n', m']},
      MixedPred (J := L) S (GraphOn A f) →
      IsProperInvariant 𝒪 A → IsProperInvariant 𝒪 (f '' A) → BaseRadii[S, A, f] →
      IsProperCovariant (L := L) 𝒪 𝒫 A f := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  intro S n m n' m' A f hf hA hB hR
  obtain ⟨a, _, b, _, ha, hb, hrad⟩ := hR
  obtain ⟨g, he, hg⟩ := totalize_graph M.d.orderedTerms hf
  have hAt := IntegrationTCVF.Section4.MixedPred.toTop
    (IntegrationTCVF.Section4.mixedPred_graph_domain hf)
  have hgt := IntegrationTCVF.Section4.MixedPred.toTop hg
  have hB' : IsProperInvariant 𝒪 (g '' A) := he.image_eq.symm ▸ hB
  apply scalar_covariance_congr he
  refine ⟨hA.bounded, hB'.bounded, hA.doublyBounded, hB'.doublyBounded,
    fun _ => (𝒪).valuation a, fun _ => (𝒪).valuation b,
    IntegrationTCVF.Section4.valueGraphDefinable_const hAt hgt ((𝒪).valuation a),
    IntegrationTCVF.Section4.valueGraphDefinable_const hAt hgt ((𝒪).valuation b),
    fun u _ => ⟨(map_ne_zero _).mpr ha, (map_ne_zero _).mpr hb, ?_⟩⟩
  obtain ⟨hd, hm, hr⟩ := IntegrationTCVF.Section4.diamond_fiber_eqOn he (leftPart u) (rightPart u)
  obtain ⟨hdom, hran, hc⟩ := hrad (leftPart u) (rightPart u)
  rw [hd, hr]
  refine ⟨?_, hdom, hran⟩
  intro x hx y hy hxy
  rw [hm (hd.symm ▸ hx), hm (hd.symm ▸ hy)]
  exact hc x hx y hy hxy

/-- Lemma 4.5. A definable continuous surjection of proper invariant sets with open fiber
domains and clopen fiber ranges is proper covariant. For a bijection, open fiber ranges suffice. -/
theorem lemma_4_5 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
    ∀ {n m n' m' : ℕ} {A : Set Pts[n, m]} {B : Set Pts[n', m']} {f : Pts[n, m] → Pts[n', m']},
      MixedPred (J := L) S (GraphOn A f) → IsProperInvariant 𝒪 A → IsProperInvariant 𝒪 B →
      f '' A = B → (∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t)) →
      (∀ s t, IsOpen (fiberDom A f s t)) →
      ((∀ s t, IsClopen (fiberRan A f s t)) ∨ (InjOn f A ∧ ∀ s t, IsOpen (fiberRan A f s t))) →
      -- 4.2: upgrade to the tuple notion
      IsProperCovariant (L := L) 𝒪 𝒫 A f ∧
        BaseRadii[S, A, f] := by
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
  suffices h : IsProperCovariant (L := L) 𝒪 𝒫 A f from
    ⟨h, base_covariance_radii M hS hf hcont h⟩
  apply scalar_covariance_congr he
  rcases hran with h | ⟨hi, h⟩
  · exact IntegrationTCVF.Section4.isProperCovariant_of_continuous I hAt hgt hA hB hGB hc ho
      (fun s t => (hr s t).symm ▸ h s t)
  · exact IntegrationTCVF.Section4.isProperCovariant_of_bijective I hAt hgt hA hB hGB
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
      IsProperCovariantTuple (L := L) 𝒪 𝒫 A f →
      (∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t)) →
      MixedPred (J := L) S (fun v t => (v, t) ∈ A') → A' ⊆ A → IsProperInvariant 𝒪 A' →
      -- 4.2: upgrade to the tuple notion
      IsProperCovariant (L := L) 𝒪 𝒫 A' f ∧
        BaseRadii[S, A', f] := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS n m n' m' A A' B f hf hbij htuple hcont hA' hsub hAi'
  have I := M.covarianceInputs
  obtain ⟨g, he, hg⟩ := totalize_graph M.d.orderedTerms hf
  have hAt := IntegrationTCVF.Section4.MixedPred.toTop
    (IntegrationTCVF.Section4.mixedPred_graph_domain hf)
  have hgt := IntegrationTCVF.Section4.MixedPred.toTop hg
  have hc s t : ContinuousOn (fiberMap g s) (fiberDom A g s t) := by
    obtain ⟨hd, hm, _⟩ := IntegrationTCVF.Section4.diamond_fiber_eqOn he s t
    exact hd.symm ▸ (hcont s t).congr hm
  have hcov := scalar_covariance_congr he.symm (scalar_covariance_of_tuple I hf hcont htuple)
  have hcov' : IsProperCovariant (L := L) 𝒪 𝒫 A' f :=
    scalar_covariance_congr (he.mono hsub) (IntegrationTCVF.Section4.IsProperCovariant.restrict
      I hAt (IntegrationTCVF.Section4.MixedPred.toTop hA') hgt hcov
      (fun x hx y hy hxy => hbij.injOn hx hy (by simpa only [he hx, he hy] using hxy))
      hc hAi' hsub)
  have hf' : MixedPred (J := L) S (GraphOn A' f) :=
    ((hA'.comap Sum.inl Sum.inl).and hf).congr fun _ _ =>
      ⟨fun ⟨ha', _, e⟩ => ⟨ha', e⟩, fun ⟨ha', e⟩ => ⟨ha', hsub ha', e⟩⟩
  exact ⟨hcov', base_covariance_radii M hS hf'
    (fun s t => (hcont s t).mono fun _ h => ⟨hsub h.1, h.2⟩) hcov'⟩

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

/-- Remark 4.9. Replacing origin discs yields doubly bounded invariant pieces indexed by the
moved coordinates. Each moved disc lifts by a translation of derivative one. -/
theorem remark_4_9 :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      ∀ {n r : ℕ} {A : Set Pts[n, r]},
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) →
      ∀ {b : K}, b ∈ S.carrier .vf → b ≠ 0 → IsProperInvariant 𝒪 A →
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
  intro S _ n r A hAdef b hbS hb hA hinv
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
       IsProperInvariant 𝒪 B ∧ IsDoublyBoundedVF 𝒪 (Prod.fst '' B)) ∧
      (let B := {z | Sum.inr z ∈ η.transform '' A}
       IsProperInvariant 𝒪 B ∧ IsDoublyBoundedVF 𝒪 (Prod.fst '' B)) ∧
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
  intro S _ n r A η _ hη hd
  have I := M.covarianceInputs
  obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hη.kind_spec.2.2.2
  have hfield : ∀ y ∈ A, δ ≤ (𝒪).valuation (y.1 η.coord) :=
    fun y hy => (hbound _ ⟨y, hy, rfl⟩ η.coord).1
  have hnz : ∀ y ∈ A, y.1 η.coord ≠ 0 := fun y hy =>
    (map_ne_zero _).mp ((zero_lt_iff.mpr hδ).trans_le (hfield y hy)).ne'
  refine ⟨?_, IntegrationTCVF.Section4.Centripetal.isProperInvariant_transform_inl I hη hd,
    IntegrationTCVF.Section4.Centripetal.isProperInvariant_transform_inr I hη hd, ?_,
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
    IntegrationTCVF.Section4.lemma_4_11 Pin dim (M.muVFInputs dim).reg A f hG
  exact ⟨tags, finiteTags, R, hchain, hsteps, hdef, hinj, hwhole, hconst⟩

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
  exact IntegrationTCVF.Section4.measuredLift_graded (M.muVFInputs dim)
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
      IsProperInvariant 𝒪 (fromSorted (liftFieldObject U).carrier) ∧
        IsDoublyBoundedVF 𝒪 (Prod.fst '' fromSorted (liftFieldObject U).carrier) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k U hU hnz
  have Lin := M.liftInputs lit hS hSmall
  exact IntegrationTCVF.Section4.RVObject.isProperInvariant_lift_of_nonzero
    M.covarianceInputs (IntegrationTCVF.Section4.LiftInputs.rvCountableSaturation Lin) U hU hnz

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
      IsProperInvariant 𝒪 A → (∀ x ∈ A, ω x ≠ 0) →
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
  intro S _ n m A ω hω hAi hnz α hα hr
  have I := M.covarianceInputs
  have hG : MixedPred (J := L) S (GraphOn A (formValue ω)) := form_value_graph hω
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
      IsProperInvariantPair (L := L) (P := 𝒫) A ω →
      let B := formGraph ω '' A
      IsDoublyBoundedRV 𝒪 (Prod.snd '' (formValue ω '' A)) ∧
        IsProperInvariantPair (L := L) (P := 𝒫) B (fun y => y.2 (Fin.last m)) ∧
        BijOn (formGraph ω) A B ∧ (∀ x ∈ A, dropLast (formGraph ω x) = x) ∧
        MixedPred (J := L) S (GraphOn A (formGraph ω)) ∧
        MixedPred (J := L) S (GraphOn B dropLast) ∧
        -- 4.2: upgrade to the tuple notion
        IsProperCovariant (L := L) 𝒪 𝒫 A (formGraph ω) ∧
        -- 4.2: upgrade to the tuple notion
        IsProperCovariant (L := L) 𝒪 𝒫 B dropLast ∧
        BaseRadii[S, A, formGraph ω] ∧ BaseRadii[S, B, dropLast] := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS n m A ω hω h
  dsimp only
  have I := M.covarianceInputs
  have hG : MixedPred (J := L) S (GraphOn A (formValue ω)) := form_value_graph hω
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
  have h' : IsProperInvariantPair (L := L) (P := 𝒫) A ω' :=
    ⟨h.1, scalar_covariance_congr hEqValue h.2⟩
  have hA := IntegrationTCVF.Section4.mixedPred_graph_domain hG
  obtain ⟨hcov, hinv⟩ := IntegrationTCVF.Section4.IsProperInvariantPair.isProperCovariant_formGraph
    I h' (IntegrationTCVF.Section4.MixedPred.toTop hA)
      (IntegrationTCVF.Section4.MixedPred.toTop hG')
  have hcov' : IsProperCovariant (L := L) 𝒪 𝒫 A (formGraph ω) :=
    scalar_covariance_congr hEqGraph hcov
  have hinv' : IsProperCovariant (L := L) 𝒪 𝒫 (formGraph ω '' A) dropLast :=
    hEqGraph.image_eq ▸ hinv
  obtain ⟨hforward, hback⟩ := form_graph_definable hω
  exact ⟨h.2.doublyBounded_ran,
    IntegrationTCVF.Section4.IsProperInvariantPair.isProperInvariantPair_formGraph I h hω,
    (IntegrationTCVF.Section4.formGraph_injective ω).injOn.bijOn_image,
    fun x _ => IntegrationTCVF.Section4.dropLast_formGraph ω x,
    hforward, hback, hcov', hinv',
    base_covariance_radii M hS hforward (fun _ _ => continuous_id.continuousOn) hcov',
    base_covariance_radii M hS hback (fun _ _ => continuous_id.continuousOn) hinv'⟩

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
        (MuVFObject.IsProperInvariantObject A →
          MuVFObject.IsProperInvariantObject
            (IntegrationTCVF.Section4.MuVFObject.formGraphObject A)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A
  have dim := M.vfDimensionInputs lit hS hSmall
  exact ⟨⟨IntegrationTCVF.Section4.MuVFObject.formGraphHom (M.muVFInputs dim) A⟩,
    IntegrationTCVF.Section4.MuVFObject.isProperInvariantObject_formGraphObject
      M.covarianceInputs A⟩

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
      IntegrationTCVF.Section4.exists_strict_completion Lin (M.muVFInputs dim) hU hnz f hf
    refine ⟨g, hg, hrv, fun a ha => ?_, hdiff⟩
    change rv 𝒪 ∘ g a ∈ V
    rw [hrv a ha]
    exact hmaps ha
  · intro k U V hU hV hUnz hVnz e he
    exact IntegrationTCVF.Section4.exists_strict_lift Lin (M.muVFInputs dim)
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
        MuVFObject.IsProperInvariantObject A → MuVFObject.IsProperInvariantObject B →
      ∀ (f : Pts[k, A.rvArity] → Pts[k, B.rvArity]),
        IsUnaryStepOn (O := 𝒪) (fromSorted A.carrier) f →
        (∀ s t, ContinuousOn (fiberMap f s) (fiberDom (fromSorted A.carrier) f s t)) →
      ∀ (hi : InjOn f (fromSorted A.carrier))
        (himg : f '' fromSorted A.carrier = fromSorted B.carrier)
        (hf : MixedPred (J := L) S (GraphOn (fromSorted A.carrier) f)),
      (∃ step : DiamondStep A B, step.map = f) ↔
        BaseRadii[S, fromSorted A.carrier, f] ∧
        (IntegrationTCVF.Section4.EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
          A.definable B.definable hi himg hf).Preserves (rv 𝒪)
          (fun x => IntegrationTCVF.Section4.MuVFObject.formExt A (x.val .vf, x.val .rv))
          (fun y => IntegrationTCVF.Section4.MuVFObject.formExt B (y.val .vf, y.val .rv)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A B hA hB f hun hcont hi himg hf
  have dim := M.vfDimensionInputs lit hS hSmall
  have hJ := IntegrationTCVF.Section4.diamond_jacobian_iff_preserves (M.muVFInputs dim) (rv 𝒪)
    A.definable B.definable hi himg hf (IntegrationTCVF.Section4.MuVFObject.formExt A)
    (IntegrationTCVF.Section4.MuVFObject.formExt B)
  refine ⟨?_, fun ⟨hR, h⟩ => ?_⟩
  · rintro ⟨step, rfl⟩
    exact ⟨base_covariance_radii M hS hf hcont step.covariant, hJ.mp step.jacobian⟩
  · exact ⟨⟨f, hun, hi, himg, hf, hcont,
      scalar_covariance_of_base_radii M hf hA.1 (himg.symm ▸ hB.1) hR, hJ.mpr h⟩, rfl⟩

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
        IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject A →
        IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject B →
      ∀ (f : Pts[k, A.rvArity] → Pts[k, B.rvArity]),
        IsUnaryStepOn (O := 𝒪) (fromSorted A.carrier) f →
        (∀ s t, ContinuousOn (fiberMap f s) (fiberDom (fromSorted A.carrier) f s t)) →
      ∀ (hi : InjOn f (fromSorted A.carrier))
        (himg : f '' fromSorted A.carrier = fromSorted B.carrier)
        (hf : MixedPred (J := L) S (GraphOn (fromSorted A.carrier) f)),
      (∃ step : GammaDiamondStep A B, step.map = f) ↔
        BaseRadii[S, fromSorted A.carrier, f] ∧
        (IntegrationTCVF.Section4.EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
          A.definable B.definable hi himg hf).Preserves (signedValuation 𝒪 M.d.convex)
          (fun x => IntegrationTCVF.Section4.MuGammaVFObject.formExt A (x.val .vf, x.val .rv))
          (fun y => IntegrationTCVF.Section4.MuGammaVFObject.formExt B (y.val .vf, y.val .rv)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A B hA hB f hun hcont hi himg hf
  have dim := M.vfDimensionInputs lit hS hSmall
  have hJ := IntegrationTCVF.Section4.diamond_jacobian_iff_preserves (M.muVFInputs dim)
    (signedValuation 𝒪 M.d.convex) A.definable B.definable hi himg hf
    (IntegrationTCVF.Section4.MuGammaVFObject.formExt A)
    (IntegrationTCVF.Section4.MuGammaVFObject.formExt B)
  refine ⟨?_, fun ⟨hR, h⟩ => ?_⟩
  · rintro ⟨step, rfl⟩
    exact ⟨base_covariance_radii M hS hf hcont step.covariant, hJ.mp step.jacobian⟩
  · exact ⟨⟨f, hun, hi, himg, hf, hcont,
      scalar_covariance_of_base_radii M hf hA.1 (himg.symm ▸ hB.1) hR, hJ.mpr h⟩, rfl⟩

/-- Corollary 4.28. The measured lifts induce surjections in every degree in the ordinary and
doubly bounded categories. Every proper class formula can be evaluated on an isomorphic
representative with doubly bounded carrier coordinates. -/
theorem corollary_4_28 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
       ∀ k : ℕ,
      let R := muRV M₀ S
      let V := muVFLevels 𝒪 L 𝒫 S
      let Rdb := muRVdb M₀ S
      let Vd := muVFDiamondLevels 𝒪 L 𝒫 S
      ∃ (lift : R.LevelPlus k →+ V.LevelPlus k) (liftDb : Rdb.LevelPlus k →+ Vd.LevelPlus k),
        Function.Surjective lift ∧ Function.Surjective liftDb ∧
        (∀ U : R.Obj k, lift (R.lpcls U) = V.lpcls (IntegrationTCVF.Section4.MuRVObject.lift U)) ∧
        (∀ U W : Rdb.Obj k, Rdb.Iso U W → IsDoublyBoundedRV 𝒪 W.1.carrier →
          ∃ h, liftDb (Rdb.lpcls U) = Vd.lpcls ⟨IntegrationTCVF.Section4.MuRVObject.lift W.1, h⟩) ∧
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
  have Idim := M.muVFInputs dim
  obtain ⟨lift, hlift, hsurj⟩ := IntegrationTCVF.Section4.corollary_4_28
    Idim Pin Lin laws smooth τ separate rdi M.d.orderedTerms k
  obtain ⟨liftDb, hliftDb, hsurjDb⟩ := IntegrationTCVF.Section4.corollary_4_28_diamond
    I Idim Pin Lin laws smooth τ separate rdi k
  refine ⟨lift, liftDb, hsurj, hsurjDb, hlift, ?_, ?_⟩
  · intro U W hiso hW
    exact ⟨_, (congrArg liftDb (GradedScissors.lpcls_eq_of_iso hiso)).trans (hliftDb W hW)⟩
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
  exact IntegrationTCVF.Section4.remark_4_29 (M.muVFInputs dim)
    Pin Lin laws smooth τ separate rdi M.d.orderedTerms Gin k

/-- Remark 4.29 for the doubly bounded and proper invariant categories. All four maps are
surjective and commute, with the lifts evaluated on any isomorphic representative with
doubly bounded carrier coordinates. -/
theorem remark_4_29_diamond (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀}, IsStandingBase S →
      IsSmallBase M.toSection2Standing S →
      ∀ k : ℕ,
      let R := muRVdb M₀ S
      let V := muVFDiamondLevels 𝒪 L 𝒫 S
      let RG := muGammaRVdb M₀ S
      let VG := muGammaVFDiamondLevels 𝒪 L 𝒫 S
      ∃ (lift : R.LevelPlus k →+ V.LevelPlus k) (liftG : RG.LevelPlus k →+ VG.LevelPlus k)
        (FR : R.LevelPlus k →+ RG.LevelPlus k) (FV : V.LevelPlus k →+ VG.LevelPlus k),
        (∀ U W : R.Obj k, R.Iso U W → IsDoublyBoundedRV 𝒪 W.1.carrier →
          ∃ h, lift (R.lpcls U) = V.lpcls ⟨IntegrationTCVF.Section4.MuRVObject.lift W.1, h⟩) ∧
        (∀ U W : RG.Obj k, RG.Iso U W → IsDoublyBoundedRV 𝒪 W.1.carrier →
          ∃ h, liftG (RG.lpcls U) =
            VG.lpcls ⟨IntegrationTCVF.Section4.MuGammaRVObject.lift W.1, h⟩) ∧
        (∀ U : R.Obj k, ∃ h, FR (R.lpcls U) = RG.lpcls ⟨MuRVObject.toGamma U.1, h⟩) ∧
        (∀ A : V.Obj k, ∃ h, FV (V.lpcls A) =
          VG.lpcls ⟨IntegrationTCVF.Section4.MuVFObject.toGamma A.1, h⟩) ∧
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
    IntegrationTCVF.Section4.remark_4_29_diamond M.covarianceInputs (M.muVFInputs dim)
      Pin Lin laws smooth τ separate rdi Gin k
  have hrep (U : (muRVdb M₀ S).Obj k) :
      ∃ W : (muRVdb M₀ S).Obj k, (muRVdb M₀ S).Iso U W ∧ IsDoublyBoundedRV 𝒪 W.1.carrier := by
    obtain ⟨W, _, hW, hc, _, _, _, hi⟩ := IntegrationTCVF.Section4.exists_diamond_recoding
      M.d.orderedTerms laws (IntegrationTCVF.Section4.LiftInputs.rvCountableSaturation Lin) U.1 U.2
    exact ⟨⟨W, hW⟩, hi, hc⟩
  refine ⟨lift, liftG, FR, FV, ?_, ?_, hFR, hFV, hsL, hsG, hsFR, hsFV, hsq, hrep, ?_⟩
  · intro U W hi hc
    exact ⟨_, (congrArg lift (GradedScissors.lpcls_eq_of_iso hi)).trans (hL W hc)⟩
  · intro U W hi hc
    obtain ⟨hW, h⟩ := hG W hc
    exact ⟨hW, (congrArg liftG (GradedScissors.lpcls_eq_of_iso hi)).trans h⟩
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
      ∀ A' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject A' →
      IntegrationTCVF.Section4.MuVFObject.toGamma A' = A →
      ∃ B' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject B' ∧
        IntegrationTCVF.Section4.MuVFObject.toGamma B' = B ∧ Nonempty (DiamondHom A' B') := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k A B f A' hA' hover
  have dim := M.vfDimensionInputs lit hS hSmall
  exact IntegrationTCVF.Section4.lemma_4_30_hom M.covarianceInputs (M.muVFInputs dim)
      (M.baseVFPoints hS) f A' hA' hover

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
        -- 4.2: upgrade to the tuple notion
        IsProperCovariant (L := L) 𝒪 𝒫 (fromSorted e.domain) m →
        IsProperInvariant 𝒪 (fromSorted e.domain) ∧ IsProperInvariant 𝒪 (fromSorted e.range) ∧
          (∀ s, vfFiber (fromSorted e.domain) s = interior (vfFiber (fromSorted A.carrier) s)) ∧
          (∀ t, vfFiber (fromSorted e.range) t = interior (vfFiber (fromSorted B.carrier) t))) ∧
      (∀ {A B C : MuVFObject M₀ S k} (f : A.Hom B) (g : B.Hom C),
        let e := f.toEssential
        let e' := g.toEssential
        let h := (f.comp (M.muVFInputs dim) g).toEssential
        let mf := IntegrationTCVF.Section4.EssentialBijection.mapExt e
        let mg := IntegrationTCVF.Section4.EssentialBijection.mapExt e'
        let mh := IntegrationTCVF.Section4.EssentialBijection.mapExt h
        let Df := fromSorted e.domain
        let Dg := fromSorted e'.domain
        let Dh := fromSorted h.domain
        let endpoints := e.range = e'.domain ∧ h.domain = e.domain ∧ h.range = e'.range
        -- 4.2: upgrade to the tuple notion
        let covariance := IsProperCovariant (L := L) 𝒪 𝒫 Dh mh ∧ BaseRadii[S, Dh, mh]
        IsProperCovariant (L := L) 𝒪 𝒫 Df mf → IsProperCovariant (L := L) 𝒪 𝒫 Dg mg →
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
  refine ⟨fun f hf =>
    IntegrationTCVF.Section4.EssentialBijection.properInvariant_fiberInteriors I f.toEssential hf,
    ?_⟩
  intro A B C f g hf hg
  have hgraph := IntegrationTCVF.Section4.measured_mapExt_graph
    (f.comp (M.muVFInputs dim) g).toEssential
  constructor
  · intro hfc hgc
    obtain ⟨hmid, hd, hr, hc, hcov⟩ :=
      IntegrationTCVF.Section4.EssentialBijection.comp_continuous_properCovariant
        I dim A.definable B.definable C.definable f.toEssential g.toEssential hf hg hfc hgc
    exact ⟨⟨hmid, hd, hr⟩, hc, hcov, base_covariance_radii M hS hgraph hc hcov⟩
  · intro hfd hgd
    obtain ⟨hmid, hd, hr, hderiv, hcov⟩ :=
      IntegrationTCVF.Section4.EssentialBijection.comp_valuativelyDifferentiable_properCovariant
        I dim A.definable B.definable C.definable f.toEssential g.toEssential hf hg hfd hgd
    obtain ⟨c, _, hc0, hc⟩ := exists_small_base_element hS
    refine ⟨⟨hmid, hd, hr⟩, hderiv, hcov, base_covariance_radii M hS hgraph ?_ hcov⟩
    intro s u a ha
    obtain ⟨l, hl⟩ := hderiv s u a ha
    exact (IntegrationTCVF.Section4.HasValDerivAt.continuousAt hc0 hc hl).continuousWithinAt

/-- Remark 4.27 for `μVF^◇[k]`. Diamond morphisms are continuous proper covariant
bijections of the carriers and have inverse diamond morphisms. The carrier maps satisfy
the groupoid laws, and in every positive degree there is a nonidentity endomorphism. -/
theorem remark_4_27 (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀},
      ∀ (hS : IsStandingBase S) (hSmall : IsSmallBase M.toSection2Standing S), ∀ k : ℕ,
      let dim := M.vfDimensionInputs lit hS hSmall
      (∀ {A B : MuVFObject M₀ S k},
        IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject B →
        ∀ f : DiamondHom A B,
          let D := fromSorted A.carrier
          let R := fromSorted B.carrier
          BijOn f.map D R ∧
            (∀ s t, ContinuousOn (fiberMap f.map s) (fiberDom D f.map s t)) ∧
            -- 4.2: upgrade to the tuple notion
            IsProperCovariant (L := L) 𝒪 𝒫 D f.map ∧ BaseRadii[S, D, f.map] ∧
            ∃ g : DiamondHom B A,
              (∀ x ∈ D, g.map (f.map x) = x) ∧ ∀ y ∈ R, f.map (g.map y) = y) ∧
      (∀ {A B C D : MuVFObject M₀ S k} (f : DiamondMor A B)
        (g : DiamondMor B C) (h : DiamondMor C D),
        IntegrationTCVF.Section4.DiamondMor.comp
            (IntegrationTCVF.Section4.DiamondMor.comp f g) h =
          IntegrationTCVF.Section4.DiamondMor.comp f
            (IntegrationTCVF.Section4.DiamondMor.comp g h)) ∧
      (∀ {A B : MuVFObject M₀ S k}
        (hA : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject A)
        (hB : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject B)
        (f : DiamondMor A B),
        let idA := IntegrationTCVF.Section4.DiamondMor.id A hA
        let idB := IntegrationTCVF.Section4.DiamondMor.id B hB
        let g := IntegrationTCVF.Section4.DiamondMor.symm
          M.covarianceInputs (M.muVFInputs dim) hB f
        IntegrationTCVF.Section4.DiamondMor.comp idA f = f ∧
          IntegrationTCVF.Section4.DiamondMor.comp f idB = f ∧
          IntegrationTCVF.Section4.DiamondMor.comp f g = idA ∧
          IntegrationTCVF.Section4.DiamondMor.comp g f = idB) ∧
      (1 ≤ k → ∃ (A : MuVFObject M₀ S k)
        (hA : IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject A)
        (f : DiamondMor A A), f ≠ IntegrationTCVF.Section4.DiamondMor.id A hA) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  dsimp only
  have dim := M.vfDimensionInputs lit hS hSmall
  have I := M.covarianceInputs
  have Idim := M.muVFInputs dim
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
    exact ⟨IntegrationTCVF.Section4.DiamondHom.bijOn f, hc, hcov,
      base_covariance_radii M hS hgraph hc hcov,
      IntegrationTCVF.Section4.DiamondHom.symm I Idim hB f,
      IntegrationTCVF.Section4.DiamondHom.symm_map I Idim hB f⟩
  · intro A B hA hB f
    exact ⟨IntegrationTCVF.Section4.DiamondMor.id_comp hA f,
      IntegrationTCVF.Section4.DiamondMor.comp_id hB f,
      IntegrationTCVF.Section4.DiamondMor.comp_symm I Idim hA hB f,
      IntegrationTCVF.Section4.DiamondMor.symm_comp I Idim hB f⟩
  · intro hk
    obtain ⟨c, hcS, hc0, hc⟩ := exists_small_base_element hS
    obtain ⟨A, hA, f, x, hx, hne⟩ :=
      IntegrationTCVF.Section4.exists_nontrivial_diamondHom I hk hcS hc0 hc
    refine ⟨A, hA, IntegrationTCVF.Section4.DiamondMor.mk f, fun h => ?_⟩
    have he : (IntegrationTCVF.Section4.DiamondHom.setoid A A).r f
        (IntegrationTCVF.Section4.DiamondHom.id A hA) := Quotient.exact h
    exact hne (he hx)

/-- Remark 4.27 for `μΓVF^◇[k]`. Diamond morphisms are continuous proper covariant
bijections of the carriers and have inverse diamond morphisms. The carrier maps satisfy
the groupoid laws, and in every positive degree there is a nonidentity endomorphism. -/
theorem remark_4_27_gamma (lit : IntegrationTCVF.Section3.PaperLiterature M.d) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
    letI := Preorder.topology K
    ∀ {S : SortedSubstructure M₀},
      ∀ (hS : IsStandingBase S) (hSmall : IsSmallBase M.toSection2Standing S), ∀ k : ℕ,
      let dim := M.vfDimensionInputs lit hS hSmall
      (∀ {A B : MuGammaVFObject M₀ S k},
        IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject B →
        ∀ f : GammaDiamondHom A B,
          let D := fromSorted A.carrier
          let R := fromSorted B.carrier
          BijOn f.map D R ∧
            (∀ s t, ContinuousOn (fiberMap f.map s) (fiberDom D f.map s t)) ∧
            -- 4.2: upgrade to the tuple notion
            IsProperCovariant (L := L) 𝒪 𝒫 D f.map ∧ BaseRadii[S, D, f.map] ∧
            ∃ g : GammaDiamondHom B A,
              (∀ x ∈ D, g.map (f.map x) = x) ∧ ∀ y ∈ R, f.map (g.map y) = y) ∧
      (∀ {A B C D : MuGammaVFObject M₀ S k} (f : GammaDiamondMor A B)
        (g : GammaDiamondMor B C) (h : GammaDiamondMor C D),
        IntegrationTCVF.Section4.GammaDiamondMor.comp
            (IntegrationTCVF.Section4.GammaDiamondMor.comp f g) h =
          IntegrationTCVF.Section4.GammaDiamondMor.comp f
            (IntegrationTCVF.Section4.GammaDiamondMor.comp g h)) ∧
      (∀ {A B : MuGammaVFObject M₀ S k}
        (hA : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject A)
        (hB : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject B)
        (f : GammaDiamondMor A B),
        let idA := IntegrationTCVF.Section4.GammaDiamondMor.id A hA
        let idB := IntegrationTCVF.Section4.GammaDiamondMor.id B hB
        let g := IntegrationTCVF.Section4.GammaDiamondMor.symm
          M.covarianceInputs (M.muVFInputs dim) hB f
        IntegrationTCVF.Section4.GammaDiamondMor.comp idA f = f ∧
          IntegrationTCVF.Section4.GammaDiamondMor.comp f idB = f ∧
          IntegrationTCVF.Section4.GammaDiamondMor.comp f g = idA ∧
          IntegrationTCVF.Section4.GammaDiamondMor.comp g f = idB) ∧
      (1 ≤ k → ∃ (A : MuGammaVFObject M₀ S k)
        (hA : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject A)
        (f : GammaDiamondMor A A), f ≠ IntegrationTCVF.Section4.GammaDiamondMor.id A hA) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex 𝒪) := ⟨M.d.convex⟩
  letI := Preorder.topology K
  intro S hS hSmall k
  dsimp only
  have dim := M.vfDimensionInputs lit hS hSmall
  have I := M.covarianceInputs
  have Idim := M.muVFInputs dim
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
    exact ⟨IntegrationTCVF.Section4.GammaDiamondHom.bijOn f, hc, hcov,
      base_covariance_radii M hS hgraph hc hcov,
      IntegrationTCVF.Section4.GammaDiamondHom.symm I Idim hB f,
      IntegrationTCVF.Section4.GammaDiamondHom.symm_map I Idim hB f⟩
  · intro A B hA hB f
    exact ⟨IntegrationTCVF.Section4.GammaDiamondMor.id_comp hA f,
      IntegrationTCVF.Section4.GammaDiamondMor.comp_id hB f,
      IntegrationTCVF.Section4.GammaDiamondMor.comp_symm I Idim hA hB f,
      IntegrationTCVF.Section4.GammaDiamondMor.symm_comp I Idim hB f⟩
  · intro hk
    obtain ⟨c, hcS, hc0, hc⟩ := exists_small_base_element hS
    obtain ⟨A, hA, f, x, hx, hne⟩ :=
      IntegrationTCVF.Section4.exists_nontrivial_gammaDiamondHom I hk hcS hc0 hc
    refine ⟨A, hA, IntegrationTCVF.Section4.GammaDiamondMor.mk f, fun h => ?_⟩
    have he : (IntegrationTCVF.Section4.GammaDiamondHom.setoid A A).r f
        (IntegrationTCVF.Section4.GammaDiamondHom.id A hA) := Quotient.exact h
    exact hne (he hx)

end IntegrationTCVF.Section4.Paper
