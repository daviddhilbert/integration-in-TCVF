module

public import TCVFSection4.GammaJacobian
public import TCVFSection4.LiftJacobian
import TCVFSection3.DegreeZeroCategories
import TCVFSection3.MonomialPieces
import all TCVFSection3.Jacobians
import all TCVFSection3.RVCategories
import all TCVFSection3.GenericContinuity
import all Section2.Residue
import all Section2.RVDefinableEquivalence
public import TCVFSection4.LiftRegularLocus
public import TCVFSection3.LocalBijection
import all Section3.TorsorRegularity

/-!
# Normalized RV Jacobians in a composition

Strict residue-chart partials give the chain and inverse rules. For two successive definable RV
bijections, the normalized determinants obey the chain identity off a definable small set.
Rescaling a volume form by the prefix Jacobian there, and by the ratio of label products elsewhere,
gives measured morphisms with the prescribed prefix and suffix.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  FirstOrder FirstOrder.Language Set Filter Topology
open scoped Topology
open scoped IntegrationTCVF.Section3

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "RV" => RV0 O
local notation "CSet" k => Set ((Fin k → RV) × (Fin k → RV))
local notation "𝔸" => allParams (O := O) (J := L) (P := P)

local instance : TopologicalSpace (Residue O) := residueOrderTopology O hO.out
local instance : OrderTopology (Residue O) := ⟨rfl⟩
local instance : LinearOrder (RV0 O) := rvLinearOrder O hO.out

private theorem isRVSet_residueRange {S : SortedSubstructure M₀} {I : Type} (i : I) :
    isRVSet M₀ S {w : I → RV | w i ∈ range (residueRV O)} := by
  rw [range_residueRV]
  exact (isRVSet_eq_param (S := S) i 0 zero_mem_base).union (isRVSet_unit (S := S) i)

private theorem isRVSet_pred_congr {S : SortedSubstructure M₀} {I : Type}
    {A B : Set (I → RV)} (h : isRVSet M₀ S A)
    (he : ∀ w, w ∈ A ↔ w ∈ B) : isRVSet M₀ S B :=
  Set.ext he ▸ h

private theorem residueDefinable_of_thin {S : SortedSubstructure M₀}
    (rdi : ResidueDifferentialInputs (L := L) O P) {I : Type} [Finite I]
    {W : Set (I → Residue O)} (hW : isRVSet M₀ S (embeddedResidueSet O W))
    (hnz : ∀ x ∈ W, ∀ i, x i ≠ 0) (hti : interior W = ∅) :
    (univ : Set (Residue O)).Definable L W := by
  classical
  let := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let E' : (Fin (Fintype.card I) → Residue O) ≃ₜ (I → Residue O) :=
    Homeomorph.piCongrLeft (Y := fun _ : I => Residue O) e
  let W' := E' ⁻¹' W
  have hW' : isRVSet M₀ S (embeddedResidueSet O W') := by
    refine isRVSet_pred_congr (isRVSet_precomp e.symm hW) fun x => ?_
    simp only [embeddedResidueSet_eq_image, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨E'.symm y, by simpa [W'] using hy, funext fun i => by
        simpa [E', Function.comp_def] using congrFun he (e i)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨E' y, hy, funext fun i => by
        have h := Homeomorph.piCongrLeft_apply_apply (Y := fun _ : I => Residue O) e y
          (e.symm i)
        rw [e.apply_symm_apply] at h
        exact congrArg (residueRV O) h⟩
  have hnz' (x) (hx : x ∈ W') (i) : x i ≠ 0 := by
    simpa [E'] using hnz (E' x) hx (e i)
  have hti' : interior W' = ∅ := by rw [← E'.preimage_interior, hti, preimage_empty]
  obtain ⟨V, hVW, hV, -, hVo, -, -⟩ :=
    rdi S (J := Empty) W' hW' hnz' Empty.elim Empty.elim
      (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      Empty.elim (fun _ => 0) (fun _ => 0) (fun _ _ => map_zero _)
  have hs := interior_mono (sdiff_subset : W' \ V ⊆ W')
  rw [hVo.interior_eq, hti', subset_empty_iff, sdiff_eq_empty] at hs
  rw [← hVW.antisymm' hs] at hV
  convert hV.preimage_comp e using 1
  ext x
  change x ∈ W ↔ E' (E'.symm x) ∈ W
  rw [E'.apply_symm_apply]

private theorem residueDefinable_support {S : SortedSubstructure M₀}
    (rdi : ResidueDifferentialInputs (L := L) O P) {I : Type} [Finite I]
    {D : Set (I → Residue O)} (hD : isRVSet M₀ S (embeddedResidueSet O D)) (p : Set I) :
    (univ : Set (Residue O)).Definable L
      {x : I → Residue O | x ∈ D ∧ ∀ i, x i ≠ 0 ↔ i ∈ p} := by
  classical
  let W : Set (Option p → Residue O) :=
    {t | t none = 1 ∧ ∃ x ∈ D, (∀ i, x i ≠ 0 ↔ i ∈ p) ∧ ∀ i : p, t (some i) = x i}
  have hW : isRVSet M₀ 𝔸 (embeddedResidueSet O W) := by
    let Q := Option p ⊕ I
    have hD₀ : isRVSet M₀ 𝔸 (embeddedResidueSet O D) := hD.mono fun _ => subset_univ _
    have hD' := isRVSet_precomp (Sum.inr : I → Q) hD₀
    have hone := isRVSet_eq_param (S := 𝔸) (Sum.inl none : Q)
      (residueRV O 1) (mem_univ _)
    have hnz : isRVSet M₀ 𝔸 {v : Q → RV0 O | ∀ i, v (.inr i) ≠ 0 ↔ i ∈ p} := by
      rw [← Set.iInter_ofPred]
      refine isRVSet_iInter fun i => ?_
      by_cases hi : i ∈ p
      · simpa [hi, Set.compl_ofPred] using
          isRVSet_compl (isRVSet_eq_param (S := 𝔸) (Sum.inr i : Q) (0 : RV0 O) (mem_univ _))
      · simpa [hi] using isRVSet_eq_param (S := 𝔸) (Sum.inr i : Q)
          (0 : RV0 O) (mem_univ _)
    have heq : isRVSet M₀ 𝔸 {v : Q → RV0 O | ∀ i : p, v (.inl (some i)) = v (.inr i)} := by
      rw [← Set.iInter_ofPred]
      exact isRVSet_iInter fun i => isRVSet_eq (S := 𝔸) (Sum.inl (some i) : Q) (Sum.inr i)
    refine isRVSet_pred_congr
      (isRVSet_project (isRVSet_inter hD' (isRVSet_inter hone (isRVSet_inter hnz heq)))) fun t => ?_
    simp only [embeddedResidueSet_eq_image, mem_image]
    constructor
    · rintro ⟨b, ⟨x, hx, hb⟩, ht, hp, he⟩
      change residueRV O ∘ x = b at hb
      subst b
      refine ⟨fun o => o.elim 1 fun i => x i, ⟨rfl, x, hx, ?_, fun _ => rfl⟩, ?_⟩
      · intro i
        have hi : residueRV O (x i) ≠ 0 ↔ i ∈ p := hp i
        rwa [← residueRV_zero O, (residueRV_injective O).ne_iff] at hi
      · exact funext fun o => Option.casesOn o ht.symm fun i => (he i).symm
    · rintro ⟨z, ⟨hz, x, hx, hx₀, hzx⟩, rfl⟩
      exact ⟨residueRV O ∘ x, ⟨x, hx, rfl⟩, congrArg (residueRV O) hz,
        fun i => by
          change residueRV O (x i) ≠ 0 ↔ i ∈ p
          simpa only [← residueRV_zero O, (residueRV_injective O).ne_iff] using hx₀ i,
        fun i => congrArg (residueRV O) (hzx i)⟩
  have hWnz : ∀ z ∈ W, ∀ i, z i ≠ 0 := by
    rintro z ⟨h₁, x, -, hp, he⟩ (_ | i)
    · simpa only [h₁] using (one_ne_zero : (1 : Residue O) ≠ 0)
    · rw [he i]
      exact (hp i).mpr i.property
  have hi : interior W = ∅ := by
    have hsub : W ⊆ (fun x : Option p → Residue O => x none) ⁻¹' {1} := fun _ hx => hx.1
    have he := (isOpenMap_eval (X := fun _ : Option p => Residue O) none)
      |>.interior_preimage_subset_preimage_interior (s := {1})
    rw [interior_singleton, preimage_empty] at he
    exact eq_empty_of_subset_empty ((interior_mono hsub).trans he)
  have h := (residueDefinable_of_thin rdi hW hWnz hi).image_comp (some : p → Option p)
  have hz : (univ : Set (Residue O)).Definable L
      {x : I → Residue O | ∀ i : (pᶜ : Set I), x i = 0} := by
    rw [← Set.iInter_ofPred]
    exact definable_iInter_of_finite fun i : (pᶜ : Set I) =>
      (Set.Definable.singleton_of_mem (L := L) (mem_univ (0 : Residue O))).preimage_comp
        (fun _ : Fin 1 => i.val)
  convert (h.preimage_comp (Subtype.val : p → I)).inter hz using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_ofPred_eq, Subtype.forall, mem_compl_iff]
  constructor
  · intro ⟨hx, hp⟩
    exact ⟨⟨fun o => o.elim 1 fun i => x i, ⟨rfl, x, hx, hp, fun _ => rfl⟩, rfl⟩,
      fun i hi => not_ne_iff.mp (fun h => hi ((hp i).mp h))⟩
  · rintro ⟨⟨z, ⟨_, y, hy, hp, hzy⟩, hzx⟩, hz⟩
    have he : y = x := by
      funext i
      by_cases hi : i ∈ p
      · exact (hzy ⟨i, hi⟩).symm.trans (congrFun hzx ⟨i, hi⟩)
      · exact (not_ne_iff.mp (fun h => hi ((hp i).mp h))).trans (hz i hi).symm
    exact he ▸ ⟨hy, hp⟩

/-- Residue definability in the pure language follows from the definable exceptional sets of
the residue differential theorem, by applying it to a thin copy of each support stratum. -/
theorem residueDefinable_of_embedded {S : SortedSubstructure M₀}
    (rdi : ResidueDifferentialInputs (L := L) O P) {I : Type} [Finite I]
    {D : Set (I → Residue O)} (hD : isRVSet M₀ S (embeddedResidueSet O D)) :
    (univ : Set (Residue O)).Definable L D := by
  convert definable_iUnion_of_finite (residueDefinable_support rdi hD) using 1
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨fun hx => ⟨{i | x i ≠ 0}, hx, fun _ => Iff.rfl⟩, fun ⟨_, hx, _⟩ => hx⟩

/-- A definable map of RV torsors reads in residue charts as a definable map in the residue
language under the residue differential hypothesis. -/
theorem residueDefinableMap_torConj (rdi : ResidueDifferentialInputs (L := L) O P)
    {n m : ℕ} {α : Fin n → O.ValueGroup} {β : Fin m → O.ValueGroup}
    {f : (Fin n → RV0 O) → Fin m → RV0 O}
    (hf : MapsTo f (torsorSet O α) (torsorSet O β)) {t : Fin n → RV0 O} {s : Fin m → RV0 O}
    (ht : IsTorChart α t) (hs : IsTorChart β s)
    (graph : ∀ j, isRVSet M₀ 𝔸
      {w : Option (Fin n) → RV0 O |
        w ∘ some ∈ torsorSet O α ∧ w none = f (w ∘ some) j}) :
    (univ : Set (Residue O)).DefinableMap L (torConj O t s f) := by
  intro j
  apply residueDefinable_of_embedded rdi
  have hscaled := isRVSet_scaled_mem (S := 𝔸) (fun o : Option (Fin n) => o.elim (s j) t)
    (fun _ => mem_univ _) (graph j)
  have hguard := isRVSet_iInter (isRVSet_residueRange (S := 𝔸) (I := Option (Fin n)))
  refine isRVSet_pred_congr (isRVSet_inter hguard hscaled) fun w => ?_
  simp only [embeddedResidueSet_eq_image, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_image]
  have he (x : Option (Fin n) → Residue O) :
      x none = torConj O t s f (x ∘ some) j ↔
        s j * residueRV O (x none) = f (torChart O t (x ∘ some)) j :=
    ⟨fun h => h.symm ▸ congrFun (torChart_torCoord hs (hf (torChart_mem ht (x ∘ some)))) j,
      fun h => by
        change x none = rvResidue O (f (torChart O t (x ∘ some)) j / s j)
        rw [← h, rvResidue_mul_residueRV_div O (hs j).1]⟩
  constructor
  · rintro ⟨hr, -, hs⟩
    choose x hx using hr
    obtain rfl : residueRV O ∘ x = w := funext hx
    exact ⟨x, ((he x).mpr hs).symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => ⟨x i, rfl⟩, torChart_mem ht (x ∘ some), (he x).mp hx.symm⟩

private theorem unsignedValueTuple_isOpen {k : ℕ} (x : Fin k → RV0 O)
    (hx : ∀ i, x i ≠ 0) :
    IsOpen {y : Fin k → RV0 O | ∀ i, unsignedValue O (y i) = unsignedValue O (x i)} := by
  rw [← Set.iInter_ofPred]
  refine isOpen_iInter_of_finite fun i => ?_
  change IsOpen ((fun y : Fin k → RV => y i) ⁻¹'
    (unsignedValue O ⁻¹' {unsignedValue O (x i)}))
  exact (unsignedValue_fiber_isOpen O hO.out ((map_ne_zero _).mpr (hx i))).preimage
    (continuous_apply i)

section Germs

variable {k : ℕ} {u v w : Fin k → RV0 O}

private theorem torChart_continuousAt_one (hu : ∀ i, u i ≠ 0) :
    ContinuousAt (torChart O u) (1 : Fin k → Residue O) :=
  continuousAt_torChart hu fun _ => one_ne_zero

omit hO in
private theorem torConj_one {f : (Fin k → RV0 O) → Fin k → RV0 O}
    (hv : ∀ i, v i ≠ 0) (hf : f u = v) : torConj O u v f 1 = 1 := by
  simpa only [torConj, show torChart O u 1 = u from normalizedChart_one O u, hf,
    show torChart O v 1 = v from normalizedChart_one O v] using
      (torCoord_torChart hv (1 : Fin k → Residue O))

theorem torConj_congr {f g : (Fin k → RV0 O) → Fin k → RV0 O}
    (hu : ∀ i, u i ≠ 0) (h : f =ᶠ[𝓝 u] g) :
    torConj O u v f =ᶠ[𝓝 (1 : Fin k → Residue O)] torConj O u v g := by
  have he : torChart O u 1 = u := normalizedChart_one O u
  have ht : Tendsto (torChart O u) (𝓝 1) (𝓝 u) := by
    simpa only [ContinuousAt, he] using torChart_continuousAt_one hu
  exact (h.comp_tendsto ht).mono fun _ hz => congrArg (torCoord O v) hz

private theorem torConj_comp {f g : (Fin k → RV0 O) → Fin k → RV0 O}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hf : f u = v) (hc : ContinuousAt f u) :
    (torConj O v w g ∘ torConj O u v f) =ᶠ[𝓝 (1 : Fin k → Residue O)]
      torConj O u w (g ∘ f) := by
  let N := {y : Fin k → RV | ∀ i, unsignedValue O (y i) = unsignedValue O (v i)}
  have hvN : N ∈ 𝓝 v := (unsignedValueTuple_isOpen v hv).mem_nhds (fun _ => rfl)
  have hpre := (torChart_continuousAt_one hu).preimage_mem_nhds
    ((normalizedChart_one O u).symm ▸ hc.preimage_mem_nhds (hf.symm ▸ hvN))
  filter_upwards [hpre] with x hx
  have hx' : f (torChart O u x) ∈ torsorSet O (fun i => unsignedValue O (v i)) :=
    fun i => Or.inr (hx i)
  simp only [Function.comp_apply, torConj]
  rw [torChart_torCoord (fun i => ⟨hv i, rfl⟩) hx']

/-- Strict partial derivatives in normalized residue charts compose by matrix multiplication. -/
theorem hasStrictPartialsAt_torConj_comp
    {f g h : (Fin k → RV0 O) → Fin k → RV0 O}
    {D M : Matrix (Fin k) (Fin k) (Residue O)}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hf : f u = v)
    (hc : ContinuousAt f u) (hcomp : g ∘ f =ᶠ[𝓝 u] h)
    (hD : HasStrictPartialsAt (torConj O u v f) 1 D)
    (hM : HasStrictPartialsAt (torConj O v w g) 1 M) :
    HasStrictPartialsAt (torConj O u w h) 1 (M * D) := by
  have hM' := (torConj_one hv hf).symm ▸ hM
  exact hasStrictPartialsAt_congr_eventually (hasStrictPartialsAt_comp hD hM')
    ((torConj_comp hu hv hf hc).trans (torConj_congr hu hcomp))

/-- In normalized residue charts, a strictly differentiable local left inverse has reciprocal
determinant, and the original determinant is nonzero. -/
theorem hasStrictPartialsAt_torConj_inverse
    {f g : (Fin k → RV0 O) → Fin k → RV0 O}
    {D M : Matrix (Fin k) (Fin k) (Residue O)}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hf : f u = v)
    (hc : ContinuousAt f u) (hinv : g ∘ f =ᶠ[𝓝 u] id)
    (hD : HasStrictPartialsAt (torConj O u v f) 1 D)
    (hM : HasStrictPartialsAt (torConj O v u g) 1 M) :
    D.det ≠ 0 ∧ M.det = D.det⁻¹ := by
  have h := hasStrictPartialsAt_torConj_comp hu hv hf hc hinv hD hM
  have hid : torConj O u u id = id := funext (torCoord_torChart hu)
  rw [hid] at h
  have hdet := congrArg Matrix.det
    (hasStrictPartialsAt_matrix_unique h (hasStrictPartialsAt_id 1))
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact ⟨right_ne_zero_of_mul_eq_one hdet, eq_inv_of_mul_eq_one_left hdet⟩

/-- Continuous local functions agree as germs with any other witness for the same graph. -/
theorem localFunction_eventuallyEq
    {C : Set ((Fin k → RV0 O) × (Fin k → RV0 O))}
    {f g : (Fin k → RV0 O) → Fin k → RV0 O}
    (hC : IsLocalFunctionAt O C u v f) (hg : IsLocalFunctionAt O C u v g)
    (hc : ContinuousAt f u) (hf : f u = v) : f =ᶠ[𝓝 u] g := by
  obtain ⟨A, B, hA, hB, huA, hvB, -, hg⟩ := hg
  obtain ⟨A', B', hA', hB', huA', hvB', hmap, hgraph⟩ := hC
  filter_upwards [hA.mem_nhds huA, hA'.mem_nhds huA',
    hc.preimage_mem_nhds (hf.symm ▸ hB.mem_nhds hvB)] with z hz hz' hBz
  exact (hg z hz (f z) hBz).mp ((hgraph z hz' (f z) (hmap hz')).mpr rfl)

private theorem localFunction_center
    {C : CSet k} {f : (Fin k → RV) → Fin k → RV}
    (hC : (u, v) ∈ C) (hf : IsLocalFunctionAt O C u v f) : f u = v := by
  obtain ⟨A, B, -, -, hu, hv, -, hg⟩ := hf
  exact ((hg u hu v hv).mp hC).symm

private theorem eventuallyEq_partial {f g : (Fin k → Residue O) → Fin k → Residue O}
    (h : f =ᶠ[𝓝 1] g) (i j : Fin k) :
    (fun s => f (Function.update 1 j s) i) =ᶠ[𝓝 1]
      fun s => g (Function.update 1 j s) i := by
  have ht : Tendsto (Function.update (1 : Fin k → Residue O) j) (𝓝 1) (𝓝 1) := by
    have hc : ContinuousAt (Function.update (1 : Fin k → Residue O) j) 1 :=
      (continuous_const.update j continuous_id).continuousAt
    have he : Function.update (1 : Fin k → Residue O) j 1 = 1 := Function.update_eq_self j _
    simpa only [ContinuousAt, he] using hc
  exact (h.comp_tendsto ht).mono fun _ hz => congrFun hz i

/-- A continuous local graph with strict normalized partials determines the normalized
Jacobian of the correspondence. -/
theorem normalizedJacobian_iff_of_strict
    {C : Set ((Fin k → RV0 O) × (Fin k → RV0 O))}
    {f : (Fin k → RV0 O) → Fin k → RV0 O} {J : Residue O}
    {D : Matrix (Fin k) (Fin k) (Residue O)}
    (hu : ∀ i, u i ≠ 0) (hc : ContinuousAt f u) (hf : f u = v)
    (hC : IsLocalFunctionAt O C u v f) (hD : HasStrictPartialsAt (torConj O u v f) 1 D) :
    HasNormalizedJacobian O C u v J ↔ J = D.det := by
  constructor
  · rintro ⟨g, M, hg, hM, rfl⟩
    have hmem : (u, v) ∈ C := by
      obtain ⟨A, B, -, -, huA, hvB, -, hgraph⟩ := hC
      exact (hgraph u huA v hvB).mpr hf.symm
    have he := torConj_congr (v := v) hu (localFunction_eventuallyEq hC hg hc hf)
    congr 1
    ext i j
    have hMj := hM i j
    rw [localFunction_center hmem hg] at hMj
    exact hMj.unique (hasOrderDerivativeAt_congr_nhds
      (hD.hasOrderDerivativeAt_partial j i) (eventuallyEq_partial he i j))
  · rintro rfl
    refine ⟨f, D, hC, fun i j => ?_, rfl⟩
    rw [hf]
    exact hD.hasOrderDerivativeAt_partial j i

end Germs

/-- On a nonempty open subset of any definable open box in nonzero source and target torsors,
the map has strict partial derivatives in its normalized residue charts. -/
theorem exists_open_normalizedStrict (rdi : ResidueDifferentialInputs (L := L) O P)
    (tsmooth : TorsorGenericSmoothness O M₀) (pure : ResidueUnaryCalculus (L := L) O)
    {k : ℕ} {W : Set (Fin k → RV0 O)} (hWdef : isRVSet M₀ 𝔸 W) (hWo : IsOpen W)
    {x₀ : Fin k → RV0 O} (hx₀ : x₀ ∈ W)
    (hWα : ∀ x ∈ W, ∀ i, x i ≠ 0 ∧ unsignedValue O (x i) = unsignedValue O (x₀ i))
    {β : Fin k → O.ValueGroup} {s : Fin k → RV0 O} (hs : IsTorChart β s)
    (ψ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hψ : ∀ x ∈ W, ∀ j, ψ x j ≠ 0 ∧ unsignedValue O (ψ x j) = β j)
    (hψdef : ∀ j, isRVSet M₀ 𝔸
      {w : Option (Fin k) → RV0 O | w ∘ some ∈ W ∧ w none = ψ (w ∘ some) j}) :
    ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ ∀ x ∈ W',
      ∃ D, HasStrictPartialsAt (torConj O x (ψ x) ψ) 1 D := by
  classical
  let α : Fin k → O.ValueGroup := fun i => unsignedValue O (x₀ i)
  have hWtor : ∀ x ∈ W, x ∈ torsorSet O α := fun x hx i => Or.inr (hWα x hx i).2
  choose a ha using fun i => rv_surjective O (x₀ i)
  let t : Fin k → RV0 O := fun i => rv O |a i|
  have hpos (i : Fin k) : 0 < t i := (zero_lt_rv_iff O hO.out).mpr (abs_pos.mpr
    ((map_ne_zero (rv O)).mp (ha i ▸ (hWα x₀ hx₀ i).1)))
  have ht : IsTorChart α t := fun i => ⟨(hpos i).ne', by
    change unsignedValue O (rv O |a i|) = unsignedValue O (x₀ i)
    rw [← ha i, unsignedValue_rv, unsignedValue_rv, valuation_abs]⟩
  let f : (Fin k → RV0 O) → Fin k → RV0 O := fun x => if x ∈ W then ψ x else s
  have hf : MapsTo f (torsorSet O α) (torsorSet O β) := by
    intro x _ j
    by_cases hx : x ∈ W
    · simpa only [f, ite_eq_left hx] using Or.inr (hψ x hx j).2
    · simpa only [f, ite_eq_right hx] using Or.inr (hs j).2
  have hgraph (j : Fin k) : isRVSet M₀ 𝔸
      {w : Option (Fin k) → RV0 O |
        w ∘ some ∈ torsorSet O α ∧ w none = f (w ∘ some) j} := by
    have h2 : isRVSet M₀ 𝔸 {w : Option (Fin k) → RV0 O |
        w ∘ some ∈ torsorSet O α ∧ w ∘ some ∉ W ∧ w none = s j} :=
      isRVSet_inter (isRVSet_precomp some (isRVSet_torsorSet (J := L) (P := P) x₀))
        (isRVSet_inter (isRVSet_compl (isRVSet_precomp some hWdef))
          (isRVSet_eq_param none (s j) (mem_univ _)))
    unfold isRVSet
    convert SortedDefinableOver.union (hψdef j) h2 using 1
    ext w
    by_cases hx : w .rv ∘ some ∈ W
    · simp [f, hx, hWtor _ hx]
    · simp [f, hx]
  obtain ⟨U, -, hUopen, hUdim, ⟨Jt⟩⟩ := tsmooth α β f hf hgraph t s ht hpos hs 1
  obtain ⟨x₁, hx₁W, hx₁U⟩ : (W ∩ U).Nonempty := by
    by_contra hne
    have hsub := interior_maximal (s := torsorSet O α \ U)
      (fun x hx => ⟨hWtor x hx, fun hU => hne ⟨x, hx, hU⟩⟩) hWo
    have h := hsub hx₀
    simp [dimensionWithBot_lt_arity_iff.mp hUdim] at h
  have hr₁ (i : Fin k) : torCoord O t x₁ i ≠ 0 :=
    torCoord_ne_zero ht (hWtor _ hx₁W) (hWα _ hx₁W i).1
  choose b hb using fun i => exists_nonzeroSignRegion_of_ne_zero (hr₁ i)
  let incl (w : ∀ i, nonzeroSignRegion (X := Residue O) (b i)) i := (w i).val
  let g := torChart O t ∘ incl
  have hg : IsOpenEmbedding g := torChart_isOpenEmbedding hpos b
  have hincl : Continuous incl :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let V := g ⁻¹' W ∩ incl ⁻¹' (torCoord O t '' U)
  have hVo : IsOpen V := (hWo.preimage hg.continuous).inter (hUopen.preimage hincl)
  let w₁ : ∀ i, nonzeroSignRegion (X := Residue O) (b i) := fun i => ⟨_, hb i⟩
  have hw₁ : w₁ ∈ V :=
    ⟨by change torChart O t (torCoord O t x₁) ∈ W
        rwa [torChart_torCoord ht (hWtor _ hx₁W)],
      ⟨x₁, hx₁U, rfl⟩⟩
  refine ⟨g '' V, image_subset_iff.mpr inter_subset_left, hg.isOpenMap V hVo,
    ⟨g w₁, w₁, hw₁, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  let x := g w
  have hxW : x ∈ W := hw.1
  have hxU : torCoord O t x ∈ torCoord O t '' U := by
    simpa only [x, g, Function.comp_apply, torCoord_torChart (fun i => (ht i).1), mem_preimage]
      using hw.2
  have ht' : IsTorChart α x := hWα _ hxW
  have hs' : IsTorChart β (ψ x) := hψ _ hxW
  have hp := torRatio_ne_zero ht ht'
  obtain ⟨J', -⟩ := Jt.affineConj 0 0 hp (torRatio_ne_zero hs hs')
  rw [← torConj_change hf ht ht' hs hs'] at J'
  have hxone : coordAffine (torRatio t x) 0 (torCoord O t x) = 1 := by
    rw [← torCoord_change ht ht' (hWtor _ hxW)]
    simpa only [show torChart O x 1 = x from normalizedChart_one O x] using
      (torCoord_torChart (fun i => (ht' i).1) (1 : Fin k → Residue O))
  have hpart := IntegrationTCVF.Section3.OrderJetOn.hasStrictPartialsAt pure
    (residueDefinableMap_torConj rdi hf ht' hs' hgraph)
    (hUopen.preimage (continuous_coordAffineInv (torRatio t x) 0)) le_rfl J'
    (show coordAffineInv (torRatio t x) 0 1 ∈ torCoord O t '' U by
      rwa [← hxone, coordAffineInv_coordAffine hp])
  refine ⟨_, hasStrictPartialsAt_congr_eventually hpart
    (torConj_congr (fun i => (ht' i).1) ?_)⟩
  filter_upwards [hWo.mem_nhds hxW] with z hz
  exact ite_eq_left hz

private theorem exists_open_normalizedStrict_localGraph {k : ℕ}
    (rdi : ResidueDifferentialInputs (L := L) O P)
    (tsmooth : TorsorGenericSmoothness O M₀) (pure : ResidueUnaryCalculus (L := L) O)
    {C : Set ((Fin k → RV0 O) × (Fin k → RV0 O))}
    (hdC : isRVSet M₀ 𝔸 {z : Fin k ⊕ Fin k → RV0 O | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ C})
    {A D N : Set (Fin k → RV0 O)} {a b : Fin k → RV0 O}
    {f : (Fin k → RV0 O) → Fin k → RV0 O}
    (oA : IsOpen A) (oD : IsOpen D) (haA : a ∈ A) (hbD : b ∈ D)
    (ha₀ : ∀ i, a i ≠ 0) (hb₀ : ∀ i, b i ≠ 0)
    (hfa : f a = b) (hc : ContinuousOn f A)
    (hcf : ∀ x ∈ A, ∀ y ∈ D, (x, y) ∈ C ↔ y = f x) (hN : N ∈ 𝓝 a) :
    ∃ W ⊆ N ∩ A, IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W,
      ∃ D, HasStrictPartialsAt (torConj O x (f x) f) 1 D := by
  let α := {z : Fin k → RV0 O | ∀ i, unsignedValue O (z i) = unsignedValue O (a i)}
  let β := {z : Fin k → RV0 O | ∀ i, unsignedValue O (z i) = unsignedValue O (b i)}
  have oα : IsOpen α := unsignedValueTuple_isOpen a ha₀
  have oβ : IsOpen β := unsignedValueTuple_isOpen b hb₀
  let _ : DenselyOrdered (RV0 O) := rv_denselyOrdered O hO.out
  obtain ⟨l, r, hbBox, hboxD⟩ := (mem_interior_iff_box _ b).mp
    (mem_interior_iff_mem_nhds.mpr ((oD.inter oβ).mem_nhds ⟨hbD, fun _ => rfl⟩))
  have haN : N ∩ A ∩ α ∩ f ⁻¹' openBox l r ∈ 𝓝 a :=
    inter_mem (inter_mem (inter_mem hN (oA.mem_nhds haA)) (oα.mem_nhds (fun _ => rfl)))
      ((hc.continuousAt (oA.mem_nhds haA)).preimage_mem_nhds
        (hfa.symm ▸ (isOpen_openBox l r).mem_nhds hbBox))
  obtain ⟨lo, hi, haW, hWN⟩ := (mem_interior_iff_box _ a).mp
    (mem_interior_iff_mem_nhds.mpr haN)
  let W := openBox lo hi
  have hWdef : isRVSet M₀ 𝔸 W := isRVSet_box lo hi
  have nz {x y : RV} (hy : y ≠ 0) (h : unsignedValue O x = unsignedValue O y) :
      x ≠ 0 ∧ unsignedValue O x = unsignedValue O y :=
    ⟨fun hx => (map_ne_zero (G₀ := RV) (unsignedValue O)).mpr hy
      (by simpa [hx] using h.symm), h⟩
  have hfg : isRVSet M₀ 𝔸
      {z : Fin k ⊕ Fin k → RV | z ∘ Sum.inl ∈ W ∧ z ∘ Sum.inr = f (z ∘ Sum.inl)} := by
    refine isRVSet_pred_congr (isRVSet_inter (isRVSet_precomp Sum.inl hWdef)
      (isRVSet_inter (isRVSet_precomp Sum.inr (isRVSet_box l r)) hdC)) fun z => ?_
    constructor
    · rintro ⟨hz, hBz, hC⟩
      exact ⟨hz, (hcf _ (hWN _ hz).1.1.2 _ (hboxD _ hBz).1).mp hC⟩
    · rintro ⟨hz, rflEq⟩
      have hBz : z ∘ Sum.inr ∈ openBox l r := rflEq.symm ▸ (hWN _ hz).2
      exact ⟨hz, hBz, (hcf _ (hWN _ hz).1.1.2 _ (hboxD _ hBz).1).mpr rflEq⟩
  obtain ⟨W', hW'W, hW'o, hW'ne, hStrict⟩ :=
    exists_open_normalizedStrict rdi tsmooth pure hWdef (isOpen_openBox lo hi) haW
      (fun _ hy i => nz (ha₀ i) ((hWN _ hy).1.2 i)) (s := b) (fun i => ⟨hb₀ i, rfl⟩) f
      (fun _ hy i => nz (hb₀ i) ((hboxD _ (hWN _ hy).2).2 i))
      (isRVSet_coordGraph hfg hWdef subset_rfl)
  exact ⟨W', fun _ hx => (hWN _ (hW'W hx)).1.1, hW'o, hW'ne, hStrict⟩

/-- The preimage of a small set under a definable bijection is definable and small. -/
theorem smallRVPreimage {S : SortedSubstructure M₀} (laws : OrdinaryRVProjectionLaws M₀)
    {k : ℕ} {U V : RVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    {B : Set (Fin V.arity → RV0 O)} (hB : isRVSet M₀ S B) (hBk : RVDimLT O B k) :
    isRVSet M₀ S (ObjectLift.tagImage (U := V) (V := U) e.symm B) ∧
      RVDimLT O (ObjectLift.tagImage (U := V) (V := U) e.symm B) k := by
  have he' := definable_rvGraph_inverse e he
  refine ⟨ObjectLift.tagImage_definable e.symm he' hB, ?_⟩
  let A := V.carrier ∩ B
  have hA : isRVSet M₀ S A := V.definable.inter hB
  have hSub : A ⊆ V.carrier := inter_subset_left
  have hEq : ObjectLift.tagImage (U := V) (V := U) e.symm A =
      ObjectLift.tagImage (U := V) (V := U) e.symm B := by
    ext x
    exact exists_congr fun y => and_congr_left' (by simp [A, y.property])
  have hDim := OrdinaryRVProjectionLaws.dim_eq laws
    (A := A) (B := ObjectLift.tagImage (U := V) (V := U) e.symm A)
    ⟨ObjectLift.restrictIso e.symm he' hSub hA,
      (ObjectLift.restrictIso_definable e.symm he' hSub hA).mono fun _ => subset_univ _⟩
  unfold RVDimLT
  rw [← hEq, ← hDim]
  exact RVDimLT.mono O hBk inter_subset_right

/-- A continuous local function and its strict derivative in the normalized residue charts. -/
structure NormalizedRVLocalMap {k : ℕ}
    (C : Set ((Fin k → RV0 O) × (Fin k → RV0 O))) (u v : Fin k → RV0 O)
    (D : Matrix (Fin k) (Fin k) (Residue O)) where
  toFun : (Fin k → RV0 O) → Fin k → RV0 O
  localGraph : IsLocalFunctionAt O C u v toFun
  continuous : ContinuousAt toFun u
  center : toFun u = v
  strict : HasStrictPartialsAt (torConj O u v toFun) 1 D

/-- A definable set on which the normalized chain rule fails has dimension below the label arity.
The witnesses use strict partials and a strictly differentiable local inverse of the prefix. -/
theorem rvDimLT_normalizedJacobianFailure {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) |
          (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P) (pure : ResidueUnaryCalculus (L := L) O)
    {k : ℕ} {U W V : RVObject M₀ S k}
    (e : U.carrier ≃ W.carrier) (d : W.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hd : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (d x).val))
    {B : Set (Fin U.arity → RV0 O)} (hB : isRVSet M₀ S B) (hBU : B ⊆ U.carrier)
    (hbad : ∀ x : U.carrier, x.val ∈ B → ∀ D E : Matrix (Fin k) (Fin k) (Residue O),
      NormalizedRVLocalMap (rvCorrespondence U W e) (U.label x) (W.label (e x)) D →
      NormalizedRVLocalMap (rvCorrespondence W V d) (W.label (e x)) (V.label (d (e x))) E →
      NormalizedRVLocalMap (rvCorrespondence U V (d ∘ e))
        (U.label x) (V.label (d (e x))) (E * D) →
      D.det ≠ 0 → False) : RVDimLT O B k := by
  classical
  suffices hinj : ∀ (B' : Set (Fin U.arity → RV)) (hB' : isRVSet M₀ S B') (hB'B : B' ⊆ B),
      Function.Injective (restrictRVObject U B' hB' (hB'B.trans hBU)).label →
        RVDimLT O B' k by
    let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
    have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
    obtain ⟨N, -, hcover⟩ := U.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
    let B' (i : Fin N) := U.tagPiece lt i.val ∩ B
    have hB' (i : Fin N) : isRVSet M₀ S (B' i) := (U.tagPiece_definable lt hlt i.val).inter hB
    have hInj (i : Fin N) :
        Function.Injective
          (restrictRVObject U (B' i) (hB' i) (inter_subset_right.trans hBU)).label := by
      intro x y hxy
      have h := U.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
        (fun a b ne => lt_or_gt_of_ne (fun eq => ne (toLex.injective eq))) i.val
        (a₁ := ⟨x.val, x.property.1⟩) (a₂ := ⟨y.val, y.property.1⟩) hxy
      exact Subtype.ext (congrArg (fun q : U.tagPiece lt i.val => q.val) h)
    apply RVDimLT.mono O (rvDimLT_iUnion laws B' hB' fun i =>
      hinj (B' i) (hB' i) inter_subset_right (hInj i))
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hBU hx)
    exact mem_iUnion.mpr ⟨i, hi, hx⟩
  intro B hB hBB hInj
  have hBU := hBB.trans hBU
  let C₁ := rvCorrespondence U W e
  let C₂ := rvCorrespondence W V d
  let C₃ := rvCorrespondence U V (d ∘ e)
  let C₄ := Prod.swap ⁻¹' C₁
  let U' := restrictRVObject U B hB hBU
  let incl (x : U'.carrier) : U.carrier := ⟨x.val, hBU x.property⟩
  let C₁' := rvCorrespondence U' W (e ∘ incl)
  let C₃' := rvCorrespondence U' V ((d ∘ e) ∘ incl)
  have hde := definable_rvGraph_comp e d he hd
  have hd₁ : isRVSet M₀ 𝔸
      {z : Fin k ⊕ Fin k → RV0 O | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ C₁} :=
    (isRVSet_rvCorrespondence U W e he).mono fun _ => subset_univ _
  have hd₂ : isRVSet M₀ 𝔸
      {z : Fin k ⊕ Fin k → RV0 O | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ C₂} :=
    (isRVSet_rvCorrespondence W V d hd).mono fun _ => subset_univ _
  have hd₄ : isRVSet M₀ 𝔸 {z | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ C₄} :=
    isRVSet_precomp Sum.swap hd₁
  obtain ⟨X₁, hdX₁, hkX₁, hX₁⟩ :=
    rvCorrespondence_isLocalBijectionAt laws sat tsmooth T separate U W e he
  obtain ⟨X₂, hdX₂, hkX₂, hX₂⟩ :=
    exists_small_set_mem_interior_boxLocus laws sat tsmooth T separate W V d hd
  obtain ⟨X₃, hdX₃, hkX₃, hX₃⟩ :=
    exists_small_set_mem_interior_boxLocus laws sat tsmooth T separate U V (d ∘ e) hde
  obtain ⟨hdY₂, hkY₂⟩ := smallRVPreimage laws e he hdX₂ hkX₂
  let Y₂ := ObjectLift.tagImage (U := W) (V := U) e.symm X₂
  obtain ⟨Y₁, hdY₁, hkY₁, hY₁⟩ :=
    exists_small_set_mem_interior_boxLocus laws sat tsmooth T separate U' W (e ∘ incl)
      (rvGraph_restrict hBU (fun x => (e x).val) he hB)
  obtain ⟨Y₃, hdY₃, hkY₃, hY₃⟩ :=
    exists_small_set_mem_interior_boxLocus laws sat tsmooth T separate U' V ((d ∘ e) ∘ incl)
      (rvGraph_restrict hBU (fun x => (d (e x)).val) hde hB)
  let X := X₁ ∪ Y₂ ∪ X₃ ∪ Y₁ ∪ Y₃
  have hdX₁₂ : isRVSet M₀ S (X₁ ∪ Y₂) := hdX₁.union hdY₂
  have hdX₁₃ : isRVSet M₀ S (X₁ ∪ Y₂ ∪ X₃) := hdX₁₂.union hdX₃
  have hdX : isRVSet M₀ S (X₁ ∪ Y₂ ∪ X₃ ∪ Y₁) := hdX₁₃.union hdY₁
  have hkX := rvDimLT_union laws hdX hdY₃
    (rvDimLT_union laws hdX₁₃ hdY₁
      (rvDimLT_union laws hdX₁₂ hdX₃
        (rvDimLT_union laws hdX₁ hdY₂ hkX₁ hkY₂) hkX₃) hkY₁)
    hkY₃
  by_contra hn
  obtain ⟨x, hxB, hxX⟩ : (B \ X).Nonempty := by
    by_contra h
    exact hn (RVDimLT.mono O hkX (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp h)))
  let x' : U'.carrier := ⟨x, hxB⟩
  let p := incl x'
  let a := U.label p
  let b := W.label (e p)
  let c := V.label (d (e p))
  have havoid : ¬((((x ∈ X₁ ∨ x ∈ Y₂) ∨ x ∈ X₃) ∨ x ∈ Y₁) ∨ x ∈ Y₃) := hxX
  simp only [not_or] at havoid
  obtain ⟨⟨⟨⟨hx₁, hx₂⟩, hx₃⟩, hy₁⟩, hy₃⟩ := havoid
  obtain ⟨A, D, f, i, oA, oD, haA, hbD, hfd, hiA, hinv, hfc, hic, hfg⟩ := hX₁ p hx₁
  have h₂ : (e p).val ∉ X₂ := fun h =>
    hx₂ ⟨e p, h, congrArg Subtype.val (e.symm_apply_apply p)⟩
  obtain ⟨D₂, E₂, g, oD₂, oE₂, hbD₂, hcE₂, hgE₂, hgc, hgg⟩ :=
    exists_localFunction_of_mem_interior (hX₂ (e p) h₂) (show (b, c) ∈ C₂ from ⟨e p, rfl⟩)
  obtain ⟨A₃, E₃, h, oA₃, oE₃, haA₃, hcE₃, hhE₃, hhc, hhg⟩ :=
    exists_localFunction_of_mem_interior (hX₃ p hx₃) (show (a, c) ∈ C₃ from ⟨p, rfl⟩)
  obtain ⟨A₁', D', f', oA₁', -, haA₁', hbD', hf'D', hf'c, hf'g⟩ :=
    exists_localFunction_of_mem_interior (hY₁ x' hy₁) (show (a, b) ∈ C₁' from ⟨x', rfl⟩)
  obtain ⟨A₃', E', h', oA₃', -, haA₃', hcE', hh'E', hh'c, hh'g⟩ :=
    exists_localFunction_of_mem_interior (hY₃ x' hy₃) (show (a, c) ∈ C₃' from ⟨x', rfl⟩)
  have hfa : f a = b := ((hfg a haA b hbD).mp ⟨p, rfl⟩).symm
  have hig (y) (hy : y ∈ D) (x) (hx : x ∈ A) : (y, x) ∈ C₄ ↔ x = i y :=
    (hfg x hx y hy).trans ⟨fun h => h.symm ▸ (hinv.1 hx).symm,
      fun h => h ▸ (hinv.2 hy).symm⟩
  let N := {y |
    y ∈ A₁' ∧ y ∈ A₃' ∧ y ∈ A ∧ y ∈ A₃ ∧
      f' y ∈ D ∩ D₂ ∧ h' y ∈ E₂ ∩ E₃}
  have hpre₁ : f' ⁻¹' (D ∩ D₂) ∈ 𝓝 a :=
    (hf'c.continuousAt (oA₁'.mem_nhds haA₁')).preimage_mem_nhds <| by
      change D ∩ D₂ ∈ 𝓝 (f' a)
      rw [← (hf'g a haA₁' b hbD').mp ⟨x', rfl⟩]
      exact (oD.inter oD₂).mem_nhds ⟨hbD, hbD₂⟩
  have hpre₂ : h' ⁻¹' (E₂ ∩ E₃) ∈ 𝓝 a :=
    (hh'c.continuousAt (oA₃'.mem_nhds haA₃')).preimage_mem_nhds <| by
      change E₂ ∩ E₃ ∈ 𝓝 (h' a)
      rw [← (hh'g a haA₃' c hcE').mp ⟨x', rfl⟩]
      exact (oE₂.inter oE₃).mem_nhds ⟨hcE₂, hcE₃⟩
  have hN : N ∈ 𝓝 a := by
    filter_upwards [oA₁'.mem_nhds haA₁', oA₃'.mem_nhds haA₃', oA.mem_nhds haA,
      oA₃.mem_nhds haA₃, hpre₁, hpre₂] with y h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hpts (y) (hy : y ∈ N) : ∃ q : U'.carrier, U.label (incl q) = y ∧
      W.label (e (incl q)) = f y ∧ V.label (d (e (incl q))) = h y ∧ f y ∈ D₂ ∧
      g (f y) = h y := by
    obtain ⟨hy₁, hy₃, hyA, hyA₃, hyD, hyE⟩ := hy
    obtain ⟨q, hq⟩ := (hf'g y hy₁ (f' y) (hf'D' hy₁)).mpr rfl
    obtain ⟨q', hq'⟩ := (hh'g y hy₃ (h' y) (hh'E' hy₃)).mpr rfl
    have hqq' : q = q' := hInj ((congrArg Prod.fst hq).trans (congrArg Prod.fst hq').symm)
    subst q'
    have hey := (hfg y hyA (f' y) hyD.1).mp ⟨incl q, hq⟩
    have hhy := (hhg y hyA₃ (h' y) hyE.2).mp ⟨incl q, hq'⟩
    have hq₁ : W.label (e (incl q)) = f' y := congrArg Prod.snd hq
    have hq₃ : V.label (d (e (incl q))) = h' y := congrArg Prod.snd hq'
    have hgy := (hgg (f' y) hyD.2 (h' y) hyE.1).mp ⟨e (incl q), Prod.ext hq₁ hq₃⟩
    exact ⟨q, congrArg Prod.fst hq, (congrArg Prod.snd hq).trans hey,
      (congrArg Prod.snd hq').trans hhy, hey ▸ hyD.2, hey ▸ hhy ▸ hgy.symm⟩
  have hny (y) (hy : y ∈ N) :
      (∀ j, y j ≠ 0) ∧ (∀ j, f y j ≠ 0) ∧ (∀ j, g (f y) j ≠ 0) := by
    obtain ⟨q, h₁, h₂, h₃, -, h₄⟩ := hpts y hy
    rw [h₄, ← h₂, ← h₃, ← h₁]
    exact ⟨U.nonzero _, W.nonzero _, V.nonzero _⟩
  obtain ⟨Z, hZ, oZ, ⟨z, hz⟩, hZs⟩ :=
    exists_open_normalizedStrict_localGraph rdi tsmooth pure hd₁ oA oD haA hbD
      (U.nonzero p) (W.nonzero (e p)) hfa hfc hfg hN
  have oZim : IsOpen (f '' Z) :=
    Section4.isOpen_image_of_continuousAt_leftInverse
      ⟨hfd, hinv.1.injOn, fun y hy => ⟨i y, hiA hy, hinv.2 hy⟩⟩ hinv.1 oZ
      (fun _ hx => (hZ hx).2) (fun _ hx => oD.interior_eq.symm ▸ hfd (hZ hx).2)
      (fun _ hx => (hic _ (hfd (hZ hx).2)).continuousAt (oD.mem_nhds (hfd (hZ hx).2)))
  obtain ⟨Y, hY, oY, ⟨t, ht⟩, hYs⟩ :=
    exists_open_normalizedStrict_localGraph rdi tsmooth pure hd₂ oD₂ oE₂
      (hpts z (hZ hz).1).choose_spec.2.2.2.1
    (hgE₂ (hpts z (hZ hz).1).choose_spec.2.2.2.1)
    (hny z (hZ hz).1).2.1 (hny z (hZ hz).1).2.2 rfl hgc hgg
    (oZim.mem_nhds (mem_image_of_mem _ hz))
  obtain ⟨s, hs, rfl⟩ := (hY ht).1
  obtain ⟨T', hT', -, ⟨t', ht'⟩, hTs⟩ :=
    exists_open_normalizedStrict_localGraph rdi tsmooth pure hd₄ oD oA
      (hfd (hZ hs).2) (hiA (hfd (hZ hs).2)) (hny s (hZ hs).1).2.1
      ((hinv.1 (hZ hs).2).symm ▸ (hny s (hZ hs).1).1) rfl hic hig (oY.mem_nhds ht)
  obtain ⟨y, hy, rfl⟩ := (hY (hT' ht').1).1
  have hyN := (hZ hy).1
  obtain ⟨q, h₁, h₂, h₃, hyD₂, hcomp⟩ := hpts y hyN
  have hyA := (hZ hy).2
  have hyyA₃ : y ∈ A₃ := hyN.2.2.2.1
  obtain ⟨M, hM⟩ := hZs y hy
  obtain ⟨K', hK⟩ := hYs (f y) (hT' ht').1
  obtain ⟨J, hJ⟩ := hTs (f y) ht'
  rw [hinv.1 hyA] at hJ
  have him : i ∘ f =ᶠ[𝓝 y] id := by
    filter_upwards [oA.mem_nhds hyA] with x hx
    exact hinv.1 hx
  have hEq : g ∘ f =ᶠ[𝓝 y] h := by
    filter_upwards [oZ.mem_nhds hy] with x hx
    exact (hpts x (hZ hx).1).choose_spec.2.2.2.2
  have hfcy := hfc.continuousAt (oA.mem_nhds hyA)
  obtain ⟨hy₀, hfy₀, -⟩ := hny y hyN
  have hMd := (hasStrictPartialsAt_torConj_inverse hy₀ hfy₀ rfl hfcy him hM hJ).1
  have hMK : HasStrictPartialsAt (torConj O y (h y) h) 1 (K' * M) :=
    hcomp ▸ hasStrictPartialsAt_torConj_comp hy₀ hfy₀ rfl hfcy hEq hM hK
  have p₁ : NormalizedRVLocalMap C₁ y (f y) M :=
    ⟨f, ⟨A, D, oA, oD, hyA, hfd hyA, hfd, hfg⟩, hfcy, rfl, hM⟩
  have p₂ : NormalizedRVLocalMap C₂ (f y) (h y) K' := by
    rw [← hcomp]
    exact ⟨g, ⟨D₂, E₂, oD₂, oE₂, hyD₂, hgE₂ hyD₂, hgE₂, hgg⟩,
      hgc.continuousAt (oD₂.mem_nhds hyD₂), rfl, hK⟩
  have p₃ : NormalizedRVLocalMap C₃ y (h y) (K' * M) :=
    ⟨h, ⟨A₃, E₃, oA₃, oE₃, hyyA₃, hhE₃ hyyA₃, hhE₃, hhg⟩,
      hhc.continuousAt (oA₃.mem_nhds hyyA₃), rfl, hMK⟩
  exact hbad (incl q) (hBB q.property) M K' (h₁.symm ▸ h₂.symm ▸ p₁)
    (h₂.symm ▸ h₃.symm ▸ p₂) (h₁.symm ▸ h₃.symm ▸ p₃) hMd

private theorem mixedPred_rvTotalResidue {S : SortedSubstructure M₀} {I R : Type}
    (i : I) (j : R) :
    MixedPred (O := O) (J := L) (P := P) S (fun (v : I → K) t =>
      t j = residueRV O (totalResidue O (v i))) := by
  let o : R ⊕ Unit := .inr ()
  have hunit := mixedPred_of_isRVSet (I := I) (isRVSet_unit (S := S) o) id
  have h0 := Section4.mixedPred_rv_eq_param (S := S) (I := I)
    (Sum.inl j : R ⊕ Unit) 0 zero_mem_base
  have heq := MixedPred.eq_rv (S := S) (I := I) (Sum.inl j) o
  have h := (mixedPred_rv_eq (S := S) i o).and
    ((hunit.and heq).or (hunit.not.and h0))
  refine ((h.comap (Sum.inl : I → I ⊕ Empty) id).exists_mixed (Y := Empty)).congr ?_
  intro v t
  simp only [Function.comp_id, Sum.elim_comp_inl, Sum.elim_inl, Sum.elim_inr,
    mem_ofPred_eq, o]
  have ht (x : K) : residueRV O (totalResidue O x) =
      if unsignedValue O (rv O x) = 1 then rv O x else 0 := by
    classical
    have he : unsignedValue O (rv O x) = O.valuation x := unsignedValue_rv O x
    by_cases hx : x ∈ O
    · rw [totalResidue_of_mem O hx, residueRV_residue, he]
    · have hu : O.valuation x ≠ 1 := fun h => hx ((O.valuation_le_one_iff x).mp h.le)
      rw [he, ite_eq_right hu, totalResidue, dite_eq_right hx, residueRV_zero]
  rw [ht, eq_ite_iff]
  exact ⟨fun ⟨_, z, hz, h⟩ => hz ▸ h, fun h => ⟨Empty.elim, fun _ => rv O (v i), rfl, h⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem residueRep_data {r : Residue O} {x : K} (hx : rv O x = residueRV O r) :
    ∃ h : x ∈ O, IsLocalRing.residue O (⟨x, h⟩ : O) = r := by
  have hm : rv O x ∈ range (residueRV O) := ⟨r, hx.symm⟩
  rw [range_residueRV, mem_ofPred_eq, rv_eq_zero_iff, unsignedValue_rv] at hm
  have hO' : x ∈ O := hm.elim (fun h => h.symm ▸ O.zero_mem)
    (fun h => (O.valuation_le_one_iff x).mp h.le)
  exact ⟨hO', by simpa only [rvResidue_rv, totalResidue_of_mem O hO', rvResidue_residueRV]
    using congrArg (rvResidue O) hx⟩

/-- A definable field operation that descends to the residue field has a definable residue graph. -/
private theorem isRVSet_residue_op {S : SortedSubstructure M₀} {I : Type} [Finite I]
    (f : (I → K) → K) (g : (I → Residue O) → Residue O)
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl)))
    (reduce : ∀ x : I → O, totalResidue O (f (Subtype.val ∘ x)) =
      g (IsLocalRing.residue O ∘ x)) :
    isRVSet M₀ S {w : I ⊕ Unit → RV0 O | ∃ x : I → Residue O,
      (∀ i, w (.inl i) = residueRV O (x i)) ∧ w (.inr ()) = residueRV O (g x)} := by
  let R := I ⊕ Unit
  let W := Empty ⊕ R
  have hv := MixedPred.iInter fun i : I =>
    mixedPred_rv_eq (S := S) (Sum.inr (.inl i) : W) (Sum.inl i : R)
  have hg := hf.comap (Sum.inr : R → W) (Empty.elim : Empty → R)
  have hr := mixedPred_rvTotalResidue (S := S) (Sum.inr (.inr ()) : W) (Sum.inr () : R)
  have hguard := MixedPred.iInter fun i : I =>
    mixedPred_of_isRVSet (I := W) (isRVSet_residueRange (S := S) (.inl i : R)) id
  apply isRVSet_of_mixedPred
  refine (hguard.and (hv.and (hg.and hr))).exists_vf.congr fun _ t => ?_
  constructor
  · rintro ⟨z, hrange, hrv, hval, hred⟩
    choose x hx using hrange
    choose ho hres using fun i => residueRep_data ((hrv i).symm.trans (hx i).symm)
    let a (i : I) : O := ⟨z (.inl i), ho i⟩
    refine ⟨x, fun i => (hx i).symm, ?_⟩
    change z (.inr ()) = f (z ∘ Sum.inl) at hval
    change t (.inr ()) = residueRV O (totalResidue O (z (.inr ()))) at hred
    rw [hred, hval, show z ∘ Sum.inl = Subtype.val ∘ a from rfl, reduce]
    exact congrArg (residueRV O ∘ g) (funext hres)
  · rintro ⟨x, hx, hval⟩
    choose y hy using fun i : I => rv_surjective O (t (.inl i))
    choose ho hres using fun i => residueRep_data ((hy i).trans (hx i))
    let a (i : I) : O := ⟨y i, ho i⟩
    refine ⟨Sum.elim y (fun _ => f y), fun i => ⟨x i, (hx i).symm⟩,
      fun i => (hy i).symm, rfl, ?_⟩
    rw [hval]
    change residueRV O (g x) = residueRV O (totalResidue O (f (Subtype.val ∘ a)))
    rw [reduce, show IsLocalRing.residue O ∘ a = x from funext hres]

/-- Subtraction on the residue field, expressed on its embedded RV coordinates. -/
@[expose]
def residueSubtraction (x y d : RV) : Prop :=
  ∃ a b : Residue O, x = residueRV O a ∧ y = residueRV O b ∧ d = residueRV O (a - b)

private theorem mixedPred_fieldTerm {S : SortedSubstructure M₀} {I : Type}
    (τ : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars (I ⊕ Unit) Empty s) .vf)
    (f : (I → K) → K)
    (hτ : ∀ w : (s : TCsort) → VRVars (I ⊕ Unit) Empty s → CanonicalSort O s,
      τ.realize M₀ (fun s => Sum.elim Subtype.val (w s)) = f (w .vf ∘ Sum.inl)) :
    MixedPred S (I := I ⊕ Unit) (R := Empty) (fun v _ => v (.inr ()) = f (v ∘ Sum.inl)) := by
  have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars (I ⊕ Unit) Empty) .vf (.inr ()) τ
  unfold MixedPred
  convert h using 1
  ext w
  rw [mem_ofPred_eq, mem_ofPred_eq, hτ]

section ResidueOperations

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- Subtraction of two embedded residues has a definable graph in RV. -/
private theorem isRVSet_residue_sub {S : SortedSubstructure M₀} :
    isRVSet M₀ S {w : Fin 2 ⊕ Unit → RV |
      residueSubtraction (w (.inl 0)) (w (.inl 1)) (w (.inr ()))} := by
  let op : (Fin 2 → K) → K := fun x => x 0 - x 1
  let op' : (Fin 2 → Residue O) → Residue O := fun x => x 0 - x 1
  have hop := mixedPred_fieldTerm (S := S)
    (vfSubTerm F (.var (.inr (.inl 0))) (.var (.inr (.inl 1)))) op fun w => by
      rw [realize_vfSubTerm O hO.out P hF]
      rfl
  have hred (x : Fin 2 → O) : totalResidue O (op (Subtype.val ∘ x)) =
      op' (IsLocalRing.residue O ∘ x) := by
    change totalResidue O ((x 0 - x 1 : O) : K) = _
    rw [totalResidue_of_mem O (x 0 - x 1).property]
    exact map_sub _ _ _
  convert isRVSet_residue_op op op' hop hred using 1
  ext w
  constructor
  · rintro ⟨x, y, h₁, h₂, h₃⟩
    refine ⟨![x,y], fun i => ?_, h₃⟩
    fin_cases i <;> assumption
  · rintro ⟨x, hx, hy⟩
    exact ⟨x 0, x 1, hx 0, hx 1, hy⟩

/-- The determinant of a matrix of embedded residues has a definable graph in RV. -/
private theorem isRVSet_residue_det {S : SortedSubstructure M₀} {k : ℕ} :
    isRVSet M₀ S {w : (Fin k × Fin k) ⊕ Unit → RV0 O |
      ∃ D : Matrix (Fin k) (Fin k) (Residue O),
        (∀ i j, w (.inl (i, j)) = residueRV O (D i j)) ∧ w (.inr ()) = residueRV O D.det} := by
  let I := Fin k × Fin k
  let W := fun s => (S.carrier s : Type u) ⊕ VRVars (I ⊕ Unit) Empty s
  let op : (I → K) → K := fun v => (Matrix.of fun i j => v (i, j)).det
  let op' : (I → Residue O) → Residue O := fun v => (Matrix.of fun i j => v (i, j)).det
  obtain ⟨τ, hτ⟩ := exists_det_term O hO.out P (W := W) (F := F)
    (fun i j => (.var (.inr (.inl (i,j))) : SortedTerm L E W .vf)) hF
  have hop := mixedPred_fieldTerm τ op fun w => hτ _
  have hred (x : I → O) : totalResidue O (op (Subtype.val ∘ x)) =
      op' (IsLocalRing.residue O ∘ x) := by
    let A : Matrix (Fin k) (Fin k) O := Matrix.of fun i j => x (i, j)
    have he : op (Subtype.val ∘ x) = (A.det : K) := (RingHom.map_det O.subtype A).symm
    rw [he, totalResidue_of_mem O A.det.property, RingHom.map_det]
    rfl
  refine isRVSet_pred_congr (isRVSet_residue_op op op' hop hred) fun w => ?_
  exact ⟨fun ⟨x, hx, hy⟩ => ⟨Matrix.of fun i j => x (i, j), fun i j => hx (i, j), hy⟩,
    fun ⟨D, hx, hy⟩ => ⟨fun ij => D ij.1 ij.2, fun ij => hx ij.1 ij.2, hy⟩⟩

end ResidueOperations

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The difference of two embedded residues is their unique embedded difference. -/
private theorem residueSubtraction_iff (a b : Residue O) (d : RV) :
    residueSubtraction (residueRV O a) (residueRV O b) d ↔ d = residueRV O (a - b) := by
  simp [residueSubtraction, (residueRV_injective O).eq_iff]

/-- Absolute value comparison on embedded residue coordinates. -/
@[expose]
def residueAbsLt (x b : RV) : Prop :=
  0 < b ∧ x * x < b * b

private theorem residueAbsLt_iff (a b : Residue O) :
    residueAbsLt (residueRV O a) (residueRV O b) ↔ 0 < b ∧ |a| < b := by
  unfold residueAbsLt
  rw [← residueRV_zero O, ← residueRV_mul O, ← residueRV_mul O]
  simp only [(residueRV_strictMono O hO.out).lt_iff_lt]
  exact and_congr_right fun hb => by
    simpa only [abs_of_pos hb] using (abs_lt_iff_mul_self_lt (a := a) (b := b)).symm

/-- A box-local secant estimate for one entry of a normalized Jacobian. -/
@[expose]
def NormalizedRVSlope {k : ℕ} (C : CSet k) (u v : Fin k → RV) (i j : Fin k) (d : RV) :
    Prop :=
  d ∈ range (residueRV O) ∧ ∃ a b : Fin k → RV, v ∈ openBox a b ∧
    ∀ ε : RV, 0 < ε → ε ∈ range (residueRV O) →
      ∃ δ : RV, 0 < δ ∧ δ ∈ range (residueRV O) ∧
        ∀ (w x : Fin k → RV) (s h q diff quot err : RV),
          w ∈ openBox a b → (x, w) ∈ C →
          (∀ l, l ≠ j → x l = u l) → x j = u j * s →
          residueSubtraction s 1 h → residueAbsLt h δ → h ≠ 0 →
          q = w i / v i → residueSubtraction q 1 diff → quot = diff / h →
          residueSubtraction quot d err → residueAbsLt err ε

private theorem isRVSet_order_pos {S : SortedSubstructure M₀} {I : Type} (i : I) :
    isRVSet M₀ S {w : I → RV | 0 < w i} :=
  isRVSet_pred_congr (isRVSet_pos i) (fun _ => isPositiveRV_iff_pos O hO.out)

/-- The bound given by the absolute values of two embedded residues is definable. -/
private theorem isRVSet_residueAbsLt {S : SortedSubstructure M₀} {I : Type} (i j : I) :
    isRVSet M₀ S {w : I → RV | residueAbsLt (w i) (w j)} := by
  refine isRVSet_inter (isRVSet_order_pos (S := S) j)
    (B := {w : I → RV | w i * w i < w j * w j}) ?_
  refine isRVSet_pred_congr (isRVSet_project (J := Bool)
    (isRVSet_inter (isRVSet_mul (.inl i) (.inl i) (.inr false))
      (isRVSet_inter (isRVSet_mul (.inl j) (.inl j) (.inr true))
        (isRVSet_lt (.inr false) (.inr true))))) fun w => ?_
  constructor
  · rintro ⟨t, ht, ht', h⟩
    simpa only [mem_ofPred_eq, Sum.elim_inr, show t false = w i * w i from ht,
      show t true = w j * w j from ht'] using h
  · exact fun h => ⟨fun b => if b then w j * w j else w i * w i, rfl, rfl, h⟩

/-- Each normalized slope can be expressed by quantifying only over RV coordinates. -/
theorem isRVSet_normalizedRVSlope {S : SortedSubstructure M₀} {k : ℕ} {C : CSet k}
    (hC : isRVSet M₀ S {w | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C})
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (i j : Fin k) :
    isRVSet M₀ S {w : (Fin k ⊕ Fin k) ⊕ Unit → RV |
      NormalizedRVSlope C (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr)
        i j (w (.inr ()))} := by
  let I := (Fin k ⊕ Fin k) ⊕ Unit
  let J := I ⊕ (Fin k ⊕ Fin k)
  let R := (J ⊕ Unit) ⊕ Unit
  let T := R ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 7)
  let b (r : J) : T := .inl (.inl (.inl r))
  let u (l : Fin k) := b (.inl (.inl (.inl l)))
  let v (l : Fin k) := b (.inl (.inl (.inr l)))
  let d := b (.inl (.inr ()))
  let lo (l : Fin k) := b (.inr (.inl l))
  let hi (l : Fin k) := b (.inr (.inr l))
  let eps : T := .inl (.inl (.inr ()))
  let delta : T := .inl (.inr ())
  let x (l : Fin k) : T := .inr (.inl (.inr l))
  let y (l : Fin k) : T := .inr (.inl (.inl l))
  let s (n : Fin 7) : T := .inr (.inr n)
  have hSub (a c e : T) :
      isRVSet M₀ S {w | residueSubtraction (w a) (w c) (w e)} := by
    exact isRVSet_precomp (Sum.elim ![a, c] (fun _ => e)) (isRVSet_residue_sub hF)
  have hSlice := isRVSet_iInter (J := {l : Fin k // l ≠ j}) fun l =>
    isRVSet_eq (S := S) (x l.val) (u l.val)
  have hSlice' : isRVSet M₀ S {w : T → RV | ∀ l, l ≠ j → w (x l) = w (u l)} := by
    convert hSlice using 1
    ext w
    simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
  have hImp := isRVSet_imp (isRVSet_openBox_comp y lo hi) <|
    isRVSet_imp (isRVSet_corr_comp hC x y) <| isRVSet_imp hSlice' <|
    isRVSet_imp (isRVSet_mul (u j) (s 0) (x j)) <|
    isRVSet_imp (isRVSet_eq_param (s 6) 1 one_mem_base) <|
    isRVSet_imp (hSub (s 0) (s 6) (s 1)) <| isRVSet_imp (isRVSet_residueAbsLt (s 1) delta) <|
    isRVSet_imp (isRVSet_compl (isRVSet_eq_param (s 1) 0 zero_mem_base)) <|
    isRVSet_imp (isRVSet_div (y i) (v i) (s 2)) <| isRVSet_imp (hSub (s 2) (s 6) (s 3)) <|
    isRVSet_imp (isRVSet_div (s 3) (s 1) (s 4)) <|
    isRVSet_imp (hSub (s 4) d (s 5)) (isRVSet_residueAbsLt (s 5) eps)
  have hDelta := isRVSet_project (I := J ⊕ Unit) (J := Unit)
    (isRVSet_inter (isRVSet_order_pos (.inr ())) (isRVSet_inter (isRVSet_residueRange (.inr ()))
      (isRVSet_forall hImp)))
  have hEps := isRVSet_forall (I := J) (J := Unit)
    (isRVSet_imp (isRVSet_order_pos (.inr ()))
      (isRVSet_imp (isRVSet_residueRange (.inr ())) hDelta))
  have hBox := isRVSet_project (I := I) (J := Fin k ⊕ Fin k)
    (isRVSet_inter (isRVSet_openBox_comp (S' := S) (Sum.inl ∘ Sum.inl ∘ Sum.inr)
      (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)) hEps)
  unfold NormalizedRVSlope
  refine isRVSet_inter (S := S) (isRVSet_residueRange (.inr () : I)) ?_
  refine isRVSet_pred_congr hBox fun w => ?_
  constructor
  · rintro ⟨a, hv, H⟩
    refine ⟨a ∘ Sum.inl, a ∘ Sum.inr, hv, fun e he heR => ?_⟩
    obtain ⟨δ, hp, hr, h⟩ := H (fun _ => e) he heR
    refine ⟨δ (), hp, hr, ?_⟩
    intro y' x' s' r q diff quot err hy hc hx hs hd hn h₀ hq hf ht hh
    exact h (Sum.elim (Sum.elim y' x') ![s', r, q, diff, quot, err, 1])
      hy hc hx hs rfl hd hn h₀ hq hf ht hh
  · rintro ⟨a, c, hv, H⟩
    refine ⟨Sum.elim a c, hv, fun e he heR => ?_⟩
    obtain ⟨δ, hp, hr, h⟩ := H (e ()) he heR
    refine ⟨fun _ => δ, hp, hr, fun t hy hc hx hs h₁ hd hn h₀ hq hf ht hh => ?_⟩
    change t (.inr 6) = 1 at h₁
    exact h _ _ _ _ _ _ _ _ hy hc hx hs (h₁ ▸ hd) hn h₀ hq (h₁ ▸ hf) ht hh

/-- A neighbourhood of one contains an open radius ball in the residue field. -/
private theorem exists_residue_radius {U : Set (Residue O)} (hU : U ∈ 𝓝 (1 : Residue O)) :
    ∃ r : Residue O, 0 < r ∧ ∀ t : Residue O, |t - 1| < r → t ∈ U := by
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  refine ⟨min (1 - a) (b - 1), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun t ht => hs ⟨?_, ?_⟩⟩
  · linarith [(abs_lt.mp ht).1, min_le_left (1 - a) (b - 1)]
  · linarith [(abs_lt.mp ht).2, min_le_right (1 - a) (b - 1)]

/-- On a continuous local graph the RV secant predicate is the normalized partial derivative. -/
theorem normalizedRVSlope_iff_of_local {k : ℕ} {C : CSet k} {u v : Fin k → RV}
    {φ : (Fin k → RV) → Fin k → RV} (hu : ∀ l, u l ≠ 0) (hv : ∀ l, v l ≠ 0)
    (hc : (u, v) ∈ C) (hloc : IsLocalFunctionAt O C u v φ) (hcont : ContinuousAt φ u)
    (i j : Fin k) (d : Residue O) :
    NormalizedRVSlope C u v i j (residueRV O d) ↔
      HasOrderDerivativeAt (fun s => torConj O u v φ (Function.update 1 j s) i) 1 d := by
  classical
  obtain ⟨A, B, oA, oB, huA, hvB, hAB, hg⟩ := hloc
  have hφu : φ u = v := ((hg u huA v hvB).mp hc).symm
  let γ (s : Residue O) := torChart O u (Function.update 1 j s)
  let f (s : Residue O) := torConj O u v φ (Function.update 1 j s) i
  have hupd : Function.update (1 : Fin k → Residue O) j 1 = 1 :=
    Function.update_eq_self j (1 : Fin k → Residue O)
  have hγ1 : γ 1 = u := by
    change torChart O u (Function.update 1 j 1) = u
    rw [hupd]
    exact normalizedChart_one O u
  have hγc : ContinuousAt γ 1 := by
    have ht : ContinuousAt (torChart O u) (Function.update (1 : Fin k → Residue O) j 1) :=
      hupd.symm ▸ torChart_continuousAt_one hu
    exact ht.comp (continuous_const.update j continuous_id).continuousAt
  have hf1 : f 1 = 1 := by
    simpa only [f, hupd, Pi.one_apply] using congrFun (torConj_one hv hφu) i
  have hγN : ∀ᶠ s in 𝓝 (1 : Residue O), γ s ∈ A := hγc.preimage_mem_nhds
    (hγ1.symm ▸ oA.mem_nhds huA)
  have hφγc : ContinuousAt (φ ∘ γ) 1 :=
    (show ContinuousAt φ (γ 1) by rwa [hγ1]).comp hγc
  have hφγ1 : (φ ∘ γ) 1 = v := by simp only [Function.comp_apply, hγ1, hφu]
  let N := {y : Fin k → RV | ∀ l, unsignedValue O (y l) = unsignedValue O (v l)}
  have hN : N ∈ 𝓝 ((φ ∘ γ) 1) := by
    rw [hφγ1]
    exact (unsignedValueTuple_isOpen v hv).mem_nhds (fun _ => rfl)
  have hvalN : ∀ᶠ s in 𝓝 (1 : Residue O),
      unsignedValue O (φ (γ s) i) = unsignedValue O (v i) := by
    filter_upwards [hφγc.preimage_mem_nhds hN] with s hs
    exact hs i
  have pos {r : Residue O} : 0 < residueRV O r ↔ 0 < r := by
    rw [← residueRV_zero O, (residueRV_strictMono O hO.out).lt_iff_lt]
  have hquot (s : Residue O) (hs : unsignedValue O (φ (γ s) i) = unsignedValue O (v i)) :
      residueRV O (f s) = φ (γ s) i / v i :=
    residueRV_rvResidue_of_mem_range O (div_mem_residueRV_of_equal_unsignedValue O hs)
  have hj (s : Residue O) : γ s j = u j * residueRV O s := by
    change u j * residueRV O (Function.update (1 : Fin k → Residue O) j s j) = _
    rw [Function.update_self]
  have haway (s : Residue O) (l : Fin k) (hl : l ≠ j) : γ s l = u l := by
    change u l * residueRV O (Function.update (1 : Fin k → Residue O) j s l) = _
    rw [Function.update_of_ne hl, Pi.one_apply, residueRV_one, mul_one (u l)]
  rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
  change NormalizedRVSlope C u v i j (residueRV O d) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ h : Residue O, h ≠ 0 → |h| < δ →
      |(f (1 + h) - f 1) / h - d| < ε
  constructor
  · rintro ⟨-, a, b, hvab, hs⟩ ε hε
    obtain ⟨δr, hδpos, ⟨δ, rfl⟩, H⟩ := hs (residueRV O ε) (pos.mpr hε) ⟨ε, rfl⟩
    have hδ := pos.mp hδpos
    have hboxN : ∀ᶠ s in 𝓝 (1 : Residue O), φ (γ s) ∈ openBox a b :=
      hφγc.preimage_mem_nhds (hφγ1.symm ▸ (isOpen_openBox a b).mem_nhds hvab)
    obtain ⟨r, hr, hnear⟩ := exists_residue_radius
      (hγN.and (hboxN.and hvalN) : {s | γ s ∈ A ∧ φ (γ s) ∈ openBox a b ∧
        unsignedValue O (φ (γ s) i) = unsignedValue O (v i)} ∈ 𝓝 (1 : Residue O))
    refine ⟨min δ r, lt_min hδ hr, fun h h0 hh => ?_⟩
    obtain ⟨hxA, hwBox, hwVal⟩ := hnear (1 + h)
      (by simpa only [add_sub_cancel_left] using hh.trans_le (min_le_right δ r))
    let y := f (1 + h)
    let Q := (y - 1) / h
    have hH := H (φ (γ (1 + h))) (γ (1 + h)) (residueRV O (1 + h)) (residueRV O h)
      (residueRV O y) (residueRV O (y - 1)) (residueRV O Q) (residueRV O (Q - d))
      hwBox ((hg _ hxA _ (hAB hxA)).mpr rfl) (haway _) (hj _)
      (by rw [← residueRV_one O, residueSubtraction_iff, add_sub_cancel_left])
      ((residueAbsLt_iff h δ).mpr ⟨hδ, hh.trans_le (min_le_left δ r)⟩)
      (residueRV_ne_zero h0) (hquot _ hwVal)
      (by rw [← residueRV_one O, residueSubtraction_iff]) (residueRV_div _ _)
      ((residueSubtraction_iff _ _ _).mpr rfl)
    rw [hf1]
    exact ((residueAbsLt_iff _ _).mp hH).2
  · intro hd
    obtain ⟨a, b, hvab, habB⟩ :=
      (mem_interior_iff_box B v).mp (oB.interior_eq.symm ▸ hvB)
    refine ⟨⟨d, rfl⟩, a, b, hvab, ?_⟩
    rintro ε hε ⟨e, rfl⟩
    obtain ⟨δ, hδ, H⟩ := hd e (pos.mp hε)
    obtain ⟨r, hr, hnear⟩ := exists_residue_radius
      (hγN.and hvalN : {s | γ s ∈ A ∧ unsignedValue O (φ (γ s) i) =
        unsignedValue O (v i)} ∈ 𝓝 (1 : Residue O))
    let Δ := min δ r
    refine ⟨residueRV O Δ, pos.mpr (lt_min hδ hr), ⟨Δ, rfl⟩, ?_⟩
    rintro w x s h q diff quot err hw hC hx hxs ⟨s', b', hs', hb', hh⟩ hlt h₀ hq
      hdiff hquot' herr
    have hb' : b' = 1 := (residueRV_injective O) (hb'.symm.trans (residueRV_one O).symm)
    subst b' s h
    have hm : x = γ s' := by
      funext l
      by_cases hl : l = j
      · subst l
        exact hxs.trans (hj s').symm
      · exact (hx l hl).trans (haway s' l hl).symm
    subst x
    have hr' : |s' - 1| < Δ := ((residueAbsLt_iff _ _).mp hlt).2
    obtain ⟨hA, hV⟩ := hnear s' (hr'.trans_le (min_le_right δ r))
    rw [(hg _ hA w (habB w hw)).mp hC, ← hquot s' hV] at hq
    subst q
    rw [← residueRV_one O, residueSubtraction_iff] at hdiff
    subst diff
    rw [← residueRV_div] at hquot'
    subst quot
    rw [residueSubtraction_iff] at herr
    subst err
    have hnon : s' - 1 ≠ 0 := fun hz => h₀ (by rw [hz, residueRV_zero])
    have h := H (s' - 1) hnon (hr'.trans_le (min_le_left δ r))
    rw [add_sub_cancel, hf1] at h
    exact (residueAbsLt_iff _ _).mpr ⟨pos.mp hε, h⟩

/-- An RV value is the embedded determinant of the normalized partials of a correspondence. -/
@[expose]
def NormalizedRVDet {k : ℕ} (C : CSet k) (u v : Fin k → RV) (p : RV) : Prop :=
  ∃ D : Matrix (Fin k) (Fin k) (Residue O),
    (∀ i j, NormalizedRVSlope C u v i j (residueRV O (D i j))) ∧ p = residueRV O D.det

/-- The relation giving the normalized determinant is definable on the label correspondence. -/
theorem isRVSet_normalizedRVDet {S : SortedSubstructure M₀} {k : ℕ} {C : CSet k}
    (hC : isRVSet M₀ S {w | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C})
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) :
    isRVSet M₀ S {w : (Fin k ⊕ Fin k) ⊕ Unit → RV |
      NormalizedRVDet C (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr) (w (.inr ()))} := by
  let I := (Fin k ⊕ Fin k) ⊕ Unit
  let J := Fin k × Fin k
  let θ (ij : J) : I ⊕ J := Sum.inr ij
  let p : I ⊕ J := Sum.inl (.inr ())
  let maps (ij : J) : I → I ⊕ J := Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => θ ij)
  have hSlopes := isRVSet_iInter fun ij : J =>
    isRVSet_precomp (maps ij) (isRVSet_normalizedRVSlope hC hF ij.1 ij.2)
  have hDet := isRVSet_precomp (Sum.elim θ fun _ => p) (isRVSet_residue_det (S := S) hF (k := k))
  refine isRVSet_pred_congr (isRVSet_project (isRVSet_inter hSlopes hDet)) fun w => ?_
  simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, NormalizedRVDet]
  symm
  constructor
  · rintro ⟨D, hs, hdet⟩
    exact ⟨fun ij => residueRV O (D ij.1 ij.2), fun ij => hs ij.1 ij.2,
      D, fun _ _ => rfl, hdet⟩
  · rintro ⟨t, hs, D, he, hdet⟩
    exact ⟨D, fun i j => he i j ▸ hs (i, j), hdet⟩

/-- On a continuous local graph the definable determinant is the normalized Jacobian. -/
theorem normalizedRVDet_iff_of_local {k : ℕ} {C : CSet k} {u v : Fin k → RV}
    {φ : (Fin k → RV) → Fin k → RV} (hu : ∀ l, u l ≠ 0) (hv : ∀ l, v l ≠ 0)
    (hc : (u, v) ∈ C) (hloc : IsLocalFunctionAt O C u v φ) (hcont : ContinuousAt φ u)
    (p : RV) :
    NormalizedRVDet C u v p ↔
      ∃ J : Residue O, p = residueRV O J ∧ HasNormalizedJacobian O C u v J := by
  have center {f} (hf : IsLocalFunctionAt O C u v f) := localFunction_center hc hf
  constructor
  · rintro ⟨D, hs, hD⟩
    refine ⟨D.det, hD, φ, D, hloc, fun i j => ?_, rfl⟩
    rw [center hloc]
    exact (normalizedRVSlope_iff_of_local hu hv hc hloc hcont i j (D i j)).mp (hs i j)
  · rintro ⟨J, hp, ψ, D, hψ, hD, rfl⟩
    have hnear := torConj_congr (v := v) hu (localFunction_eventuallyEq hloc hψ hcont
      (center hloc)).symm
    refine ⟨D, fun i j => ?_, hp⟩
    apply (normalizedRVSlope_iff_of_local hu hv hc hloc hcont i j (D i j)).mpr
    have h := hD i j
    rw [center hψ] at h
    exact hasOrderDerivativeAt_congr_nhds h (eventuallyEq_partial hnear i j)

/-- At a point of a continuous local graph, each normalized determinant is the Jacobian. -/
theorem normalizedRVDet_iff_hasNormalizedJacobian
    {k : ℕ} {C : CSet k} {u v : Fin k → RV} {φ : (Fin k → RV) → Fin k → RV}
    (hu : ∀ l, u l ≠ 0) (hv : ∀ l, v l ≠ 0) (hc : (u, v) ∈ C)
    (hloc : IsLocalFunctionAt O C u v φ) (hcont : ContinuousAt φ u) (J : Residue O) :
    NormalizedRVDet C u v (residueRV O J) ↔ HasNormalizedJacobian O C u v J := by
  simp [normalizedRVDet_iff_of_local hu hv hc hloc hcont, (residueRV_injective O).eq_iff]

/-- Pulling a definable scalar relation back along the two labels preserves definability. -/
theorem isRVSet_on_equiv_label_comp {S : SortedSubstructure M₀} {k : ℕ}
    (U V : RVObject M₀ S k) (e : U.carrier → V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    {Q : (Fin k → RV) → (Fin k → RV) → RV → Prop}
    (hQ : isRVSet M₀ S {w : (Fin k ⊕ Fin k) ⊕ Unit → RV |
      Q (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr) (w (.inr ()))}) :
    isRVSet M₀ S {w : Fin U.arity ⊕ Unit → RV |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧
        Q (U.label x) (V.label (e x)) (w (.inr ()))} := by
  let I := Fin U.arity ⊕ Unit
  let W := I ⊕ (Fin k ⊕ Fin k)
  let p : Fin U.arity ⊕ Fin k → W := Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
  let q : Fin U.arity ⊕ Fin k → W := Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
  let r : (Fin k ⊕ Fin k) ⊕ Unit → W := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  let label (y : V.carrier) : (univ : Set (Fin k → RV)) := ⟨V.label y, mem_univ _⟩
  have hU : isRVSet M₀ S {w | ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧
      U.label x = w ∘ Sum.inr} := U.graph
  have hV : isRVSet M₀ S {w | ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧
      V.label (e x) = w ∘ Sum.inr} := definable_rvGraph_comp e label he V.graph
  refine isRVSet_pred_congr (isRVSet_project (isRVSet_inter (isRVSet_precomp p hU)
    (isRVSet_inter (isRVSet_precomp q hV) (isRVSet_precomp r hQ)))) fun w => ?_
  symm
  constructor
  · rintro ⟨x, hx, hq⟩
    exact ⟨Sum.elim (U.label x) (V.label (e x)), ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, hq⟩
  · rintro ⟨t, ⟨x, hx, hU⟩, ⟨y, hy, hV⟩, hq⟩
    have hyx : y = x := Subtype.ext (hy.trans hx.symm)
    subst y
    exact ⟨x, hx, hU.symm ▸ hV.symm ▸ hq⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The coordinate products cancel when multiplying successive RV Jacobians. -/
theorem rvJacobian_chain {k : ℕ} (u z v : Fin k → RV0 O)
    (hz : ∀ i, z i ≠ 0) (A B : Residue O) :
    rvJacobian O u v (B * A) = rvJacobian O u z A * rvJacobian O z v B := by
  have hnz : (∏ i, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz i
  rw [rvJacobian, rvJacobian, rvJacobian, residueRV_mul]
  calc
    _ = (∏ i, u i)⁻¹ * (∏ i, v i) * (residueRV O B * residueRV O A) *
        ((∏ i, z i) * (∏ i, z i)⁻¹) := by
      simp only [mul_inv_cancel₀ (G₀ := RV) hnz, mul_one (M := RV)]
    _ = _ := by simp only [mul_assoc (G := RV), mul_left_comm (G := RV), mul_comm (G := RV)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The unsigned coordinate ratios multiply along successive label changes. -/
private theorem absGammaJacobian_chain {k : ℕ} (u z v : Fin k → RV0 O) (hz : ∀ i, z i ≠ 0) :
    absGammaJacobian O u v = absGammaJacobian O u z * absGammaJacobian O z v := by
  have hnz : (∏ i, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz i
  simp only [Section4.absGammaJacobian_eq]
  rw [← map_mul]
  exact congrArg (unsignedValue O)
    (div_mul_div_cancel₀' (G₀ := RV0 O) hnz (∏ i, u i) (∏ i, v i)).symm

/-- The coordinate-product rescaling of a form divided by a scalar with definable graph. -/
private theorem isRVGraph_rescale {S : SortedSubstructure M₀} {n k : ℕ}
    {A : Set (Fin n → RV0 O)} (u z : A → Fin k → RV0 O) (ω θ : A → RV0 O)
    (hu : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) u))
    (hz : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) z))
    (hω : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => ω x))
    (hθ : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => θ x)) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O)
      fun x (_ : Fin 1) => (ω x * (∏ i, u x i) / ∏ i, z x i) / θ x) := by
  rw [DegreeZero.rvGraph_form_eq]
  let I := (Fin n ⊕ Fin 1) ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 6)
  let a (i : Fin n) : I := .inl (.inl i)
  let b (i : Fin k) : I := .inr (.inl (.inl i))
  let c (i : Fin k) : I := .inr (.inl (.inr i))
  let t (i : Fin 6) : I := .inr (.inr i)
  let out : I := .inl (.inr 0)
  have graph {m : ℕ} {g : A → Fin m → RV} (p : Fin m → I)
      (hg : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) g)) :=
    isRVSet_precomp (M := M₀) (S := S) (Sum.elim a p)
      (D := {w | ∃ x : A, x.val = w ∘ Sum.inl ∧ g x = w ∘ Sum.inr}) hg
  have hAll := isRVSet_inter (isRVSet_inter (graph b hu) (graph c hz))
    (isRVSet_inter (isRVSet_inter (graph (fun _ => t 1) hω) (graph (fun _ => t 2) hθ))
      (isRVSet_inter (isRVSet_inter (isRVSet_eq_param (t 0) 1 one_mem_base)
        (isRVSet_mul_prod k b (t 1) (t 3)))
        (isRVSet_inter (isRVSet_mul_prod k c (t 0) (t 4))
          (isRVSet_inter (isRVSet_div (t 3) (t 4) (t 5)) (isRVSet_div (t 5) (t 2) out)))))
  change isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV | ∃ hx : w ∘ Sum.inl ∈ A,
    w (.inr 0) =
      (ω ⟨_, hx⟩ * (∏ i, u ⟨_, hx⟩ i) / ∏ i, z ⟨_, hx⟩ i) / θ ⟨_, hx⟩}
  refine isRVSet_pred_congr (isRVSet_project hAll) fun v => ?_
  constructor
  · rintro ⟨aux, ⟨⟨x, hx, hp⟩, ⟨y, hy, hq⟩⟩,
      ⟨⟨xω, hxω, eω⟩, ⟨xθ, hxθ, eθ⟩⟩, ⟨hOne, hNum⟩, hDen, hRat, hOut⟩
    have hxy : y = x := Subtype.ext (hy.trans hx.symm)
    have he1 : xω = x := Subtype.ext (hxω.trans hx.symm)
    have he2 : xθ = x := Subtype.ext (hxθ.trans hx.symm)
    subst y xω xθ
    have hw : ω x = Sum.elim v aux (t 1) := congrFun eω 0
    have ht : θ x = Sum.elim v aux (t 2) := congrFun eθ 0
    have hxmem : v ∘ Sum.inl ∈ A := hx ▸ x.property
    refine ⟨hxmem, ?_⟩
    rw [show (⟨_, hxmem⟩ : A) = x from Subtype.ext hx.symm]
    change v (.inr 0) = _ at hOut
    change u x = (fun i => Sum.elim v aux (b i)) at hp
    change z x = (fun i => Sum.elim v aux (c i)) at hq
    rw [hOut, hRat, hNum, hDen, hOne, one_mul (M := RV), ← hw, ← ht, hp, hq]
  · rintro ⟨hx, hForm⟩
    let x : A := ⟨v ∘ Sum.inl, hx⟩
    let p := ∏ i, u x i
    let q := ∏ i, z x i
    let aux : (Fin k ⊕ Fin k) ⊕ Fin 6 → RV0 O :=
      Sum.elim (Sum.elim (u x) (z x)) ![1, ω x, θ x, ω x * p, q, ω x * p / q]
    exact ⟨aux, ⟨⟨x, rfl, rfl⟩, ⟨x, rfl, rfl⟩⟩, ⟨⟨x, rfl, rfl⟩, ⟨x, rfl, rfl⟩⟩,
      ⟨rfl, rfl⟩, (one_mul q).symm, rfl, hForm⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The transported scalar form recovers its original value after multiplication by the ratio. -/
private theorem rvRescale_cancel (ω a b t : RV0 O) (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    ((ω * a / b) / t) * (a⁻¹ * b * t) = ω := by
  simp only [div_eq_mul_inv (G := RV0 O)]
  calc
    _ = ω * ((a * a⁻¹) * ((b * b⁻¹) * (t * t⁻¹))) := by
      simp only [mul_assoc (G := RV0 O), mul_left_comm (G := RV0 O), mul_comm (G := RV0 O)]
    _ = _ := by simp only [mul_inv_cancel₀ (G₀ := RV) ha, mul_inv_cancel₀ (G₀ := RV) hb,
      mul_inv_cancel₀ (G₀ := RV) ht, mul_one (M := RV)]

/-- A normalized chain rule on a definable generic locus yields a volume form on the intermediate
object and morphisms with the original prefix and suffix. -/
theorem exists_formedRVFactorization {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) {k : ℕ} {U V : MuRVObject M₀ S k}
    (f : U.Hom V) (W : RVObject M₀ S k)
    (e : U.carrier ≃ W.carrier) (d : W.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hd : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (d x).val))
    (heq : e.trans d = f.toEquiv)
    (B : Set (Fin U.arity → RV0 O)) (hB : isRVSet M₀ S B) (hBk : RVDimLT O B k)
    (θ : U.carrier → RV0 O) (hθ : ∀ x, unsignedValue O (θ x) = 1)
    (hθd : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => θ x))
    (hJ : ∀ x : U.carrier, x.val ∉ B → ∃ A D : Residue O,
      θ x = residueRV O A ∧
      HasNormalizedJacobian O (rvCorrespondence U.toRVObject W e)
        (U.label x) (W.label (e x)) A ∧
      HasNormalizedJacobian O (rvCorrespondence W V.toRVObject d)
        (W.label (e x)) (V.label (d (e x))) D ∧
      ∀ J, HasNormalizedJacobian O (rvCorrespondence U.toRVObject V.toRVObject (e.trans d))
        (U.label x) (V.label (d (e x))) J → J = D * A) :
    ∃ ω : W.carrier → RV0 O, ∃ hnz hdω,
      let W' : MuRVObject M₀ S k := ⟨W, ω, hnz, hdω⟩
      ∃ (p : U.Hom W') (q : W'.Hom V), p.toEquiv = e ∧ q.toEquiv = d := by
  have hθnz (x : U.carrier) : θ x ≠ 0 := fun h =>
    zero_ne_one (by simpa only [h, map_zero] using hθ x)
  let t (x : U.carrier) :=
    (U.form x * (∏ i, U.label x i) / ∏ i, W.label (e x) i) / θ x
  let ω (y : W.carrier) := t (e.symm y)
  have hu (x : U.carrier) : (∏ i, U.label x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => U.nonzero x i
  have hw (x : U.carrier) : (∏ i, W.label (e x) i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => W.nonzero (e x) i
  have hnz (y : W.carrier) : ω y ≠ 0 :=
    div_ne_zero (G₀ := RV0 O) (div_ne_zero (G₀ := RV0 O)
      (@mul_ne_zero (RV0 O) _ _ _ _ _ (U.form_ne_zero _) (hu _)) (hw _)) (hθnz _)
  let t' (x : U.carrier) : (Set.univ : Set (Fin 1 → RV0 O)) := ⟨fun _ => t x, mem_univ _⟩
  let z' (x : W.carrier) : (Set.univ : Set (Fin k → RV0 O)) := ⟨W.label x, mem_univ _⟩
  have hdω : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => ω x) :=
    definable_rvGraph_comp e.symm t' (definable_rvGraph_inverse e he)
      (isRVGraph_rescale U.label (fun x => W.label (e x)) U.form θ U.graph
        (definable_rvGraph_comp e z' he W.graph) U.form_graph hθd)
  have hωe (x : U.carrier) : ω (e x) = t x := congrArg t (e.symm_apply_apply x)
  let W' : MuRVObject M₀ S k := ⟨W, ω, hnz, hdω⟩
  have hPref (x : U.carrier) (A : Residue O) (hA : θ x = residueRV O A) :
      U.form x = ω (e x) * rvJacobian O (U.label x) (W.label (e x)) A := by
    simpa only [hωe, rvJacobian, ← hA] using (rvRescale_cancel _ _ _ _ (hu x) (hw x) (hθnz x)).symm
  have hEvery (x : U.carrier) : unsignedValue O (U.form x) =
      unsignedValue O (ω (e x)) * absGammaJacobian O (U.label x) (W.label (e x)) := by
    simpa only [hωe, absGammaJacobian, ← map_prod, ← unsignedValue_inv, ← map_mul,
      map_mul, hθ, mul_one] using congrArg (unsignedValue O)
        (rvRescale_cancel (U.form x) _ _ (θ x) (hu x) (hw x) (hθnz x)).symm
  let first : U.Hom W' := ⟨e, he, ⟨B, hB, hBk, fun x hx => by
    obtain ⟨A, _, hA, hp, -⟩ := hJ x hx
    exact ⟨A, hp, hPref x A hA⟩⟩, hEvery⟩
  obtain ⟨C, hC, hCk, hTotal⟩ := f.generic
  obtain ⟨hImage, hImagek⟩ := smallRVPreimage laws e.symm (definable_rvGraph_inverse e he)
    (B := B ∪ C) (hB.union hC) (rvDimLT_union laws hB hC hBk hCk)
  have hel (x : U.carrier) : d (e x) = f.toEquiv x :=
    DFunLike.congr_fun heq x
  refine ⟨ω, hnz, hdω, first, ⟨d, hd, ⟨_, hImage, hImagek, ?_⟩, ?_⟩, rfl, rfl⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x.val ∉ B ∪ C := fun hx => hy ⟨x, hx, rfl⟩
    obtain ⟨A, D, hA, hp, hq, hc⟩ := hJ x (fun hb => hx (Or.inl hb))
    obtain ⟨J, hJ', hf⟩ := hTotal x (fun hc => hx (Or.inr hc))
    rw [← heq] at hJ' hf
    change U.form x = V.form (d (e x)) * rvJacobian O (U.label x) (V.label (d (e x))) J at hf
    have hJa : rvJacobian O (U.label x) (W.label (e x)) A ≠ 0 := by
      intro hj
      exact U.form_ne_zero x (by simpa only [hj, @mul_zero RV _] using hPref x A hA)
    refine ⟨D, hq, ?_⟩
    change ω (e x) = V.form (d (e x)) * rvJacobian O (W.label (e x)) (V.label (d (e x))) D
    rw [hc _ hJ', rvJacobian_chain _ _ _ (W.nonzero (e x)), hPref x A hA] at hf
    have e₀ := congrArg (fun t : RV => t / rvJacobian O (U.label x) (W.label (e x)) A) hf
    rwa [mul_comm (G := RV) (ω (e x)), rv_mul_div_cancel_left O hJa,
      mul_left_comm (G := RV) (V.form (d (e x))), rv_mul_div_cancel_left O hJa] at e₀
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hf := f.everywhere x
    change unsignedValue O (U.form x) =
      unsignedValue O (V.form (f.toEquiv x)) * absGammaJacobian O (U.label x)
        (V.label (f.toEquiv x)) at hf
    rw [← hel, absGammaJacobian_chain _ (W.label (e x)) _ (W.nonzero (e x)), hEvery x,
      mul_comm (absGammaJacobian O (U.label x) (W.label (e x))), ← mul_assoc] at hf
    apply mul_right_cancel₀ _ hf
    rw [absGammaJacobian_eq]
    exact (map_ne_zero (G₀ := RV) (unsignedValue O)).mpr (div_ne_zero (G₀ := RV) (hw x) (hu x))

/-- Two definable RV predicates have a definable equivalence. -/
private theorem isRVSet_iff {S : SortedSubstructure M₀} {I : Type}
    {A B : (I → RV) → Prop} (hA : isRVSet M₀ S {w | A w})
    (hB : isRVSet M₀ S {w | B w}) :
    isRVSet M₀ S {w | A w ↔ B w} :=
  isRVSet_pred_congr (isRVSet_inter (isRVSet_imp hA hB) (isRVSet_imp hB hA))
    (fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩)

/-- The prefix determinant is nonzero and unique, and the composite determinant is
the product of the two determinants. -/
private def normalizedChainGood {n : ℕ}
    (A B C : (Fin n → RV) → RV → Prop) (x : Fin n → RV) : Prop :=
  ∃ a b, a ≠ 0 ∧ A x a ∧ B x b ∧ ∀ c, (A x c ↔ c = a) ∧ (C x c ↔ c = b * a)

/-- The points where the determinant relations satisfy the chain identity form a definable set. -/
private theorem isRVSet_normalizedChainGood {S : SortedSubstructure M₀} {n : ℕ}
    {A B C : (Fin n → RV) → RV → Prop}
    (hA : isRVSet M₀ S {w : Fin n ⊕ Unit → RV | A (w ∘ Sum.inl) (w (.inr ()))})
    (hB : isRVSet M₀ S {w : Fin n ⊕ Unit → RV | B (w ∘ Sum.inl) (w (.inr ()))})
    (hC : isRVSet M₀ S {w : Fin n ⊕ Unit → RV | C (w ∘ Sum.inl) (w (.inr ()))}) :
    isRVSet M₀ S {x | normalizedChainGood A B C x} := by
  let I := Fin n ⊕ Bool
  let J := I ⊕ Unit
  let a : I := .inr false
  let b : I := .inr true
  let c : J := .inr ()
  have ha := isRVSet_comp_two (Q := fun x y => A x (y ())) hA Sum.inl (fun _ => a)
  have hb := isRVSet_comp_two (Q := fun x y => B x (y ())) hB Sum.inl (fun _ => b)
  have hcu := isRVSet_comp_two (Q := fun x y => A x (y ())) hA (Sum.inl ∘ Sum.inl) (fun _ => c)
  have hcv := isRVSet_comp_two (Q := fun x y => C x (y ())) hC (Sum.inl ∘ Sum.inl) (fun _ => c)
  have hall := isRVSet_forall (I := I) (J := Unit)
    (isRVSet_inter (isRVSet_iff hcu (isRVSet_eq c (.inl a)))
      (isRVSet_iff hcv (isRVSet_mul (.inl b) (.inl a) c)))
  have h := isRVSet_project (I := Fin n) (J := Bool)
    (isRVSet_inter (isRVSet_compl (isRVSet_eq_param a 0 zero_mem_base))
      (isRVSet_inter ha (isRVSet_inter hb hall)))
  refine isRVSet_pred_congr h (fun x => ?_)
  constructor
  · rintro ⟨z, hn, ha', hb', hc⟩
    exact ⟨z false, z true, hn, ha', hb', fun c => hc (fun _ => c)⟩
  · rintro ⟨a, b, hn, ha', hb', hc⟩
    exact ⟨fun v => if v then b else a, hn, ha', hb', fun c => hc (c ())⟩

/-- A unique definable normalized determinant on a definable locus extends by one. -/
private theorem exists_normalizedScale {S : SortedSubstructure M₀} {n : ℕ}
    {U G : Set (Fin n → RV)} {A : (Fin n → RV) → RV → Prop}
    (hU : isRVSet M₀ S U) (hG : isRVSet M₀ S G)
    (hA : isRVSet M₀ S {w : Fin n ⊕ Unit → RV | A (w ∘ Sum.inl) (w (.inr ()))})
    (h : ∀ x ∈ U ∩ G, ∃! p, A x p)
    (hUnit : ∀ x ∈ U ∩ G, ∀ p, A x p → unsignedValue O p = 1) :
    ∃ θ : U → RV, (∀ x, unsignedValue O (θ x) = 1) ∧
      SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => θ x) ∧
      ∀ x : U, x.val ∈ G → A x.val (θ x) := by
  classical
  let Q (x : U) (p : RV) := if x.val ∈ G then A x.val p else p = 1
  have hQ (x : U) : ∃! p, Q x p := by
    by_cases hx : x.val ∈ G
    · simpa only [Q, ite_eq_left hx] using h x ⟨x.property, hx⟩
    · simp [Q, hx]
  let θ (x : U) := (hQ x).choose
  have spec (x : U) (p : RV) : Q x p ↔ p = θ x :=
    ⟨(hQ x).choose_spec.2 p, fun hp => hp.symm ▸ (hQ x).choose_spec.1⟩
  have hθ (x : U) (hx : x.val ∈ G) : A x.val (θ x) := by
    simpa only [Q, ite_eq_left hx] using (spec x (θ x)).mpr rfl
  refine ⟨θ, fun x => ?_, ?_, hθ⟩
  · by_cases hx : x.val ∈ G
    · exact hUnit _ ⟨x.property, hx⟩ _ (hθ x hx)
    · rw [← (spec x 1).mp (by simp [Q, hx]), map_one]
  rw [DegreeZero.rvGraph_form_eq]
  let r : Fin n ⊕ Unit → Fin n ⊕ Fin 1 := Sum.elim Sum.inl (fun _ => .inr 0)
  have hGood := isRVSet_inter (isRVSet_precomp Sum.inl (isRVSet_inter hU hG)) hA
  have hBad := isRVSet_inter (isRVSet_precomp Sum.inl (isRVSet_inter hU (isRVSet_compl hG)))
    (isRVSet_eq_param (.inr () : Fin n ⊕ Unit) 1 one_mem_base)
  change isRVSet M₀ S {w | ∃ hx : w ∘ Sum.inl ∈ U, w (.inr 0) = θ ⟨_, hx⟩}
  have hAll : isRVSet M₀ S
      ({w | w ∘ Sum.inl ∈ U ∩ G ∧ A (w ∘ Sum.inl) (w (.inr ()))} ∪
        {w | w ∘ Sum.inl ∈ U ∩ Gᶜ ∧ w (.inr ()) = 1}) := hGood.union hBad
  refine isRVSet_pred_congr (isRVSet_precomp r hAll) fun w => ?_
  simp only [mem_ofPred_eq, ← spec]
  change ((w ∘ Sum.inl ∈ U ∩ G ∧ A (w ∘ Sum.inl) (w (.inr 0))) ∨
    (w ∘ Sum.inl ∈ U ∩ Gᶜ ∧ w (.inr 0) = 1)) ↔ _
  by_cases hw : w ∘ Sum.inl ∈ G <;> simp [Q, hw]

/-- The normalized determinant is the determinant of the strict residue-chart matrix. -/
private theorem normalizedRVDet_iff_of_strict
    {k : ℕ} {C : CSet k} {u v : Fin k → RV} {f : (Fin k → RV) → Fin k → RV}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hc : (u, v) ∈ C)
    (hf : IsLocalFunctionAt O C u v f) (hfc : ContinuousAt f u)
    {D : Matrix (Fin k) (Fin k) (Residue O)}
    (hD : HasStrictPartialsAt (torConj O u v f) 1 D) (p : RV) :
    NormalizedRVDet C u v p ↔ p = residueRV O D.det := by
  rw [normalizedRVDet_iff_of_local hu hv hc hf hfc]
  simp only [normalizedJacobian_iff_of_strict hu hfc (localFunction_center hc hf) hf hD,
    exists_eq_right]

/-- A local bijection identifies its embedded determinant with its normalized Jacobian. -/
private theorem normalizedRVDet_iff_of_localBijection
    {k : ℕ} {C : CSet k} {u v : Fin k → RV}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hc : (u, v) ∈ C)
    (h : IsLocalBijectionAt C u v) (J : Residue O) :
    NormalizedRVDet C u v (residueRV O J) ↔ HasNormalizedJacobian O C u v J := by
  obtain ⟨A, B, f, -, oA, oB, huA, hvB, hf, -, -, hfc, -, hg⟩ := h
  exact normalizedRVDet_iff_hasNormalizedJacobian hu hv hc
    ⟨A, B, oA, oB, huA, hvB, hf, hg⟩ (hfc.continuousAt (oA.mem_nhds huA)) J

/-- A definable prefix and suffix of a measured RV morphism preserve forms for a suitable
form on the intermediate object. -/
theorem exists_rvFactorizationHom {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) |
          (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    (pure : ResidueUnaryCalculus (L := L) O)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k : ℕ} {U V : MuRVObject M₀ S k}
    (f : U.Hom V) (W : RVObject M₀ S k)
    (e : U.carrier ≃ W.carrier) (d : W.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hd : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (d x).val))
    (heq : e.trans d = f.toEquiv) :
    ∃ ω : W.carrier → RV, ∃ hnz hdω,
      let W' : MuRVObject M₀ S k := ⟨W, ω, hnz, hdω⟩
      ∃ (p : U.Hom W') (q : W'.Hom V), p.toEquiv = e ∧ q.toEquiv = d := by
  let U' := U.toRVObject
  let V' := V.toRVObject
  let g := e.trans d
  let C₁ := rvCorrespondence U' W e
  let C₂ := rvCorrespondence W V' d
  let C₃ := rvCorrespondence U' V' g
  let A (a : Fin U.arity → RV) (p : RV) :=
    ∃ x : U.carrier, x.val = a ∧ NormalizedRVDet C₁ (U.label x) (W.label (e x)) p
  let B (a : Fin U.arity → RV) (p : RV) :=
    ∃ x : U.carrier, x.val = a ∧ NormalizedRVDet C₂ (W.label (e x)) (V.label (g x)) p
  let C (a : Fin U.arity → RV) (p : RV) :=
    ∃ x : U.carrier, x.val = a ∧ NormalizedRVDet C₃ (U.label x) (V.label (g x)) p
  let G := {a | normalizedChainGood A B C a}
  have hg := definable_rvGraph_comp e d he hd
  have hA : isRVSet M₀ S {w : Fin U.arity ⊕ Unit → RV | A (w ∘ Sum.inl) (w (.inr ()))} :=
    isRVSet_on_equiv_label_comp U' W e he
      (isRVSet_normalizedRVDet (isRVSet_rvCorrespondence U' W e he) hF)
  have hB : isRVSet M₀ S {w : Fin U.arity ⊕ Unit → RV | B (w ∘ Sum.inl) (w (.inr ()))} :=
    isRVSet_on_equiv_label_comp (relabelBy U' W e he) V' g hg
      (isRVSet_normalizedRVDet (isRVSet_rvCorrespondence W V' d hd) hF)
  have hC : isRVSet M₀ S {w : Fin U.arity ⊕ Unit → RV | C (w ∘ Sum.inl) (w (.inr ()))} :=
    isRVSet_on_equiv_label_comp U' V' g hg
      (isRVSet_normalizedRVDet (isRVSet_rvCorrespondence U' V' g hg) hF)
  have hG : isRVSet M₀ S G := isRVSet_normalizedChainGood hA hB hC
  have atTag (Q : U.carrier → Prop) (x : U.carrier) :
      (∃ y : U.carrier, y.val = x.val ∧ Q y) ↔ Q x :=
    ⟨fun ⟨y, hy, h⟩ => (Subtype.ext hy : y = x) ▸ h, fun h => ⟨x, rfl, h⟩⟩
  have hAx (x : U.carrier) (a : RV) : A x.val a ↔
      NormalizedRVDet C₁ (U.label x) (W.label (e x)) a := atTag _ x
  have hBx (x : U.carrier) (a : RV) : B x.val a ↔
      NormalizedRVDet C₂ (W.label (e x)) (V.label (g x)) a := atTag _ x
  have hCx (x : U.carrier) (a : RV) : C x.val a ↔
      NormalizedRVDet C₃ (U.label x) (V.label (g x)) a := atTag _ x
  have hs (x) (hx : x ∈ U.carrier ∩ G) : ∃! a, A x a := by
    obtain ⟨a, _, _, ha, _, H⟩ := hx.2
    exact ⟨a, ha, fun p hp => (H p).1.mp hp⟩
  have hunit (x) (hx : x ∈ U.carrier ∩ G) (a) (ha : A x a) : unsignedValue O a = 1 := by
    obtain ⟨p, _, hn, _, _, H⟩ := hx.2
    have heq := (H a).1.mp ha
    obtain ⟨_, _, D, -, hD⟩ := ha
    rw [hD]
    exact unsignedValue_residueRV_of_ne_zero O fun h => hn (by simpa [hD, h] using heq.symm)
  obtain ⟨θ, hθ, hθd, hθp⟩ := exists_normalizedScale U.definable hG hA hs hunit
  let N₀ : Set (Fin U.arity → RV) := U.carrier \ G
  have hN₀ : isRVSet M₀ S N₀ := U.definable.inter (isRVSet_compl hG)
  have hN₀k : RVDimLT O N₀ k := by
    apply rvDimLT_normalizedJacobianFailure laws sat tsmooth T separate rdi pure
      e d he hd hN₀ inter_subset_left
    intro x hx D E hf hg hh hDn
    have det {u v : Fin k → RV} {C : CSet k} {M}
        (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hc : (u, v) ∈ C)
        (h : NormalizedRVLocalMap C u v M) :=
      normalizedRVDet_iff_of_strict hu hv hc h.localGraph h.continuous h.strict
    have h₁ := det (U.nonzero x) (W.nonzero (e x)) (show (_, _) ∈ C₁ from ⟨x, rfl⟩) hf
    have h₂ := det (W.nonzero (e x)) (V.nonzero (g x)) (show (_, _) ∈ C₂ from ⟨e x, rfl⟩) hg
    have h₃ := det (U.nonzero x) (V.nonzero (g x)) (show (_, _) ∈ C₃ from ⟨x, rfl⟩) hh
    apply hx.2
    refine ⟨residueRV O D.det, residueRV O E.det, ?_, ?_, ?_, fun r => ⟨?_, ?_⟩⟩
    · exact fun h => hDn (residueRV_injective O (h.trans (residueRV_zero O).symm))
    · exact (hAx _ _).mpr ((h₁ _).mpr rfl)
    · exact (hBx _ _).mpr ((h₂ _).mpr rfl)
    · exact (hAx _ _).trans (h₁ _)
    · rw [hCx, h₃, Matrix.det_mul, residueRV_mul]
  obtain ⟨N₁, hN₁, hN₁k, hloc₁⟩ :=
    rvCorrespondence_isLocalBijectionAt laws sat tsmooth T separate U' W e he
  obtain ⟨N₂, hN₂, hN₂k, hloc₂⟩ :=
    rvCorrespondence_isLocalBijectionAt laws sat tsmooth T separate W V' d hd
  obtain ⟨N₃, hN₃, hN₃k, hloc₃⟩ :=
    rvCorrespondence_isLocalBijectionAt laws sat tsmooth T separate U' V' g hg
  let N₂' := ObjectLift.tagImage (U := W) (V := U') e.symm N₂
  have ⟨hN₂', hN₂'k⟩ := smallRVPreimage laws e he hN₂ hN₂k
  have h₂₃ := hN₂'.union hN₃
  refine exists_formedRVFactorization laws f W e d he hd heq (N₀ ∪ (N₁ ∪ (N₂' ∪ N₃)))
    (hN₀.union (hN₁.union h₂₃)) (rvDimLT_union laws hN₀ (hN₁.union h₂₃) hN₀k
      (rvDimLT_union laws hN₁ h₂₃ hN₁k (rvDimLT_union laws hN₂' hN₃ hN₂'k hN₃k)))
    θ hθ hθd ?_
  intro x hx
  have hxG : x.val ∈ G := not_not.mp fun h => hx (Or.inl ⟨x.property, h⟩)
  have hθx := hθp x hxG
  obtain ⟨a, b, _, ha, hb, H⟩ := hxG
  obtain ⟨D, hd', hD⟩ := (hAx x a).mp ha
  obtain ⟨E, he', hE⟩ := (hBx x b).mp hb
  have h₁ := normalizedRVDet_iff_of_localBijection (U.nonzero x) (W.nonzero (e x))
    (show (_, _) ∈ C₁ from ⟨x, rfl⟩) (hloc₁ x fun h => hx (Or.inr (Or.inl h)))
  have h₂ := normalizedRVDet_iff_of_localBijection (W.nonzero (e x)) (V.nonzero (g x))
    (show (_, _) ∈ C₂ from ⟨e x, rfl⟩)
    (hloc₂ (e x) fun h => hx (Or.inr (Or.inr (Or.inl ⟨e x, h, by simp⟩))))
  have h₃ := normalizedRVDet_iff_of_localBijection (U.nonzero x) (V.nonzero (g x))
    (show (_, _) ∈ C₃ from ⟨x, rfl⟩) (hloc₃ x fun h => hx (Or.inr (Or.inr (Or.inr h))))
  refine ⟨D.det, E.det, ((H (θ x)).1.mp hθx).trans hD,
    (h₁ _).mp ⟨D, hd', rfl⟩, (h₂ _).mp ⟨E, he', rfl⟩, fun J hJ => ?_⟩
  apply residueRV_injective O
  rw [residueRV_mul, ← hE, ← hD]
  exact (H _).2.mp ((hCx _ _).mpr ((h₃ J).mpr hJ))

end IntegrationTCVF.Section4
