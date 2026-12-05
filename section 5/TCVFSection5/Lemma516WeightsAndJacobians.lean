module

public import TCVFSection3.CanonicalDefinability
public import TCVFSection3.Jacobians
public import Section5.DefinableProjection
public import TCVFSection3.ProductHoms
public import TCVFSection4.NormalizedJacobianChain
import TCVFSection3.MonomialSigns
import all TCVFSection5.RVMorphisms
public import TCVFSection4.Definability
public import TCVFSection5.RVMorphisms
public import Section5.DefinableCovers
import all TCVFSection4.NormalizedJacobianChain
public import Section5.RelativeRVTests
public import Section5.GeneratedParameterSchemes
public import TCVFSection5.BlowupCongruence

/-!
# Jacobian weights in RV families

Expresses fiber dimension, normalized determinants, and weight correspondence by
first-order tests. A retained RV coordinate block lets these tests descend to
named histories and lets fiberwise Jacobians give a measured map on the whole family.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### First-order dimension tests for RV fibers with parameters in both sorts -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 IntegrationTCVF.Section3 FirstOrder Set
open scoped IntegrationTCVF.Section3

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {W : TCsort → Type}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local instance lemma516FiberDimensionOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

private theorem rvBox_definable {r : ℕ} (lo x hi : Fin r → W .rv) :
    SortedDefinableOver M₀ S.carrier
      {p : SortedAssignment Z W | ∀ i, p .rv (lo i) < p .rv (x i) ∧ p .rv (x i) < p .rv (hi i)} := by
  have cmp (i j : W .rv) : SortedDefinableOver M₀ S.carrier
      {p : SortedAssignment Z W | p .rv i < p .rv j} := by
    let ρ : ∀ s, RVVariables (W .rv) s → W s
      | .vf => fun i => i.elim
      | .rv => id
    exact (isRVSet_lt (S := S) i j).pullback_relabel ρ
  convert SortedDefinableOver.iInter (fun i => (cmp (lo i) (x i)).inter (cmp (x i) (hi i))) using 1
  ext p
  simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]

/-- Nonempty interior of an RV fiber is a definable test on the parameter tuple. -/
theorem definable_rvFiber_interior_nonempty {r : ℕ}
    {D : Set (SortedAssignment Z (AddRVBlock W r))} (hD : SortedDefinableOver M₀ S.carrier D) :
    SortedDefinableOver M₀ S.carrier
      {p : SortedAssignment Z W | (interior {x | appendRVAssignment p x ∈ D}).Nonempty} := by
  let C := AddRVBlock W r
  let B := AddRVBlock (AddRVBlock C r) r
  let lo : Fin r → B .rv := Sum.inl ∘ Sum.inr
  let hi : Fin r → B .rv := Sum.inr
  let center : Fin r → B .rv := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let ρ : ∀ s, C s → AddRVBlock B r s
    | .vf => id
    | .rv => Sum.map (Sum.inl ∘ Sum.inl ∘ Sum.inl) id
  have hbad := (rvBox_definable (S := S) (Sum.inl ∘ lo) Sum.inr (Sum.inl ∘ hi)).inter
    (hD.pullback_relabel ρ).compl
  have hgood := (rvBox_definable (S := S) lo center hi).inter hbad.project_rv_block.compl
  convert hgood.project_rv_block.project_rv_block.project_rv_block using 1
  ext p
  change (∃ x, x ∈ interior _) ↔ ∃ x a b : Fin r → RV0 O,
    (∀ i, a i < x i ∧ x i < b i) ∧
      ¬ ∃ y : Fin r → RV0 O, (∀ i, a i < y i ∧ y i < b i) ∧
        (fun s => appendRVAssignment (appendRVAssignment (appendRVAssignment
          (appendRVAssignment p x) a) b) y s ∘ ρ s) ∉ D
  simp only [mem_interior_iff_box, not_exists, not_and, not_not]
  have eq (x a b y : Fin r → RV0 O) :
      (fun s => appendRVAssignment (appendRVAssignment (appendRVAssignment
        (appendRVAssignment p x) a) b) y s ∘ ρ s) = appendRVAssignment p y := by
    funext s i
    cases s with
    | vf => rfl
    | rv => cases i <;> rfl
  simp only [eq, mem_ofPred_eq]

private theorem rvDimLT_iff_projections {r k : ℕ} (D : Set (Fin r → RV0 O)) :
    RVDimLT O D k ↔ ∀ (m : Fin (r + 1)) (e : Fin m.val ↪ Fin r), k ≤ m.val →
      ¬ (interior (coordinateProjection e '' D)).Nonempty := by
  constructor
  · intro h m e hm hne
    have hD : D.Nonempty := (hne.mono interior_subset).of_image
    have hdim : projectionDimension D < k := by
      unfold RVDimLT at h
      rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hD] at h
      exact WithBot.coe_lt_coe.mp h
    exact (lt_irrefl k) ((hm.trans (le_projectionDimension ⟨e, hne⟩)).trans_lt hdim)
  · intro h
    rcases D.eq_empty_or_nonempty with rfl | hD
    · exact rvDimLT_empty O k
    have hp := hasInteriorProjection_projectionDimension hD
    obtain ⟨e, he⟩ := hp
    have le : projectionDimension D ≤ r := by
      simpa using Fintype.card_le_of_injective e e.injective
    refine (show projectionDimensionWithBot D < (k : WithBot ℕ) from ?_)
    rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hD]
    exact WithBot.coe_lt_coe.mpr (lt_of_not_ge fun hk => h ⟨_, Nat.lt_succ_of_le le⟩ e hk he)

/-- The fibers of RV dimension less than `k` form a definable parameter set. -/
theorem definable_rvFiber_dimLT {r k : ℕ} {D : Set (SortedAssignment Z (AddRVBlock W r))}
    (hD : SortedDefinableOver M₀ S.carrier D) :
    SortedDefinableOver M₀ S.carrier
      {p : SortedAssignment Z W | RVDimLT O {x | appendRVAssignment p x ∈ D} k} := by
  let I := Σ m : {m : Fin (r + 1) // k ≤ m.val}, Fin m.val.val ↪ Fin r
  let A (i : I) (p : SortedAssignment Z W) :=
    (interior (coordinateProjection i.2 '' {x | appendRVAssignment p x ∈ D})).Nonempty
  have test (i : I) : SortedDefinableOver M₀ S.carrier {p | A i p} := by
    let ρ : ∀ s, AddRVBlock W r s → AddRVBlock (AddRVBlock W i.1.val.val) r s
      | .vf => id
      | .rv => Sum.map Sum.inl id
    let U := AddRVBlock (AddRVBlock W i.1.val.val) r
    have hEq (j : Fin i.1.val.val) : SortedDefinableOver M₀ S.carrier
        {p : SortedAssignment Z U | p .rv (.inr (i.2 j)) = p .rv (.inl (.inr j))} :=
      SortedDefinableOver.coordinate_eq .rv _ _
    have h := ((hD.pullback_relabel ρ).inter (SortedDefinableOver.iInter hEq)).project_rv_block
    let params (p : SortedAssignment Z (AddRVBlock W i.1.val.val)) : SortedAssignment Z W
      | .vf => p .vf
      | .rv => p .rv ∘ Sum.inl
    have hProj : SortedDefinableOver M₀ S.carrier {p : SortedAssignment Z (AddRVBlock W i.1.val.val) |
        ∃ x, appendRVAssignment (params p) x ∈ D ∧
          coordinateProjection i.2 x = p .rv ∘ Sum.inr} := by
      convert h using 1
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, coordinateProjection, funext_iff]
      refine exists_congr fun x => and_congr_left fun _ => ?_
      have eq : (fun s => appendRVAssignment p x s ∘ ρ s) = appendRVAssignment (params p) x := by
        funext s j
        cases s with
        | vf => rfl
        | rv => cases j <;> rfl
      rw [eq]
    convert definable_rvFiber_interior_nonempty hProj using 1
    ext p
    change A i p ↔ (interior {x | appendRVAssignment p x ∈ _}).Nonempty
    have eq : {x | appendRVAssignment p x ∈ {q : SortedAssignment Z (AddRVBlock W i.1.val.val) |
        ∃ y, appendRVAssignment (params q) y ∈ D ∧ coordinateProjection i.2 y = q .rv ∘ Sum.inr}} =
        coordinateProjection i.2 '' {x | appendRVAssignment p x ∈ D} := by
      ext x
      rfl
    rw [eq]
  convert SortedDefinableOver.iInter (fun i => (test i).compl) using 1
  ext p
  simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, rvDimLT_iff_projections, A]
  exact ⟨fun h i => h i.1.val i.2 i.1.property, fun h m e hm => h ⟨⟨m, hm⟩, e⟩⟩

end

/-! ### Jacobians and exceptional loci for maps preserving a block of retained RV labels -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 Filter Set Topology
open scoped IntegrationTCVF.Section3

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

local notation "RV" => RV0 O

private theorem normalizedUpdate_tendsto {n : ℕ} {a : Fin n → RV}
    (ha : ∀ i, a i ≠ 0) (j : Fin n) :
    Tendsto (fun r => normalizedChart O a (Function.update 1 j r)) (𝓝 1) (𝓝 a) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases h : i = j
  · subst i
    have h₁ : Tendsto (residueRV O) (𝓝 1) (𝓝 (residueRV O 1)) :=
      (continuousAt_residueRV (O := O) (r := 1) one_ne_zero).tendsto
    rw [residueRV_one] at h₁
    have h₂ := ((continuous_rv_mul (ha j)).tendsto 1).comp h₁
    simpa only [normalizedChart, Function.update_self, Function.comp_def, mul_one (M := RV)] using h₂
  · simp only [normalizedChart, Function.update_of_ne h, Pi.one_apply, residueRV_one, mul_one (M := RV)]
    exact tendsto_const_nhds

private theorem localFunction_value {n : ℕ}
    {C : Set ((Fin n → RV) × (Fin n → RV))} {a b : Fin n → RV}
    {f : (Fin n → RV) → Fin n → RV} (hf : IsLocalFunctionAt O C a b f) (hab : (a, b) ∈ C) :
    f a = b := by
  obtain ⟨A, B, -, -, ha, hb, -, hgraph⟩ := hf
  exact ((hgraph a ha b hb).mp hab).symm

/-- The normalized determinant of a correspondence fixing the retained labels is that of the
fiber correspondence, whenever both Jacobians exist and the full graph has a continuous branch. -/
theorem normalizedJacobian_eq_of_retained_labels {h k : ℕ}
    {C : Set ((Fin (h + k) → RV) × (Fin (h + k) → RV))}
    {Z : Set ((Fin k → RV) × (Fin k → RV))}
    {t : Fin h → RV} {u v : Fin k → RV}
    (ht : ∀ i, t i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (hmem : (combine t u, combine t v) ∈ C)
    (hkeep : ∀ xy ∈ C, xy.2 ∘ finSumFinEquiv ∘ Sum.inl = xy.1 ∘ finSumFinEquiv ∘ Sum.inl)
    (hslice : ∀ x y, (combine t x, combine t y) ∈ C → (x, y) ∈ Z)
    {f : (Fin (h + k) → RV) → Fin (h + k) → RV}
    (hf : IsLocalFunctionAt O C (combine t u) (combine t v) f)
    (hfc : ContinuousAt f (combine t u)) {J J' : Residue O}
    (hJ : HasNormalizedJacobian O C (combine t u) (combine t v) J)
    (hJ' : HasNormalizedJacobian O Z u v J') : J = J' := by
  classical
  let a := combine t u
  let b := combine t v
  let left : Fin h → Fin (h + k) := finSumFinEquiv ∘ Sum.inl
  let right : Fin k → Fin (h + k) := finSumFinEquiv ∘ Sum.inr
  have ha (i : Fin (h + k)) : a i ≠ 0 := by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · simpa [a, combine] using ht i
    · simpa [a, combine] using hu i
  have hfa : f a = b := localFunction_value hf hmem
  obtain ⟨F, D, hF, hD, rfl⟩ := hJ
  have hFD := localFunction_eventuallyEq hf hF hfc hfa
  have hFa : F a = b := localFunction_value hF hmem
  have hDf (i j : Fin (h + k)) :
      HasOrderDerivativeAt
        (fun s => rvResidue O (f (normalizedChart O a (Function.update 1 j s)) i / b i))
        1 (D i j) := by
    have hd := hD i j
    rw [hFa] at hd
    refine hasOrderDerivativeAt_congr_nhds hd ?_
    filter_upwards [hFD.comp_tendsto (normalizedUpdate_tendsto ha j)] with s hs
    change f (normalizedChart O a (Function.update 1 j s)) =
      F (normalizedChart O a (Function.update 1 j s)) at hs
    exact congrArg (fun p : Fin (h + k) → RV => rvResidue O (p i / b i)) hs.symm
  obtain ⟨g, E, hg, hE, rfl⟩ := hJ'
  have hgu : g u = v := localFunction_value hg (hslice u v hmem)
  obtain ⟨A, B, hAo, -, haA, _, hfB, hgraph⟩ := hf
  obtain ⟨U, V, hUo, hVo, huU, hvV, -, hgraph'⟩ := hg
  have hmap {x : Fin (h + k) → RV} (hx : x ∈ A) : (x, f x) ∈ C :=
    (hgraph x hx (f x) (hfB hx)).mpr rfl
  have hhead : (fun x => f x ∘ left) =ᶠ[𝓝 a] (fun x => x ∘ left) := by
    filter_upwards [hAo.mem_nhds haA] with x hx
    exact hkeep _ (hmap hx)
  have hcombine : Continuous (combine t : (Fin k → RV) → Fin (h + k) → RV) := by
    refine continuous_pi fun i => ?_
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · simpa [combine] using (continuous_const (y := t i) : Continuous (fun _ : Fin k → RV => t i))
    · simpa [combine] using (continuous_apply i : Continuous (fun x : Fin k → RV => x i))
  have htail : (fun x => f (combine t x) ∘ right) =ᶠ[𝓝 u] g := by
    have hpr : Continuous (fun x : Fin (h + k) → RV => x ∘ right) :=
      continuous_pi fun i => continuous_apply (right i)
    have hh : (fun x => f (combine t x) ∘ right) ⁻¹' V ∈ 𝓝 u := by
      have hc := hpr.continuousAt.comp (hfc.comp hcombine.continuousAt)
      have hfv : (f (combine t u) ∘ right) = v := by
        change f a ∘ right = v
        rw [hfa]
        exact combine_comp_inr t v
      apply hc.preimage_mem_nhds
      change V ∈ 𝓝 (f (combine t u) ∘ right)
      rw [hfv]
      exact hVo.mem_nhds hvV
    filter_upwards [hcombine.continuousAt.preimage_mem_nhds (hAo.mem_nhds haA),
      hUo.mem_nhds huU, hh] with x hx hxU hxV
    have hfx : f (combine t x) = combine t (f (combine t x) ∘ right) := by
      have h : f (combine t x) ∘ left = t := by
        simpa only [left, combine_comp_inl] using hkeep _ (hmap hx)
      exact (combine_split _).symm.trans (congrArg (fun p => combine p (f (combine t x) ∘ right)) h)
    exact (hgraph' x hxU _ hxV).mp (hslice x _ (hfx ▸ hmap hx))
  have h₁₁ (i j : Fin h) : D (left i) (left j) = (1 : Matrix (Fin h) (Fin h) (Residue O)) i j := by
    have hd := hDf (left i) (left j)
    by_cases he : i = j
    · subst i
      rw [Matrix.one_apply_eq]
      refine (hasOrderDerivativeAt_congr_nhds hd ?_).unique (hasOrderDerivativeAt_id (1 : Residue O))
      filter_upwards [hhead.comp_tendsto (normalizedUpdate_tendsto ha (left j))] with s hs
      rw [show f (normalizedChart O a (Function.update 1 (left j) s)) (left j) =
          normalizedChart O a (Function.update 1 (left j) s) (left j) from congrFun hs j]
      have ha' : a (left j) = t j := by simp [a, left, combine]
      have hb' : b (left j) = t j := by simp [b, left, combine]
      rw [normalizedChart, Function.update_self, ha', hb', rv_mul_div_cancel_left O (ht j), rvResidue_residueRV]
    · rw [Matrix.one_apply_ne he]
      refine (hasOrderDerivativeAt_congr_nhds hd ?_).unique (hasOrderDerivativeAt_const (1 : Residue O) 1)
      filter_upwards [hhead.comp_tendsto (normalizedUpdate_tendsto ha (left j))] with s hs
      rw [show f (normalizedChart O a (Function.update 1 (left j) s)) (left i) =
          normalizedChart O a (Function.update 1 (left j) s) (left i) from congrFun hs i]
      have ha' : a (left i) = t i := by simp [a, left, combine]
      have hb' : b (left i) = t i := by simp [b, left, combine]
      have hij : left i ≠ left j := fun eq => he (Sum.inl_injective (finSumFinEquiv.injective eq))
      rw [normalizedChart, Function.update_of_ne hij, Pi.one_apply, residueRV_one, mul_one (M := RV),
        ha', hb', div_self (G₀ := RV) (ht i)]
      exact (residueRV_one O) ▸ rvResidue_residueRV O 1
  have h₁₂ (i : Fin h) (j : Fin k) : D (left i) (right j) = 0 := by
    refine (hasOrderDerivativeAt_congr_nhds (hDf (left i) (right j)) ?_).unique
      (hasOrderDerivativeAt_const (1 : Residue O) 1)
    filter_upwards [hhead.comp_tendsto (normalizedUpdate_tendsto ha (right j))] with s hs
    rw [show f (normalizedChart O a (Function.update 1 (right j) s)) (left i) =
        normalizedChart O a (Function.update 1 (right j) s) (left i) from congrFun hs i]
    have ha' : a (left i) = t i := by simp [a, left, combine]
    have hb' : b (left i) = t i := by simp [b, left, combine]
    have hij : left i ≠ right j := fun eq => Sum.inl_ne_inr (finSumFinEquiv.injective eq)
    rw [normalizedChart, Function.update_of_ne hij, Pi.one_apply, residueRV_one, mul_one (M := RV),
      ha', hb', div_self (G₀ := RV) (ht i)]
    exact (residueRV_one O) ▸ rvResidue_residueRV O 1
  have h₂₂ (i j : Fin k) : D (right i) (right j) = E i j := by
    have he := hE i j
    rw [hgu] at he
    refine (hasOrderDerivativeAt_congr_nhds (hDf (right i) (right j)) ?_).unique he
    filter_upwards [htail.comp_tendsto (normalizedUpdate_tendsto hu j)] with s hs
    have hsrc : normalizedChart O a (Function.update 1 (right j) s) =
        combine t (normalizedChart O u (Function.update 1 j s)) := by
      change normalizedChart O (combine t u) (Function.update 1 (finSumFinEquiv (Sum.inr j)) s) = _
      rw [normalizedChart_combine, update_one_comp_inl_of_inr, normalizedChart_one,
        update_one_comp_inr]
    rw [hsrc, show b (right i) = v i by simp [b, right, combine]]
    exact congrArg (fun y : Fin k → RV => rvResidue O (y i / v i)) hs
  have hblock : D.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks 1 0 (D.submatrix right left) E := by
    ext (i | i) (j | j)
    · exact h₁₁ i j
    · exact h₁₂ i j
    · rfl
    · exact h₂₂ i j
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv D, hblock,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- A continuous local branch of a correspondence fixing the first coordinate block
restricts to a continuous local branch on each slice. -/
theorem localFunctionAt_retained_slice {h k : ℕ}
    {C : Set ((Fin (h + k) → RV) × (Fin (h + k) → RV))}
    {t : Fin h → RV} {u v : Fin k → RV}
    (hkeep : ∀ xy ∈ C, xy.2 ∘ finSumFinEquiv ∘ Sum.inl = xy.1 ∘ finSumFinEquiv ∘ Sum.inl)
    {f : (Fin (h + k) → RV) → Fin (h + k) → RV}
    (hf : IsLocalFunctionAt O C (combine t u) (combine t v) f)
    (hfc : ContinuousAt f (combine t u)) :
    let Z' := {z : (Fin k → RV) × (Fin k → RV) | (combine t z.1, combine t z.2) ∈ C}
    let g (x : Fin k → RV) := f (combine t x) ∘ finSumFinEquiv ∘ Sum.inr
    IsLocalFunctionAt O Z' u v g ∧ ContinuousAt g u := by
  intro Z' g
  let right : Fin k → Fin (h + k) := finSumFinEquiv ∘ Sum.inr
  have hcombine : Continuous (combine t : (Fin k → RV) → Fin (h + k) → RV) := by
    refine continuous_pi fun i => ?_
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · simpa [combine] using (continuous_const (y := t i) : Continuous (fun _ : Fin k → RV => t i))
    · simpa [combine] using (continuous_apply i : Continuous (fun x : Fin k → RV => x i))
  refine ⟨?_, ?_⟩
  · obtain ⟨A, B, hAo, hBo, huA, hvB, hfB, hgraph⟩ := hf
    have hfx {x : Fin k → RV} (hx : combine t x ∈ A) :
        f (combine t x) = combine t (f (combine t x) ∘ right) := by
      have h := hkeep _ ((hgraph _ hx _ (hfB hx)).mpr rfl)
      change f (combine t x) ∘ finSumFinEquiv ∘ Sum.inl = combine t x ∘ finSumFinEquiv ∘ Sum.inl at h
      rw [combine_comp_inl] at h
      exact (combine_split _).symm.trans (congrArg (fun a => combine a (f (combine t x) ∘ right)) h)
    refine ⟨(combine t) ⁻¹' A, (combine t) ⁻¹' B, hAo.preimage hcombine, hBo.preimage hcombine,
      huA, hvB, fun x hx => ?_, fun x hx y hy => ?_⟩
    · change combine t (f (combine t x) ∘ right) ∈ B
      rw [← hfx hx]
      exact hfB hx
    · change (combine t x, combine t y) ∈ C ↔ y = f (combine t x) ∘ right
      rw [hgraph _ hx _ hy]
      exact ⟨fun e => by simpa only [right, combine_comp_inr] using congrArg (fun a => a ∘ right) e,
        fun e => (congrArg (combine t) e).trans (hfx hx).symm⟩
  · have hright : Continuous (fun a : Fin (h + k) → RV => a ∘ right) :=
      continuous_pi fun i => continuous_apply (right i)
    exact hright.continuousAt.comp (hfc.comp hcombine.continuousAt)

/-- The determinant identity holds for a subcorrespondence of a retained slice with a
continuous local branch at the point in question. -/
theorem normalizedJacobian_eq_of_retained_labels_of_subset {h k : ℕ}
    {C : Set ((Fin (h + k) → RV) × (Fin (h + k) → RV))}
    {Z : Set ((Fin k → RV) × (Fin k → RV))}
    {t : Fin h → RV} {u v : Fin k → RV}
    (ht : ∀ i, t i ≠ 0) (hu : ∀ i, u i ≠ 0) (hmem : (u, v) ∈ Z)
    (hkeep : ∀ xy ∈ C, xy.2 ∘ finSumFinEquiv ∘ Sum.inl = xy.1 ∘ finSumFinEquiv ∘ Sum.inl)
    (hsub : ∀ x y, (x, y) ∈ Z → (combine t x, combine t y) ∈ C)
    {f : (Fin (h + k) → RV) → Fin (h + k) → RV} {g : (Fin k → RV) → Fin k → RV}
    (hf : IsLocalFunctionAt O C (combine t u) (combine t v) f)
    (hfc : ContinuousAt f (combine t u))
    (hg : IsLocalFunctionAt O Z u v g) (hgc : ContinuousAt g u) {J J' : Residue O}
    (hJ : HasNormalizedJacobian O C (combine t u) (combine t v) J)
    (hJ' : HasNormalizedJacobian O Z u v J') : J = J' := by
  let Z' := {z : (Fin k → RV) × (Fin k → RV) | (combine t z.1, combine t z.2) ∈ C}
  have hloc := (localFunctionAt_retained_slice hkeep hf hfc).1
  have hJlarge : HasNormalizedJacobian O Z' u v J' :=
    (normalizedJacobian_iff_of_subset (fun z hz => hsub z.1 z.2 hz) hmem hg hgc hloc).mp hJ'
  exact normalizedJacobian_eq_of_retained_labels ht hu (hsub u v hmem) hkeep
    (fun _ _ h => h) hf hfc hJ hJlarge

omit hO [LinearOrder K] [IsStrictOrderedRing K] in
theorem rvJacobian_combine_retained {h k : ℕ} {t : Fin h → RV} (ht : ∀ i, t i ≠ 0)
    (u v : Fin k → RV) (J : Residue O) :
    rvJacobian O (combine t u) (combine t v) J = rvJacobian O u v J := by
  have hp : (∏ i, t i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  simp only [rvJacobian, Fin.prod_univ_add, combine_castAdd, combine_natAdd]
  rw [mul_inv (α := RV)]
  apply congrArg (· * residueRV O J)
  rw [mul_mul_mul_comm (G := RV), inv_mul_cancel₀ (G₀ := RV) hp, one_mul (M := RV)]

omit hO [LinearOrder K] [IsStrictOrderedRing K] in
theorem absGammaJacobian_combine_retained {h k : ℕ} {t : Fin h → RV} (ht : ∀ i, t i ≠ 0)
    (u v : Fin k → RV) :
    absGammaJacobian O (combine t u) (combine t v) = absGammaJacobian O u v := by
  have hp : (∏ i, unsignedValue O (t i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (ht i)
  have hdiag : absGammaJacobian O t t = 1 := inv_mul_cancel₀ hp
  rw [absGammaJacobian_combine, hdiag, one_mul]

omit hO [LinearOrder K] [IsStrictOrderedRing K] in
/-- Full-dimensional interior in a block of coordinates gives interior in one slice. -/
theorem interior_eq_empty_of_retained_slices {X : Type*} [TopologicalSpace X] {h k : ℕ}
    {D : Set (Fin (h + k) → X)}
    (hslice : ∀ t : Fin h → X, interior ((combine t) ⁻¹' D) = ∅) :
    interior D = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  let t := z ∘ finSumFinEquiv ∘ Sum.inl
  let u := z ∘ finSumFinEquiv ∘ Sum.inr
  have hcombine : Continuous (combine t : (Fin k → X) → Fin (h + k) → X) := by
    refine continuous_pi fun i => ?_
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · simpa [combine] using (continuous_const (y := t i) : Continuous (fun _ : Fin k → X => t i))
    · simpa [combine] using (continuous_apply i : Continuous (fun x : Fin k → X => x i))
  have hu : u ∈ (combine t) ⁻¹' interior D := by
    change combine (z ∘ finSumFinEquiv ∘ Sum.inl) (z ∘ finSumFinEquiv ∘ Sum.inr) ∈ interior D
    rw [combine_split]
    exact hz
  have hu' := interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage hcombine) hu
  rw [hslice] at hu'
  exact hu'

end

/-! ### First-order tests for the normalized determinant and the volume form of a fiber map -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "RV" => RV0 O

private theorem mixedExistsRV {S : SortedSubstructure M₀} {I R Z : Type} [Finite Z]
    {Q : (I → K) → (R ⊕ Z → RV) → Prop} (h : MixedPred (J := L) (P := P) S Q) :
    MixedPred (J := L) (P := P) S (fun a t => ∃ z : Z → RV, Q a (Sum.elim t z)) := by
  let ρ : (s : TCsort) → VRVars I (R ⊕ Z) s → AddRVCoordinates (VRVars I R) Z s
    | .vf => id
    | .rv => id
  have hp : SortedDefinableOver M₀ S.carrier
      {x : SortedAssignment (CanonicalSort O) (AddRVCoordinates (VRVars I R) Z) |
        Q (x .vf) (x .rv)} := h.pullback_relabel ρ
  exact hp.project_rv_coordinates

private theorem mixedForallRV {S : SortedSubstructure M₀} {I R Z : Type} [Finite Z]
    {Q : (I → K) → (R ⊕ Z → RV) → Prop} (h : MixedPred (J := L) (P := P) S Q) :
    MixedPred (J := L) (P := P) S (fun a t => ∀ z : Z → RV, Q a (Sum.elim t z)) :=
  ((mixedExistsRV h.not).not).congr fun _ _ => by simp only [not_exists, not_not]

local notation "Labels[" k "]" => Fin k ⊕ Fin k
local notation "Point[" k "]" => Labels[k] ⊕ Unit

local instance lemma516WeightRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

/-- Normalized RV slopes are definable uniformly in field and RV parameters. -/
private theorem mixedPred_normalizedRVSlope
    {S : SortedSubstructure M₀} {I R : Type} {k : ℕ}
    {C : (I → K) → (R → RV) → Set ((Fin k → RV) × (Fin k → RV))} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (hC : MixedPred (J := L) (P := P) S (fun a (t : R ⊕ Labels[k] → RV) =>
      (t ∘ Sum.inr ∘ Sum.inl, t ∘ Sum.inr ∘ Sum.inr) ∈ C a (t ∘ Sum.inl)))
    (i j : Fin k) :
    MixedPred (J := L) (P := P) S (fun a (t : R ⊕ Point[k] → RV) =>
      NormalizedRVSlope (C a (t ∘ Sum.inl)) (t ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl)
        (t ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr) i j (t (.inr (.inr ())))) := by
  let U := R ⊕ Point[k]
  let J := U ⊕ Labels[k]
  let W := (J ⊕ Unit) ⊕ Unit
  let T := W ⊕ (Labels[k] ⊕ Fin 7)
  let b (r : J) : T := .inl (.inl (.inl r))
  let u (l : Fin k) := b (.inl (.inr (.inl (.inl l))))
  let v (l : Fin k) := b (.inl (.inr (.inl (.inr l))))
  let d := b (.inl (.inr (.inr ())))
  let lo (l : Fin k) := b (.inr (.inl l))
  let hi (l : Fin k) := b (.inr (.inr l))
  let eps : T := .inl (.inl (.inr ()))
  let delta : T := .inl (.inr ())
  let x (l : Fin k) : T := .inr (.inl (.inr l))
  let y (l : Fin k) : T := .inr (.inl (.inl l))
  let s (n : Fin 7) : T := .inr (.inr n)
  let p (r : R) : T := b (.inl (.inl r))
  have atom {W' : Type} {D : Set (W' → RV)} (h : isRVSet M₀ S D) (map : W' → T) :=
    mixedPred_of_isRVSet (L := L) (P := P) (I := I) h map
  have hSub (a c e : T) :=
    atom (isRVSet_residue_sub hF) (Sum.elim ![a, c] (fun _ => e))
  have hSlice := MixedPred.iInter fun l : {l : Fin k // l ≠ j} =>
    MixedPred.eq_rv (J := L) (P := P) (S := S) (I := I) (x l.val) (u l.val)
  have hSlice' : MixedPred (J := L) (P := P) S (fun (_ : I → K) (t : T → RV) =>
      ∀ l, l ≠ j → t (x l) = t (u l)) :=
    hSlice.congr fun _ _ => Subtype.forall
  have hImp := (atom (isRVSet_openBox_comp y lo hi) id).imp <|
    (hC.comap id (Sum.elim p (Sum.elim x y))).imp <| hSlice'.imp <|
    (atom (isRVSet_mul (u j) (s 0) (x j)) id).imp <|
    (atom (isRVSet_eq_param (s 6) 1 one_mem_base) id).imp <|
    (hSub (s 0) (s 6) (s 1)).imp <| (atom (isRVSet_residueAbsLt (s 1) delta) id).imp <|
    (atom (isRVSet_eq_param (s 1) 0 zero_mem_base) id).not.imp <|
    (atom (isRVSet_div (y i) (v i) (s 2)) id).imp <| (hSub (s 2) (s 6) (s 3)).imp <|
    (atom (isRVSet_div (s 3) (s 1) (s 4)) id).imp <| (hSub (s 4) d (s 5)).imp
    (atom (isRVSet_residueAbsLt (s 5) eps) id)
  have hDelta := mixedExistsRV
    ((mixedPred_of_isRVSet (L := L) (P := P) (I := I) (isRVSet_order_pos (.inr () : W)) id).and
      ((mixedPred_of_isRVSet (L := L) (P := P) (I := I) (isRVSet_residueRange (.inr () : W)) id).and
        (mixedForallRV hImp)))
  have hEps := mixedForallRV
    ((mixedPred_of_isRVSet (L := L) (P := P) (I := I) (isRVSet_order_pos (.inr () : J ⊕ Unit)) id).imp
      ((mixedPred_of_isRVSet (L := L) (P := P) (I := I) (isRVSet_residueRange (.inr () : J ⊕ Unit)) id).imp hDelta))
  have hBox := mixedExistsRV
    ((mixedPred_of_isRVSet (L := L) (P := P) (I := I)
      (isRVSet_openBox_comp (S' := S) (fun l => (.inl (.inr (.inl (.inr l))) : J))
        (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)) id).and hEps)
  refine ((mixedPred_of_isRVSet (L := L) (P := P) (I := I)
    (isRVSet_residueRange (S := S) (.inr (.inr ()) : U)) id).and hBox).congr fun a t => ?_
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ab, hv, H⟩
    refine ⟨ab ∘ Sum.inl, ab ∘ Sum.inr, hv, fun e he heR => ?_⟩
    obtain ⟨δ, hp, hr, h⟩ := H (fun _ => e) he heR
    refine ⟨δ (), hp, hr, fun y' x' s' r q diff quot err hy hc hx hs hd hn hq hf ht hh => ?_⟩
    exact h (Sum.elim (Sum.elim y' x') ![s', r, q, diff, quot, err, 1])
      hy hc hx hs rfl hd hn hq hf ht hh
  · rintro ⟨a', c, hv, H⟩
    refine ⟨Sum.elim a' c, hv, fun e he heR => ?_⟩
    obtain ⟨δ, hp, hr, h⟩ := H (e ()) he heR
    refine ⟨fun _ => δ, hp, hr, fun t' hy hc hx hs h₁ hd hn h₀ hq hf ht hh => ?_⟩
    change t' (.inr 6) = 1 at h₁
    exact h _ _ _ _ _ _ _ _ hy hc hx hs (h₁ ▸ hd) hn h₀ hq (h₁ ▸ hf) ht hh

/-- The determinant test for a mixed-parameter family of RV correspondences is first order. -/
theorem mixedPred_normalizedRVDet
    {S : SortedSubstructure M₀} {I R : Type} {k : ℕ}
    {C : (I → K) → (R → RV) → Set ((Fin k → RV) × (Fin k → RV))} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (hC : MixedPred (J := L) (P := P) S (fun a (t : R ⊕ Labels[k] → RV) =>
      (t ∘ Sum.inr ∘ Sum.inl, t ∘ Sum.inr ∘ Sum.inr) ∈ C a (t ∘ Sum.inl))) :
    MixedPred (J := L) (P := P) S (fun a (t : R ⊕ Point[k] → RV) =>
      NormalizedRVDet (C a (t ∘ Sum.inl)) (t ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl)
        (t ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr) (t (.inr (.inr ())))) := by
  let U := R ⊕ Point[k]
  let W := U ⊕ (Fin k × Fin k)
  let θ (ij : Fin k × Fin k) : W := .inr ij
  let p : W := .inl (.inr (.inr ()))
  let maps (ij : Fin k × Fin k) : U → W :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) (fun _ => θ ij))
  have hSlopes := MixedPred.iInter fun ij : Fin k × Fin k =>
    (mixedPred_normalizedRVSlope hF hC ij.1 ij.2).comap id (maps ij)
  have hDet := mixedPred_of_isRVSet (L := L) (P := P) (I := I) (isRVSet_residue_det (S := S) hF (k := k))
    (Sum.elim θ fun _ => p)
  refine (mixedExistsRV (hSlopes.and hDet)).congr fun a w => ?_
  constructor
  · rintro ⟨t, hs, D, he, hdet⟩
    exact ⟨D, fun i j => he i j ▸ hs (i, j), hdet⟩
  · rintro ⟨D, hs, hdet⟩
    exact ⟨fun ij => residueRV O (D ij.1 ij.2), fun ij => hs ij.1 ij.2, D,
      fun _ _ => rfl, hdet⟩

/-- The label product ratio, multiplied by a target weight, is a definable relation. -/
private theorem isRVSet_weightRatio {S : SortedSubstructure M₀} {T : Type} {k : ℕ} (u v : Fin k → T) (σ r : T) :
    isRVSet M₀ S {t : T → RV | t r = t σ * ((∏ i, t (v i)) / ∏ i, t (u i))} := by
  let one : T ⊕ Fin 4 := .inr 0
  let source : T ⊕ Fin 4 := .inr 1
  let target : T ⊕ Fin 4 := .inr 2
  let ratio : T ⊕ Fin 4 := .inr 3
  have hone := isRVSet_eq_param (S := S) one (1 : RV) (one_mem_base (S := S))
  have hs := isRVSet_mul_prod (S := S) k (Sum.inl ∘ u) one source
  have ht := isRVSet_mul_prod (S := S) k (Sum.inl ∘ v) one target
  have hdiv := isRVSet_div (S := S) target source ratio
  have hm := isRVSet_mul (S := S) (.inl σ) ratio (.inl r)
  convert isRVSet_project (isRVSet_inter hone
    (isRVSet_inter hs (isRVSet_inter ht (isRVSet_inter hdiv hm)))) using 1
  ext t
  change _ ↔ ∃ z : Fin 4 → RV, z 0 = 1 ∧ z 1 = z 0 * (∏ i, t (u i)) ∧
    z 2 = z 0 * (∏ i, t (v i)) ∧ z 3 = z 2 / z 1 ∧ t r = t σ * z 3
  constructor
  · intro ht
    exact ⟨![1, ∏ i, t (u i), ∏ i, t (v i), (∏ i, t (v i)) / ∏ i, t (u i)],
      rfl, (one_mul (M := RV) _).symm, (one_mul (M := RV) _).symm, rfl, ht⟩
  · rintro ⟨z, h₀, h₁, h₂, h₃, hr⟩
    rw [h₀, one_mul (M := RV)] at h₁ h₂
    change t r = _
    rw [hr, h₃, h₂, h₁]

/-- The everywhere identity of unsigned weights is first order in the labels and forms. -/
theorem isRVSet_unsignedVolumeIdentity {S : SortedSubstructure M₀} {T : Type} {k : ℕ} (u v : Fin k → T) (ω σ : T) :
    isRVSet M₀ S {t : T → RV | unsignedValue O (t ω) =
      unsignedValue O (t σ) * absGammaJacobian O (t ∘ u) (t ∘ v)} := by
  have h := isRVSet_project (I := T) (J := Unit) (isRVSet_inter
    (isRVSet_weightRatio (S := S) (Sum.inl ∘ u) (Sum.inl ∘ v) (.inl σ) (.inr ()))
    (isRVSet_unsignedValue_eq (S := S) (.inl ω) (.inr ())))
  convert h using 1
  ext t
  change _ ↔ ∃ z : Unit → RV, z () = t σ * ((∏ i, t (v i)) / ∏ i, t (u i)) ∧
    unsignedValue O (t ω) = unsignedValue O (z ())
  rw [mem_ofPred_eq, absGammaJacobian_eq, ← map_mul (unsignedValue O)]
  exact ⟨fun ht => ⟨fun _ => _, rfl, ht⟩, fun ⟨z, hz, ht⟩ => hz ▸ ht⟩

/-- The normalized determinant test multiplied by the ratio of the RV labels. -/
theorem mixedPred_normalizedVolumeIdentity
    {S : SortedSubstructure M₀} {I R : Type} {k : ℕ}
    {C : (I → K) → (R → RV) → Set ((Fin k → RV) × (Fin k → RV))} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (hC : MixedPred (J := L) (P := P) S (fun a (t : R ⊕ Labels[k] → RV) =>
      (t ∘ Sum.inr ∘ Sum.inl, t ∘ Sum.inr ∘ Sum.inr) ∈ C a (t ∘ Sum.inl)))
    {T : Type} (params : R → T) (u v : Fin k → T) (ω σ : T) :
    MixedPred (J := L) (P := P) S (fun a (t : T → RV) =>
      ∃ p : RV, NormalizedRVDet (C a (t ∘ params)) (t ∘ u) (t ∘ v) p ∧
        t ω = t σ * (((∏ i, t (v i)) / ∏ i, t (u i)) * p)) := by
  let det : T ⊕ Bool := .inr false
  let ratio : T ⊕ Bool := .inr true
  let rename : R ⊕ Point[k] → T ⊕ Bool :=
    Sum.elim (Sum.inl ∘ params)
      (Sum.elim (Sum.elim (Sum.inl ∘ u) (Sum.inl ∘ v)) (fun _ => det))
  have hDet := (mixedPred_normalizedRVDet hF hC).comap id rename
  have hRatio := mixedPred_of_isRVSet (L := L) (P := P) (I := I)
    (isRVSet_weightRatio (S := S) (Sum.inl ∘ u) (Sum.inl ∘ v) (.inl σ) ratio) id
  have hMul := mixedPred_of_isRVSet (L := L) (P := P) (I := I)
    (isRVSet_mul (S := S) ratio det (.inl ω)) id
  refine (mixedExistsRV (hDet.and (hRatio.and hMul))).congr fun a t => ?_
  let r := t σ * ((∏ i, t (v i)) / ∏ i, t (u i))
  change (∃ z : Bool → RV, NormalizedRVDet (C a (t ∘ params)) (t ∘ u) (t ∘ v) (z false) ∧
    z true = r ∧ t ω = z true * z false) ↔ _
  constructor
  · rintro ⟨z, hz, hratio, hω⟩
    refine ⟨z false, hz, ?_⟩
    rw [hratio] at hω
    change t ω = (t σ * ((∏ i, t (v i)) / ∏ i, t (u i))) * z false at hω
    rwa [mul_assoc (G := RV)] at hω
  · rintro ⟨p, hp, hω⟩
    exact ⟨fun b => if b then r else p, hp, rfl, by rwa [← mul_assoc (G := RV)] at hω⟩

/-- At a continuous local graph the normalized determinant test is exactly the measured identity. -/
theorem normalizedVolumeIdentity_iff {k : ℕ} {C : Set ((Fin k → RV) × (Fin k → RV))}
    {u v : Fin k → RV} {φ : (Fin k → RV) → Fin k → RV}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hc : (u, v) ∈ C)
    (hloc : IsLocalFunctionAt O C u v φ) (hcont : ContinuousAt φ u) (ω σ : RV) :
    (∃ p : RV, NormalizedRVDet C u v p ∧
      ω = σ * (((∏ i, v i) / ∏ i, u i) * p)) ↔
      ∃ J : Residue O, HasNormalizedJacobian O C u v J ∧ ω = σ * rvJacobian O u v J := by
  have hRatio : (∏ i, v i) / (∏ i, u i) = (∏ i, u i)⁻¹ * ∏ i, v i :=
    (div_eq_mul_inv (G := RV) _ _).trans (mul_comm (G := RV) _ _)
  simp only [normalizedRVDet_iff_of_local hu hv hc hloc hcont, hRatio, rvJacobian]
  exact ⟨fun ⟨p, ⟨J, hp, hJ⟩, hω⟩ => ⟨J, hJ, hp ▸ hω⟩, fun ⟨J, hJ, hω⟩ =>
    ⟨residueRV O J, ⟨J, rfl, hJ⟩, hω⟩⟩

section Graph

/-- The correspondence of the structural labels recorded in a family of graphs. -/
@[expose] def weightCorrespondence {I R D : Type} {k : ℕ}
    (G : (I → K) → (R → RV) → (D → RV) → Prop) (u v : Fin k → D)
    (a : I → K) (r : R → RV) : Set ((Fin k → RV) × (Fin k → RV)) :=
  {z | ∃ d : D → RV, G a r d ∧ z.1 = d ∘ u ∧ z.2 = d ∘ v}

private theorem mixedPred_weightCorrespondence
    {S : SortedSubstructure M₀} {I R D : Type} [Finite D] {k : ℕ}
    {G : (I → K) → (R → RV) → (D → RV) → Prop}
    (hG : MixedPred (J := L) (P := P) S (fun a (t : R ⊕ D → RV) =>
      G a (t ∘ Sum.inl) (t ∘ Sum.inr))) (u v : Fin k → D) :
    MixedPred (J := L) (P := P) S (fun a (t : R ⊕ Labels[k] → RV) =>
      (t ∘ Sum.inr ∘ Sum.inl, t ∘ Sum.inr ∘ Sum.inr) ∈ weightCorrespondence G u v a (t ∘ Sum.inl)) := by
  let T := (R ⊕ Labels[k]) ⊕ D
  let param : R ⊕ D → T := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let x : Fin k → T := Sum.inl ∘ Sum.inr ∘ Sum.inl
  let y : Fin k → T := Sum.inl ∘ Sum.inr ∘ Sum.inr
  have hU := mixedPred_of_isRVSet (L := L) (P := P) (I := I)
    (isRVSet_eq_comp (S' := S) x (Sum.inr ∘ u)) id
  have hV := mixedPred_of_isRVSet (L := L) (P := P) (I := I)
    (isRVSet_eq_comp (S' := S) y (Sum.inr ∘ v)) id
  refine (mixedExistsRV ((hG.comap id param).and (hU.and hV))).congr fun _ _ => ?_
  rfl

/-- A fixed graph on a mixed-parameter family satisfies the two first-order volume tests. The graph
records source and target labels and forms, and the exceptional predicate is tested on its rows. -/
theorem mixedPred_weightGraphValid
    {S : SortedSubstructure M₀} {I R D : Type} [Finite D] {k : ℕ} {F : OrderedFieldTerms L}
    {G B : (I → K) → (R → RV) → (D → RV) → Prop}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (hG : MixedPred (J := L) (P := P) S (fun a (t : R ⊕ D → RV) =>
      G a (t ∘ Sum.inl) (t ∘ Sum.inr)))
    (hB : MixedPred (J := L) (P := P) S (fun a (t : R ⊕ D → RV) =>
      B a (t ∘ Sum.inl) (t ∘ Sum.inr))) (u v : Fin k → D) (ω σ : D) :
    MixedPred (J := L) (P := P) S (fun a t => ∀ d : D → RV, G a t d →
      (unsignedValue O (d ω) =
        unsignedValue O (d σ) * absGammaJacobian O (d ∘ u) (d ∘ v)) ∧
      (¬ B a t d → ∃ p : RV, NormalizedRVDet (weightCorrespondence G u v a t)
        (d ∘ u) (d ∘ v) p ∧ d ω = d σ * (((∏ i, d (v i)) / ∏ i, d (u i)) * p))) := by
  have hund := mixedPred_of_isRVSet (L := L) (P := P) (I := I)
    (isRVSet_unsignedVolumeIdentity (S := S) (T := R ⊕ D)
      (Sum.inr ∘ u) (Sum.inr ∘ v) (.inr ω) (.inr σ)) id
  have hnorm := mixedPred_normalizedVolumeIdentity (C := weightCorrespondence G u v)
    hF (mixedPred_weightCorrespondence (G := G) hG u v)
    (Sum.inl : R → R ⊕ D) (Sum.inr ∘ u) (Sum.inr ∘ v) (.inr ω) (.inr σ)
  refine (mixedForallRV (hG.imp (hund.and (hB.not.imp hnorm)))).congr fun _ _ => ?_
  rfl

end Graph

section Schemes

local notation "Z" => CanonicalSort O

/-- A graph with designated coordinates for its source tags, labels and forms, together with its
exceptional set in the source tags. -/
structure RelativeWeightScheme (S : SortedSubstructure M₀) (W : TCsort → Type) (k : ℕ) where
  arity : ℕ
  sourceArity : ℕ
  graph : Set (SortedAssignment Z (AddRVBlock W arity))
  graph_definable : SortedDefinableOver M₀ S.carrier graph
  exceptional : Set (SortedAssignment Z (AddRVBlock W sourceArity))
  exceptional_definable : SortedDefinableOver M₀ S.carrier exceptional
  source : Fin sourceArity → Fin arity
  leftLabel : Fin k → Fin arity
  rightLabel : Fin k → Fin arity
  leftForm : Fin arity
  rightForm : Fin arity

namespace RelativeWeightScheme

@[expose] def correspondence {S : SortedSubstructure M₀} {W : TCsort → Type} {k : ℕ}
    (A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k) (p : SortedAssignment Z W) :
    Set ((Fin k → RV) × (Fin k → RV)) :=
  {z | ∃ d : Fin A.arity → RV, appendRVAssignment p d ∈ A.graph ∧
    z.1 = d ∘ A.leftLabel ∧ z.2 = d ∘ A.rightLabel}

/-- Validity of the measure identities for a named graph, including its source exceptional set. -/
@[expose] def valid {S : SortedSubstructure M₀} {W : TCsort → Type} {k : ℕ}
    (A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k) (p : SortedAssignment Z W) : Prop :=
  RVDimLT O {x | appendRVAssignment p x ∈ A.exceptional} k ∧
  ∀ d : Fin A.arity → RV, appendRVAssignment p d ∈ A.graph →
    (unsignedValue O (d A.leftForm) = unsignedValue O (d A.rightForm) *
      absGammaJacobian O (d ∘ A.leftLabel) (d ∘ A.rightLabel)) ∧
    (appendRVAssignment p (d ∘ A.source) ∉ A.exceptional →
      ∃ j : RV, NormalizedRVDet (A.correspondence p) (d ∘ A.leftLabel) (d ∘ A.rightLabel) j ∧
        d A.leftForm = d A.rightForm *
          (((∏ i, d (A.rightLabel i)) / ∏ i, d (A.leftLabel i)) * j))

/-- Both the size of the exceptional fiber and the weighted graph tests are first order. -/
theorem valid_definable {S : SortedSubstructure M₀} {W : TCsort → Type} {k : ℕ}
    (A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) :
    SortedDefinableOver M₀ S.carrier {p | A.valid p} := by
  let params (a : W .vf → K) (r : W .rv → RV) : SortedAssignment Z W
    | .vf => a
    | .rv => r
  let χ : ∀ s, AddRVBlock W A.arity s → VRVars (W .vf) (W .rv ⊕ Fin A.arity) s
    | .vf => id
    | .rv => id
  let ψ : ∀ s, AddRVBlock W A.sourceArity s → VRVars (W .vf) (W .rv ⊕ Fin A.arity) s
    | .vf => id
    | .rv => Sum.map id A.source
  let G (a : W .vf → K) (r : W .rv → RV) (d : Fin A.arity → RV) :=
    appendRVAssignment (params a r) d ∈ A.graph
  let B (a : W .vf → K) (r : W .rv → RV) (d : Fin A.arity → RV) :=
    appendRVAssignment (params a r) (d ∘ A.source) ∈ A.exceptional
  have hg : MixedPred (J := L) (P := P) S (fun a (t : W .rv ⊕ Fin A.arity → RV) =>
      G a (t ∘ Sum.inl) (t ∘ Sum.inr)) := by
    unfold MixedPred
    convert A.graph_definable.pullback_relabel χ using 1
    ext x
    change appendRVAssignment (params (x .vf) (x .rv ∘ Sum.inl)) (x .rv ∘ Sum.inr) ∈ A.graph ↔ _
    have eq : appendRVAssignment (params (x .vf) (x .rv ∘ Sum.inl)) (x .rv ∘ Sum.inr) =
        fun s => x s ∘ χ s := by
      funext s i
      cases s
      · rfl
      · cases i <;> rfl
    rw [eq]
    rfl
  have he : MixedPred (J := L) (P := P) S (fun a (t : W .rv ⊕ Fin A.arity → RV) =>
      B a (t ∘ Sum.inl) (t ∘ Sum.inr)) := by
    unfold MixedPred
    convert A.exceptional_definable.pullback_relabel ψ using 1
    ext x
    change appendRVAssignment (params (x .vf) (x .rv ∘ Sum.inl))
      (x .rv ∘ Sum.inr ∘ A.source) ∈ A.exceptional ↔ _
    have eq : appendRVAssignment (params (x .vf) (x .rv ∘ Sum.inl))
        (x .rv ∘ Sum.inr ∘ A.source) = fun s => x s ∘ ψ s := by
      funext s i
      cases s
      · rfl
      · cases i <;> rfl
    rw [eq]
    rfl
  let ρ : ∀ s, VRVars (W .vf) (W .rv) s → W s
    | .vf => id
    | .rv => id
  have H := mixedPred_weightGraphValid (G := G) (B := B) hF hg he
    A.leftLabel A.rightLabel A.leftForm A.rightForm
  have eq (p : SortedAssignment Z W) : params (p .vf ∘ ρ .vf) (p .rv ∘ ρ .rv) = p := by
    funext s i
    cases s <;> rfl
  convert (definable_rvFiber_dimLT (k := k) A.exceptional_definable).inter
    (H.pullback_relabel ρ) using 1
  ext p
  change A.valid p ↔ _
  rw [valid]
  change _ ↔ _ ∧ ∀ d, appendRVAssignment (params (p .vf ∘ ρ .vf) (p .rv ∘ ρ .rv)) d ∈ A.graph → _
  rw [eq]
  rfl

end RelativeWeightScheme

/-- Saturation selects finitely many schemes, testing compatibility and measure identities
on each part of the definable partition. -/
theorem uniform_relative_weight_schemes
    {S : SortedSubstructure M₀} {W : TCsort → Type} {k : ℕ} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier W) (BaseAssignments S.carrier W))
    (D : Set (SortedAssignment Z W)) (hD : SortedDefinableOver M₀ S.carrier D)
    {J : Type*} (scheme : J → RelativeWeightScheme (L := L) (O := O) (P := P) S W k)
    (compatible : J → Set (SortedAssignment Z W))
    (hcompat : ∀ j, SortedDefinableOver M₀ S.carrier (compatible j))
    (cover : ∀ p ∈ D, ∃ j, p ∈ compatible j ∧ (scheme j).valid p) :
    ∃ (C : Finset J) (pieces : {i // i ∈ C} → Set (SortedAssignment Z W)),
      (∀ i, SortedDefinableOver M₀ S.carrier (pieces i)) ∧
      (∀ i p, p ∈ pieces i → p ∈ compatible i.val ∧ (scheme i.val).valid p) ∧
      Pairwise (fun i j => Disjoint (pieces i) (pieces j)) ∧ (⋃ i, pieces i) = D :=
  finite_definable_partition_of_cover sat D hD
    (fun j => compatible j ∩ {p | (scheme j).valid p})
    (fun j => (hcompat j).inter ((scheme j).valid_definable hF)) cover

end Schemes

section Realization

/-- The first-order determinant and volume test at a point of a bijection. -/
@[expose] def determinantWeightAt {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (e : U.carrier ≃ V.carrier) (x : U.carrier) : Prop :=
  ∃ p : RV, NormalizedRVDet (U.data.correspondence V.data e) (U.label x) (V.label (e x)) p ∧
    U.form x = V.form (e x) * (((∏ i, V.label (e x) i) / ∏ i, U.label x i) * p)

/-- A measured map admits a definable small exceptional set for the first-order determinant test. -/
theorem exists_small_determinantWeight {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (Ireg : RVRegularityInputs S) (f : U.Hom V) :
    ∃ B : Set (Fin U.arity → RV), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B → determinantWeightAt f.toEquiv x := by
  obtain ⟨B, hB, hdB, hgen⟩ := f.generic
  obtain ⟨N, hN, hdN, hlocal⟩ :=
    exists_rvHom_localFunction Ireg U.toRVObject V.toRVObject f.toEquiv f.definable
  refine ⟨B ∪ N, SortedDefinableOver.union hB hN, rvDimLT_union Ireg.laws hB hN hdB hdN, ?_⟩
  intro x hx
  obtain ⟨φ, hφ, hc⟩ := hlocal x (fun h => hx (Or.inr h))
  have hm : (U.label x, V.label (f.toEquiv x)) ∈
      U.data.correspondence V.data f.toEquiv := ⟨x, rfl⟩
  exact (normalizedVolumeIdentity_iff (U.nonzero x) (V.nonzero (f.toEquiv x))
    hm hφ hc _ _).mpr (hgen x (fun h => hx (Or.inl h)))

/-- A definable bijection satisfying the two volume tests gives a measured isomorphism. -/
theorem nonempty_hom_of_determinantWeight {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (Ireg : RVRegularityInputs S) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    {B : Set (Fin U.arity → RV)} (hB : isRVSet M₀ S B)
    (hdB : RVDimLT O B k) (hgen : ∀ x : U.carrier, x.val ∉ B → determinantWeightAt e x)
    (hund : ∀ x : U.carrier, unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (U.label x) (V.label (e x))) :
    U.Isomorphic V := by
  obtain ⟨N, hN, hdN, hlocal⟩ :=
    exists_rvHom_localFunction Ireg U.toRVObject V.toRVObject e he
  refine ⟨⟨e, he, ⟨B ∪ N, SortedDefinableOver.union hB hN, rvDimLT_union Ireg.laws hB hN hdB hdN,
    ?_⟩, hund⟩⟩
  intro x hx
  obtain ⟨φ, hφ, hc⟩ := hlocal x (fun h => hx (Or.inr h))
  have hm : (U.label x, V.label (e x)) ∈ U.data.correspondence V.data e := ⟨x, rfl⟩
  exact (normalizedVolumeIdentity_iff (U.nonzero x) (V.nonzero (e x))
    hm hφ hc _ _).mp (hgen x (fun h => hx (Or.inl h)))

end Realization

end

/-! ### Descent of the measured graph tests to a unary preparation history -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {W Q : TCsort → Type}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O

@[expose] def rvBlockToSumVariables {m : ℕ} (W : TCsort → Type) :
    ∀ s, AddRVBlock W m s → SumVariables W (RVVariables (Fin m)) s
  | .vf => Sum.inl
  | .rv => id

/-- Regard a definable set with an extra RV block as a preparation test. -/
@[expose] def rvBlockTest {m : ℕ} {D : Set (SortedAssignment Z (AddRVBlock W m))}
    (hD : SortedDefinableOver M₀ S.carrier D) : RelativeRVTest M₀ S W :=
  RelativeRVTest.ofSet (hD.pullback_relabel (rvBlockToSumVariables W))

theorem rvBlockTest_same {m : ℕ} {D : Set (SortedAssignment Z (AddRVBlock W m))}
    (hD : SortedDefinableOver M₀ S.carrier D) {p p' : SortedAssignment Z W}
    (h : (rvBlockTest hD).Same p p') (t : Fin m → RV0 O) :
    appendRVAssignment p t ∈ D ↔ appendRVAssignment p' t ∈ D := by
  have eq (x : SortedAssignment Z W) :
      (fun s => appendAssignments x (rvTupleAssignment t) s ∘ rvBlockToSumVariables W s) = appendRVAssignment x t := by
    funext s i
    cases s <;> rfl
  have he := h (rvTupleAssignment t)
  change (fun s => appendAssignments p (rvTupleAssignment t) s ∘ rvBlockToSumVariables W s) ∈ D ↔
    (fun s => appendAssignments p' (rvTupleAssignment t) s ∘ rvBlockToSumVariables W s) ∈ D at he
  simpa only [eq] using he

@[expose] def restrictRVBlockAssignment {m : ℕ}
    (a : SortedAssignment Z (AddRVBlock Q m)) : SortedAssignment Z Q
  | .vf => a .vf
  | .rv => a .rv ∘ Sum.inl

@[expose] def descendRVBlock {m : ℕ} (H : SortedAssignment Z W → SortedAssignment Z Q → Prop)
    (D : Set (SortedAssignment Z (AddRVBlock W m))) : Set (SortedAssignment Z (AddRVBlock Q m)) :=
  {a | ∃ p, H p (restrictRVBlockAssignment a) ∧ appendRVAssignment p (a .rv ∘ Sum.inr) ∈ D}

theorem descendRVBlock_definable [Finite (W .vf)] [Finite (W .rv)] {m : ℕ}
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop} (hH : DefinableRelation M₀ S.carrier H)
    {D : Set (SortedAssignment Z (AddRVBlock W m))} (hD : SortedDefinableOver M₀ S.carrier D) :
    SortedDefinableOver M₀ S.carrier (descendRVBlock H D) := by
  let T := SumVariables (AddRVBlock Q m) W
  let ρ : ∀ s, SumVariables W Q s → T s
    | .vf => Sum.elim Sum.inr Sum.inl
    | .rv => Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)
  let τ : ∀ s, AddRVBlock W m s → T s
    | .vf => Sum.inr
    | .rv => Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  unfold DefinableRelation at hH
  convert definable_project_mixed ((hH.pullback_relabel ρ).inter (hD.pullback_relabel τ)) using 1
  ext a
  change (∃ p, H p (restrictRVBlockAssignment a) ∧ appendRVAssignment p (a .rv ∘ Sum.inr) ∈ D) ↔
    (∃ p, H (fun s => appendAssignments a p s ∘ ρ s ∘ Sum.inl)
      (fun s => appendAssignments a p s ∘ ρ s ∘ Sum.inr) ∧
      (fun s => appendAssignments a p s ∘ τ s) ∈ D)
  refine exists_congr fun p => ?_
  have e₁ : (fun s => appendAssignments a p s ∘ ρ s ∘ Sum.inl) = p := by funext s i; cases s <;> rfl
  have e₂ : (fun s => appendAssignments a p s ∘ ρ s ∘ Sum.inr) = restrictRVBlockAssignment a := by
    funext s i
    cases s <;> rfl
  have e₃ : (fun s => appendAssignments a p s ∘ τ s) = appendRVAssignment p (a .rv ∘ Sum.inr) := by
    funext s i
    cases s with
    | vf => rfl
    | rv => cases i <;> rfl
  rw [e₁, e₂, e₃]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem descendRVBlock_at {m : ℕ} {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    {D : Set (SortedAssignment Z (AddRVBlock W m))} {p : SortedAssignment Z W} {q : SortedAssignment Z Q}
    (hp : H p q) (same : ∀ p', H p' q → ∀ t, appendRVAssignment p t ∈ D ↔ appendRVAssignment p' t ∈ D)
    (t : Fin m → RV0 O) : appendRVAssignment q t ∈ descendRVBlock H D ↔ appendRVAssignment p t ∈ D := by
  have hq : restrictRVBlockAssignment (appendRVAssignment q t) = q := by funext s i; cases s <;> rfl
  change (∃ p', H p' (restrictRVBlockAssignment (appendRVAssignment q t)) ∧ appendRVAssignment p' t ∈ D) ↔ _
  rw [hq]
  exact ⟨fun ⟨p', h', hm⟩ => (same p' h' t).mpr hm, fun hm => ⟨p, hp, hm⟩⟩

namespace RelativeWeightScheme

variable {k : ℕ} (A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k)

@[expose] def tests : List (RelativeRVTest M₀ S W) :=
  [rvBlockTest A.graph_definable, rvBlockTest A.exceptional_definable]

@[expose] def descend [Finite (W .vf)] [Finite (W .rv)]
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H) : RelativeWeightScheme (L := L) (O := O) (P := P) S Q k :=
  { arity := A.arity
    sourceArity := A.sourceArity
    graph := descendRVBlock H A.graph
    graph_definable := descendRVBlock_definable hH A.graph_definable
    exceptional := descendRVBlock H A.exceptional
    exceptional_definable := descendRVBlock_definable hH A.exceptional_definable
    source := A.source
    leftLabel := A.leftLabel
    rightLabel := A.rightLabel
    leftForm := A.leftForm
    rightForm := A.rightForm }

theorem descend_valid [Finite (W .vf)] [Finite (W .rv)]
    {H : SortedAssignment Z W → SortedAssignment Z Q → Prop}
    (hH : DefinableRelation M₀ S.carrier H) {p : SortedAssignment Z W} {q : SortedAssignment Z Q}
    (hp : H p q) (same : ∀ p', H p' q → RelativeRVTest.Agree A.tests p p') (h : A.valid p) :
    (A.descend hH).valid q := by
  have graph p' h' := rvBlockTest_same A.graph_definable
    (same p' h' (rvBlockTest A.graph_definable) (by simp [tests]))
  have exceptional p' h' := rvBlockTest_same A.exceptional_definable
    (same p' h' (rvBlockTest A.exceptional_definable) (by simp [tests]))
  have hg (t : Fin A.arity → RV0 O) := descendRVBlock_at (D := A.graph) hp graph t
  have he (t : Fin A.sourceArity → RV0 O) := descendRVBlock_at (D := A.exceptional) hp exceptional t
  have hb : {t | appendRVAssignment q t ∈ (A.descend hH).exceptional} =
      {t | appendRVAssignment p t ∈ A.exceptional} := Set.ext he
  have hc : (A.descend hH).correspondence q = A.correspondence p := by
    ext z
    exact exists_congr fun t => and_congr_left fun _ => hg t
  refine ⟨hb.symm ▸ h.1, fun d hd => ?_⟩
  obtain ⟨hund, hgen⟩ := h.2 d ((hg d).mp hd)
  refine ⟨hund, fun hn => ?_⟩
  obtain ⟨j, hj, hw⟩ := hgen (fun hm => hn ((he _).mpr hm))
  exact ⟨j, hc.symm ▸ hj, hw⟩

end RelativeWeightScheme

end

/-! ### Naming the labeled and weighted graph of a measured RV isomorphism -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {W : TCsort → Type}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "RV" => RV0 O

/-- Name an RV set over a generated base by a set with an added block of RV coordinates. -/
theorem name_rv_set_at {m : ℕ} (p : SortedAssignment Z W) {D : Set (Fin m → RV)}
    (hD : isRVSet M₀ ((M₀).termGenerated (namedTuple S p)) D) :
    ∃ A : Set (SortedAssignment Z (AddRVBlock W m)),
      SortedDefinableOver M₀ S.carrier A ∧ ∀ t, appendRVAssignment p t ∈ A ↔ t ∈ D := by
  obtain ⟨A, hA, test⟩ := definable_fiber_as_scheme p _ hD
  let ρ : ∀ s, SumVariables W (RVVariables (Fin m)) s → AddRVBlock W m s
    | .vf => Sum.elim id (fun i => i.elim)
    | .rv => id
  refine ⟨_, hA.pullback_relabel ρ, fun t => ?_⟩
  have eq : (fun s => appendRVAssignment p t s ∘ ρ s) = appendAssignments p (rvTupleAssignment t) := by
    funext s i
    cases s with
    | vf => cases i with
      | inl i => rfl
      | inr i => exact i.elim
    | rv => rfl
  change (fun s => appendRVAssignment p t s ∘ ρ s) ∈ A ↔ t ∈ D
  rw [eq]
  exact test (rvTupleAssignment t)

/-- Name the complete weighted graph of a measured isomorphism, with a row at every source point. -/
theorem relativeWeightScheme_of_hom_complete (p : SortedAssignment Z W) {k : ℕ}
    {U V : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) k}
    (I : RVRegularityInputs ((M₀).termGenerated (namedTuple S p))) (f : U.Hom V) :
    ∃ (A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k) (hm : A.sourceArity = U.arity)
      (target : Fin V.arity → Fin A.arity), A.valid p ∧
      (∀ d : Fin A.arity → RV, appendRVAssignment p d ∈ A.graph ↔
        ∃ x : U.carrier, x.val = d ∘ A.source ∘ Fin.cast hm.symm ∧
          (f.toEquiv x).val = d ∘ target ∧ U.label x = d ∘ A.leftLabel ∧
          V.label (f.toEquiv x) = d ∘ A.rightLabel ∧
          U.form x = d A.leftForm ∧ V.form (f.toEquiv x) = d A.rightForm) ∧
      (∀ x : U.carrier, ∃ d : Fin A.arity → RV, x.val = d ∘ A.source ∘ Fin.cast hm.symm ∧
        (f.toEquiv x).val = d ∘ target ∧ U.label x = d ∘ A.leftLabel ∧
        V.label (f.toEquiv x) = d ∘ A.rightLabel ∧ U.form x = d A.leftForm ∧
        V.form (f.toEquiv x) = d A.rightForm) := by
  let T := (M₀).termGenerated (namedTuple S p)
  let J := (Fin U.arity ⊕ (Fin k ⊕ Unit)) ⊕ (Fin V.arity ⊕ (Fin k ⊕ Unit))
  let m := Fintype.card J
  let enc : J ≃ Fin m := Fintype.equivFin J
  let src (i : Fin U.arity) := enc (.inl (.inl i))
  let tgt (i : Fin V.arity) := enc (.inr (.inl i))
  let ul (i : Fin k) := enc (.inl (.inr (.inl i)))
  let vl (i : Fin k) := enc (.inr (.inr (.inl i)))
  let uf := enc (.inl (.inr (.inr ())))
  let vf := enc (.inr (.inr (.inr ())))
  let Rows : Set (Fin m → RV) := {d | ∃ x : U.carrier, x.val = d ∘ src ∧
    (f.toEquiv x).val = d ∘ tgt ∧ U.label x = d ∘ ul ∧ V.label (f.toEquiv x) = d ∘ vl ∧
    U.form x = d uf ∧ V.form (f.toEquiv x) = d vf}
  have defRows : isRVSet M₀ T Rows := by
    have he : isRVSet M₀ T {d : Fin U.arity ⊕ Fin V.arity → RV | ∃ x : U.carrier,
        x.val = d ∘ Sum.inl ∧ (f.toEquiv x).val = d ∘ Sum.inr} := f.definable
    have hlU : isRVSet M₀ T {d : Fin U.arity ⊕ Fin k → RV | ∃ x : U.carrier,
        x.val = d ∘ Sum.inl ∧ U.label x = d ∘ Sum.inr} := U.graph
    have hlV : isRVSet M₀ T {d : Fin V.arity ⊕ Fin k → RV | ∃ y : V.carrier,
        y.val = d ∘ Sum.inl ∧ V.label y = d ∘ Sum.inr} := V.graph
    have hwU : isRVSet M₀ T {d : Fin U.arity ⊕ Fin 1 → RV | ∃ x : U.carrier,
        x.val = d ∘ Sum.inl ∧ (fun _ : Fin 1 => U.form x) = d ∘ Sum.inr} := U.form_graph
    have hwV : isRVSet M₀ T {d : Fin V.arity ⊕ Fin 1 → RV | ∃ y : V.carrier,
        y.val = d ∘ Sum.inl ∧ (fun _ : Fin 1 => V.form y) = d ∘ Sum.inr} := V.form_graph
    have hdef := (isRVSet_precomp (Sum.elim src tgt) he).inter
      ((isRVSet_precomp (Sum.elim src ul) hlU).inter
        ((isRVSet_precomp (Sum.elim tgt vl) hlV).inter
          ((isRVSet_precomp (Sum.elim src (fun _ => uf)) hwU).inter
            (isRVSet_precomp (Sum.elim tgt (fun _ => vf)) hwV))))
    unfold isRVSet at hdef ⊢
    convert hdef using 1
    ext d
    simp only [mem_ofPred_eq, mem_inter_iff, Rows]
    constructor
    · rintro ⟨x, hx, hy, hlu, hlv, hfu, hfv⟩
      exact ⟨⟨x, hx, hy⟩, ⟨x, hx, hlu⟩, ⟨f.toEquiv x, hy, hlv⟩,
        ⟨x, hx, funext fun _ => hfu⟩, ⟨f.toEquiv x, hy, funext fun _ => hfv⟩⟩
    · rintro ⟨⟨x, hx, hy⟩, ⟨x', hx', hlu⟩, ⟨y', hy', hlv⟩,
        ⟨a, ha, hfu⟩, ⟨b, hb, hfv⟩⟩
      have e₁ : x' = x := Subtype.ext (hx'.trans hx.symm)
      have e₂ : y' = f.toEquiv x := Subtype.ext (hy'.trans hy.symm)
      have e₃ : a = x := Subtype.ext (ha.trans hx.symm)
      have e₄ : b = f.toEquiv x := Subtype.ext (hb.trans hy.symm)
      exact ⟨x, hx, hy, e₁ ▸ hlu, e₂ ▸ hlv, e₃ ▸ congrFun hfu 0, e₄ ▸ congrFun hfv 0⟩
  obtain ⟨B, defB, small, hgen⟩ := exists_small_determinantWeight I f
  obtain ⟨G', hG', testG⟩ := name_rv_set_at p defRows
  obtain ⟨B', hB', testB⟩ := name_rv_set_at p defB
  let A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k :=
    ⟨m, U.arity, G', hG', B', hB', src, ul, vl, uf, vf⟩
  have full (x : U.carrier) : ∃ d : Fin m → RV, x.val = d ∘ src ∧
      (f.toEquiv x).val = d ∘ tgt ∧ U.label x = d ∘ ul ∧ V.label (f.toEquiv x) = d ∘ vl ∧
      U.form x = d uf ∧ V.form (f.toEquiv x) = d vf := by
    let row : J → RV := Sum.elim
      (Sum.elim x.val (Sum.elim (U.label x) (fun _ => U.form x)))
      (Sum.elim (f.toEquiv x).val (Sum.elim (V.label (f.toEquiv x)) (fun _ => V.form (f.toEquiv x))))
    let d := row ∘ enc.symm
    have hd (i : J) : d (enc i) = row i := congrArg row (enc.symm_apply_apply i)
    have hx : x.val = d ∘ src := funext fun i => (hd (.inl (.inl i))).symm
    have hy : (f.toEquiv x).val = d ∘ tgt := funext fun i => (hd (.inr (.inl i))).symm
    have hlu : U.label x = d ∘ ul := funext fun i => (hd (.inl (.inr (.inl i)))).symm
    have hlv : V.label (f.toEquiv x) = d ∘ vl := funext fun i => (hd (.inr (.inr (.inl i)))).symm
    have hfu : U.form x = d uf := (hd (.inl (.inr (.inr ())))).symm
    have hfv : V.form (f.toEquiv x) = d vf := (hd (.inr (.inr (.inr ())))).symm
    exact ⟨d, hx, hy, hlu, hlv, hfu, hfv⟩
  refine ⟨A, rfl, tgt, ?_, fun d => testG d, full⟩
  have ec : A.correspondence p = U.data.correspondence V.data f.toEquiv := by
    ext z
    constructor
    · rintro ⟨d, hd, h₁, h₂⟩
      obtain ⟨x, _, _, hx, hy, _, _⟩ := (testG d).mp hd
      exact ⟨x, Prod.ext (hx.trans h₁.symm) (hy.trans h₂.symm)⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨d, hx, hy, hlu, hlv, hfu, hfv⟩ := full x
      exact ⟨d, (testG _).mpr ⟨x, hx, hy, hlu, hlv, hfu, hfv⟩, hlu, hlv⟩
  have eB : {x | appendRVAssignment p x ∈ A.exceptional} = B := Set.ext testB
  refine ⟨eB.symm ▸ small, fun d hd => ?_⟩
  obtain ⟨x, hx, _, hlu, hlv, hfu, hfv⟩ := (testG d).mp hd
  change (unsignedValue O (d uf) = unsignedValue O (d vf) * absGammaJacobian O (d ∘ ul) (d ∘ vl)) ∧
    (appendRVAssignment p (d ∘ src) ∉ B' → _)
  refine ⟨?_, fun hn => ?_⟩
  · rw [← hfu, ← hfv, ← hlu, ← hlv]
    exact f.everywhere x
  have hv : x.val ∉ B := fun h => hn ((testB _).mpr (hx ▸ h))
  change ∃ j, NormalizedRVDet (A.correspondence p) (d ∘ ul) (d ∘ vl) j ∧
    d uf = d vf * (((∏ i, (d ∘ vl) i) / ∏ i, (d ∘ ul) i) * j)
  rw [ec, ← hlu, ← hlv, ← hfu, ← hfv]
  exact hgen x hv

/-- A measured isomorphism supplies a valid weight scheme whose rows record the exact map,
structural labels and forms. -/
theorem relativeWeightScheme_of_hom (p : SortedAssignment Z W) {k : ℕ}
    {U V : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) k}
    (I : RVRegularityInputs ((M₀).termGenerated (namedTuple S p))) (f : U.Hom V) :
    ∃ (A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k) (hm : A.sourceArity = U.arity)
      (target : Fin V.arity → Fin A.arity), A.valid p ∧
      ∀ d : Fin A.arity → RV, appendRVAssignment p d ∈ A.graph ↔
        ∃ x : U.carrier, x.val = d ∘ A.source ∘ Fin.cast hm.symm ∧
          (f.toEquiv x).val = d ∘ target ∧ U.label x = d ∘ A.leftLabel ∧
          V.label (f.toEquiv x) = d ∘ A.rightLabel ∧
          U.form x = d A.leftForm ∧ V.form (f.toEquiv x) = d A.rightForm := by
  obtain ⟨A, hm, target, hA, rows, _⟩ := relativeWeightScheme_of_hom_complete p I f
  exact ⟨A, hm, target, hA, rows⟩

/-- Recover the measured isomorphism from a valid scheme and its realized bijection. -/
theorem RelativeWeightScheme.realize_isomorphic (p : SortedAssignment Z W) {k : ℕ}
    (A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k) (hv : A.valid p)
    {U V : MuRVObject M₀ ((M₀).termGenerated (namedTuple S p)) k}
    (I : RVRegularityInputs ((M₀).termGenerated (namedTuple S p)))
    (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ ((M₀).termGenerated (namedTuple S p)).carrier
      (rvGraph (X := Z) fun x => (e x).val))
    (hs : A.sourceArity = U.arity) (hc : A.correspondence p = U.data.correspondence V.data e)
    (rows : ∀ x : U.carrier, ∃ d, appendRVAssignment p d ∈ A.graph ∧
      x.val = d ∘ A.source ∘ Fin.cast hs.symm ∧ U.label x = d ∘ A.leftLabel ∧
      V.label (e x) = d ∘ A.rightLabel ∧ U.form x = d A.leftForm ∧ V.form (e x) = d A.rightForm) :
    U.Isomorphic V := by
  obtain ⟨arity, sourceArity, graph, hG, exceptional, hE, source, ul, vl, uf, vf⟩ := A
  change sourceArity = U.arity at hs
  subst sourceArity
  let A : RelativeWeightScheme (L := L) (O := O) (P := P) S W k :=
    ⟨arity, U.arity, graph, hG, exceptional, hE, source, ul, vl, uf, vf⟩
  let B : Set (Fin U.arity → RV) := {x | appendRVAssignment p x ∈ A.exceptional}
  have hB : isRVSet M₀ ((M₀).termGenerated (namedTuple S p)) B := by
    let ρ : ∀ s, AddRVBlock W U.arity s → SumVariables W (RVVariables (Fin U.arity)) s
      | .vf => Sum.inl
      | .rv => id
    have hd := definable_scheme_at_fiber p _ (A.exceptional_definable.pullback_relabel ρ)
    unfold isRVSet
    convert hd using 1
    ext x
    change appendRVAssignment p (x .rv) ∈ A.exceptional ↔
      (fun s => appendAssignments p x s ∘ ρ s) ∈ A.exceptional
    have eq : (fun s => appendAssignments p x s ∘ ρ s) = appendRVAssignment p (x .rv) := by
      funext s i
      cases s <;> rfl
    rw [eq]
  refine nonempty_hom_of_determinantWeight I e he hB hv.1 ?_ ?_
  · intro x hx
    obtain ⟨d, hd, hs', hu, hv', hω, hσ⟩ := rows x
    change x.val = d ∘ A.source at hs'
    have hmem : appendRVAssignment p (d ∘ A.source) ∉ A.exceptional := fun hm => hx (hs'.symm ▸ hm)
    obtain ⟨j, hj, hjw⟩ := (hv.2 d hd).2 hmem
    unfold determinantWeightAt
    refine ⟨j, ?_, ?_⟩
    · rw [hu, hv', ← hc]
      exact hj
    · rw [hu, hv', hω, hσ]
      exact hjw
  · intro x
    obtain ⟨d, hd, _, hu, hv', hω, hσ⟩ := rows x
    rw [hu, hv', hω, hσ]
    exact (hv.2 d hd).1

end

/-! ### Gluing measured isomorphisms over a retained block of RV labels -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set Topology
open scoped IntegrationTCVF.Section3

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "RV" => RV0 O

/-- A definable equivalence has a normalized Jacobian and a continuous local branch off a small
definable subset. -/
theorem exists_small_rvJacobian (I : RVAlgebraInputs S)
    {k : ℕ} {U V : RVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (e x).val)) :
    ∃ N : Set (Fin U.arity → RV), isRVSet M₀ S N ∧ RVDimLT O N k ∧
      ∀ x : U.carrier, x.val ∉ N →
        ∃ (f : (Fin k → RV) → Fin k → RV) (J : Residue O),
          IsLocalFunctionAt O (rvCorrespondence U V e) (U.label x) (V.label (e x)) f ∧
          ContinuousAt f (U.label x) ∧
          HasNormalizedJacobian O (rvCorrespondence U V e) (U.label x) (V.label (e x)) J := by
  obtain ⟨N, hN, hNk, hJ⟩ := exists_small_normalizedJacobianChain I I.interpret e
    (Equiv.refl V.carrier) he (definable_identity_label M₀ S V.definable)
  obtain ⟨B, hB, hBk, hloc⟩ := rvCorrespondence_isLocalBijectionAt
    I.laws I.sat I.tsmooth I.section_ I.separate U V e he
  refine ⟨N ∪ B, hN.union hB, rvDimLT_union I.laws hN hB hNk hBk, fun x hx => ?_⟩
  obtain ⟨J, _, hJac⟩ := hJ x (fun hn => hx (Or.inl hn))
  obtain ⟨A, D, f, _, hAo, hDo, hxA, hxD, hmap, _, _, hfc, _, hgraph⟩ :=
    hloc x (fun hb => hx (Or.inr hb))
  exact ⟨f, J, ⟨A, D, hAo, hDo, hxA, hxD, hmap, hgraph⟩,
    hfc.continuousAt (hAo.mem_nhds hxA), (hJac J).1.mpr rfl⟩

/-- Establish the fiber Jacobian identities using the continuous local branches of the
full correspondence. -/
theorem exists_glued_rvHom_of_local (I : RVAlgebraInputs S)
    {h k : ℕ} {U V : MuRVObject M₀ S (h + k)} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (e x).val))
    (t : U.carrier → Fin h → RV) (u v : U.carrier → Fin k → RV)
    (hu : ∀ x, U.label x = combine (t x) (u x))
    (hv : ∀ x, V.label (e x) = combine (t x) (v x))
    (C : (Fin h → RV) → Set ((Fin k → RV) × (Fin k → RV)))
    (hC : ∀ x, (u x, v x) ∈ C (t x))
    (B : Set (Fin U.arity → RV)) (hB : isRVSet M₀ S B)
    (hsmall : ∀ a : Fin h → RV, interior
      {b | ∃ x : U.carrier, x.val ∈ B ∧ U.label x = combine a b} = ∅)
    (hgen : ∀ x : U.carrier, x.val ∉ B →
      ∀ f : (Fin (h + k) → RV) → Fin (h + k) → RV,
      IsLocalFunctionAt O (rvCorrespondence U.toRVObject V.toRVObject e)
        (U.label x) (V.label (e x)) f → ContinuousAt f (U.label x) → ∃ J : Residue O,
      HasNormalizedJacobian O (C (t x)) (u x) (v x) J ∧
      U.form x = V.form (e x) * rvJacobian O (u x) (v x) J)
    (habs : ∀ x, unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (u x) (v x)) :
    ∃ F : U.Hom V, F.toEquiv = e := by
  let W := restrictRVObject U.toRVObject (U.carrier ∩ B) (U.definable.inter hB) inter_subset_left
  let Z := range W.label
  have hZ : isRVSet M₀ S Z := definable_range_of_rvGraph W.label W.graph
  have hZi : interior Z = ∅ := by
    apply interior_eq_empty_of_retained_slices
    intro a
    convert hsmall a using 2
    ext b
    change (∃ x : W.carrier, W.label x = combine a b) ↔
      ∃ x : U.carrier, x.val ∈ B ∧ U.label x = combine a b
    exact ⟨fun ⟨x, hx⟩ => ⟨⟨x.val, x.property.1⟩, x.property.2, hx⟩,
      fun ⟨x, hxB, hx⟩ => ⟨⟨x.val, x.property, hxB⟩, hx⟩⟩
  let Y := {x | ∃ hx : x ∈ U.carrier, U.label ⟨x, hx⟩ ∈ Z}
  have hY : isRVSet M₀ S Y := isRVSet_label_preimage U.toRVObject hZ
  have hYk : RVDimLT O Y (h + k) :=
    rvDimLT_label_preimage_small I.laws I.sat U.toRVObject hZ (rvDimLT_of_interior_eq_empty hZi)
  obtain ⟨N, hN, hNk, hJ⟩ := exists_small_rvJacobian I (U := U.toRVObject) (V := V.toRVObject) e he
  have htnz (x : U.carrier) (i : Fin h) : t x i ≠ 0 := by
    have hnz := U.nonzero x (Fin.castAdd k i)
    rw [hu, combine_castAdd] at hnz
    exact hnz
  refine ⟨⟨e, he, ⟨Y ∪ N, hY.union hN, rvDimLT_union I.laws hY hN hYk hNk, ?_⟩, ?_⟩, rfl⟩
  · intro x hx
    have hxB : x.val ∉ B := fun hxB =>
      hx (Or.inl ⟨x.property, ⟨⟨x.val, x.property, hxB⟩, rfl⟩⟩)
    obtain ⟨f, J, hf, hfc, hJac⟩ := hJ x (fun hxN => hx (Or.inr hxN))
    obtain ⟨J', hJac', hform⟩ := hgen x hxB f hf hfc
    let D := rvCorrespondence U.toRVObject V.toRVObject e
    have hmem : (combine (t x) (u x), combine (t x) (v x)) ∈ D := by
      rw [← hu x, ← hv x]
      exact ⟨x, rfl⟩
    have hkeep : ∀ xy ∈ D, xy.2 ∘ finSumFinEquiv ∘ Sum.inl =
        xy.1 ∘ finSumFinEquiv ∘ Sum.inl := by
      rintro _ ⟨y, rfl⟩
      change V.label (e y) ∘ finSumFinEquiv ∘ Sum.inl = U.label y ∘ finSumFinEquiv ∘ Sum.inl
      rw [hu y, hv y, combine_comp_inl, combine_comp_inl]
    have hslice : ∀ a b, (combine (t x) a, combine (t x) b) ∈ D → (a, b) ∈ C (t x) := by
      rintro a b ⟨y, hy⟩
      have hleft : combine (t y) (u y) = combine (t x) a := (hu y).symm.trans (congrArg Prod.fst hy)
      have hright : combine (t y) (v y) = combine (t x) b := (hv y).symm.trans (congrArg Prod.snd hy)
      have ht : t y = t x := by
        simpa only [combine_comp_inl] using congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inl) hleft
      have h₁ : u y = a := by
        simpa only [combine_comp_inr] using congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inr) hleft
      have h₂ : v y = b := by
        simpa only [combine_comp_inr] using congrArg (fun z => z ∘ finSumFinEquiv ∘ Sum.inr) hright
      rw [← ht, ← h₁, ← h₂]
      exact hC y
    have hunz (i : Fin k) : u x i ≠ 0 := by
      rw [← combine_natAdd (t x) (u x) i, ← hu x]
      exact U.nonzero x (Fin.natAdd h i)
    have eq : J = J' := normalizedJacobian_eq_of_retained_labels (htnz x) hunz hmem hkeep hslice
      (by rwa [← hu x, ← hv x]) (by rwa [← hu x]) (by rwa [← hu x, ← hv x]) hJac'
    refine ⟨J, hJac, ?_⟩
    change U.form x = V.form (e x) * rvJacobian O (U.label x) (V.label (e x)) J
    rw [hu x, hv x, rvJacobian_combine_retained (htnz x), eq]
    exact hform
  · intro x
    change unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (U.label x) (V.label (e x))
    rw [hu x, hv x, absGammaJacobian_combine_retained (htnz x)]
    exact habs x

/-- A definable equivalence fixing the retained labels is a measured morphism when the fiber
Jacobians preserve the forms away from a definable exceptional set with small label slices. -/
theorem exists_glued_rvHom (I : RVAlgebraInputs S)
    {h k : ℕ} {U V : MuRVObject M₀ S (h + k)} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (e x).val))
    (t : U.carrier → Fin h → RV) (u v : U.carrier → Fin k → RV)
    (hu : ∀ x, U.label x = combine (t x) (u x))
    (hv : ∀ x, V.label (e x) = combine (t x) (v x))
    (C : (Fin h → RV) → Set ((Fin k → RV) × (Fin k → RV)))
    (hC : ∀ x, (u x, v x) ∈ C (t x))
    (B : Set (Fin U.arity → RV)) (hB : isRVSet M₀ S B)
    (hsmall : ∀ a : Fin h → RV, interior
      {b | ∃ x : U.carrier, x.val ∈ B ∧ U.label x = combine a b} = ∅)
    (hgen : ∀ x : U.carrier, x.val ∉ B → ∃ J : Residue O,
      HasNormalizedJacobian O (C (t x)) (u x) (v x) J ∧
      U.form x = V.form (e x) * rvJacobian O (u x) (v x) J)
    (habs : ∀ x, unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (u x) (v x)) :
    ∃ F : U.Hom V, F.toEquiv = e :=
  exists_glued_rvHom_of_local I e he t u v hu hv C hC B hB hsmall (fun x hx _ _ _ => hgen x hx) habs

/-- The first-order determinant tests give a measured morphism when each fiber
correspondence is the full slice of the glued correspondence. -/
theorem exists_glued_rvHom_of_volume_tests (I : RVAlgebraInputs S)
    {h k : ℕ} {U V : MuRVObject M₀ S (h + k)} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (e x).val))
    (t : U.carrier → Fin h → RV) (u v : U.carrier → Fin k → RV)
    (hu : ∀ x, U.label x = combine (t x) (u x))
    (hv : ∀ x, V.label (e x) = combine (t x) (v x))
    (C : (Fin h → RV) → Set ((Fin k → RV) × (Fin k → RV)))
    (hC : ∀ a b c, (b, c) ∈ C a ↔
      (combine a b, combine a c) ∈ rvCorrespondence U.toRVObject V.toRVObject e)
    (B : Set (Fin U.arity → RV)) (hB : isRVSet M₀ S B)
    (hsmall : ∀ a : Fin h → RV, interior
      {b | ∃ x : U.carrier, x.val ∈ B ∧ U.label x = combine a b} = ∅)
    (hgen : ∀ x : U.carrier, x.val ∉ B → ∃ p : RV, NormalizedRVDet (C (t x)) (u x) (v x) p ∧
      U.form x = V.form (e x) * (((∏ i, v x i) / ∏ i, u x i) * p))
    (habs : ∀ x, unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (u x) (v x)) :
    ∃ F : U.Hom V, F.toEquiv = e := by
  let D := rvCorrespondence U.toRVObject V.toRVObject e
  have hmem (x : U.carrier) : (u x, v x) ∈ C (t x) := by
    apply (hC _ _ _).mpr
    rw [← hu x, ← hv x]
    exact ⟨x, rfl⟩
  have hkeep : ∀ xy ∈ D,
      xy.2 ∘ finSumFinEquiv ∘ Sum.inl = xy.1 ∘ finSumFinEquiv ∘ Sum.inl := by
    rintro _ ⟨x, rfl⟩
    change V.label (e x) ∘ finSumFinEquiv ∘ Sum.inl = U.label x ∘ finSumFinEquiv ∘ Sum.inl
    rw [hu x, hv x, combine_comp_inl, combine_comp_inl]
  refine exists_glued_rvHom_of_local I e he t u v hu hv C hmem B hB hsmall ?_ habs
  intro x hx f hf hfc
  have hs : C (t x) = {z | (combine (t x) z.1, combine (t x) z.2) ∈ D} :=
    Set.ext fun z => hC _ z.1 z.2
  have hloc := localFunctionAt_retained_slice hkeep
    (show IsLocalFunctionAt O D (combine (t x) (u x)) (combine (t x) (v x)) f from by
      rwa [← hu x, ← hv x])
    (show ContinuousAt f (combine (t x) (u x)) from by rwa [← hu x])
  have hunz (i : Fin k) : u x i ≠ 0 := by
    rw [← combine_natAdd (t x) (u x) i, ← hu x]
    exact U.nonzero x (Fin.natAdd h i)
  have hvnz (i : Fin k) : v x i ≠ 0 := by
    rw [← combine_natAdd (t x) (v x) i, ← hv x]
    exact V.nonzero (e x) (Fin.natAdd h i)
  exact (normalizedVolumeIdentity_iff hunz hvnz (hmem x) (hs.symm ▸ hloc.1) hloc.2 _ _).mp (hgen x hx)

private theorem addCon_fin_sum {A : Type*} [AddCommMonoid A] (c : AddCon A) {n : ℕ}
    (a b : Fin n → A) (h : ∀ i, c (a i) (b i)) : c (∑ i, a i) (∑ i, b i) := by
  induction n with
  | zero =>
    simpa only [Fin.sum_univ_zero] using c.refl 0
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact c.add (h 0) (ih _ _ fun i => h i.succ)

/-- Piecewise blowup comparisons imply a comparison across a finite definable partition. -/
theorem isp_of_partition (I : RVAlgebraInputs S) {n k : ℕ} {U V : MuRVObject M₀ S k}
    (A : Fin n → Set (Fin U.arity → RV)) (B : Fin n → Set (Fin V.arity → RV))
    (hA : ∀ i, isRVSet M₀ S (A i)) (hB : ∀ i, isRVSet M₀ S (B i))
    (hdA : Pairwise fun i j => Disjoint (A i) (A j))
    (hdB : Pairwise fun i j => Disjoint (B i) (B j))
    (hU : ⋃ i, A i = U.carrier) (hV : ⋃ i, B i = V.carrier)
    (h : ∀ i, Isp (U.restrict (A i) (hA i) (hU ▸ subset_iUnion A i))
      (V.restrict (B i) (hB i) (hV ▸ subset_iUnion B i))) :
    Isp U V := by
  obtain ⟨c, hc⟩ := lemma_5_9 I k
  have hRel : c ((muRV M₀ S).lpcls U) ((muRV M₀ S).lpcls V) := by
    rw [lpcls_rv_partition I U A hA hdA hU, lpcls_rv_partition I V B hB hdB hV]
    exact addCon_fin_sum c _ _ fun i => (hc _ _).mpr ⟨_, _, rfl, rfl, h i⟩
  obtain ⟨U', V', hU', hV', h'⟩ := (hc _ _).mp hRel
  exact corollary_5_7 I hU' hV' h'

/-- The finite partition comparison also holds for annular blowups. -/
theorem ispDb_of_partition (I : RVAlgebraInputs S) {n k : ℕ} {U V : (muRVdb M₀ S).Obj k}
    (A : Fin n → Set (Fin U.1.arity → RV)) (B : Fin n → Set (Fin V.1.arity → RV))
    (hA : ∀ i, isRVSet M₀ S (A i)) (hB : ∀ i, isRVSet M₀ S (B i))
    (hdA : Pairwise fun i j => Disjoint (A i) (A j))
    (hdB : Pairwise fun i j => Disjoint (B i) (B j))
    (hU : ⋃ i, A i = U.1.carrier) (hV : ⋃ i, B i = V.1.carrier)
    (h : ∀ i, IspDb
      ⟨U.1.restrict (A i) (hA i) (hU ▸ subset_iUnion A i),
        MuRVObject.restrict_isDoublyBounded U.2 (A i) (hA i) (hU ▸ subset_iUnion A i)⟩
      ⟨V.1.restrict (B i) (hB i) (hV ▸ subset_iUnion B i),
        MuRVObject.restrict_isDoublyBounded V.2 (B i) (hB i) (hV ▸ subset_iUnion B i)⟩) :
    IspDb U V := by
  obtain ⟨c, hc⟩ := lemma_5_9_db I k
  have hRel : c ((muRVdb M₀ S).lpcls U) ((muRVdb M₀ S).lpcls V) := by
    rw [lpcls_rvdb_partition I U A hA hdA hU, lpcls_rvdb_partition I V B hB hdB hV]
    exact addCon_fin_sum c _ _ fun i => (hc _ _).mpr ⟨_, _, rfl, rfl, h i⟩
  obtain ⟨U', V', hU', hV', h'⟩ := (hc _ _).mp hRel
  exact corollary_5_7_db I hU' hV' h'

end

end IntegrationTCVF.Section5
