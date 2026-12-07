module

public import TCVFSection4.DiamondHomCovariance
public import TCVFSection2.ValuativeDerivative
import Mathlib.LinearAlgebra.Pi
import all TCVFSection4.DiamondHomCovariance

/-!
# Remark 4.25 · Composition of valuatively differentiable morphisms

The derivative of Definition 2.39 satisfies the chain rule, depends only on the map on
a ball about the point, and implies continuity for a nontrivial valuation. For proper
covariant essential bijections the first map fixes the intermediate RV tuple on such a
ball, so the derivative of the composite is computed by composing two field fiber maps.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pts[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

section Derivative

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem tupleValue_lt_iff
    {b : n → K} {δ : O.ValueGroup} (hδ : δ ≠ 0) :
    tupleValue O b < δ ↔ ∀ i, O.valuation (b i) < δ := by
  simpa [tupleValue] using
    (Finset.sup_lt_iff (s := Finset.univ) (f := fun i => O.valuation (b i))
      (zero_lt_iff.mpr hδ))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem exists_linear_bound
    (l : (n → K) →ₗ[K] (m → K)) :
    ∃ C : O.ValueGroup, 1 ≤ C ∧ ∀ b, tupleValue O (l b) ≤ C * tupleValue O b := by
  classical
  let C := max 1 (Finset.univ.sup fun i => tupleValue O (l (Pi.single i 1)))
  refine ⟨C, le_max_left _ _, fun b => tupleValue_le_iff.mpr fun j => ?_⟩
  have hb : b = ∑ i, b i • Pi.single i (1 : K) := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
      (LinearMap.sum_single_apply (fun _ => K) b).symm
  conv_lhs => rw [hb, map_sum, Finset.sum_apply]
  apply O.valuation.map_sum_le
  intro i _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm C]
  exact mul_le_mul' (valuation_le_tupleValue b i) <|
    (valuation_le_tupleValue (l (Pi.single i 1)) j).trans <|
      (Finset.le_sup (f := fun i => tupleValue O (l (Pi.single i 1)))
        (Finset.mem_univ i)).trans (le_max_right _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem tupleValue_add_le (x y : m → K) :
    tupleValue O (x + y) ≤ max (tupleValue O x) (tupleValue O y) :=
  tupleValue_le_iff.mpr fun i => (O.valuation.map_add (x i) (y i)).trans
    (max_le_max (valuation_le_tupleValue x i) (valuation_le_tupleValue y i))

omit [IsStrictOrderedRing K] hO in
/-- **Definition 2.39** and **Remark 4.25**. The valuative derivative of a composite
is the composition of the valuative derivatives at the corresponding points. -/
theorem HasValDerivAt.comp
    {f : (n → K) → (m → K)} {g : (m → K) → (p → K)}
    {l : (n → K) →ₗ[K] (m → K)} {l' : (m → K) →ₗ[K] (p → K)} {a : n → K}
    (hf : HasValDerivAt O f l a) (hg : HasValDerivAt O g l' (f a)) :
    HasValDerivAt O (g ∘ f) (l'.comp l) a := by
  obtain ⟨C, hC, hl⟩ := exists_linear_bound (O := O) l
  obtain ⟨D, hD, hl'⟩ := exists_linear_bound (O := O) l'
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  intro ε hε
  let η := min 1 (ε / D)
  have hη : 0 < η := lt_min zero_lt_one (div_pos (zero_lt_iff.mpr hε) hD0)
  obtain ⟨δf, hδf, hf'⟩ := hf η hη.ne'
  obtain ⟨δg, hδg, hg'⟩ := hg (ε / C) (div_ne_zero hε hC0.ne')
  refine ⟨min δf (δg / C),
    (lt_min (zero_lt_iff.mpr hδf) (div_pos (zero_lt_iff.mpr hδg) hC0)).ne', ?_⟩
  intro b hb hbδ
  let d := f (a + b) - f a
  have hrem := hf' b hb (hbδ.trans_le (min_le_left _ _))
  change tupleValue O (d - l b) < η * tupleValue O b at hrem
  have hd : tupleValue O d ≤ C * tupleValue O b := by
    calc
      tupleValue O d ≤ max (tupleValue O (d - l b)) (tupleValue O (l b)) := by
        simpa only [sub_add_cancel] using tupleValue_add_le (d - l b) (l b)
      _ ≤ C * tupleValue O b :=
        max_le (hrem.le.trans (mul_le_mul_left ((min_le_left _ _).trans hC) _)) (hl b)
  have hdδ : tupleValue O d < δg := hd.trans_lt <| by
    rw [mul_comm C]
    exact (lt_div_iff₀ hC0).mp (hbδ.trans_le (min_le_right _ _))
  have hgrem : tupleValue O (g (f a + d) - g (f a) - l' d) < ε * tupleValue O b := by
    by_cases hd0 : d = 0
    · rw [hd0, add_zero, sub_self, map_zero, sub_zero, tupleValue_eq_zero_iff.mpr rfl]
      exact mul_pos (zero_lt_iff.mpr hε) (zero_lt_iff.mpr (mt tupleValue_eq_zero_iff.mp hb))
    calc
      _ < (ε / C) * tupleValue O d := hg' d hd0 hdδ
      _ ≤ (ε / C) * (C * tupleValue O b) := mul_le_mul_right hd _
      _ = ε * tupleValue O b := by rw [← mul_assoc, div_mul_cancel₀ _ hC0.ne']
  have hlrem : tupleValue O (l' (d - l b)) < ε * tupleValue O b := by
    calc
      _ ≤ D * tupleValue O (d - l b) := hl' _
      _ < D * (η * tupleValue O b) := mul_lt_mul_of_pos_left hrem hD0
      _ ≤ ε * tupleValue O b := by
        rw [← mul_assoc, mul_comm D η]
        exact mul_le_mul_left ((le_div_iff₀ hD0).mp (min_le_right _ _)) _
  have hsplit : (g ∘ f) (a + b) - (g ∘ f) a - (l'.comp l) b =
      (g (f a + d) - g (f a) - l' d) + l' (d - l b) := by
    have hfd : f a + d = f (a + b) := add_sub_cancel _ _
    rw [hfd, l'.map_sub d (l b)]
    simp only [Function.comp_apply, LinearMap.comp_apply]
    abel
  rw [hsplit]
  exact (tupleValue_add_le _ _).trans_lt (max_lt hgrem hlrem)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **Definition 2.39** and **Remark 4.25**. Agreement on a ball of nonzero radius about the
point gives the same valuative derivatives there. -/
theorem HasValDerivAt.congr_ball
    {f f' : (n → K) → (m → K)} {l : (n → K) →ₗ[K] (m → K)} {a : n → K}
    {δ : O.ValueGroup} (hδ : δ ≠ 0) (heq : EqOn f f' {x | tupleValue O (x - a) < δ}) :
    HasValDerivAt O f l a ↔ HasValDerivAt O f' l a := by
  have transfer {g g' : (n → K) → (m → K)}
      (he : EqOn g g' {x | tupleValue O (x - a) < δ}) (hg : HasValDerivAt O g l a) :
      HasValDerivAt O g' l a := by
    have ha : g a = g' a := he (by
      change tupleValue O (a - a) < δ
      rw [sub_self, tupleValue_eq_zero_iff.mpr rfl]
      exact zero_lt_iff.mpr hδ)
    intro ε hε
    obtain ⟨r, hr, h⟩ := hg ε hε
    refine ⟨min r δ, (lt_min (zero_lt_iff.mpr hr) (zero_lt_iff.mpr hδ)).ne', ?_⟩
    intro b hb hbr
    have hab : g (a + b) = g' (a + b) := he (by
      change tupleValue O (a + b - a) < δ
      rw [add_sub_cancel_left]
      exact hbr.trans_le (min_le_right _ _))
    rw [← ha, ← hab]
    exact h b hb (hbr.trans_le (min_le_left _ _))
  exact ⟨transfer heq, transfer heq.symm⟩

/-- **Definition 2.39** and **Remark 4.25**. A valuative derivative gives continuity
at the point in the product order topology when the valuation is nontrivial. -/
theorem HasValDerivAt.continuousAt
    [TopologicalSpace K] [OrderTopology K]
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {f : (n → K) → (m → K)} {l : (n → K) →ₗ[K] (m → K)} {a : n → K}
    (hf : HasValDerivAt O f l a) : ContinuousAt f a := by
  obtain ⟨C, hC, hl⟩ := exists_linear_bound (O := O) l
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨δ, hδ, hf'⟩ := hf 1 one_ne_zero
  apply tendsto_pi_nhds.mpr
  intro j
  apply ((nhds_hasBasis_openDisc hO.out hc0 hc (f a j)).tendsto_right_iff).mpr
  intro ε hε
  let r := min δ (ε / C)
  have hr : r ≠ 0 := (lt_min (zero_lt_iff.mpr hδ)
    (div_pos (zero_lt_iff.mpr hε) hC0)).ne'
  have hball : ∀ᶠ x in 𝓝 a, ∀ i, O.valuation (x i - a i) < r := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.preimage_mem_nhds
      ((nhds_hasBasis_openDisc hO.out hc0 hc (a i)).mem_of_mem hr)
  filter_upwards [hball] with x hx
  by_cases hxa : x = a
  · simpa [hxa] using zero_lt_iff.mpr hε
  let b := x - a
  have hb : a + b = x := add_sub_cancel _ _
  have hbr : tupleValue O b < r := (tupleValue_lt_iff hr).mpr hx
  have hrem := hf' b (sub_ne_zero.mpr hxa) (hbr.trans_le (min_le_left _ _))
  rw [hb, one_mul] at hrem
  have hinc : tupleValue O (f x - f a) ≤ C * tupleValue O b := by
    calc
      _ ≤ max (tupleValue O (f x - f a - l b)) (tupleValue O (l b)) := by
        simpa only [sub_add_cancel] using tupleValue_add_le (f x - f a - l b) (l b)
      _ ≤ _ := max_le (hrem.le.trans (le_mul_of_one_le_left' hC)) (hl b)
  refine (valuation_le_tupleValue (f x - f a) j).trans_lt (hinc.trans_lt ?_)
  rw [mul_comm C]
  exact (lt_div_iff₀ hC0).mp (hbr.trans_le (min_le_right _ _))

end Derivative

attribute [local instance] Preorder.topology

/-- **Remark 4.25**. Valuatively differentiable proper covariant essential bijections
have equal middle essential sets. Their composite retains the outer essential sets, is
proper covariant, and has a valuative derivative at each point of each field fiber domain. -/
theorem EssentialBijection.comp_valuativelyDifferentiable_properCovariant
    {S : SortedSubstructure M₀} (I : CovarianceInputs (L := L) O P F) (Idim : VFDimensionInputs S)
    {k r r' r'' : ℕ} {A : Set Pts[k, r]} {B : Set Pts[k, r']} {C : Set Pts[k, r'']}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C)
    (f : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k A B)
    (g : IntegrationTCVF.Section3.EssentialBijection (M := M₀) (S := S) k B C)
    (hf : IsProperCovariant (L := L) O P (fromSorted f.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt f))
    (hg : IsProperCovariant (L := L) O P (fromSorted g.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt g))
    (hfd : ∀ s t, ∀ a ∈ fiberDom (fromSorted f.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt f) s t,
        ∃ l, HasValDerivAt O
          (fiberMap (IntegrationTCVF.Section4.EssentialBijection.mapExt f) s) l a)
    (hgd : ∀ t u, ∀ b ∈ fiberDom (fromSorted g.domain)
      (IntegrationTCVF.Section4.EssentialBijection.mapExt g) t u,
        ∃ l, HasValDerivAt O
          (fiberMap (IntegrationTCVF.Section4.EssentialBijection.mapExt g) t) l b) :
    let e := f.comp Idim hA hB hC g
    let m := IntegrationTCVF.Section4.EssentialBijection.mapExt e
    f.range = g.domain ∧ e.domain = f.domain ∧ e.range = g.range ∧
      (∀ s u, ∀ a ∈ fiberDom (fromSorted e.domain) m s u,
        ∃ l, HasValDerivAt O (fiberMap m s) l a) ∧
      IsProperCovariant (L := L) O P (fromSorted e.domain) m := by
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨hmid, hd, hr, _, hcov⟩ :=
    IntegrationTCVF.Section4.EssentialBijection.comp_continuous_properCovariant
      I Idim hA hB hC f g hf hg
      (fun s t a ha => by
        obtain ⟨l, hl⟩ := hfd s t a ha
        exact (IntegrationTCVF.Section4.HasValDerivAt.continuousAt hc0 hc
          hl).continuousWithinAt)
      (fun t u b hb => by
        obtain ⟨l, hl⟩ := hgd t u b hb
        exact (IntegrationTCVF.Section4.HasValDerivAt.continuousAt hc0 hc
          hl).continuousWithinAt)
  dsimp only
  refine ⟨hmid, hd, hr, ?_, hcov⟩
  let f' := IntegrationTCVF.Section4.EssentialBijection.mapExt f
  let g' := IntegrationTCVF.Section4.EssentialBijection.mapExt g
  let e := f.comp Idim hA hB hC g
  let m := IntegrationTCVF.Section4.EssentialBijection.mapExt e
  intro s u a (ha : a ∈ fiberDom (fromSorted e.domain) m s u)
  let t := (f' (a, s)).2
  have haf : a ∈ fiberDom (fromSorted f.domain) f' s t := ⟨hd ▸ ha.1, rfl⟩
  have hbg : (fiberMap f' s a, t) ∈ fromSorted g.domain := by
    rw [← hmid]
    exact (IntegrationTCVF.Section4.measured_mapExt_bijOn f).mapsTo haf.1
  obtain ⟨l, hl⟩ := hfd s t a haf
  obtain ⟨l', hl'⟩ := hgd t (g' (fiberMap f' s a, t)).2 (fiberMap f' s a) ⟨hbg, rfl⟩
  obtain ⟨δ, hδ, hrad⟩ := IntegrationTCVF.Section4.IsProperCovariant.exists_uniform I hf
  obtain ⟨_, _, _, hinv, _⟩ := hrad s t ⟨a, haf⟩
  refine ⟨l'.comp l, (IntegrationTCVF.Section4.HasValDerivAt.congr_ball hδ ?_).mp
    (IntegrationTCVF.Section4.HasValDerivAt.comp hl hl')⟩
  intro b hb
  have hb' : b ∈ fiberDom (fromSorted f.domain) f' s t :=
    (IntegrationTCVF.Section4.isInvariant_const_iff hδ).mp hinv a haf
      ((tupleValue_lt_iff hδ).mp hb)
  change (g' ((f' (b, s)).1, t)).1 = (m (b, s)).1
  rw [← hb'.2]
  exact congrArg Prod.fst
    (IntegrationTCVF.Section4.measured_comp_mapExt Idim hA hB hC f g (hd.symm ▸ hb'.1))

end IntegrationTCVF.Section4
