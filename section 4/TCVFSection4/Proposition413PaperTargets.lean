module

public import TCVFSection4.Proposition413Core

import all TCVFSection4.Proposition413Core

/-!
# Center labels for Proposition 4.13

The center data and auxiliary targets may read RV tags, including the tags from the
preparation in Remark 4.9.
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

attribute [local instance] Preorder.topology

section

variable {n r M : ℕ}

local notation "Pt[" r "]" => ((Fin (n + 1) → K) × (Fin r → RV0 O))

/-- **Proposition 4.13.** One base radius controls the variation of the centers on each fiber. -/
theorem exists_paper_frozen_center_radius (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {H : Set Pt[r]}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hHi : IsProperInvariant O H) {ρ : K} (hρ : ρ ∈ S.carrier .vf) (hρ0 : ρ ≠ 0)
    (hInv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber H t))
    {c : Fin M → Pt[r] → K}
    (hc : ∀ j, MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Unit) (R := Fin r) (fun v t => v (Sum.inr ()) = c j (v ∘ Sum.inl, t)))
    (hCont : ∀ j t, ContinuousOn (fun a => c j (a, t)) (vfFiber H t)) :
    ∃ ρ₁ ∈ S.carrier .vf, ρ₁ ≠ 0 ∧ O.valuation ρ₁ ≤ O.valuation ρ ∧
      ∀ y ∈ H, ∀ b : Fin (n + 1) → K, (b, y.2) ∈ H →
        (∀ i, O.valuation (b i - y.1 i) < O.valuation ρ₁) →
        ∀ j, SameClass O (O.valuation ρ) (c j y) (c j (b, y.2)) := by
  have hF := I.section2.terms
  classical
  let : OrderTopology K := ⟨rfl⟩
  have hρv : O.valuation ρ ≠ 0 := (Valuation.ne_zero_iff _).2 hρ0
  refine exists_base_point_ne_zero pts hF ?_ ?_
  · let Q : Set K := {ρ}
    have hQ : Q ⊆ S.carrier .vf := singleton_subset_iff.mpr hρ
    let rt {m : ℕ} : (convexLanguage L).Term (Q ⊕ Fin m) := .var (.inl ⟨ρ, rfl⟩)
    have hle : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty)
        (fun v _ => O.valuation (v 0) ≤ O.valuation ρ) :=
      (mixedPredS_val_le hF hQ (.var (.inr 0)) rt ![0]).congr fun _ _ => by simp [rt]
    let X := Fin 1 ⊕ Fin (n + 1)
    let Y := X ⊕ Fin (n + 1)
    have hcls (j : Fin M) : MixedPred (O := O) (J := L) (P := P) S (I := Y) (R := Fin r)
        (fun v t => SameClass O (O.valuation ρ)
          (c j (v ∘ Sum.inl ∘ Sum.inr, t)) (c j (v ∘ Sum.inr, t))) := by
      have hval : MixedPred (O := O) (J := L) (P := P) S (I := Y ⊕ Fin 2) (R := Fin r)
          (fun v _ => O.valuation (v (.inr 0) - v (.inr 1)) < O.valuation ρ) :=
        (mixedPredS_val_le hF hQ rt
          (cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))) ![.inr 0, .inr 1]).not.congr
          fun _ _ => by simp [rt, realize_cSub (O := O) hF.toInterpretsFieldTerms]
      have h := ((hc j).comap
        (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inr) (fun _ => Sum.inr 0)) id).and
        (((hc j).comap (Sum.elim (Sum.inl ∘ Sum.inr) (fun _ => Sum.inr 1)) id).and hval)
      refine h.exists_vf.congr fun v t => ?_
      rw [sameClass_iff hρv]
      constructor
      · rintro ⟨z, hz₀, hz₁, hv⟩
        exact hz₀ ▸ hz₁ ▸ hv
      · intro hv
        exact ⟨![c j (v ∘ Sum.inl ∘ Sum.inr, t), c j (v ∘ Sum.inr, t)], rfl, rfl, hv⟩
    have hclose : MixedPred (O := O) (J := L) (P := P) S (I := Y) (R := Fin r)
        (fun v _ => ∀ i, O.valuation (v (.inr i) - v (.inl (.inr i))) <
          O.valuation (v (.inl (.inl 0)))) :=
      MixedPred.iInter fun i => mixedPredS_val_sub_lt_val hF (I := Y)
        (Sum.inr i) (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl 0))
    have hpair := ((hH.comap (Sum.inr : Fin (n + 1) → Y) id).imp
      (hclose.imp (MixedPred.iInter hcls))).forall_vf
    exact hle.and (mixedPred_forall_mem hH hpair)
  · obtain ⟨s, hs0, hs⟩ := I.section2.nontrivial
    have hcov (j : Fin M) := IntegrationTCVF.Section4.exists_covariance_radius_of_continuousOn I
      (IntegrationTCVF.Section4.MixedPred.toTop hH)
      (fun t => (hInv t).isClosed hO.out hs0 hs hρv)
      (fun t => (hInv t).isOpen hO.out hs0 hs hρv) hHi.bounded hHi.doublyBounded
      (g := c j) (IntegrationTCVF.Section4.MixedPred.toTop (hc j)) (hCont j) hρv
    choose γ hγ hb using hcov
    let B : Finset O.ValueGroup := insert (O.valuation ρ) (Finset.univ.image γ)
    have hB : B.Nonempty := Finset.insert_nonempty _ _
    obtain ⟨α, hα⟩ := O.valuation_surjective (B.min' hB)
    have hαv : O.valuation α ≠ 0 := by
      have hm := B.min'_mem hB
      rw [← hα] at hm
      exact (show O.valuation α ∈ B → O.valuation α ≠ 0 from by
        intro h
        rcases Finset.mem_insert.mp h with he | he
        · exact he ▸ hρv
        · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp he
          exact hj ▸ hγ j) hm
    refine ⟨α, (Valuation.ne_zero_iff _).mp hαv, hα.le.trans (B.min'_le _ (by simp [B])),
      fun y hy b _ hb' j => ?_⟩
    exact (hb j y.2 y.1 hy b (mem_openPolydisc.mpr fun i =>
      (hb' i).trans_le (hα.le.trans (B.min'_le _ (by simp [B]))))).2

variable (O)

set_option linter.unusedVariables false in
/-- **Proposition 4.13.** A fiber of the truncated label of a center or a difference
of centers. -/
@[expose]
def paperFrozenLabelTarget {S : SortedSubstructure M₀} (ρ : K) (H : Set Pt[r])
    (c : Fin M → Pt[r] → K) (i : Fin M) (j : Option (Fin M))
    (ℓ : RV0 O × RV0 O) : Set Pt[r] :=
  {y ∈ H | truncRV O ρ (c i y - j.elim 0 (fun j => c j y)) = ℓ}

set_option linter.unusedVariables false in
/-- **Proposition 4.13.** The head-replacement target with prescribed truncated labels. -/
@[expose]
def paperFrozenPatternTarget {S : SortedSubstructure M₀} (kk : Fin (n + 1)) (ρ : K)
    (H : Set Pt[r])
    (c : Fin M → Pt[r] → K) (B : Set Pt[r])
    (ℓ : Fin M → RV0 O × RV0 O) : Set Pt[r] :=
  {y ∈ H | ∃ x, (Function.update y.1 kk x, y.2) ∈ B ∧
    ∀ i, truncRV O ρ (x - c i y) = ℓ i}

set_option linter.unusedVariables false in
/-- **Proposition 4.13.** The parameter arities for the ambient, label, and pattern families. -/
abbrev paperFrozenTargetArity {S : SortedSubstructure M₀} {ι : Type} (p : ι → ℕ) :
    Unit ⊕ ((Fin M × Option (Fin M)) ⊕ ι) → ℕ
  | .inl _ => 0
  | .inr (.inl (_, _)) => 2
  | .inr (.inr l) => p l + M * 2

/-- **Proposition 4.13.** The tail targets have label tuples indexed by finite sums. -/
@[expose]
def paperFrozenTarget {S : SortedSubstructure M₀} {ι : Type} {p : ι → ℕ}
    (kk : Fin (n + 1)) (ρ : K) (H : Set Pt[r])
    (c : Fin M → Pt[r] → K)
    (𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set Pt[r]) :
    ∀ l, (Fin (paperFrozenTargetArity (O := O) (S := S) (M := M) p l) → RV0 O) →
      Set Pt[r]
  | .inl _, _ => H
  | .inr (.inl (i, j)), w => paperFrozenLabelTarget (S := S) O ρ H c i j (w 0, w 1)
  | .inr (.inr l), w =>
    paperFrozenPatternTarget (S := S) O kk ρ H c (𝒜 l (w ∘ finSumFinEquiv ∘ Sum.inl))
      (fun i => (w (finSumFinEquiv (.inr (finProdFinEquiv (i, 0)))),
        w (finSumFinEquiv (.inr (finProdFinEquiv (i, 1))))))

variable {O}

/-- **Proposition 4.13.** The target images give pullbacks for the ambient set,
labels, and patterns. -/
theorem paperFrozenTarget_image_pullbacks {S : SortedSubstructure M₀}
    {ι : Type} {p : ι → ℕ} {kk : Fin (n + 1)} {ρ : K} {H : Set Pt[r]}
    {c : Fin M → Pt[r] → K}
    {𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set Pt[r]}
    {r' : ℕ} (f : (Fin (n + 1) → K) × (Fin r → RV0 O) →
      (Fin (n + 1) → K) × (Fin r' → RV0 O))
    (h : ∀ l w, rvHull O (f '' paperFrozenTarget (S := S) O kk ρ H c 𝒜 l w) =
      f '' paperFrozenTarget (S := S) O kk ρ H c 𝒜 l w) :
    rvHull O (f '' H) = f '' H ∧
      (∀ i j ℓ, rvHull O (f '' paperFrozenLabelTarget (S := S) O ρ H c i j ℓ) =
        f '' paperFrozenLabelTarget (S := S) O ρ H c i j ℓ) ∧
      (∀ l w ℓ, rvHull O (f '' paperFrozenPatternTarget (S := S) O kk ρ H c (𝒜 l w) ℓ) =
        f '' paperFrozenPatternTarget (S := S) O kk ρ H c (𝒜 l w) ℓ) := by
  refine ⟨h (.inl ()) Fin.elim0, ?_, ?_⟩
  · rintro i j ⟨a, b⟩
    exact h (.inr (.inl (i, j))) ![a, b]
  · intro l w ℓ
    let w' : Fin (p l + M * 2) → RV0 O :=
      Sum.elim w (fun z => ![(ℓ (finProdFinEquiv.symm z).1).1, (ℓ (finProdFinEquiv.symm z).1).2]
        (finProdFinEquiv.symm z).2) ∘ finSumFinEquiv.symm
    have hw : w' ∘ finSumFinEquiv ∘ Sum.inl = w := by
      funext i
      exact congrArg (Sum.elim w _) (finSumFinEquiv.symm_apply_apply (Sum.inl i))
    have hℓ : (fun i : Fin M => (w' (finSumFinEquiv (.inr (finProdFinEquiv (i, 0)))),
        w' (finSumFinEquiv (.inr (finProdFinEquiv (i, 1)))))) = ℓ := by
      funext i
      dsimp only [w', Function.comp_apply]
      rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply,
        Sum.elim_inr, Sum.elim_inr, finProdFinEquiv.symm_apply_apply,
        finProdFinEquiv.symm_apply_apply]
      rfl
    have h' := h (.inr (.inr l)) w'
    simpa only [paperFrozenTarget, hw, hℓ] using h'

/-- A truncated label for the difference of two definable functions is definable. -/
private theorem paper_frozen_mixedPred_trunc_sub (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {ρ : K} (hρ : ρ ∈ S.carrier .vf) {I R : Type}
    {a b : (I → K) → (R → RV0 O) → K}
    (ha : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Unit) (R := R)
      (fun v t => v (Sum.inr ()) = a (v ∘ Sum.inl) t))
    (hb : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Unit) (R := R)
      (fun v t => v (Sum.inr ()) = b (v ∘ Sum.inl) t)) (i j : R) :
    MixedPred (O := O) (J := L) (P := P) S
      (fun v t => truncRV O ρ (a v t - b v t) = (t i, t j)) := by
  let X := I ⊕ Fin 2
  let Q : Set K := {ρ}
  have hQ : Q ⊆ S.carrier .vf := singleton_subset_iff.mpr hρ
  have hv : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun v _ => O.valuation (v (.inr 0) - v (.inr 1)) < O.valuation ρ) :=
    (mixedPredS_val_le hF hQ (.var (.inl ⟨ρ, rfl⟩))
      (cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))) ![.inr 0, .inr 1]).not.congr
      fun _ _ => by simp [realize_cSub (O := O) hF.toInterpretsFieldTerms]
  let W (s) := (S.carrier s : Type u) ⊕ VRVars X R s
  let one : SortedTerm L E W .vf := vfOneTerm F
  have hone (k : R) : MixedPred (O := O) (J := L) (P := P) S (I := X)
      (fun _ t => t k = rv O 1) :=
    (Section4.frozen_mixedPred_rv_term k one).congr fun _ _ => by
      simp [one, realize_vfOneTerm O hO.out P hF]
  have htwo : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun _ t => t i = rv O 2) :=
    (Section4.frozen_mixedPred_rv_term i (vfAddTerm F one one)).congr fun _ _ => by
      simp [one, realize_vfAddTerm O hO.out P hF, realize_vfOneTerm O hO.out P hF,
        one_add_one_eq_two]
  have hsub : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun v t => t j = rv O (v (.inr 0) - v (.inr 1))) :=
    (Section4.frozen_mixedPred_rv_term j
      (vfSubTerm F (.var (.inr (.inr 0))) (.var (.inr (.inr 1))))).congr fun _ _ => by
      rw [realize_vfSubTerm O hO.out P hF]
      rfl
  have htr : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun v t => truncRV O ρ (v (.inr 0) - v (.inr 1)) = (t i, t j)) :=
    ((hv.and (htwo.and (hone j))).or (hv.not.and ((hone i).and hsub))).congr fun v t => by
      by_cases h : O.valuation (v (.inr 0) - v (.inr 1)) < O.valuation ρ
      · simp [truncRV, h, Prod.mk.injEq, eq_comm]
      · simp [truncRV, h, Prod.mk.injEq, eq_comm]
  refine (((ha.comap (Sum.elim Sum.inl (fun _ => Sum.inr 0)) id).and
    (hb.comap (Sum.elim Sum.inl (fun _ => Sum.inr 1)) id)).and htr).exists_vf.congr
      fun v t => ?_
  exact ⟨fun ⟨z, ⟨h₀, h₁⟩, h⟩ => h₀ ▸ h₁ ▸ h,
    fun h => ⟨![a v t, b v t], ⟨rfl, rfl⟩, h⟩⟩

/-- **Proposition 4.13.** All targets for the tail chain are definable over the base. -/
theorem paperFrozenTarget_definable (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {ι : Type} {p : ι → ℕ} {kk : Fin (n + 1)} {ρ : K}
    {H : Set Pt[r]}
    {c : Fin M → Pt[r] → K}
    {𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set Pt[r]}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hρ : ρ ∈ S.carrier .vf)
    (hc : ∀ j, MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Unit) (R := Fin r) (fun v t => v (Sum.inr ()) = c j (v ∘ Sum.inl, t)))
    (h𝒜 : ∀ l, MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1)) (R := Fin r ⊕ Fin (p l))
      (fun v t => (v, t ∘ Sum.inl) ∈ 𝒜 l (t ∘ Sum.inr))) :
    ∀ l, MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1))
      (R := Fin r ⊕ Fin (paperFrozenTargetArity (O := O) (S := S) (M := M) p l))
      (fun v t => (v, t ∘ Sum.inl) ∈
        paperFrozenTarget (S := S) O kk ρ H c 𝒜 l (t ∘ Sum.inr)) := by
  classical
  rintro (u | (⟨i, j⟩ | l))
  · exact hH.comap id Sum.inl
  · let R := Fin r ⊕ Fin 2
    have hj : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := R)
        (fun v t => v (Sum.inr ()) = j.elim 0 (fun j => c j (v ∘ Sum.inl, t ∘ Sum.inl))) := by
      cases j with
      | none => exact MixedPred.eq_zero hF (Sum.inr ())
      | some j => exact (hc j).comap id Sum.inl
    have hlabel := paper_frozen_mixedPred_trunc_sub hF hρ (R := R)
      (a := fun v t => c i (v, t ∘ Sum.inl))
      (b := fun v t => j.elim 0 (fun j => c j (v, t ∘ Sum.inl)))
      ((hc i).comap id Sum.inl) hj (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2))
    exact (hH.comap id Sum.inl).and hlabel
  · let X := Fin (n + 1) ⊕ Unit
    let R := Fin r ⊕ Fin (p l + M * 2)
    let e : Fin r ⊕ Fin (p l) → R :=
      Sum.map id (fun i => finSumFinEquiv (.inl i))
    let g : Fin (n + 1) → X := fun i => if i = kk then Sum.inr () else Sum.inl i
    have hupdate (v : X → K) : v ∘ g = Function.update (v ∘ Sum.inl) kk (v (Sum.inr ())) := by
      funext i
      by_cases hi : i = kk <;> simp [g, hi, Function.update]
    have hw : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
        (fun v t => (Function.update (v ∘ Sum.inl) kk (v (Sum.inr ())), t ∘ Sum.inl) ∈
          𝒜 l (t ∘ Sum.inr ∘ finSumFinEquiv ∘ Sum.inl)) :=
      ((h𝒜 l).comap g e).congr fun v t => by rw [hupdate]; rfl
    have hx : MixedPred (O := O) (J := L) (P := P) S (I := X ⊕ Unit) (R := R)
        (fun v _ => v (Sum.inr ()) = (v ∘ Sum.inl) (Sum.inr ())) :=
      MixedPred.eq_vf (Sum.inr ()) (Sum.inl (Sum.inr ()))
    have ht (i : Fin M) : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
        (fun v t => truncRV O ρ (v (Sum.inr ()) - c i (v ∘ Sum.inl, t ∘ Sum.inl)) =
          (t (.inr (finSumFinEquiv (.inr (finProdFinEquiv (i, 0))))),
            t (.inr (finSumFinEquiv (.inr (finProdFinEquiv (i, 1))))))) :=
      paper_frozen_mixedPred_trunc_sub hF hρ hx ((hc i).comap (Sum.map Sum.inl id) Sum.inl) _ _
    exact (hH.comap id Sum.inl).and
      ((hw.and (MixedPred.iInter ht)).exists_vf.congr fun v t =>
        ⟨fun ⟨z, hz⟩ => ⟨z (), hz⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩)

/-- **Proposition 4.13.** A radius controlling the variation of the centers also
serves as a radius of invariance for the targets. -/
theorem paperFrozenTarget_invariant {S : SortedSubstructure M₀}
    {ι : Type} {p : ι → ℕ} {kk : Fin (n + 1)} {ρ ρ₁ : K}
    {H : Set Pt[r]}
    {c : Fin M → Pt[r] → K}
    {𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set Pt[r]}
    (hInv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber H t))
    (h𝒜i : ∀ l w, 𝒜 l w ∈ invClass O (O.valuation ρ) H)
    (hρ0 : ρ ≠ 0) (hρ₁0 : ρ₁ ≠ 0) (hρ₁le : O.valuation ρ₁ ≤ O.valuation ρ)
    (hClose : ∀ y ∈ H, ∀ b : Fin (n + 1) → K, (b, y.2) ∈ H →
      (∀ i, O.valuation (b i - y.1 i) < O.valuation ρ₁) →
      ∀ j, SameClass O (O.valuation ρ) (c j y) (c j (b, y.2))) :
    ∀ l w, paperFrozenTarget (S := S) O kk ρ H c 𝒜 l w ∈
      invClass O (O.valuation ρ₁) H := by
  have hρv : O.valuation ρ ≠ 0 := (Valuation.ne_zero_iff _).2 hρ0
  have hρ₁v : O.valuation ρ₁ ≠ 0 := (Valuation.ne_zero_iff _).2 hρ₁0
  intro l w
  have hsub : paperFrozenTarget (S := S) O kk ρ H c 𝒜 l w ⊆ H := by
    rcases l with u | (⟨i, j⟩ | l)
    · exact subset_rfl
    · exact fun _ hy => hy.1
    · exact fun _ hy => hy.1
  refine ⟨hsub, fun t => (isInvariant_const_iff hρ₁v).mpr fun a ha b hb => ?_⟩
  have haH : (a, t) ∈ H := hsub ha
  have hb₀ (i : Fin (n + 1)) : O.valuation (b i - a i) < O.valuation ρ₁ :=
    mem_openPolydisc.mp hb i
  have hbH : (b, t) ∈ H := (isInvariant_const_iff hρv).mp (hInv t) a haH
    (mem_openPolydisc.mpr fun i => (hb₀ i).trans_le hρ₁le)
  have hcent (i : Fin M) : O.valuation (c i (b, t) - c i (a, t)) < O.valuation ρ :=
    (sameClass_iff hρv).mp (hClose (a, t) haH b hbH hb₀ i).symm
  rcases l with u | (⟨i, j⟩ | l)
  · exact hbH
  · have hj : O.valuation
        (j.elim 0 (fun j => c j (b, t)) - j.elim 0 (fun j => c j (a, t))) < O.valuation ρ := by
      cases j with
      | none => simpa using (zero_lt_iff.mpr hρv)
      | some j => exact hcent j
    have he : c i (b, t) - j.elim 0 (fun j => c j (b, t)) =
        (c i (a, t) - j.elim 0 (fun j => c j (a, t))) +
        ((c i (b, t) - c i (a, t)) -
          (j.elim 0 (fun j => c j (b, t)) - j.elim 0 (fun j => c j (a, t)))) := by
      ring
    refine ⟨hbH, ?_⟩
    rw [he, Section4.truncRV_add_of_lt (O.valuation.map_sub_lt (hcent i) hj)]
    exact ha.2
  · obtain ⟨-, x, hx, hℓ⟩ := ha
    let x' := x + (b kk - a kk)
    have hx' : (Function.update b kk x', t) ∈ 𝒜 l (w ∘ finSumFinEquiv ∘ Sum.inl) := by
      refine (isInvariant_const_iff hρv).mp ((h𝒜i l _).2 t) _ hx
        (mem_openPolydisc.mpr fun i => ?_)
      by_cases hi : i = kk
      · subst i
        simpa [x'] using (hb₀ kk).trans_le hρ₁le
      · simpa [Function.update_of_ne hi] using (hb₀ i).trans_le hρ₁le
    refine ⟨hbH, x', hx', fun i => ?_⟩
    have he : x' - c i (b, t) = (x - c i (a, t)) + ((b kk - a kk) - (c i (b, t) - c i (a, t))) := by
      dsimp [x']
      ring
    rw [he, Section4.truncRV_add_of_lt
      (O.valuation.map_sub_lt ((hb₀ kk).trans_le hρ₁le) (hcent i))]
    exact hℓ i

/-- **Proposition 4.13.** The tail targets depend on coordinates through the head and
initially forgotten coordinates by their leading terms. -/
theorem paperFrozenTarget_cylindrical {S : SortedSubstructure M₀}
    {ι : Type} {p : ι → ℕ} {k : Fin (n + 1)} {ρ : K} {H : Set Pt[r]}
    {J : (Fin r → RV0 O) → Finset (Fin (n + 1))}
    {c : Fin M → Pt[r] → K} {𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set Pt[r]}
    (hHpb : rvHull O H = H)
    (hTail : ∀ j (y z : Pt[r]), y.2 = z.2 →
      (∀ i ∈ J y.2, k < i → y.1 i = z.1 i) → c j y = c j z)
    (h𝒜cyl : ∀ l w y, y ∈ 𝒜 l w → ∀ z, polydiscRVMap O z = polydiscRVMap O y →
      (∀ i ∈ J y.2, k.val ≤ i.val → z.1 i = y.1 i) → z ∈ 𝒜 l w) :
    ∀ l w y, y ∈ paperFrozenTarget (S := S) O k ρ H c 𝒜 l w →
      ∀ z, polydiscRVMap O z = polydiscRVMap O y →
        (∀ i ∈ J y.2, k < i → z.1 i = y.1 i) →
        z ∈ paperFrozenTarget (S := S) O k ρ H c 𝒜 l w := by
  intro l w y hy z hpoly hhigh
  have ht : z.2 = y.2 :=
    congrArg (fun q : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) => q.2) hpoly
  have hH' (hyH : y ∈ H) : z ∈ H := hHpb.le ⟨y, hyH, hpoly.symm⟩
  have hc' (i : Fin M) : c i z = c i y :=
    hTail i _ _ ht (fun j hj => hhigh j (ht ▸ hj))
  rcases l with u | (⟨i, j⟩ | l)
  · exact hH' hy
  · refine ⟨hH' hy.1, ?_⟩
    rw [hc' i]
    cases j with
    | none => exact hy.2
    | some j => simpa only [Option.elim, hc' j] using hy.2
  · obtain ⟨hyH, x, hx, hℓ⟩ := hy
    refine ⟨hH' hyH, x, h𝒜cyl l _ _ hx _ ?_ ?_, fun i => ?_⟩
    · refine Prod.ext (funext fun i => ?_) ht
      by_cases hi : i = k
      · subst i
        simp [polydiscRVMap]
      · simpa only [polydiscRVMap, Function.comp_apply, Function.update_of_ne hi] using
          congrFun (congrArg Prod.fst hpoly) i
    · intro i hi hik
      by_cases hie : i = k
      · subst i
        simp
      · simp only [Function.update_of_ne hie]
        have hlt : k.val < i.val := lt_of_le_of_ne hik (fun e => hie (Fin.ext e.symm))
        exact hhigh i hi hlt
    · rw [hc' i]
      exact hℓ i

end

end IntegrationTCVF.Section4
