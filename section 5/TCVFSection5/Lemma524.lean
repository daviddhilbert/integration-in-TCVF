module

public import TCVFSection5.ContractionComparison
public import TCVFSection5.Lemma516
public import TCVFSection5.Corollary517
public import TCVFSection5.Lemma523
public import TCVFSection5.Lemma524SlicesAndTags
public import TCVFSection5.Lemma524FixedHeads
public import TCVFSection5.Lemma524CompareRuns

/-!
# Lemma 5.24 and the comparison of standard contractions in different orders

**Lemma 5.24**: for a pair `A` (an object of `μVF[n]`, resp. a proper invariant pair) and orders
`σ₁`, `σ₂` that differ by exchanging their first two entries `i`, `j` and agree from the third
entry on, standard contractions in the two orders have `μI_sp`-related top components (resp.
`μD_sp`).

**The claim in the proof of Proposition 5.25**: any two standard contractions of the same pair with
the same head start, in any orders, have `μI_sp`-related top components (resp. `μD_sp`).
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

variable {n m k : ℕ}

namespace ContractionPair

/-- Two orders that differ by exchanging their first two entries and agree from the third on. -/
@[expose]
def FirstTwoSwapped (σ₁ σ₂ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (i j : Fin n) (h0 : 0 < n) (h1 : 1 < n), i ≠ j ∧ σ₁ ⟨0, h0⟩ = i ∧ σ₁ ⟨1, h1⟩ = j ∧
    σ₂ ⟨0, h0⟩ = j ∧ σ₂ ⟨1, h1⟩ = i ∧ ∀ l : Fin n, 2 ≤ l.val → σ₁ l = σ₂ l

private theorem firstTwoSwapped_trans_swap {r : ℕ} (σ : Equiv.Perm (Fin (r + 2))) :
    FirstTwoSwapped σ ((Equiv.swap 0 1).trans σ) := by
  refine ⟨σ 0, σ 1, by omega, by omega, fun h => zero_ne_one (σ.injective h),
    rfl, rfl, ?_, ?_, ?_⟩
  · exact congrArg σ (Equiv.swap_apply_left 0 1)
  · exact congrArg σ (Equiv.swap_apply_right 0 1)
  · intro i hi
    have h0 : i ≠ 0 := fun h => by subst i; exact (by decide : ¬ 2 ≤ 0) hi
    have h1 : i ≠ 1 := fun h => by subst i; exact (by decide : ¬ 2 ≤ 1) hi
    exact (congrArg σ (Equiv.swap_apply_of_ne_of_ne h0 h1)).symm

private theorem FirstTwoSwapped.eq_trans_swap {r : ℕ} {σ τ : Equiv.Perm (Fin (r + 2))}
    (h : FirstTwoSwapped σ τ) : τ = (Equiv.swap 0 1).trans σ := by
  obtain ⟨_, _, _, _, _, e₀, e₁, f₀, f₁, rest⟩ := h
  apply Equiv.ext
  intro i
  change τ i = σ (Equiv.swap 0 1 i)
  by_cases h0 : i = 0
  · subst i
    rw [Equiv.swap_apply_left]
    exact f₀.trans e₁.symm
  by_cases h1 : i = 1
  · subst i
    rw [Equiv.swap_apply_right]
    exact f₁.trans e₀.symm
  rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  exact (rest i (by
    have hh0 : i.val ≠ 0 := fun e => h0 (Fin.ext e)
    have hh1 : i.val ≠ 1 := fun e => h1 (Fin.ext e)
    omega)).symm

private theorem compareFirstTwoWithHead_pseudo (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    (A : ContractionPair S n m k) {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ : FirstTwoSwapped σ₁ σ₂)
    (C : StandardContraction .pseudo A.graphFamily σ₁)
    (D : StandardContraction .pseudo A.graphFamily σ₂) :
    Isp (A.measured C) (A.measured D) := by
  cases n with
  | zero => obtain ⟨_, _, _, h₁, _⟩ := hσ; omega
  | succ n =>
    cases n with
    | zero => obtain ⟨_, _, _, h₁, _⟩ := hσ; omega
    | succ n =>
      obtain rfl := hσ.eq_trans_swap
      let B := A.permuteField σ₁
      have hB : B.graphFamily = A.graphFamily.permuteVF σ₁ := A.permuteField_graphFamily σ₁
      have hB' : B.graphFamily.permuteVF (Equiv.swap 0 1) =
          A.graphFamily.permuteVF ((Equiv.swap 0 1).trans σ₁) := by
        rw [hB, RetainedFieldFamily.permuteVF_comp]
      have runC : ContractionRun .pseudo B.graphFamily C.terminal C.lift :=
        C.run.castSourceByHEq hB.symm HEq.rfl
      have runD : ContractionRun .pseudo (B.graphFamily.permuteVF (Equiv.swap 0 1)) D.terminal D.lift :=
        D.run.castSourceByHEq hB'.symm HEq.rfl
      have hd : k + (n + 2) = (k + 2) + n := by omega
      obtain ⟨j, j', nz, nz', keep, keep', terminal⟩ :=
        B.compare_firstTwoRuns_headStart_pseudo Ia (fun a => Imix a) runC runD hd
      exact A.compareContractions_of_reselectedTerminal I A C D j j' nz nz'
        (fun p hp => keep p (retainedFamily_mem_of_eq hB.symm HEq.rfl hp)) (fun p hp => keep' p (retainedFamily_mem_of_eq hB'.symm HEq.rfl hp))
        (firstTwoRunLabelSwapWithHead k n hd) (terminalReadingOrder_firstTwoSwapWithHead k σ₁ hd)
        (retainedTerminalComparison_of_fieldwise
          (V := retainedReselect D.terminal (firstTwoRunLabelSwapWithHead k n hd))
          C.tags D.tags terminal)

/-- **Lemma 5.24**. -/
theorem lemma_5_24 (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    (A : ContractionPair S n m 0) {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ : FirstTwoSwapped σ₁ σ₂)
    (C : StandardContraction .pseudo A.graphFamily σ₁)
    (D : StandardContraction .pseudo A.graphFamily σ₂) :
    Isp (A.measured C) (A.measured D) :=
  compareFirstTwoWithHead_pseudo I Ia Imix A hσ C D

private theorem compareFirstTwoWithHead_proper (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S n m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ : FirstTwoSwapped σ₁ σ₂)
    (C : StandardContraction .proper A.graphFamily σ₁)
    (D : StandardContraction .proper A.graphFamily σ₂) :
    IspDb (A.measuredDb C) (A.measuredDb D) := by
  cases n with
  | zero => obtain ⟨_, _, _, h₁, _⟩ := hσ; omega
  | succ n =>
    cases n with
    | zero => obtain ⟨_, _, _, h₁, _⟩ := hσ; omega
    | succ n =>
      obtain rfl := hσ.eq_trans_swap
      let B := A.permuteField σ₁
      have hB : B.graphFamily = A.graphFamily.permuteVF σ₁ := A.permuteField_graphFamily σ₁
      have hB' : B.graphFamily.permuteVF (Equiv.swap 0 1) =
          A.graphFamily.permuteVF ((Equiv.swap 0 1).trans σ₁) := by
        rw [hB, RetainedFieldFamily.permuteVF_comp]
      have runC : ContractionRun .proper B.graphFamily C.terminal C.lift :=
        C.run.castSourceByHEq hB.symm HEq.rfl
      have runD : ContractionRun .proper (B.graphFamily.permuteVF (Equiv.swap 0 1)) D.terminal D.lift :=
        D.run.castSourceByHEq hB'.symm HEq.rfl
      have hd : k + (n + 2) = (k + 2) + n := by omega
      obtain ⟨j, j', nz, nz', keep, keep', terminal⟩ :=
        B.compare_firstTwoRuns_headStart_proper (A.permuteField_proper hA σ₁) Ia runC runD hd
      obtain ⟨_, _, h⟩ := A.compareContractions_of_reselectedTerminal I A C D j j' nz nz'
        (fun p hp => keep p (retainedFamily_mem_of_eq hB.symm HEq.rfl hp)) (fun p hp => keep' p (retainedFamily_mem_of_eq hB'.symm HEq.rfl hp))
        (firstTwoRunLabelSwapWithHead k n hd) (terminalReadingOrder_firstTwoSwapWithHead k σ₁ hd)
        (retainedTerminalComparison_of_fieldwise
          (V := retainedReselect D.terminal (firstTwoRunLabelSwapWithHead k n hd))
          C.tags D.tags terminal)
      exact h

/-- **Lemma 5.24**, for proper invariant pairs. -/
theorem lemma_5_24_db (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S n m 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ : FirstTwoSwapped σ₁ σ₂)
    (C : StandardContraction .proper A.graphFamily σ₁)
    (D : StandardContraction .proper A.graphFamily σ₂) :
    IspDb (A.measuredDb C) (A.measuredDb D) :=
  compareFirstTwoWithHead_proper I Ia A hA hσ C D

/-- **Proposition 5.25, the claim of its proof**: any two standard contractions of the same pair with
the same head start have `μI_sp`-related top components. -/
theorem standardContractions_isp (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    (A : ContractionPair S n m k) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (C : StandardContraction .pseudo A.graphFamily σ₁)
    (D : StandardContraction .pseudo A.graphFamily σ₂) :
    Isp (A.measured C) (A.measured D) := by
  let step : RetainedHeadComparison .pseudo S :=
    retainedHeadComparison_pseudo_of_unary (fun a =>
      unaryRetainedHeadComparison_pseudo (Ia a) (comparisonInputs_baseAt_append Ia a))
  have front (r : ℕ) : RetainedOrderComparisonFor .pseudo (Equiv.swap (0 : Fin (r + 2)) 1) S := by
    refine retainedOrderComparison_of_paired I step ?_ ?_
    · intro k U proper i nz
      obtain ⟨m, B, hp, h⟩ :=
        RetainedFieldFamily.exists_topPair_fieldwise I (fun a => Ia a) .pseudo U proper i nz
      exact ⟨m, B, hp, h⟩
    · intro k m B _ C D
      have first : FirstTwoSwapped (Equiv.refl (Fin (r + 2))) (Equiv.swap 0 1) := by
        simpa only [Equiv.trans_refl] using firstTwoSwapped_trans_swap (Equiv.refl (Fin (r + 2)))
      exact compareFirstTwoWithHead_pseudo I Ia Imix B first C D
  exact A.compareStandardContractions_of_retainedOrders (kind := .pseudo) I (fun h => nomatch h)
    (retainedOrderComparison_of_firstTwo I Ia step front n) C D

/-- **Proposition 5.25, the claim of its proof**, for proper invariant pairs. -/
theorem standardContractions_ispDb (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S n m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (C : StandardContraction .proper A.graphFamily σ₁)
    (D : StandardContraction .proper A.graphFamily σ₂) :
    IspDb (A.measuredDb C) (A.measuredDb D) := by
  let step : RetainedHeadComparison .proper S :=
    retainedHeadComparison_proper_of_unary (fun a =>
      unaryRetainedHeadComparison_proper516 (Ia a) (comparisonInputs_baseAt_append Ia a))
  have front (r : ℕ) : RetainedOrderComparisonFor .proper (Equiv.swap (0 : Fin (r + 2)) 1) S := by
    refine retainedOrderComparison_of_paired I step ?_ ?_
    · intro k U proper i nz
      obtain ⟨m, B, hp, h⟩ :=
        RetainedFieldFamily.exists_topPair_fieldwise I (fun a => Ia a) .proper U proper i nz
      exact ⟨m, B, hp, h⟩
    · intro k m B proper C D
      have first : FirstTwoSwapped (Equiv.refl (Fin (r + 2))) (Equiv.swap 0 1) := by
        simpa only [Equiv.trans_refl] using firstTwoSwapped_trans_swap (Equiv.refl (Fin (r + 2)))
      exact ⟨B.proper_measured_doublyBounded C, B.proper_measured_doublyBounded D,
        compareFirstTwoWithHead_proper I Ia B (proper rfl) first C D⟩
  obtain ⟨_, _, h⟩ := A.compareStandardContractions_of_retainedOrders I
    (fun _ => hA.isProperInvariant_formGraph I.covariance)
    (retainedOrderComparison_of_firstTwo I Ia step front n) C D
  exact h

end ContractionPair

end IntegrationTCVF.Section5
