module

public import TCVFSection4.ProperPreparation
public import TCVFSection4.SpecialRestriction
public import TCVFSection4.BijectionLift
public import Section5.TwoCellContractionOrders

/-!
# Special covariant bijections with continuous focus maps

Proposition 4.13 asks for special covariant bijections whose focus maps, and hence components, are
continuous. `Centripetal.FocusContinuousOn T A`: the focus of `T` is continuous on every `VF`-fiber
of the part of `A` in the locus (continuity of a map between sets with `RV`-coordinates means
continuity of its `VF`-fibers, Terminology 2.13). `IsContSpecialCovariant` is
`IsSpecialCovariant` with this condition at every centripetal step, and
`IsContProperSpecialCovariant` is `IsProperSpecialCovariant` (Remark 4.9) with it; the
preparation of Remark 4.9 has the constant focus `0`.

`BaseVFPoints S`: every nonempty set of field tuples definable over `S` has a point in `S`. This is
how the paper's standing hypothesis enters (Remark 2.10: `S` is `VF`-generated with `Γ(S)`
nontrivial, hence an elementary substructure); it follows from the elementarity of the base
(`LiftInputs.baseVFPoints`).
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

/-- Proposition 4.13, first item: the focus of `T` is continuous on every `VF`-fiber of the part of
`A` in the locus. -/
@[expose]
def Centripetal.FocusContinuousOn {n r : ℕ} (T : Centripetal O n r)
    (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) : Prop :=
  ∀ t : Fin r → RV0 O,
    ContinuousOn (fun a => T.focus (a, t)) {a | (a, t) ∈ A ∧ T.InLocus (a, t)}

/-- Special covariant bijections of a given length whose focus maps are continuous. -/
inductive IsContSpecialCovariantOfLength (S : SortedSubstructure M₀) (kind : SpecialKind)
    {n : ℕ} :
    ℕ → {r r' : ℕ} → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) →
      ((Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)) → Prop
  | id {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (hA : kind.Domain O A) :
      IsContSpecialCovariantOfLength S kind 0 A id
  | regularize {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
      (hA : kind.Domain O A) : IsContSpecialCovariantOfLength S kind 0 A (regularize O)
  | centripetal {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (T : Centripetal O n r)
      (hT : T.Valid kind A) (hdef : CentripetalDefinable S T) (hcont : T.FocusContinuousOn A)
      (hA : kind.Domain O A) : IsContSpecialCovariantOfLength S kind 1 A T.lift
  | comp {ℓ m r r' r'' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
      {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      {g : (Fin (n + 1) → K) × (Fin r' → RV0 O) → (Fin (n + 1) → K) × (Fin r'' → RV0 O)}
      (hf : IsContSpecialCovariantOfLength S kind ℓ A f)
      (hg : IsContSpecialCovariantOfLength S kind m (f '' A) g) :
      IsContSpecialCovariantOfLength S kind (ℓ + m) A (g ∘ f)
  | congr {ℓ r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
      {f g : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      (hf : IsContSpecialCovariantOfLength S kind ℓ A f) (he : EqOn f g A) :
      IsContSpecialCovariantOfLength S kind ℓ A g

/-- Special covariant bijections (`IsSpecialCovariant`) whose focus maps are continuous. -/
@[expose]
def IsContSpecialCovariant (S : SortedSubstructure M₀) (kind : SpecialKind) {n r r' : ℕ}
    (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)) : Prop :=
  ∃ ℓ, IsContSpecialCovariantOfLength S kind ℓ A f

namespace IsContSpecialCovariant

variable {kind : SpecialKind} {n r r' r'' : ℕ}
  {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
  {f f' : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
  {g : (Fin (n + 1) → K) × (Fin r' → RV0 O) → (Fin (n + 1) → K) × (Fin r'' → RV0 O)}

theorem id {S : SortedSubstructure M₀} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (hA : kind.Domain O A) : IsContSpecialCovariant S kind A _root_.id :=
  ⟨0, .id A hA⟩

theorem regularize {S : SortedSubstructure M₀}
    (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (hA : kind.Domain O A) :
    IsContSpecialCovariant S kind A (Section4.regularize O) :=
  ⟨0, .regularize A hA⟩

theorem centripetal {S : SortedSubstructure M₀}
    (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (T : Centripetal O n r)
    (hT : T.Valid kind A) (hdef : CentripetalDefinable S T) (hcont : T.FocusContinuousOn A)
    (hA : kind.Domain O A) : IsContSpecialCovariant S kind A T.lift :=
  ⟨1, .centripetal A T hT hdef hcont hA⟩

theorem comp {S : SortedSubstructure M₀} (hf : IsContSpecialCovariant S kind A f)
    (hg : IsContSpecialCovariant S kind (f '' A) g) : IsContSpecialCovariant S kind A (g ∘ f) :=
  let ⟨ℓ, hf⟩ := hf
  let ⟨m, hg⟩ := hg
  ⟨ℓ + m, .comp hf hg⟩

theorem congr {S : SortedSubstructure M₀} (hf : IsContSpecialCovariant S kind A f)
    (he : EqOn f f' A) : IsContSpecialCovariant S kind A f' :=
  let ⟨ℓ, hf⟩ := hf
  ⟨ℓ, .congr hf he⟩

/-- Induction on a continuous special covariant bijection with its length hidden. -/
@[elab_as_elim]
theorem inductionOn {S : SortedSubstructure M₀}
    {motive : ∀ {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
      {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)},
      IsContSpecialCovariant S kind A f → Prop}
    (id : ∀ {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
      (hA : kind.Domain O A), motive (IsContSpecialCovariant.id A hA))
    (regularize : ∀ {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
      (hA : kind.Domain O A), motive (IsContSpecialCovariant.regularize A hA))
    (centripetal : ∀ {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
      (T : Centripetal O n r) (hT : T.Valid kind A) (hdef : CentripetalDefinable S T)
      (hcont : T.FocusContinuousOn A) (hA : kind.Domain O A),
      motive (IsContSpecialCovariant.centripetal A T hT hdef hcont hA))
    (comp : ∀ {r r' r'' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
      {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      {g : (Fin (n + 1) → K) × (Fin r' → RV0 O) → (Fin (n + 1) → K) × (Fin r'' → RV0 O)}
      (hf : IsContSpecialCovariant S kind A f) (hg : IsContSpecialCovariant S kind (f '' A) g),
      motive hf → motive hg → motive (hf.comp hg))
    (congr : ∀ {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
      {f g : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      (hf : IsContSpecialCovariant S kind A f) (he : EqOn f g A),
      motive hf → motive (hf.congr he))
    {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsContSpecialCovariant S kind A f) : motive h := by
  obtain ⟨ℓ, h⟩ := h
  induction h with
  | id A hA => exact id A hA
  | regularize A hA => exact regularize A hA
  | centripetal A T hT hdef hcont hA => exact centripetal A T hT hdef hcont hA
  | comp hf hg ihf ihg => exact comp ⟨_, hf⟩ ⟨_, hg⟩ ihf ihg
  | congr hf he ih => exact congr ⟨_, hf⟩ he ih

end IsContSpecialCovariant

/-- Proper special covariant bijections on proper invariant sets (`IsProperSpecialCovariant`,
Remark 4.9) whose focus maps are continuous. -/
inductive IsContProperSpecialCovariant (S : SortedSubstructure M₀) {n r : ℕ}
    (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) :
    {r' : ℕ} → ((Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)) →
      Prop
  | special {r' : ℕ}
      {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      (hf : IsContSpecialCovariant S .proper A f) : IsContProperSpecialCovariant S A f
  | prepared {r' : ℕ} (b : K) (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0) (hA : IsProperInvariant O A)
      (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber A t))
      {g : (Fin (n + 1) → K) × (Fin (r + (n + 1)) → RV0 O) →
        (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      (hg : IsContSpecialCovariant S .proper (boundedPreparation O b '' A) g) :
      IsContProperSpecialCovariant S A (g ∘ boundedPreparation O b)

section Forget

/-- Forgetting continuity preserves length. -/
theorem IsContSpecialCovariantOfLength.toOfLength {S : SortedSubstructure M₀}
    {n ℓ r r' : ℕ} {kind : SpecialKind}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsContSpecialCovariantOfLength S kind ℓ A f) :
    IsSpecialCovariantOfLength S kind ℓ A f := by
  induction h with
  | id A hA => exact .id A hA
  | regularize A hA => exact .regularize A hA
  | centripetal A T hT hdef _ hA => exact .centripetal A T hT hdef hA
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | congr _ he ih => exact .congr ih he

/-- Forgetting continuity. -/
theorem IsContSpecialCovariant.toSpecial {S : SortedSubstructure M₀} {n : ℕ} {kind : SpecialKind}
    {r r' : ℕ}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsContSpecialCovariant S kind A f) : IsSpecialCovariant S kind A f :=
  let ⟨ℓ, h⟩ := h
  ⟨ℓ, h.toOfLength⟩

/-- Forgetting continuity. -/
theorem IsContProperSpecialCovariant.toProper {S : SortedSubstructure M₀} {n : ℕ} {r r' : ℕ}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsContProperSpecialCovariant S A f) : IsProperSpecialCovariant S A f := by
  cases h with
  | special hf => exact .special hf.toSpecial
  | prepared b hb hb0 hA hinv hg => exact .prepared b hb hb0 hA hinv hg.toSpecial

end Forget

/-! ### Points of the base -/

/-- Every nonempty set of field tuples definable over `S` has a point in `S` (the paper's
Remark 2.10: a `VF`-generated base with nontrivial `Γ(S)` is an elementary substructure). -/
@[expose]
def BaseVFPoints (S : SortedSubstructure M₀) : Prop :=
  ∀ {m : ℕ} (U : Set (fieldAssignment m (CanonicalSort O))),
    SortedDefinableOver M₀ S.carrier U → U.Nonempty → ∃ x ∈ U, ∀ i, x .vf i ∈ S.carrier .vf

/-- An elementary base has points in its definable sets. -/
theorem LiftInputs.baseVFPoints {S : SortedSubstructure M₀} (Lin : LiftInputs S) :
    BaseVFPoints S :=
  fun _ hU hne => vf_base_witness M₀ S Lin.elemBase hU hne

end IntegrationTCVF.Section4

/-!
## Points of the base

Over a base with `BaseVFPoints` (the paper's Remark 2.10: every definable set contains a definable
point), every radius and aperture used in the proof of Proposition 4.13 can be chosen as the value
of a point of the base satisfying a definable condition (`exists_base_point`,
`exists_base_point_ne_zero`). The conditions used are definable over the base: quantification over
a definable set (`mixedPred_forall_mem`), "`A` is `v(e)`-invariant"
(`mixedPred_isInvariant_radius`).
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **A point of the base** satisfying a nonempty condition definable over the base. -/
theorem exists_base_point {S : SortedSubstructure M₀} (pts : BaseVFPoints S) {m : ℕ}
    {Φ : (Fin m → K) → Prop}
    (hΦ : MixedPred (O := O) (J := L) (P := P) S (I := Fin m) (R := Empty) (fun v _ => Φ v))
    (hne : ∃ e, Φ e) : ∃ e : Fin m → K, (∀ i, e i ∈ S.carrier .vf) ∧ Φ e := by
  let ρ : ∀ s, VRVars (Fin m) Empty s → MixedVariables m Empty s
    | .vf => id
    | .rv => id
  have hU : SortedDefinableOver M₀ S.carrier
      {x : fieldAssignment m (CanonicalSort O) | Φ (x .vf)} :=
    SortedDefinableOver.pullback_relabel hΦ ρ
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, hx, hxS⟩ := pts _ hU ⟨fun s => match s with | .vf => e | .rv => Empty.elim, he⟩
  exact ⟨x .vf, hxS, hx⟩

/-- **A nonzero point of the base** satisfying a condition, definable over the base, that holds
for some nonzero element. -/
theorem exists_base_point_ne_zero {S : SortedSubstructure M₀} (pts : BaseVFPoints S)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {Φ : K → Prop}
    (hΦ : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty) (fun v _ => Φ (v 0)))
    (hne : ∃ e, e ≠ 0 ∧ Φ e) : ∃ e ∈ S.carrier .vf, e ≠ 0 ∧ Φ e := by
  obtain ⟨e, he, hΦe⟩ := exists_base_point pts (Φ := fun v => v 0 ≠ 0 ∧ Φ (v 0))
    ((MixedPred.eq_zero hF 0).not.and hΦ) (by
      obtain ⟨e, he0, he⟩ := hne
      exact ⟨fun _ => e, he0, he⟩)
  exact ⟨e 0, he 0, hΦe⟩

/-- Quantification over a definable set keeps definability over the base. -/
theorem mixedPred_forall_mem {S : SortedSubstructure M₀} {I : Type} [Finite I] {n r : ℕ}
    {A : Set ((Fin n → K) × (Fin r → RV0 O))}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A))
    {Q : (I → K) → (Fin n → K) × (Fin r → RV0 O) → Prop}
    (hQ : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Fin n) (R := Fin r)
      (fun v t => Q (v ∘ Sum.inl) (v ∘ Sum.inr, t))) :
    MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty) (fun v _ => ∀ y ∈ A, Q v y) := by
  have h : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Fin n) (R := Empty ⊕ Fin r)
      (fun v t => (v ∘ Sum.inr, t ∘ Sum.inr) ∈ A ∧
        ¬ Q (v ∘ Sum.inl) (v ∘ Sum.inr, t ∘ Sum.inr)) :=
    (hA.comap Sum.inr Sum.inr).and (hQ.comap id Sum.inr).not
  refine (h.exists_mixed (Y := Fin n) (Z := Fin r)).not.congr fun v t => ?_
  constructor
  · intro hn y hy
    by_contra hq
    exact hn ⟨y.1, y.2, by simpa [Function.comp_def] using hy,
      by simpa [Function.comp_def] using hq⟩
  · rintro h ⟨a, s, hmem, hq⟩
    exact hq (by simpa [Function.comp_def] using h (a, s) (by simpa [Function.comp_def] using hmem))

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- "`A` is `v(e)`-invariant", as a condition on `e`, is definable over the base. -/
theorem mixedPred_isInvariant_radius {S : SortedSubstructure M₀} {n r : ℕ}
    {A : Set ((Fin n → K) × (Fin r → RV0 O))}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty)
      (fun v _ => ∀ t, IsInvariant O (fun _ : Fin n => O.valuation (v 0)) (vfFiber A t)) := by
  -- `∀ (a, t) ∈ A, ∀ b, (∀ i, v(b_i - a_i) < v(e)) → (b, t) ∈ A`
  have hb : MixedPred (O := O) (J := L) (P := P) S (I := (Fin 1 ⊕ Fin n) ⊕ Fin n) (R := Fin r)
      (fun v t => (∀ i, O.valuation (v (.inr i) - v (.inl (.inr i))) <
        O.valuation (v (.inl (.inl 0))))
        → (v ∘ Sum.inr, t) ∈ A) :=
    (MixedPred.iInter fun i => IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (S := S)
      (I := (Fin 1 ⊕ Fin n) ⊕ Fin n) (R := Fin r) (Sum.inr i) (Sum.inl (Sum.inr i))
      (Sum.inl (Sum.inl 0))).imp ((hA.comap Sum.inr id).congr fun _ _ => Iff.rfl)
  have hQ := (hb.forall_vf (Y := Fin n)).congr (Q' := fun v t =>
      (fun e (y : (Fin n → K) × (Fin r → RV0 O)) => ∀ b : Fin n → K,
        (∀ i, O.valuation (b i - y.1 i) < O.valuation (e 0)) → (b, y.2) ∈ A)
        (v ∘ Sum.inl) (v ∘ Sum.inr, t)) fun v t => Iff.rfl
  refine (mixedPred_forall_mem hA (Q := fun e y => ∀ b : Fin n → K,
      (∀ i, O.valuation (b i - y.1 i) < O.valuation (e 0)) → (b, y.2) ∈ A) hQ).congr
    fun v _ => ?_
  by_cases he : O.valuation (v 0) = 0
  · simp only [he]
    refine iff_of_true (fun y hy b hb => ?_) fun t => isInvariant_infty _
    have : b = y.1 := funext fun i => absurd (hb i) (not_lt.mpr zero_le)
    rw [this]
    exact hy
  · simp only [isInvariant_const_iff he]
    constructor
    · intro h t a ha b hb
      exact h (a, t) ha b ((mem_openPolydisc).mp hb)
    · intro h y hy b hb
      exact h y.2 y.1 hy ((mem_openPolydisc).mpr hb)

end IntegrationTCVF.Section4
