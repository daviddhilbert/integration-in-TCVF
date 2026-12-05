module

public import TCVFSection4.LiftSurjective
public import TCVFSection4.ContinuousCovariance

/-!
# Remark 4.17 · Volume forms as coordinates

For a definable function `ω : A → RV`, `A_ω = {(a, ω(a)) : a ∈ A}` is the image of the map
`formGraph ω : x ↦ (x, ω(x))`. The pair `(A, ω)` is *proper invariant* when `A` is proper
invariant and `ω`, read as a map without field coordinates (`formValue ω`), is proper covariant
(`IsProperInvariantPair`).

* `isProperCovariant_formValue`: the double boundedness of `ω(A)` is not needed in the
  definition, it follows from the other conditions (Lemmas 2.35 and 2.33, through
  `doublyBounded_ran_of_isClosed`).
* `IsProperInvariantPair.isProperInvariant_formGraph`: `A_ω` is then proper invariant.
* `MuVFObject.formGraphHom`: an object `(A, ω)` of `μVF[k]` is isomorphic to `(A_ω, ω)`
  (`MuVFObject.formGraphObject`), the volume form read at the last coordinate.
* `IsProperInvariantPair.isProperCovariant_formGraph` gives proper covariance of `formGraph ω`
  and, in its second conjunct, of the inverse `dropLast`. It takes definability with ambient
  parameters of `A` and the total form `ω` as hypotheses.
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
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

variable {n m : ℕ}

/-- A volume form `ω`, read as a map without field coordinates. -/
@[expose]
def formValue (ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O) (x : (Fin n → K) × (Fin m → RV0 O)) :
    (Fin 0 → K) × (Fin 1 → RV0 O) :=
  (Fin.elim0, fun _ => ω x)

/-- The map `x ↦ (x, ω(x))`; its image of `A` is `A_ω`. -/
@[expose]
def formGraph (ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O) (x : (Fin n → K) × (Fin m → RV0 O)) :
    (Fin n → K) × (Fin (m + 1) → RV0 O) :=
  (x.1, Fin.snoc x.2 (ω x))

/-- Forgetting the last `RV`-coordinate: the inverse of `formGraph ω` on `A_ω`. -/
@[expose]
def dropLast (y : (Fin n → K) × (Fin (m + 1) → RV0 O)) : (Fin n → K) × (Fin m → RV0 O) :=
  (y.1, Fin.init y.2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem dropLast_formGraph (ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O)
    (x : (Fin n → K) × (Fin m → RV0 O)) : dropLast (formGraph ω x) = x := by
  simp [dropLast, formGraph]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem formGraph_injective (ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O) :
    Function.Injective (formGraph ω) := fun x y h => by
  simpa using congrArg dropLast h

/-- **Remark 4.17**: the pair `(A, ω)` is proper invariant when `A` is proper invariant and `ω`
is proper covariant. -/
def IsProperInvariantPair (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O) : Prop :=
  IsProperInvariant O A ∧ IsProperCovariant (L := L) O P A (formValue ω)

variable {F : OrderedFieldTerms L}

/-- **Remark 4.17**: for `A` proper invariant and `ω` nonzero with the covariance conditions of
Terminology 4.2, the double boundedness of `ω(A)` follows (as in Terminology 4.2, by Lemmas 2.35
and 2.33), so `ω` is proper covariant. -/
theorem isProperCovariant_formValue (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} {ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hω : MapDefinable (L := L) (P := P) (formValue ω))
    (hAi : IsProperInvariant O A) (hnz : ∀ x ∈ A, ω x ≠ 0)
    (hr : ∃ α β : (Fin (m + 1) → RV0 O) → O.ValueGroup,
      ValueGraphDefinable (L := L) O P (fiberIndex A (formValue ω)) α ∧
      ValueGraphDefinable (L := L) O P (fiberIndex A (formValue ω)) β ∧
      ∀ u ∈ fiberIndex A (formValue ω), α u ≠ 0 ∧ β u ≠ 0 ∧
        IsCovariant O (fun _ => α u) (fun _ => β u)
          (fiberDom A (formValue ω) (leftPart u) (rightPart u))
          (fiberMap (formValue ω) (leftPart u)) ∧
        IsInvariant O (fun _ => α u) (fiberDom A (formValue ω) (leftPart u) (rightPart u)) ∧
        IsInvariant O (fun _ => β u)
          (fiberRan A (formValue ω) (leftPart u) (rightPart u))) :
    IsProperCovariant (L := L) O P A (formValue ω) := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hinv⟩ := hAi.radius
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hr
  refine ⟨hAi.bounded, (isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩,
    hAi.doublyBounded, ?_, α, β, hα, hβ, hαβ⟩
  exact doublyBounded_ran_of_isClosed I hA hω hAi.bounded hAi.doublyBounded
    (fun t => (hinv t).isClosed hO.out hc0 hc hγ) (fun x hx _ => hnz x hx) hα
    fun u hu => ⟨(hαβ u hu).1, (hαβ u hu).2.2.2.1⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The `VF`-fiber of `A_ω` over `u` is the fiber of `ω` over `(init u, u_last)`. -/
theorem vfFiber_formGraph_image (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O) (u : Fin (m + 1) → RV0 O) :
    vfFiber (formGraph ω '' A) u =
      fiberDom A (formValue ω) (Fin.init u) (fun _ => u (Fin.last m)) := by
  ext a
  constructor
  · rintro ⟨⟨x1, x2⟩, hx, he⟩
    simp only [formGraph, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨by simpa using hx, by simp [formValue]⟩
  · rintro ⟨ha, hu⟩
    refine ⟨(a, Fin.init u), ha, ?_⟩
    have h0 : ω (a, Fin.init u) = u (Fin.last m) := congrFun hu 0
    simp only [formGraph, h0, Fin.snoc_init_self]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The fibers of `formGraph ω` and of `dropLast` on `A_ω`: the `VF`-fiber of `A_ω` over `u` when
`u` extends `s`. -/
theorem fiberDom_formGraph (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O) (s : Fin m → RV0 O) (u : Fin (m + 1) → RV0 O) :
    fiberDom A (formGraph ω) s u = {a | a ∈ vfFiber (formGraph ω '' A) u ∧ Fin.init u = s} := by
  ext a
  constructor
  · rintro ⟨ha, he⟩
    refine ⟨⟨(a, s), ha, Prod.ext rfl he⟩, ?_⟩
    rw [← he]
    simp [formGraph]
  · rintro ⟨⟨⟨x1, x2⟩, hx, he⟩, hs⟩
    simp only [formGraph, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Fin.init_snoc] at hs
    subst hs
    exact ⟨hx, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem fiberDom_dropLast (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O) (u : Fin (m + 1) → RV0 O) (s : Fin m → RV0 O) :
    fiberDom (formGraph ω '' A) dropLast u s =
      {a | a ∈ vfFiber (formGraph ω '' A) u ∧ Fin.init u = s} := rfl

/-- **Remark 4.17**: for a proper invariant pair `(A, ω)`, `A_ω` is proper invariant. -/
theorem IsProperInvariantPair.isProperInvariant_formGraph (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} {ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (h : IsProperInvariantPair (L := L) (P := P) A ω) : IsProperInvariant O (formGraph ω '' A) := by
  obtain ⟨hAi, hω⟩ := h
  obtain ⟨γ, hγ, hunif⟩ := hω.exists_uniform I
  refine ⟨?_, ?_, γ, hγ, fun u => ?_⟩
  · have e : Prod.fst '' (formGraph ω '' A) = Prod.fst '' A := by
      rw [image_image]
      rfl
    rw [e]
    exact hAi.bounded
  · obtain ⟨δ₁, hδ₁, h₁⟩ := (isDoublyBoundedRV_iff _).mp hAi.doublyBounded
    obtain ⟨δ₂, hδ₂, h₂⟩ := (isDoublyBoundedRV_iff _).mp hω.doublyBounded_ran
    have hδ : min δ₁ δ₂ ≠ 0 := (lt_min (zero_lt_iff.mpr hδ₁) (zero_lt_iff.mpr hδ₂)).ne'
    refine (isDoublyBoundedRV_iff _).mpr ⟨min δ₁ δ₂, hδ, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have h2 := h₂ (fun _ => ω x) ⟨formValue ω x, ⟨x, hx, rfl⟩, rfl⟩ 0
      simp only [formGraph, Fin.snoc_last]
      exact ⟨(min_le_right _ _).trans h2.1,
        h2.2.trans (inv_anti₀ (zero_lt_iff.mpr hδ) (min_le_right _ _))⟩
    · have h1 := h₁ x.2 ⟨x, hx, rfl⟩ j
      simp only [formGraph, Fin.snoc_castSucc]
      exact ⟨(min_le_left _ _).trans h1.1,
        h1.2.trans (inv_anti₀ (zero_lt_iff.mpr hδ) (min_le_left _ _))⟩
  · rw [vfFiber_formGraph_image]
    rcases (fiberDom A (formValue ω) (Fin.init u) fun _ => u (Fin.last m)).eq_empty_or_nonempty
      with he | hne
    · rw [he]
      exact (isInvariant_const_iff hγ).mpr fun _ ha => ha.elim
    · obtain ⟨_, _, _, hinv, _⟩ := hunif _ _ hne
      exact hinv

/-- **Remark 4.17**: for a proper invariant pair `(A, ω)`, the bijection `x ↦ (x, ω(x))` of `A` onto
`A_ω` and its inverse are proper covariant (Lemma 4.5: their `VF`-fibers are the identity on open
domains). -/
theorem IsProperInvariantPair.isProperCovariant_formGraph (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} {ω : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (h : IsProperInvariantPair (L := L) (P := P) A ω)
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A))
    (hω : MixedPred ⊤ₛ (I := Fin n) (R := Fin m ⊕ Fin 1)
      (fun v t => t (Sum.inr 0) = ω (v, t ∘ Sum.inl))) :
    IsProperCovariant (L := L) O P A (formGraph ω) ∧
      IsProperCovariant (L := L) O P (formGraph ω '' A) dropLast := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hB := h.isProperInvariant_formGraph I
  obtain ⟨γ, hγ, hinv⟩ := hB.radius
  -- the graphs
  have hgraph : MapDefinable (L := L) (P := P) (formGraph ω) := by
    have h1 := (MixedPred.iInter fun i : Fin n => MixedPred.eq_vf (S := ⊤ₛ)
      (R := Fin m ⊕ Fin (m + 1)) (Sum.inl i) (Sum.inr i)).and
      ((MixedPred.iInter fun j : Fin m => MixedPred.eq_rv (S := ⊤ₛ) (I := Fin n ⊕ Fin n)
        (Sum.inl j) (Sum.inr (Fin.castSucc j))).and
        (hω.comap Sum.inl (Sum.elim Sum.inl fun _ => Sum.inr (Fin.last m))))
    refine h1.congr fun v t => ?_
    simp only [formGraph, Prod.mk.injEq, funext_iff, Function.comp_apply]
    constructor
    · rintro ⟨hv, ht, hl⟩
      refine ⟨hv, fun j => Fin.lastCases ?_ (fun j => ?_) j⟩
      · have hl' : t (Sum.inr (Fin.last m)) = ω (v ∘ Sum.inl, t ∘ Sum.inl) := hl
        simpa [Fin.snoc_last] using hl'.symm
      · simpa [Fin.snoc_castSucc] using ht j
    · rintro ⟨hv, ht⟩
      refine ⟨hv, fun j => by simpa [Fin.snoc_castSucc] using ht (Fin.castSucc j), ?_⟩
      have h := ht (Fin.last m)
      simp only [Fin.snoc_last] at h
      exact h.symm
  have hdrop : MapDefinable (L := L) (P := P) (dropLast (n := n) (m := m) (K := K) (O := O)) := by
    refine ((MixedPred.iInter fun i : Fin n => MixedPred.eq_vf (S := ⊤ₛ) (R := Fin (m + 1) ⊕ Fin m)
      (Sum.inl i) (Sum.inr i)).and (MixedPred.iInter fun j : Fin m => MixedPred.eq_rv (S := ⊤ₛ)
        (I := Fin n ⊕ Fin n) (Sum.inl (Fin.castSucc j)) (Sum.inr j))).congr fun v t => ?_
    simp only [dropLast, Prod.mk.injEq, funext_iff, Function.comp_apply, Fin.init]
  have hBdef : MixedPred ⊤ₛ (fun v t => (v, t) ∈ formGraph ω '' A) :=
    mixedPred_image (((hA.comap Sum.inl Sum.inl).and hgraph).congr fun _ _ => Iff.rfl)
  have hopen : ∀ s u, IsOpen {a | a ∈ vfFiber (formGraph ω '' A) u ∧ Fin.init u = s} := by
    intro s u
    by_cases hs : Fin.init u = s
    · simpa [hs] using (hinv u).isOpen hO.out hc0 hc hγ
    · simp [hs]
  refine ⟨IntegrationTCVF.Section4.isProperCovariant_of_bijective I hA hgraph h.1 hB rfl
      (formGraph_injective ω).injOn (fun s u => continuousOn_id.congr fun a _ => rfl)
      (fun s u => by rw [fiberDom_formGraph]; exact hopen s u)
      (fun s u => by
        rw [fiberRan, fiberDom_formGraph]
        convert hopen s u using 1
        exact image_id' _),
    IntegrationTCVF.Section4.isProperCovariant_of_bijective I hBdef hdrop hB h.1 ?_ ?_
      (fun u s => continuousOn_id.congr fun a _ => rfl)
      (fun u s => by rw [fiberDom_dropLast]; exact hopen s u)
      (fun u s => by
        rw [fiberRan, fiberDom_dropLast]
        convert hopen s u using 1
        exact image_id' _)⟩
  · rw [image_image]
    simp
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ he
    simp only [dropLast_formGraph] at he
    rw [he]

/-! ### Objects of `μVF[k]` -/

/-- A form on sorted points, extended by zero to all field and RV tuples. -/
abbrev extendFormByZero {k r : ℕ} {W : Type*} [Zero W]
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (ω : A → W) (x : (Fin k → K) × (Fin r → RV0 O)) : W :=
  open Classical in
  if h : mixedPoint x.1 x.2 ∈ A then ω ⟨_, h⟩ else 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The extension vanishes at every point outside the carrier. -/
@[simp]
theorem extendFormByZero_of_not_mem {k r : ℕ} {W : Type*} [Zero W]
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (ω : A → W) (x : (Fin k → K) × (Fin r → RV0 O)) (hx : mixedPoint x.1 x.2 ∉ A) :
    extendFormByZero ω x = 0 :=
  dite_eq_right hx

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The zero extension recovers the form at a point of the carrier. -/
theorem extendFormByZero_eq {k r : ℕ} {W : Type*} [Zero W]
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (ω : A → W) (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
    (hx : x ∈ A) : extendFormByZero ω (x .vf, x .rv) = ω ⟨x, hx⟩ := by
  have h : mixedPoint (x .vf) (x .rv) ∈ A := by rwa [mixedPoint_eta]
  exact (dite_eq_left h).trans (congrArg ω (Subtype.ext (mixedPoint_eta x)))

/-- The restricted graph of the zero extension is definable using the same RV representatives. -/
theorem mixedPred_extendFormByZero {S : SortedSubstructure M₀} {k r : ℕ} {W : Type*} [Zero W]
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (ω : A → W) (ρ : RV0 O → W)
    (hg : DefinableRelation M₀ S.carrier
      (fun (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
        (y : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : x ∈ A, ρ (y .rv 0) = ω ⟨x, h⟩)) :
    MixedPred (J := L) S (I := Fin k) (R := Fin r ⊕ Fin 1)
      (fun v t => mixedPoint v (t ∘ Sum.inl) ∈ A ∧
        ρ (t (Sum.inr 0)) = extendFormByZero ω (v, t ∘ Sum.inl)) := by
  refine (IntegrationTCVF.Section4.mixedPred_of_definableRelation_rv hg).congr fun v t => ?_
  have hext (h : mixedPoint v (t ∘ Sum.inl) ∈ A) :
      extendFormByZero ω (v, t ∘ Sum.inl) = ω ⟨_, h⟩ := dite_eq_left h
  exact ⟨fun ⟨h, he⟩ => ⟨h, he.trans (hext h).symm⟩,
    fun ⟨h, he⟩ => ⟨h, he.trans (hext h)⟩⟩

/-- The volume form of an object of `μVF[k]`, extended by `0` off its points. -/
@[expose]
def MuVFObject.formExt {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    (x : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O)) : RV0 O :=
  IntegrationTCVF.Section4.extendFormByZero 𝒜.form x

theorem MuVFObject.formExt_of_mem {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    {v : Fin k → K} {t : Fin 𝒜.rvArity → RV0 O} (h : mixedPoint v t ∈ 𝒜.carrier) :
    MuVFObject.formExt 𝒜 (v, t) = 𝒜.form ⟨_, h⟩ :=
  dite_eq_left h

theorem MuVFObject.formExt_eq {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin 𝒜.rvArity)))
    (hx : x ∈ 𝒜.carrier) : MuVFObject.formExt 𝒜 (x .vf, x .rv) = 𝒜.form ⟨x, hx⟩ :=
  IntegrationTCVF.Section4.extendFormByZero_eq 𝒜.form x hx

/-- The graph of the volume form, on the points of the object, is definable. -/
theorem MuVFObject.mixedPred_formExt {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin 𝒜.rvArity ⊕ Fin 1)
      (fun v t => mixedPoint v (t ∘ Sum.inl) ∈ 𝒜.carrier ∧
        t (Sum.inr 0) = MuVFObject.formExt 𝒜 (v, t ∘ Sum.inl)) :=
  IntegrationTCVF.Section4.mixedPred_extendFormByZero 𝒜.form id 𝒜.form_graph

/-- The graph of `x ↦ (x, ω(x))` on the points of an object of `μVF[k]` is definable. -/
theorem MuVFObject.mixedPred_graph_formGraph {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k) :
    MixedPred (O := O) (J := L) (P := P) S
      (GraphOn (fromSorted 𝒜.carrier) (formGraph (MuVFObject.formExt 𝒜))) := by
  have h1 := (((MuVFObject.mixedPred_formExt 𝒜).comap Sum.inl
    (Sum.elim Sum.inl fun _ => Sum.inr (Fin.last 𝒜.rvArity))).and
    ((MixedPred.iInter fun i : Fin k => MixedPred.eq_vf (S := S)
      (R := Fin 𝒜.rvArity ⊕ Fin (𝒜.rvArity + 1)) (Sum.inl i) (Sum.inr i)).and
      (MixedPred.iInter fun j : Fin 𝒜.rvArity => MixedPred.eq_rv (S := S) (I := Fin k ⊕ Fin k)
        (Sum.inl j) (Sum.inr (Fin.castSucc j)))))
  refine h1.congr fun v t => ?_
  constructor
  · rintro ⟨⟨hA, hl⟩, hv, ht⟩
    refine ⟨hA, Prod.ext (funext fun i => hv i) (funext fun j => Fin.lastCases ?_ (fun j => ?_) j)⟩
    · have hl' : t (Sum.inr (Fin.last _)) = MuVFObject.formExt 𝒜 (v ∘ Sum.inl, t ∘ Sum.inl) := hl
      simpa [formGraph, Fin.snoc_last] using hl'.symm
    · simpa [formGraph, Fin.snoc_castSucc] using ht j
  · rintro ⟨hA, he⟩
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    refine ⟨⟨hA, ?_⟩, fun i => congrFun h1 i, fun j => ?_⟩
    · have := congrFun h2 (Fin.last _)
      simp only [formGraph, Fin.snoc_last] at this
      exact this.symm
    · have := congrFun h2 (Fin.castSucc j)
      simpa [formGraph, Fin.snoc_castSucc] using this

/-- The object `(A_ω, ω)` of `μVF[k]`: the volume form read at the last `RV`-coordinate. -/
@[expose]
def MuVFObject.formGraphObject {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k) :
    MuVFObject M₀ S k where
  rvArity := 𝒜.rvArity + 1
  carrier := toSorted (formGraph (MuVFObject.formExt 𝒜) '' fromSorted 𝒜.carrier)
  definable := (mixedPred_image (MuVFObject.mixedPred_graph_formGraph 𝒜)).to_set
  dimension := ambient_vf_dimension_bound _
  finiteFibers b := by
    refine ((𝒜.finiteFibers b).image fun t => Fin.snoc t (MuVFObject.formExt 𝒜 (b, t))).subset ?_
    rintro r ⟨x, ⟨y, hy, he⟩, hxr⟩
    have h1 : y.1 = b := (congrArg Prod.fst he).trans (congrArg Prod.fst hxr)
    have h2 : Fin.snoc y.2 (MuVFObject.formExt 𝒜 y) = r :=
      (congrArg Prod.snd he).trans (congrArg Prod.snd hxr)
    refine ⟨y.2, ⟨mixedPoint y.1 y.2, hy, by rw [← h1]; rfl⟩, ?_⟩
    rw [← h2, ← h1]
  form x := x.1 .rv (Fin.last 𝒜.rvArity)
  form_ne_zero x := by
    obtain ⟨y, hy, he⟩ := x.2
    have h : x.1 .rv (Fin.last 𝒜.rvArity) = MuVFObject.formExt 𝒜 y := by
      rw [← show (formGraph (MuVFObject.formExt 𝒜) y).2 = x.1 .rv from congrArg Prod.snd he]
      simp [formGraph]
    change x.1 .rv (Fin.last 𝒜.rvArity) ≠ 0
    rw [h, show y = (y.1, y.2) from rfl, MuVFObject.formExt_of_mem 𝒜 hy]
    exact 𝒜.form_ne_zero _
  form_graph := (definableRelation_of_mixedPred_rv
    (Q := fun v t s => (v, t) ∈ formGraph (MuVFObject.formExt 𝒜) '' fromSorted 𝒜.carrier ∧
      s = t (Fin.last 𝒜.rvArity))
    (((mixedPred_image (MuVFObject.mixedPred_graph_formGraph 𝒜)).comap id Sum.inl).and
      (MixedPred.eq_rv _ _))).congr fun _ _ => ⟨fun ⟨h, he⟩ => ⟨h, he⟩, fun ⟨h, he⟩ => ⟨h, he⟩⟩

/-- **Remark 4.17**: an object `(A, ω)` of `μVF[k]` is isomorphic to `(A_ω, ω)`, by
`x ↦ (x, ω(x))`. -/
@[expose]
def MuVFObject.formGraphHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    (𝒜 : MuVFObject M₀ S k) : 𝒜.Hom (MuVFObject.formGraphObject 𝒜) :=
  (IntegrationTCVF.Section4.isUnimodularOn_of_fst I.toVFDimensionInputs I.reg
      (formGraph_injective _).injOn
      (MuVFObject.mixedPred_graph_formGraph 𝒜)
      fun _ _ => rfl).toHom rfl fun x hx y hy hxy => by
    subst hxy
    rw [← MuVFObject.formExt_eq 𝒜 x hx]
    exact (Fin.snoc_last (α := fun _ => RV0 O) _ _).symm

end IntegrationTCVF.Section4
