module

public import TCVFSection4.Definability

/-!
# Terminology 4.2 · Proper covariant maps

`IsProperCovariant` records the following properties of an ambient map `f` on a set
`A ⊆ VF^n × RV^m`.

* `A_VF` and `f(A)_VF` are bounded, and `A_RV` and `f(A)_RV` are doubly bounded.
* Every nonempty `VF`-fiber `f_t`, indexed by `t = (s, s')` in `fiberIndex A f`, is
  `(α_t, β_t)`-covariant, with `α_t`-invariant domain and `β_t`-invariant range.
  The functions giving `α_t, β_t ∈ |Γ|` have graphs definable with ambient parameters
  (`ValueGraphDefinable` on `fiberIndex A f`).

Terminology 4.2 also gives the following consequences.

* `IsProperCovariant.exists_uniform` uses Lemma 2.31 to give one `γ ∈ |Γ|` and, for each
  nonempty fiber, a target radius `β ∈ |Γ|`. The fiber map is `(γ, β)`-covariant and its domain
  and range are `γ`-invariant. With source and target radius graphs definable over `S`,
  `IsProperCovariant.exists_uniform_definable` in `DiamondHomCovariance` gives an
  `S`-definable `γ` and retains the specified target radii.
* `doublyBounded_ran_of_isClosed`: if every `A_t` is closed and the `RV`-coordinates of `f(A)` are
  nonzero, the double boundedness of `f(A)_RV` follows from the other conditions. The radii
  `α_t` read at the points of `A` form an `𝔬`-partition of `A`; by Lemma 2.35 its values are
  bounded away from `∞` by some `γ`, so each `|vrv(f(·)_RV)|` is constant on the open polydiscs
  of radius `γ`, and Lemma 2.33 bounds it.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

section Index

variable {K : Type*} [Field K] {O : ValuationSubring K} {n n' m m' : ℕ}

/-- The first block `s` of `t = (s, s') ∈ RV^{m + m'}`. -/
@[expose]
def leftPart (u : Fin (m + m') → RV0 O) : Fin m → RV0 O :=
  ((Fin.appendEquiv m m').symm u).1

/-- The second block `s'` of `t = (s, s') ∈ RV^{m + m'}`. -/
@[expose]
def rightPart (u : Fin (m + m') → RV0 O) : Fin m' → RV0 O :=
  ((Fin.appendEquiv m m').symm u).2

@[simp]
theorem leftPart_append (s : Fin m → RV0 O) (s' : Fin m' → RV0 O) :
    leftPart (Fin.append s s') = s :=
  congrArg Prod.fst ((Fin.appendEquiv m m').symm_apply_apply (s, s'))

@[simp]
theorem rightPart_append (s : Fin m → RV0 O) (s' : Fin m' → RV0 O) :
    rightPart (Fin.append s s') = s' :=
  congrArg Prod.snd ((Fin.appendEquiv m m').symm_apply_apply (s, s'))

/-- The indices `t = (s, s')` of the nonempty `VF`-fibers of `f` on `A`, that is `f_RV`. -/
@[expose]
def fiberIndex (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)) :
    Set (Fin (m + m') → RV0 O) :=
  {u | (fiberDom A f (leftPart u) (rightPart u)).Nonempty}

/-- `f_RV` is doubly bounded when `A_RV` and `f(A)_RV` are. -/
theorem isDoublyBoundedRV_fiberIndex {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : IsDoublyBoundedRV O (Prod.snd '' A)) (hB : IsDoublyBoundedRV O (Prod.snd '' (f '' A))) :
    IsDoublyBoundedRV O (fiberIndex A f) := by
  obtain ⟨γ₁, hγ₁, h₁⟩ := (isDoublyBoundedRV_iff _).mp hA
  obtain ⟨γ₂, hγ₂, h₂⟩ := (isDoublyBoundedRV_iff _).mp hB
  have hγ : min γ₁ γ₂ ≠ 0 := (lt_min (zero_lt_iff.mpr hγ₁) (zero_lt_iff.mpr hγ₂)).ne'
  refine (isDoublyBoundedRV_iff _).mpr ⟨min γ₁ γ₂, hγ, ?_⟩
  rintro u ⟨a, haA, hfa⟩ j
  have bound : ∀ {γ x : O.ValueGroup}, γ ≠ 0 → γ ≤ x ∧ x ≤ γ⁻¹ →
      min γ₁ γ₂ ≤ γ → min γ₁ γ₂ ≤ x ∧ x ≤ (min γ₁ γ₂)⁻¹ := fun hγ0 hx hle =>
    ⟨hle.trans hx.1, hx.2.trans (inv_anti₀ (zero_lt_iff.mpr hγ) hle)⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact bound hγ₁ (h₁ _ ⟨_, haA, rfl⟩ i) (min_le_left _ _)
  · have h := h₂ _ ⟨f (a, leftPart u), ⟨_, haA, rfl⟩, rfl⟩ i
    rw [hfa] at h
    exact bound hγ₂ h (min_le_right _ _)

end Index

section Proper

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} (P : E → RV0 O → RV0 O) {n n' m m' : ℕ}

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

/-- Terminology 4.2: `f : A → f(A)` is proper covariant. -/
structure IsProperCovariant (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)) : Prop where
  bounded_dom : IsBoundedVF O (Prod.fst '' A)
  bounded_ran : IsBoundedVF O (Prod.fst '' (f '' A))
  doublyBounded_dom : IsDoublyBoundedRV O (Prod.snd '' A)
  doublyBounded_ran : IsDoublyBoundedRV O (Prod.snd '' (f '' A))
  /-- The radii `α_t`, `β_t`, given by functions of `t` whose graphs are definable
  with ambient parameters. -/
  radii : ∃ α β : (Fin (m + m') → RV0 O) → O.ValueGroup,
    ValueGraphDefinable (L := L) O P (fiberIndex A f) α ∧
    ValueGraphDefinable (L := L) O P (fiberIndex A f) β ∧
    ∀ u ∈ fiberIndex A f, α u ≠ 0 ∧ β u ≠ 0 ∧
      IsCovariant O (fun _ => α u) (fun _ => β u) (fiberDom A f (leftPart u) (rightPart u))
        (fiberMap f (leftPart u)) ∧
      IsInvariant O (fun _ => α u) (fiberDom A f (leftPart u) (rightPart u)) ∧
      IsInvariant O (fun _ => β u) (fiberRan A f (leftPart u) (rightPart u))

variable {O P} {F : OrderedFieldTerms L}

/-- **Terminology 4.2.** For a proper covariant map there is one radius `γ ∈ |Γ|` making
the domain and range of each nonempty field fiber `γ`-invariant. For each such fiber
there exists a target radius `β ∈ |Γ|` for which the fiber map is `(γ, β)`-covariant. -/
theorem IsProperCovariant.exists_uniform (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (h : IsProperCovariant (L := L) O P A f) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ s s', (fiberDom A f s s').Nonempty →
      ∃ β : O.ValueGroup, β ≠ 0 ∧
        IsCovariant O (fun _ => γ) (fun _ => β) (fiberDom A f s s') (fiberMap f s) ∧
        IsInvariant O (fun _ => γ) (fiberDom A f s s') ∧
        IsInvariant O (fun _ => γ) (fiberRan A f s s') := by
  obtain ⟨α, β, hα, hβ, hr⟩ := h.radii
  have hU := isDoublyBoundedRV_fiberIndex h.doublyBounded_dom h.doublyBounded_ran
  obtain ⟨δ₁, hδ₁, hb₁⟩ := I.value_bound _ α hU (fun u hu => (hr u hu).1) hα
  obtain ⟨δ₂, hδ₂, hb₂⟩ := I.value_bound _ β hU (fun u hu => (hr u hu).2.1) hβ
  refine ⟨min δ₁ δ₂, (lt_min (zero_lt_iff.mpr hδ₁) (zero_lt_iff.mpr hδ₂)).ne', ?_⟩
  intro s s' hne
  have hu : Fin.append s s' ∈ fiberIndex A f := by
    simp only [fiberIndex, mem_ofPred_eq, leftPart_append, rightPart_append]
    exact hne
  obtain ⟨-, hβ0, hcov, hdom, hran⟩ := hr _ hu
  simp only [leftPart_append, rightPart_append] at hcov hdom hran
  have h₁ : min δ₁ δ₂ ≤ α (Fin.append s s') :=
    (min_le_left _ _).trans (hb₁ _ ⟨_, hu, rfl⟩ ()).1
  have h₂ : min δ₁ δ₂ ≤ β (Fin.append s s') :=
    (min_le_right _ _).trans (hb₂ _ ⟨_, hu, rfl⟩ ()).1
  exact ⟨β (Fin.append s s'), hβ0, hcov.mono (fun _ => h₁) (fun _ => le_rfl),
    hdom.mono fun _ => h₁, hran.mono fun _ => h₂⟩

end Proper

section Closed

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {n n' m m' : ℕ} {F : OrderedFieldTerms L}

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

theorem image_fst_eq {X Y : Type*} (A : Set (X × Y)) :
    Prod.fst '' A = {a | ∃ t, (a, t) ∈ A} := by
  ext a
  simp

theorem image_snd_eq {X Y : Type*} (A : Set (X × Y)) :
    Prod.snd '' A = {t | ∃ a, (a, t) ∈ A} := by
  ext t
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reindexing a tuple of `RV`-coordinates as `(s, s', r) ↦ (Fin.append s s', r)`. -/
theorem comp_snoc_append {X : Type*} (t : Fin m ⊕ (Fin m' ⊕ Unit) → X) :
    t ∘ (Fin.snoc (Fin.append (Sum.inl : Fin m → Fin m ⊕ (Fin m' ⊕ Unit)) (Sum.inr ∘ Sum.inl))
      (Sum.inr (Sum.inr ())) : Fin (m + m' + 1) → Fin m ⊕ (Fin m' ⊕ Unit)) =
      Fin.snoc (Fin.append (t ∘ Sum.inl) (t ∘ Sum.inr ∘ Sum.inl)) (t (Sum.inr (Sum.inr ()))) := by
  rw [Fin.comp_snoc]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

/-- **Terminology 4.2**: if every `A_t` is closed and the `RV`-coordinates of `f(A)` are nonzero,
then `f(A)_RV` is doubly bounded as soon as `A_VF` is bounded, `A_RV` is doubly bounded and the
domains of the `VF`-fibers of `f` are invariant for definable radii `α_t ∈ |Γ|`. -/
theorem doublyBounded_ran_of_isClosed (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f)
    (hbA : IsBoundedVF O (Prod.fst '' A)) (hdbA : IsDoublyBoundedRV O (Prod.snd '' A))
    (hclosed : ∀ t, IsClosed (vfFiber A t)) (hnz : ∀ x ∈ A, ∀ j, (f x).2 j ≠ 0)
    {α : (Fin (m + m') → RV0 O) → O.ValueGroup}
    (hα : ValueGraphDefinable (L := L) O P (fiberIndex A f) α)
    (hαr : ∀ u ∈ fiberIndex A f, α u ≠ 0 ∧
      IsInvariant O (fun _ => α u) (fiberDom A f (leftPart u) (rightPart u))) :
    IsDoublyBoundedRV O (Prod.snd '' (f '' A)) := by
  classical
  have hmem : ∀ x ∈ A, Fin.append x.2 (f x).2 ∈ fiberIndex A f := fun x hx => by
    simp only [fiberIndex, mem_ofPred_eq, leftPart_append, rightPart_append]
    exact ⟨x.1, hx, rfl⟩
  -- points of `A` in the polydisc of radius `α_t` around `x` have the same `RV`-image
  have hsame : ∀ x ∈ A, ∀ y ∈ A, y.2 = x.2 → y.1 ∈ openPolydisc O x.1 (α (Fin.append x.2 (f x).2)) →
      (f y).2 = (f x).2 := by
    intro x hx y hy hyx hxy
    obtain ⟨hα0, hinv⟩ := hαr _ (hmem x hx)
    simp only [leftPart_append, rightPart_append] at hinv
    have hyd := (isInvariant_const_iff hα0).mp hinv x.1 ⟨hx, rfl⟩ hxy
    have hy' : y = (y.1, x.2) := Prod.ext rfl hyx
    rw [hy']
    exact hyd.2
  let p : (Fin n → K) × (Fin m → RV0 O) → O.ValueGroup := fun x => α (Fin.append x.2 (f x).2)
  have hp : IsOPartition O A p := by
    refine ⟨fun x hx => (hαr _ (hmem x hx)).1, fun x hx y hy hyx hxy => ?_⟩
    simp only [p, hyx, hsame x hx y hy hyx hxy]
  -- the graph of `p`
  have hpdef : MixedValueGraphDefinable (L := L) O P A p := by
    refine mixedValueGraphDefinable_of_mixedPred ?_
    have hgraph : MixedPred ⊤ₛ (I := Fin (n + 1) ⊕ Fin n') (R := Fin m ⊕ (Fin m' ⊕ Unit))
        (fun v t => f (v ∘ Sum.inl ∘ Fin.castSucc, t ∘ Sum.inl) =
            (v ∘ Sum.inr, t ∘ Sum.inr ∘ Sum.inl) ∧
          t (Sum.inr (Sum.inr ())) = rv O (v (Sum.inl (Fin.last n))) ∧
          t ∘ (Fin.snoc (Fin.append (Sum.inl : Fin m → Fin m ⊕ (Fin m' ⊕ Unit)) (Sum.inr ∘ Sum.inl))
            (Sum.inr (Sum.inr ())) : Fin (m + m' + 1) → Fin m ⊕ (Fin m' ⊕ Unit)) ∈
            {w : Fin (m + m' + 1) → RV0 O | Fin.init w ∈ fiberIndex A f ∧
              unsignedValue O (w (Fin.last _)) = α (Fin.init w)}) :=
      (hf.comap (Sum.elim (Sum.inl ∘ Fin.castSucc) Sum.inr)
        (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))).and
        ((mixedPred_rv_eq _ _).and (mixedPred_of_isRVSet (S := ⊤ₛ)
          (D := {w : Fin (m + m' + 1) → RV0 O | Fin.init w ∈ fiberIndex A f ∧
            unsignedValue O (w (Fin.last _)) = α (Fin.init w)}) hα _))
    refine ((hA.comap Fin.castSucc id).and hgraph.exists_mixed).congr fun v t => ?_
    refine and_congr_right fun hvA => ?_
    constructor
    swap
    · intro hv
      refine ⟨(f (v ∘ Fin.castSucc, t)).1, Sum.elim (f (v ∘ Fin.castSucc, t)).2
        (fun _ => rv O (v (Fin.last n))), rfl, rfl, ?_⟩
      rw [comp_snoc_append]
      change Fin.init (Fin.snoc _ _ : Fin (m + m' + 1) → RV0 O) ∈ fiberIndex A f ∧
        unsignedValue O ((Fin.snoc _ _ : Fin (m + m' + 1) → RV0 O) (Fin.last _)) =
          α (Fin.init (Fin.snoc _ _ : Fin (m + m' + 1) → RV0 O))
      rw [Fin.init_snoc, Fin.snoc_last]
      refine ⟨hmem _ hvA, ?_⟩
      change unsignedValue O (rv O _) = _
      rw [unsignedValue_rv]
      exact hv
    · rintro ⟨b, z, hfz, hz, hzα⟩
      rw [comp_snoc_append] at hzα
      change Fin.init (Fin.snoc _ _ : Fin (m + m' + 1) → RV0 O) ∈ fiberIndex A f ∧
        unsignedValue O ((Fin.snoc _ _ : Fin (m + m' + 1) → RV0 O) (Fin.last _)) =
          α (Fin.init (Fin.snoc _ _ : Fin (m + m' + 1) → RV0 O)) at hzα
      rw [Fin.init_snoc, Fin.snoc_last] at hzα
      simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hz hfz
      have h2 : (f (v ∘ Fin.castSucc, t)).2 = fun i => z (Sum.inl i) :=
        congrArg Prod.snd hfz
      change O.valuation (v (Fin.last n)) = α (Fin.append t (f (v ∘ Fin.castSucc, t)).2)
      rw [h2, ← unsignedValue_rv, ← hz]
      exact hzα.2
  -- Lemma 2.35
  obtain ⟨γ, hγ, hγb⟩ := I.partition_bound A p hp hpdef
    (fun t _ => ⟨hclosed t, by
      obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hbA
      exact (isBoundedVF_iff _).mpr ⟨β, hβ, fun a ha i => hb a ⟨(a, t), ha, rfl⟩ i⟩⟩)
    (by rw [← image_snd_eq]; exact hdbA)
  have hγp : ∀ x ∈ A, γ ≤ p x := fun x hx => (hγb _ ⟨x, hx, rfl⟩ ()).1
  -- Lemma 2.33, coordinatewise
  have hcoord : ∀ j : Fin m', ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ x ∈ A,
      δ ≤ unsignedValue O ((f x).2 j) ∧ unsignedValue O ((f x).2 j) ≤ δ⁻¹ := by
    intro j
    let g : (Fin n → K) × (Fin m → RV0 O) → O.ValueGroup := fun x => unsignedValue O ((f x).2 j)
    have hgdef : MixedValueGraphDefinable (L := L) O P A g := by
      refine mixedValueGraphDefinable_of_mixedPred ?_
      have hgraph : MixedPred ⊤ₛ (I := Fin (n + 1) ⊕ Fin n') (R := Fin m ⊕ (Fin m' ⊕ Unit))
          (fun v t => f (v ∘ Sum.inl ∘ Fin.castSucc, t ∘ Sum.inl) =
              (v ∘ Sum.inr, t ∘ Sum.inr ∘ Sum.inl) ∧
            t (Sum.inr (Sum.inr ())) = rv O (v (Sum.inl (Fin.last n))) ∧
            unsignedValue O (t (Sum.inr (Sum.inr ()))) =
              unsignedValue O (t (Sum.inr (Sum.inl j)))) :=
        (hf.comap (Sum.elim (Sum.inl ∘ Fin.castSucc) Sum.inr)
          (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))).and
          ((mixedPred_rv_eq _ _).and (mixedPred_unsignedValue_eq _ _))
      refine ((hA.comap Fin.castSucc id).and hgraph.exists_mixed).congr fun v t => ?_
      refine and_congr_right fun _ => ?_
      constructor
      swap
      · intro hv
        refine ⟨(f (v ∘ Fin.castSucc, t)).1, Sum.elim (f (v ∘ Fin.castSucc, t)).2
          (fun _ => rv O (v (Fin.last n))), rfl, rfl, ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, unsignedValue_rv]
        exact hv
      · rintro ⟨b, z, hfz, hz, hzv⟩
        simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hz hzv hfz
        have h2 : (f (v ∘ Fin.castSucc, t)).2 = fun i => z (Sum.inl i) := congrArg Prod.snd hfz
        change O.valuation (v (Fin.last n)) = unsignedValue O ((f (v ∘ Fin.castSucc, t)).2 j)
        rw [h2, ← unsignedValue_rv, ← hz]
        exact hzv
    have hconst : ∀ t, IsConstOnDiscs {a | (a, t) ∈ A} γ (fun a => g (a, t)) := by
      intro t a ha b hb hab
      have := hsame (a, t) ha (b, t) hb rfl (openPolydisc_mono a (hγp _ ha) hab)
      simp only [g, this]
    obtain ⟨δ, hδ, hδb⟩ := I.const_bound A g γ hγ
      (fun x hx => unsignedValue_ne_zero O (hnz x hx j)) hconst hgdef
      (by rw [← image_fst_eq]; exact hbA) (by rw [← image_snd_eq]; exact hdbA)
    exact ⟨δ, hδ, fun x hx => hδb _ ⟨x, hx, rfl⟩ ()⟩
  choose δ hδ hδb using hcoord
  let D : Finset O.ValueGroup := insert 1 (Finset.univ.image δ)
  have hDne : D.Nonempty := Finset.insert_nonempty _ _
  have hD0 : D.min' hDne ≠ 0 := by
    have hm := D.min'_mem hDne
    simp only [D, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with h | ⟨j, h⟩
    · rw [h]
      exact one_ne_zero
    · rw [← h]
      exact hδ j
  refine (isDoublyBoundedRV_iff _).mpr ⟨D.min' hDne, hD0, ?_⟩
  rintro s ⟨y, ⟨x, hx, rfl⟩, rfl⟩ j
  have hle : D.min' hDne ≤ δ j := D.min'_le _ (by simp [D])
  exact ⟨hle.trans (hδb j x hx).1,
    (hδb j x hx).2.trans (inv_anti₀ (zero_lt_iff.mpr hD0) hle)⟩

end Closed

end IntegrationTCVF.Section4
