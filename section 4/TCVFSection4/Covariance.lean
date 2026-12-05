module

public import TCVFSection2.OPartition
public import TCVFSection2.AdjustC1
public import Section2.DiscCodes

/-!
# Definition 4.1 and Terminology 4.2 · Covariance and invariance

For `γ ∈ |Γ|_∞` let `π_γ : VF → VF / 𝔪_γ` be the natural map, where `𝔪_γ` is the open disc of
radius `γ` around `0` and `𝔪_∞ = 0`. In Lean's multiplicative value group `∞` is `0` and the
order is reversed, so `π_γ(x) = π_γ(y)` reads `v(x - y) < γ ∨ x = y` (`SameClass`); for
`γ ≠ 0` the second disjunct is redundant.

Definition 4.1:
* `f : A → B`, `A ⊆ VF^n`, `B ⊆ VF^m`, is `(α, β)`-covariant if it `(π_α, π_β)`-contracts, that
  is, `π_α(a) = π_α(b)` implies `π_β(f(a)) = π_β(f(b))` for `a, b ∈ A` (`IsCovariant`);
* `A ⊆ VF^n` is `α`-invariant if its characteristic function is `(α, 0)`-covariant
  (`IsInvariant`; `isInvariant_iff`: `A` is a union of classes of `π_α`);
* for sets with `RV`-coordinates, every `VF`-fiber of `f`, a map `f_{(s,s')}` with domain
  `{a : (a, s) ∈ A, f(a, s)_RV = s'}` (`fiberDom`), is covariant for some radii
  (`IsCovariantMixed`), and a set is invariant when every `VF`-fiber is (`IsInvariantMixed`).

Terminology 4.2:
* `(∞, ∞)`-covariance and `∞`-invariance are vacuous (`isCovariant_infty`, `isInvariant_infty`);
* `f` is *proper covariant* (`IsProperCovariant`) if `A_VF`, `f(A)_VF` are bounded, `A_RV`,
  `f(A)_RV` are doubly bounded and every `VF`-fiber `f_t` is `(α_t, β_t)`-covariant with
  `α_t`-invariant domain and `β_t`-invariant range, for radii `α_t, β_t ∈ |Γ|` that depend on `t`
  through functions whose graphs are definable with parameters (the paper's "`t`-definable");
* a set is *proper invariant* (`IsProperInvariant`) if its projection to the `RV`-coordinates is
  proper covariant. The terminology leaves the reading for a map without `VF`-coordinates to the
  reader; here it is: `A_VF` is bounded, `A_RV` is doubly bounded and all `VF`-fibers `A_t` are
  `γ`-invariant for one `γ ∈ |Γ|`. Then `A` is `δ`-invariant for every smaller radius `δ`
  (`IsProperInvariant.invariant_of_le`), the paper's "for all sufficiently large `γ`".

Lemma 4.4 is proved here directly from this reading (`IsProperInvariant.inter`,
`IsProperInvariant.diff`, `IsProperInvariant.rvHull_diff`): the `RV`-hull of a `γ`-invariant set
is `γ`-invariant (`isInvariant_rvHull_fiber`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 IntegrationTCVF.Section2 Set

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-! ### The maps `π_γ` -/

/-- `π_γ(x) = π_γ(y)` for the natural map `π_γ : VF → VF / 𝔪_γ` of Definition 4.1, with
`𝔪_∞ = 0` (`γ = 0` in Lean's multiplicative value group). -/
@[expose]
def SameClass (γ : O.ValueGroup) (x y : K) : Prop :=
  O.valuation (x - y) < γ ∨ x = y

variable {O}

theorem sameClass_refl (γ : O.ValueGroup) (x : K) : SameClass O γ x x :=
  Or.inr rfl

theorem SameClass.symm {γ : O.ValueGroup} {x y : K} (h : SameClass O γ x y) :
    SameClass O γ y x := by
  rcases h with h | h
  · left
    rwa [← neg_sub, Valuation.map_neg]
  · exact Or.inr h.symm

theorem SameClass.trans {γ : O.ValueGroup} {x y z : K} (h : SameClass O γ x y)
    (h' : SameClass O γ y z) : SameClass O γ x z := by
  rcases h with h | rfl
  · rcases h' with h' | rfl
    · left
      have hs : x - z = (x - y) + (y - z) := by ring
      rw [hs]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h h')
    · exact Or.inl h
  · exact h'

theorem SameClass.mono {γ δ : O.ValueGroup} {x y : K} (h : SameClass O γ x y) (hγδ : γ ≤ δ) :
    SameClass O δ x y :=
  h.imp (fun h => h.trans_le hγδ) id

theorem sameClass_iff {γ : O.ValueGroup} (hγ : γ ≠ 0) {x y : K} :
    SameClass O γ x y ↔ O.valuation (x - y) < γ := by
  refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
  rw [h, sub_self, map_zero]
  exact zero_lt_iff.mpr hγ

theorem sameClass_zero {x y : K} : SameClass O 0 x y ↔ x = y := by
  refine ⟨fun h => h.elim (fun h => absurd h (not_lt_zero (a := O.valuation (x - y)))) id,
    Or.inr⟩

/-- A perturbation of value smaller than the reference value preserves the leading term. -/
theorem rv_eq_of_valuation_sub_lt {a b : K}
    (h : O.valuation (a - b) < O.valuation b) : rv O a = rv O b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  exact (rv_eq_rv_iff_valuation O hb).mpr h

/-- Two tuples have the same image under `π_γ` in every coordinate exactly when one lies in the
open polydisc of radius `γ` around the other. -/
theorem forall_sameClass_iff {n : Type*} {γ : O.ValueGroup} (hγ : γ ≠ 0) {a b : n → K} :
    (∀ i, SameClass O γ (a i) (b i)) ↔ b ∈ openPolydisc O a γ := by
  simp only [sameClass_iff hγ, mem_openPolydisc]
  refine forall_congr' fun i => ?_
  rw [← neg_sub, Valuation.map_neg]

/-! ### Definition 4.1 -/

section Definition

variable (O)

/-- Definition 4.1: `f` is `(α, β)`-covariant on `D`, that is, it `(π_α, π_β)`-contracts. -/
@[expose]
def IsCovariant {n n' : Type*} (α : n → O.ValueGroup) (β : n' → O.ValueGroup)
    (D : Set (n → K)) (f : (n → K) → n' → K) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, (∀ i, SameClass O (α i) (a i) (b i)) →
    ∀ j, SameClass O (β j) (f a j) (f b j)

/-- Definition 4.1: `D` is `α`-invariant if its characteristic function is `(α, 0)`-covariant
(the radius `0` of the paper is `1` here). -/
@[expose]
def IsInvariant {n : Type*} (α : n → O.ValueGroup) (D : Set (n → K)) : Prop :=
  IsCovariant O α (fun _ : Unit => (1 : O.ValueGroup)) univ
    (fun a _ => D.indicator (fun _ => (1 : K)) a)

end Definition

variable {n n' : Type*}

/-- `D` is `α`-invariant exactly when `π_α(a) = π_α(b)` implies `a ∈ D ↔ b ∈ D`. -/
theorem isInvariant_iff {α : n → O.ValueGroup} {D : Set (n → K)} :
    IsInvariant O α D ↔
      ∀ a b, (∀ i, SameClass O (α i) (a i) (b i)) → (a ∈ D ↔ b ∈ D) := by
  have key : ∀ a b : n → K, SameClass O 1 (D.indicator (fun _ => (1 : K)) a)
      (D.indicator (fun _ => (1 : K)) b) ↔ (a ∈ D ↔ b ∈ D) := by
    intro a b
    by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;>
      simp [SameClass, Set.indicator_of_mem, Set.indicator_of_notMem, ha, hb]
  refine ⟨fun h a b hab => (key a b).mp (h a trivial b trivial hab ()), fun h a _ b _ hab _ =>
    (key a b).mpr (h a b hab)⟩

/-- A smaller radius gives a weaker condition. -/
theorem IsInvariant.mono {α δ : n → O.ValueGroup} {D : Set (n → K)} (h : IsInvariant O α D)
    (hδ : ∀ i, δ i ≤ α i) : IsInvariant O δ D :=
  isInvariant_iff.mpr fun a b hab =>
    isInvariant_iff.mp h a b fun i => (hab i).mono (hδ i)

theorem IsCovariant.mono {α δ : n → O.ValueGroup} {β β' : n' → O.ValueGroup} {D : Set (n → K)}
    {f : (n → K) → n' → K} (h : IsCovariant O α β D f) (hδ : ∀ i, δ i ≤ α i)
    (hβ : ∀ j, β j ≤ β' j) : IsCovariant O δ β' D f :=
  fun a ha b hb hab j => (h a ha b hb (fun i => (hab i).mono (hδ i)) j).mono (hβ j)

theorem IsCovariant.subset {α : n → O.ValueGroup} {β : n' → O.ValueGroup} {D D' : Set (n → K)}
    {f : (n → K) → n' → K} (h : IsCovariant O α β D f) (hD : D' ⊆ D) : IsCovariant O α β D' f :=
  fun a ha b hb => h a (hD ha) b (hD hb)

/-- Terminology 4.2: `(∞, β)`-covariance, in particular `(∞, ∞)`-covariance, is vacuous. -/
theorem isCovariant_infty (β : n' → O.ValueGroup) (D : Set (n → K)) (f : (n → K) → n' → K) :
    IsCovariant O (fun _ => 0) β D f := by
  intro a _ b _ hab j
  have : a = b := funext fun i => sameClass_zero.mp (hab i)
  subst this
  exact sameClass_refl _ _

/-- Terminology 4.2: `∞`-invariance is vacuous. -/
theorem isInvariant_infty (D : Set (n → K)) : IsInvariant O (fun _ : n => 0) D :=
  isCovariant_infty _ _ _

/-- For a radius `γ ∈ |Γ|`, `D` is `γ`-invariant exactly when it contains the open polydisc of
radius `γ` around each of its points. -/
theorem isInvariant_const_iff {γ : O.ValueGroup} (hγ : γ ≠ 0) {D : Set (n → K)} :
    IsInvariant O (fun _ : n => γ) D ↔ ∀ a ∈ D, openPolydisc O a γ ⊆ D := by
  rw [isInvariant_iff]
  constructor
  · intro h a ha b hb
    exact (h a b ((forall_sameClass_iff hγ).mpr hb)).mp ha
  · intro h a b hab
    refine ⟨fun ha => h a ha ((forall_sameClass_iff hγ).mp hab), fun hb => h b hb ?_⟩
    exact (forall_sameClass_iff hγ).mp fun i => (hab i).symm

theorem IsInvariant.compl {α : n → O.ValueGroup} {D : Set (n → K)} (h : IsInvariant O α D) :
    IsInvariant O α Dᶜ :=
  isInvariant_iff.mpr fun a b hab => not_congr (isInvariant_iff.mp h a b hab)

theorem IsInvariant.inter {α : n → O.ValueGroup} {D D' : Set (n → K)} (h : IsInvariant O α D)
    (h' : IsInvariant O α D') : IsInvariant O α (D ∩ D') :=
  isInvariant_iff.mpr fun a b hab =>
    and_congr (isInvariant_iff.mp h a b hab) (isInvariant_iff.mp h' a b hab)

theorem IsInvariant.diff {α : n → O.ValueGroup} {D D' : Set (n → K)} (h : IsInvariant O α D)
    (h' : IsInvariant O α D') : IsInvariant O α (D \ D') :=
  h.inter h'.compl

section Topology

variable [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
  [Finite n]

/-- An invariant set is open: it contains a polydisc around each of its points. -/
theorem IsInvariant.isOpen (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) {γ : O.ValueGroup} (hγ : γ ≠ 0) {D : Set (n → K)}
    (h : IsInvariant O (fun _ => γ) D) : IsOpen D := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  refine Filter.mem_of_superset ?_ ((isInvariant_const_iff hγ).mp h a ha)
  rw [openPolydisc_eq_pi]
  exact (isOpen_set_pi finite_univ fun i _ => isOpen_openDisc hO hc0 hc (a i) hγ).mem_nhds
    (fun i _ => mem_openPolydisc_self hγ a i)

/-- An invariant set is closed, since its complement is invariant. -/
theorem IsInvariant.isClosed (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) {γ : O.ValueGroup} (hγ : γ ≠ 0) {D : Set (n → K)}
    (h : IsInvariant O (fun _ => γ) D) : IsClosed D :=
  isOpen_compl_iff.mp (h.compl.isOpen hO hc0 hc hγ)

end Topology

/-! ### Sets and maps with `RV`-coordinates -/

section Mixed

variable {X X' : Type*}

/-- The `VF`-fiber `A_t` of a set with `RV`-coordinates. -/
@[expose]
def vfFiber (A : Set ((n → K) × X)) (t : X) : Set (n → K) :=
  {a | (a, t) ∈ A}

/-- The domain of the `VF`-fiber `f_{(s, s')}` of `f : A → B`. -/
@[expose]
def fiberDom (A : Set ((n → K) × X)) (f : (n → K) × X → (n' → K) × X') (s : X) (s' : X') :
    Set (n → K) :=
  {a | (a, s) ∈ A ∧ (f (a, s)).2 = s'}

/-- The `VF`-fiber map `a ↦ f(a, s)_VF`. -/
@[expose]
def fiberMap (f : (n → K) × X → (n' → K) × X') (s : X) (a : n → K) : n' → K :=
  (f (a, s)).1

/-- The range of the `VF`-fiber `f_{(s, s')}`. -/
@[expose]
def fiberRan (A : Set ((n → K) × X)) (f : (n → K) × X → (n' → K) × X') (s : X) (s' : X') :
    Set (n' → K) :=
  fiberMap f s '' fiberDom A f s s'

variable (O)

/-- Definition 4.1 for sets with `RV`-coordinates: every `VF`-fiber of `f` is
`(α_t, β_t)`-covariant for some radii. -/
@[expose]
def IsCovariantMixed (A : Set ((n → K) × X)) (f : (n → K) × X → (n' → K) × X') : Prop :=
  ∀ s s', ∃ α β, IsCovariant O α β (fiberDom A f s s') (fiberMap f s)

/-- Definition 4.1: a set with `RV`-coordinates is invariant if every `VF`-fiber is. -/
@[expose]
def IsInvariantMixed (A : Set ((n → K) × X)) : Prop :=
  ∀ t, ∃ α, IsInvariant O α (vfFiber A t)

variable {O}

/-- Terminology 4.2: pseudo covariance is vacuous. -/
theorem isCovariantMixed_pseudo (A : Set ((n → K) × X)) (f : (n → K) × X → (n' → K) × X') :
    IsCovariantMixed O A f :=
  fun _ _ => ⟨fun _ => 0, fun _ => 0, isCovariant_infty _ _ _⟩

/-- Terminology 4.2: pseudo invariance is vacuous. -/
theorem isInvariantMixed_pseudo (A : Set ((n → K) × X)) : IsInvariantMixed O A :=
  fun _ => ⟨fun _ => 0, isInvariant_infty _⟩

end Mixed

/-! ### Proper invariant sets -/

section ProperInvariant

variable {m : Type*}

variable (O) in
/-- Terminology 4.2: `A` is proper invariant: `A_VF` is bounded, `A_RV` is doubly bounded and every
`VF`-fiber `A_t` is `γ`-invariant for one radius `γ ∈ |Γ|`. -/
structure IsProperInvariant (A : Set ((n → K) × (m → RV0 O))) : Prop where
  bounded : IsBoundedVF O (Prod.fst '' A)
  doublyBounded : IsDoublyBoundedRV O (Prod.snd '' A)
  radius : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ t, IsInvariant O (fun _ : n => γ) (vfFiber A t)

variable {A B : Set ((n → K) × (m → RV0 O))}

/-- Terminology 4.2: a proper invariant set is `δ`-invariant for every radius `δ` below some `γ`
(in the paper's notation, for all sufficiently large `δ`). -/
theorem IsProperInvariant.invariant_of_le (h : IsProperInvariant O A) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ δ ≤ γ, ∀ t, IsInvariant O (fun _ : n => δ) (vfFiber A t) := by
  obtain ⟨γ, hγ, hinv⟩ := h.radius
  exact ⟨γ, hγ, fun δ hδ t => (hinv t).mono fun _ => hδ⟩

theorem IsProperInvariant.subset_bounded (h : IsProperInvariant O A) (hB : B ⊆ A)
    (hinv : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ t, IsInvariant O (fun _ : n => γ) (vfFiber B t)) :
    IsProperInvariant O B where
  bounded := by
    obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp h.bounded
    exact (isBoundedVF_iff _).mpr ⟨γ, hγ, fun a ha i => hb a (image_mono hB ha) i⟩
  doublyBounded := by
    obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp h.doublyBounded
    exact (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, fun t ht j => hb t (image_mono hB ht) j⟩
  radius := hinv

/-- Lemma 4.4: `A ∩ B` is proper invariant. -/
theorem IsProperInvariant.inter (hA : IsProperInvariant O A) (hB : IsProperInvariant O B) :
    IsProperInvariant O (A ∩ B) := by
  obtain ⟨γ, hγ, hinv⟩ := hA.radius
  obtain ⟨δ, hδ, hinv'⟩ := hB.radius
  refine hA.subset_bounded inter_subset_left ⟨min γ δ, (lt_min (zero_lt_iff.mpr hγ)
    (zero_lt_iff.mpr hδ)).ne', fun t => ?_⟩
  exact ((hinv t).mono fun _ => min_le_left γ δ).inter ((hinv' t).mono fun _ => min_le_right γ δ)

/-- Lemma 4.4: `B ∖ A` is proper invariant. -/
theorem IsProperInvariant.diff (hA : IsProperInvariant O A) (hB : IsProperInvariant O B) :
    IsProperInvariant O (B \ A) := by
  obtain ⟨γ, hγ, hinv⟩ := hA.radius
  obtain ⟨δ, hδ, hinv'⟩ := hB.radius
  refine hB.subset_bounded sdiff_subset ⟨min γ δ, (lt_min (zero_lt_iff.mpr hγ)
    (zero_lt_iff.mpr hδ)).ne', fun t => ?_⟩
  exact ((hinv' t).mono fun _ => min_le_right γ δ).diff ((hinv t).mono fun _ => min_le_left γ δ)

/-- The `RV`-hull of a `γ`-invariant fiber is `γ`-invariant: if `rv(x) = rv(y)` with `y ∈ A_t` and
`x'` is close to `x`, then `y'`, equal to `x'` in the coordinates of value below `γ` and to `y`
in the others, lies in `A_t` and has `rv(y') = rv(x')`. -/
theorem isInvariant_rvHull_fiber {γ : O.ValueGroup} (hγ : γ ≠ 0)
    (hinv : ∀ t, IsInvariant O (fun _ : n => γ) (vfFiber A t)) (t : m → RV0 O) :
    IsInvariant O (fun _ : n => γ) (vfFiber (rvHull O A) t) := by
  classical
  rw [isInvariant_const_iff hγ]
  intro x hx x' hx'
  obtain ⟨⟨y, t'⟩, hyA, hyx⟩ := hx
  obtain ⟨hy1, hy2⟩ := Prod.mk.inj hyx
  change t' = t at hy2
  subst t'
  let y' : n → K := fun i => if O.valuation (x i) < γ then x' i else y i
  have hrv : ∀ i, rv O (y i) = rv O (x i) := fun i => congrFun hy1 i
  have hy'A : y' ∈ vfFiber A t := by
    refine (isInvariant_const_iff hγ).mp (hinv t) y hyA ?_
    intro i
    by_cases hi : O.valuation (x i) < γ
    · simp only [y', hi, ite_true]
      have hvy : O.valuation (y i) = O.valuation (x i) := by
        rw [← unsignedValue_rv, hrv i, unsignedValue_rv]
      have hx'i : O.valuation (x' i) < γ := by
        have h1 : x' i = (x' i - x i) + x i := by ring
        rw [h1]
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hx' i) hi)
      have h2 : x' i - y i = x' i + -y i := by ring
      rw [h2]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt hx'i (by rw [Valuation.map_neg, hvy]; exact hi))
    · simp only [y', hi, ite_false, sub_self, map_zero]
      exact zero_lt_iff.mpr hγ
  refine ⟨(y', t), hy'A, ?_⟩
  refine Prod.ext (funext fun i => ?_) rfl
  change rv O (y' i) = rv O (x' i)
  by_cases hi : O.valuation (x i) < γ
  · simp only [y', hi, ite_true]
  · simp only [y', hi, ite_false]
    rw [hrv i]
    have hx0 : x i ≠ 0 := fun h0 => hi (by rw [h0, map_zero]; exact zero_lt_iff.mpr hγ)
    have hlt : O.valuation (x' i - x i) < O.valuation (x i) :=
      lt_of_lt_of_le (hx' i) (not_lt.mp hi)
    exact ((rv_eq_rv_iff_valuation O hx0).mpr hlt).symm

/-- The RV hull of a proper invariant set is proper invariant. -/
theorem isProperInvariant_rvHull (hA : IsProperInvariant O A) :
    IsProperInvariant O (rvHull O A) where
  bounded := by
    obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
    refine (isBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro a ⟨x, ⟨⟨y, t⟩, hyA, hyx⟩, rfl⟩ i
    have hrv : rv O (y i) = rv O (x.1 i) := congrFun (Prod.mk.inj hyx).1 i
    rw [← unsignedValue_rv, ← hrv, unsignedValue_rv]
    exact hb y ⟨_, hyA, rfl⟩ i
  doublyBounded := by
    obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
    refine (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro s ⟨x, ⟨⟨y, t⟩, hyA, hyx⟩, rfl⟩ j
    have ht : t = x.2 := (Prod.mk.inj hyx).2
    subst ht
    exact hb _ ⟨_, hyA, rfl⟩ j
  radius := by
    obtain ⟨γ, hγ, hinv⟩ := hA.radius
    exact ⟨γ, hγ, isInvariant_rvHull_fiber hγ hinv⟩

/-- Lemma 4.4: `RVH(A) ∖ A` is proper invariant. -/
theorem IsProperInvariant.rvHull_diff (hA : IsProperInvariant O A) :
    IsProperInvariant O (rvHull O A \ A) :=
  IntegrationTCVF.Section4.IsProperInvariant.diff hA
    (IntegrationTCVF.Section4.isProperInvariant_rvHull hA)

end ProperInvariant

end IntegrationTCVF.Section4
