module

public import TCVFSection2.Bounded
public import Section2.ValuativeDisc

/-!
# Definition 2.34 · `𝔬`-partitions

A function `p : A → |Γ|` is an `𝔬`-partition of `A` if it is constant on `𝔬(a, p(a)) ∩ A` for
every `a ∈ A`, where `𝔬(a, γ)` is the open polydisc around `a` all of whose radii are `γ`
(Definition 2.14). For a set with `RV`-coordinates, the polydisc around `(a, t)` keeps `t`
fixed. In the paper `p` is definable; here definability is a separate hypothesis of the lemmas
that need it, so `IsOPartition` records only the condition on discs.

The traces of the discs `𝔬(a, p(a))` on `A` partition `A` (`IsOPartitionVF.disc_eq_or_disjoint`),
which explains the name. `exists_isOPartitionVF_of_local` is the step "it is enough to show
that each `a ∈ A` is contained in an open disc with the property" used in the proof of
Lemma 2.41: a property of open polydiscs that passes to open subpolydiscs and holds near every
point of `A` holds on the discs of some `𝔬`-partition of `A`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open GeneralizedEuler.Section2 Set

variable {K : Type*} [Field K] (O : ValuationSubring K)

section Polydisc

variable {n : Type*}

/-- The open polydisc `𝔬(a, γ)` of Definition 2.14 with all radii equal to `γ`. -/
@[expose]
def openPolydisc (a : n → K) (γ : O.ValueGroup) : Set (n → K) :=
  {x | ∀ i, O.valuation (x i - a i) < γ}

variable {O} {a b x : n → K} {γ δ : O.ValueGroup}

theorem mem_openPolydisc : x ∈ openPolydisc O a γ ↔ ∀ i, O.valuation (x i - a i) < γ :=
  Iff.rfl

theorem openPolydisc_eq_pi (a : n → K) (γ : O.ValueGroup) :
    openPolydisc O a γ = Set.pi univ (fun i => openDisc O (a i) γ) := by
  ext x
  simp [openPolydisc, openDisc]

theorem mem_openPolydisc_self (hγ : γ ≠ 0) (a : n → K) : a ∈ openPolydisc O a γ := by
  intro i
  rw [sub_self, map_zero]
  exact zero_lt_iff.mpr hγ

theorem openPolydisc_mono (a : n → K) (h : δ ≤ γ) : openPolydisc O a δ ⊆ openPolydisc O a γ :=
  fun _ hx i => (hx i).trans_le h

theorem mem_openPolydisc_comm : b ∈ openPolydisc O a γ ↔ a ∈ openPolydisc O b γ := by
  simp only [mem_openPolydisc]
  refine forall_congr' fun i => ?_
  rw [← neg_sub, O.valuation.map_neg]

/-- Every point of an open polydisc is a center of it. -/
theorem openPolydisc_change_center (hb : b ∈ openPolydisc O a γ) :
    openPolydisc O b γ = openPolydisc O a γ := by
  ext x
  simp only [mem_openPolydisc]
  refine forall_congr' fun i => ?_
  exact Set.ext_iff.mp (openDisc_change_center O (c := a i) (hb i)) (x i)

theorem openPolydisc_subset_of_mem (hb : b ∈ openPolydisc O a γ) (h : δ ≤ γ) :
    openPolydisc O b δ ⊆ openPolydisc O a γ := by
  rw [← openPolydisc_change_center hb]
  exact openPolydisc_mono b h

/-- Two open polydiscs that meet are nested, the one of smaller radius inside the other. -/
theorem openPolydisc_subset_of_inter (hx : x ∈ openPolydisc O a γ) (hy : x ∈ openPolydisc O b δ)
    (h : γ ≤ δ) : openPolydisc O a γ ⊆ openPolydisc O b δ := by
  rw [← openPolydisc_change_center hx, ← openPolydisc_change_center hy]
  exact openPolydisc_mono x h

end Polydisc

section Partition

variable {n : Type*}

/-- Definition 2.34 for a set in the field sort: `p` takes values in `|Γ|` (nonzero values) and is
constant on `𝔬(a, p(a)) ∩ A` for every `a ∈ A`. -/
@[expose]
def IsOPartitionVF (A : Set (n → K)) (p : (n → K) → O.ValueGroup) : Prop :=
  (∀ a ∈ A, p a ≠ 0) ∧ ∀ a ∈ A, ∀ b ∈ A, b ∈ openPolydisc O a (p a) → p b = p a

/-- Definition 2.34 for a set with field coordinates `n` and further coordinates in `X` (the
`RV`-coordinates): the polydisc around `(a, t)` keeps `t` fixed. -/
@[expose]
def IsOPartition {X : Type*} (A : Set ((n → K) × X)) (p : (n → K) × X → O.ValueGroup) : Prop :=
  (∀ a ∈ A, p a ≠ 0) ∧
    ∀ a ∈ A, ∀ b ∈ A, b.2 = a.2 → b.1 ∈ openPolydisc O a.1 (p a) → p b = p a

variable {O}

/-- An `𝔬`-partition restricts to an `𝔬`-partition of every fiber over the further
coordinates. -/
theorem IsOPartition.fiber {X : Type*} {A : Set ((n → K) × X)} {p : (n → K) × X → O.ValueGroup}
    (h : IsOPartition O A p) (t : X) :
    IsOPartitionVF O {a | (a, t) ∈ A} (fun a => p (a, t)) :=
  ⟨fun _ ha => h.1 _ ha, fun a ha b hb hab => h.2 (a, t) ha (b, t) hb rfl hab⟩

variable {A : Set (n → K)} {p : (n → K) → O.ValueGroup}

/-- If `b ∈ A` lies in the disc of `a`, the two discs coincide. -/
theorem IsOPartitionVF.disc_eq (h : IsOPartitionVF O A p) {a b : n → K} (ha : a ∈ A)
    (hb : b ∈ A) (hab : b ∈ openPolydisc O a (p a)) :
    openPolydisc O b (p b) = openPolydisc O a (p a) := by
  rw [h.2 a ha b hb hab]
  exact openPolydisc_change_center hab

/-- The discs of an `𝔬`-partition at two points of `A` are equal or disjoint. -/
theorem IsOPartitionVF.disc_eq_or_disjoint (h : IsOPartitionVF O A p) {a b : n → K}
    (ha : a ∈ A) (hb : b ∈ A) :
    openPolydisc O a (p a) = openPolydisc O b (p b) ∨
      Disjoint (openPolydisc O a (p a)) (openPolydisc O b (p b)) := by
  by_cases hd : Disjoint (openPolydisc O a (p a)) (openPolydisc O b (p b))
  · exact Or.inr hd
  left
  obtain ⟨x, hxa, hxb⟩ := Set.not_disjoint_iff.mp hd
  rcases le_total (p a) (p b) with hle | hle
  · have hsub := openPolydisc_subset_of_inter hxa hxb hle
    have haa : a ∈ openPolydisc O b (p b) := hsub (mem_openPolydisc_self (h.1 a ha) a)
    exact (h.disc_eq hb ha haa)
  · have hsub := openPolydisc_subset_of_inter hxb hxa hle
    have hbb : b ∈ openPolydisc O a (p a) := hsub (mem_openPolydisc_self (h.1 b hb) b)
    exact (h.disc_eq ha hb hbb).symm

/-- The good radii at `a` for a property `P` of open polydiscs inside `A`. -/
@[expose]
def goodRadii (A : Set (n → K)) (P : Set (n → K) → Prop) (a : n → K) : Set O.ValueGroup :=
  {γ | γ ≠ 0 ∧ openPolydisc O a γ ⊆ A ∧ P (openPolydisc O a γ)}

/-- Inside a good disc of `a`, every point has the same good radii as `a`, provided the
property passes to open subpolydiscs. -/
theorem goodRadii_eq {A : Set (n → K)} {P : Set (n → K) → Prop}
    (hP : ∀ (a b : n → K) (γ δ : O.ValueGroup), P (openPolydisc O a γ) →
      openPolydisc O b δ ⊆ openPolydisc O a γ → P (openPolydisc O b δ))
    {a b : n → K} {γ : O.ValueGroup} (hγ : γ ∈ goodRadii (O := O) A P a)
    (hb : b ∈ openPolydisc O a γ) : goodRadii (O := O) A P b = goodRadii (O := O) A P a := by
  obtain ⟨hγ0, hγA, hγP⟩ := hγ
  ext δ
  rcases le_total γ δ with hγδ | hδγ
  · have hbδ : b ∈ openPolydisc O a δ := openPolydisc_mono a hγδ hb
    simp only [goodRadii, mem_ofPred_eq, openPolydisc_change_center hbδ]
  · have hsa : openPolydisc O a δ ⊆ openPolydisc O a γ := openPolydisc_mono a hδγ
    have hsb : openPolydisc O b δ ⊆ openPolydisc O a γ := openPolydisc_subset_of_mem hb hδγ
    simp only [goodRadii, mem_ofPred_eq]
    constructor
    · rintro ⟨hδ0, -, -⟩
      exact ⟨hδ0, hsa.trans hγA, hP a a γ δ hγP hsa⟩
    · rintro ⟨hδ0, -, -⟩
      exact ⟨hδ0, hsb.trans hγA, hP a b γ δ hγP hsb⟩

/-- The step at the start of the proof of Lemma 2.41: if every point of `A` has an open polydisc
inside `A` with a property `P` that passes to open subpolydiscs, then some `𝔬`-partition `p` of
`A` has `𝔬(a, p(a)) ⊆ A` with property `P` for every `a ∈ A`. The radius `p(a)` is chosen as a
function of the set of good radii at `a`; this is a choice of the set theory, and definability
of `p` (by o-minimality in the `Γ`-sort) is not addressed here. -/
theorem exists_isOPartitionVF_of_local (A : Set (n → K)) (P : Set (n → K) → Prop)
    (hP : ∀ (a b : n → K) (γ δ : O.ValueGroup), P (openPolydisc O a γ) →
      openPolydisc O b δ ⊆ openPolydisc O a γ → P (openPolydisc O b δ))
    (hloc : ∀ a ∈ A, ∃ γ : O.ValueGroup, γ ≠ 0 ∧ openPolydisc O a γ ⊆ A ∧ P (openPolydisc O a γ)) :
    ∃ p : (n → K) → O.ValueGroup, IsOPartitionVF O A p ∧
      ∀ a ∈ A, openPolydisc O a (p a) ⊆ A ∧ P (openPolydisc O a (p a)) := by
  classical
  let p : (n → K) → O.ValueGroup := fun a => Classical.epsilon (· ∈ goodRadii (O := O) A P a)
  have hp (a : n → K) (ha : a ∈ A) : p a ∈ goodRadii (O := O) A P a :=
    Classical.epsilon_spec (p := (· ∈ goodRadii (O := O) A P a)) (hloc a ha)
  refine ⟨p, ⟨fun a ha => (hp a ha).1, fun a ha b _ hab => ?_⟩,
    fun a ha => ⟨(hp a ha).2.1, (hp a ha).2.2⟩⟩
  have heq := goodRadii_eq hP (hp a ha) hab
  change Classical.epsilon (· ∈ goodRadii (O := O) A P b) =
    Classical.epsilon (· ∈ goodRadii (O := O) A P a)
  rw [heq]

end Partition

section OneVariable

/-- Definition 2.34 for a subset of `VF` itself, with discs instead of polydiscs. -/
@[expose]
def IsOPartition₁ (A : Set K) (p : K → O.ValueGroup) : Prop :=
  (∀ a ∈ A, p a ≠ 0) ∧ ∀ a ∈ A, ∀ b ∈ A, b ∈ openDisc O a (p a) → p b = p a

variable {O}

theorem openDisc_mono' (a : K) {γ δ : O.ValueGroup} (h : δ ≤ γ) :
    openDisc O a δ ⊆ openDisc O a γ :=
  fun _ hx => lt_of_lt_of_le hx h

theorem openDisc_subset_of_mem {a b : K} {γ δ : O.ValueGroup} (hb : b ∈ openDisc O a γ)
    (h : δ ≤ γ) : openDisc O b δ ⊆ openDisc O a γ := by
  rw [← openDisc_change_center O hb]
  exact openDisc_mono' b h

/-- The good radii at `a` for a property `P` of open discs inside `A`. -/
@[expose]
def goodRadii₁ (A : Set K) (P : Set K → Prop) (a : K) : Set O.ValueGroup :=
  {γ | γ ≠ 0 ∧ openDisc O a γ ⊆ A ∧ P (openDisc O a γ)}

theorem goodRadii₁_eq {A : Set K} {P : Set K → Prop}
    (hP : ∀ (a b : K) (γ δ : O.ValueGroup), P (openDisc O a γ) →
      openDisc O b δ ⊆ openDisc O a γ → P (openDisc O b δ))
    {a b : K} {γ : O.ValueGroup} (hγ : γ ∈ goodRadii₁ (O := O) A P a)
    (hb : b ∈ openDisc O a γ) : goodRadii₁ (O := O) A P b = goodRadii₁ (O := O) A P a := by
  obtain ⟨-, hγA, hγP⟩ := hγ
  ext δ
  rcases le_total γ δ with hγδ | hδγ
  · have hbδ : b ∈ openDisc O a δ := openDisc_mono' a hγδ hb
    simp only [goodRadii₁, mem_ofPred_eq, openDisc_change_center O hbδ]
  · have hsa : openDisc O a δ ⊆ openDisc O a γ := openDisc_mono' a hδγ
    have hsb : openDisc O b δ ⊆ openDisc O a γ := openDisc_subset_of_mem hb hδγ
    simp only [goodRadii₁, mem_ofPred_eq]
    constructor
    · rintro ⟨hδ0, -, -⟩
      exact ⟨hδ0, hsa.trans hγA, hP a a γ δ hγP hsa⟩
    · rintro ⟨hδ0, -, -⟩
      exact ⟨hδ0, hsb.trans hγA, hP a b γ δ hγP hsb⟩

/-- `exists_isOPartitionVF_of_local` for subsets of `VF`. -/
theorem exists_isOPartition₁_of_local (A : Set K) (P : Set K → Prop)
    (hP : ∀ (a b : K) (γ δ : O.ValueGroup), P (openDisc O a γ) →
      openDisc O b δ ⊆ openDisc O a γ → P (openDisc O b δ))
    (hloc : ∀ a ∈ A, ∃ γ : O.ValueGroup, γ ≠ 0 ∧ openDisc O a γ ⊆ A ∧ P (openDisc O a γ)) :
    ∃ p : K → O.ValueGroup, IsOPartition₁ O A p ∧
      ∀ a ∈ A, openDisc O a (p a) ⊆ A ∧ P (openDisc O a (p a)) := by
  classical
  let p : K → O.ValueGroup := fun a => Classical.epsilon (· ∈ goodRadii₁ (O := O) A P a)
  have hp (a : K) (ha : a ∈ A) : p a ∈ goodRadii₁ (O := O) A P a :=
    Classical.epsilon_spec (p := (· ∈ goodRadii₁ (O := O) A P a)) (hloc a ha)
  refine ⟨p, ⟨fun a ha => (hp a ha).1, fun a ha b _ hab => ?_⟩,
    fun a ha => ⟨(hp a ha).2.1, (hp a ha).2.2⟩⟩
  have heq := goodRadii₁_eq hP (hp a ha) hab
  change Classical.epsilon (· ∈ goodRadii₁ (O := O) A P b) =
    Classical.epsilon (· ∈ goodRadii₁ (O := O) A P a)
  rw [heq]

end OneVariable

end IntegrationTCVF.Section2
