module

public import Section2.SignedValue
public import Section2.LeadingTermOrder

/-!
# Terminology 2.30 · Bounded and doubly bounded sets

The paper writes the value group `|Γ|_∞` additively, with `∞` the value of `0` and with
`≤` the order in which `∞` is the top. Lean uses the multiplicative value group
`O.ValueGroup` of the first paper, in which `∞` is `0` and the order is reversed. So the
box `[γ, ∞]^n` of the paper is the set of tuples whose coordinates are all `≤ γ`, and the box
`[-γ, γ]^n` is the set of tuples whose coordinates lie between `γ` and `γ⁻¹`; the second box
does not contain `∞`, that is, `0`.

The definitions on value tuples are stated for any linearly ordered commutative group with
zero. For a set `A ⊆ VF^n × RV_0^m × Γ_0^l` the paper applies them to
`|A|_Γ = {(|val(a)|, |vrv(t)|, |γ|) : (a, t, γ) ∈ A}`. This set is `absGammaImage O A`, and
`absGamma O` maps a single mixed tuple to its unsigned values.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open GeneralizedEuler.Section2 Set

section ValueBoxes

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {ι : Type*}

/-- Every coordinate of `I` is at most `γ` in the multiplicative order, the box `[γ, ∞]^n`
of Terminology 2.30. This predicate allows `γ = 0`. The paper takes `γ ∈ |Γ|`, and
`IsValueBounded` requires a nonzero witness `γ`. -/
@[expose]
def IsBoundedBy (γ : Γ₀) (I : Set (ι → Γ₀)) : Prop :=
  ∀ x ∈ I, ∀ i, x i ≤ γ

/-- Every coordinate of `I` lies between `γ` and `γ⁻¹` in the multiplicative order, the box
`[-γ, γ]^n` of Terminology 2.30. This predicate allows `γ = 0`. The paper takes `γ ∈ |Γ|`,
and `IsDoublyValueBounded` requires a nonzero witness `γ`. -/
@[expose]
def IsDoublyBoundedBy (γ : Γ₀) (I : Set (ι → Γ₀)) : Prop :=
  ∀ x ∈ I, ∀ i, γ ≤ x i ∧ x i ≤ γ⁻¹

/-- Terminology 2.30: `I` is bounded if it is `γ`-bounded for some `γ ∈ |Γ|`, that is, for some
nonzero `γ` in the multiplicative notation. -/
@[expose]
def IsValueBounded (I : Set (ι → Γ₀)) : Prop :=
  ∃ γ : Γ₀, γ ≠ 0 ∧ IsBoundedBy γ I

/-- Terminology 2.30: `I` is doubly bounded if it is doubly `γ`-bounded for some `γ ∈ |Γ|`. -/
@[expose]
def IsDoublyValueBounded (I : Set (ι → Γ₀)) : Prop :=
  ∃ γ : Γ₀, γ ≠ 0 ∧ IsDoublyBoundedBy γ I

variable {γ δ : Γ₀} {I J : Set (ι → Γ₀)}

theorem IsBoundedBy.mono (h : IsBoundedBy γ I) (hγδ : γ ≤ δ) : IsBoundedBy δ I :=
  fun x hx i => (h x hx i).trans hγδ

theorem IsBoundedBy.subset (h : IsBoundedBy γ I) (hJI : J ⊆ I) : IsBoundedBy γ J :=
  fun x hx => h x (hJI hx)

theorem IsDoublyBoundedBy.subset (h : IsDoublyBoundedBy γ I) (hJI : J ⊆ I) :
    IsDoublyBoundedBy γ J :=
  fun x hx => h x (hJI hx)

/-- Shrinking `γ` enlarges the box `[γ, γ⁻¹]`. -/
theorem IsDoublyBoundedBy.mono (h : IsDoublyBoundedBy γ I) (hδγ : δ ≤ γ) (hδ : δ ≠ 0) :
    IsDoublyBoundedBy δ I := by
  have hγ : γ ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hδ) hδγ)
  intro x hx i
  obtain ⟨h₁, h₂⟩ := h x hx i
  exact ⟨hδγ.trans h₁, h₂.trans ((inv_le_inv₀ (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hδ)).mpr hδγ)⟩

theorem IsDoublyBoundedBy.isBoundedBy (h : IsDoublyBoundedBy γ I) : IsBoundedBy γ⁻¹ I :=
  fun x hx i => (h x hx i).2

/-- A doubly bounded set does not meet the value `∞`, which is `0` in Lean. -/
theorem IsDoublyBoundedBy.ne_zero (h : IsDoublyBoundedBy γ I) (hγ : γ ≠ 0) {x : ι → Γ₀}
    (hx : x ∈ I) (i : ι) : x i ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hγ) (h x hx i).1)

theorem IsValueBounded.subset (h : IsValueBounded I) (hJI : J ⊆ I) : IsValueBounded J := by
  obtain ⟨γ, hγ, h⟩ := h
  exact ⟨γ, hγ, h.subset hJI⟩

theorem IsDoublyValueBounded.subset (h : IsDoublyValueBounded I) (hJI : J ⊆ I) :
    IsDoublyValueBounded J := by
  obtain ⟨γ, hγ, h⟩ := h
  exact ⟨γ, hγ, h.subset hJI⟩

theorem IsDoublyValueBounded.isValueBounded (h : IsDoublyValueBounded I) : IsValueBounded I := by
  obtain ⟨γ, hγ, h⟩ := h
  exact ⟨γ⁻¹, inv_ne_zero hγ, h.isBoundedBy⟩

/-- A set is doubly bounded exactly when its coordinates are bounded on both sides away from
`∞`; the two bounds need not be inverse to each other. -/
theorem isDoublyValueBounded_iff :
    IsDoublyValueBounded I ↔
      (∃ γ : Γ₀, γ ≠ 0 ∧ ∀ x ∈ I, ∀ i, γ ≤ x i) ∧ ∃ δ : Γ₀, δ ≠ 0 ∧ ∀ x ∈ I, ∀ i, x i ≤ δ := by
  constructor
  · rintro ⟨γ, hγ, h⟩
    exact ⟨⟨γ, hγ, fun x hx i => (h x hx i).1⟩, ⟨γ⁻¹, inv_ne_zero hγ, fun x hx i => (h x hx i).2⟩⟩
  · rintro ⟨⟨γ, hγ, hlow⟩, ⟨δ, hδ, hup⟩⟩
    refine ⟨min γ δ⁻¹, ?_, fun x hx i => ⟨(min_le_left _ _).trans (hlow x hx i), ?_⟩⟩
    · rcases min_choice γ δ⁻¹ with h | h <;> rw [h]
      · exact hγ
      · exact inv_ne_zero hδ
    · have hm : 0 < min γ δ⁻¹ :=
        lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr (inv_ne_zero hδ))
      calc x i ≤ δ := hup x hx i
        _ = (δ⁻¹)⁻¹ := (inv_inv δ).symm
        _ ≤ (min γ δ⁻¹)⁻¹ :=
          (inv_le_inv₀ (zero_lt_iff.mpr (inv_ne_zero hδ)) hm).mpr (min_le_right _ _)

theorem IsValueBounded.union (hI : IsValueBounded I) (hJ : IsValueBounded J) :
    IsValueBounded (I ∪ J) := by
  obtain ⟨γ, hγ, hI⟩ := hI
  obtain ⟨δ, -, hJ⟩ := hJ
  refine ⟨max γ δ, ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hγ) (le_max_left _ _))
  · rintro x (hx | hx) i
    · exact (hI x hx i).trans (le_max_left _ _)
    · exact (hJ x hx i).trans (le_max_right _ _)

theorem IsDoublyValueBounded.union (hI : IsDoublyValueBounded I) (hJ : IsDoublyValueBounded J) :
    IsDoublyValueBounded (I ∪ J) := by
  rw [isDoublyValueBounded_iff] at hI hJ ⊢
  obtain ⟨⟨γ, hγ, hIl⟩, ⟨δ, hδ, hIu⟩⟩ := hI
  obtain ⟨⟨γ', hγ', hJl⟩, ⟨δ', -, hJu⟩⟩ := hJ
  refine ⟨⟨min γ γ', ?_, ?_⟩, ⟨max δ δ', ?_, ?_⟩⟩
  · rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption
  · rintro x (hx | hx) i
    · exact (min_le_left _ _).trans (hIl x hx i)
    · exact (min_le_right _ _).trans (hJl x hx i)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hδ) (le_max_left _ _))
  · rintro x (hx | hx) i
    · exact (hIu x hx i).trans (le_max_left _ _)
    · exact (hJu x hx i).trans (le_max_right _ _)

theorem isValueBounded_empty : IsValueBounded (∅ : Set (ι → Γ₀)) :=
  ⟨1, one_ne_zero, fun _ hx => hx.elim⟩

theorem isDoublyValueBounded_empty : IsDoublyValueBounded (∅ : Set (ι → Γ₀)) :=
  ⟨1, one_ne_zero, fun _ hx => hx.elim⟩

/-- Finite unions of doubly bounded sets are doubly bounded. -/
theorem isDoublyValueBounded_biUnion {β : Type*} (s : Finset β) {I : β → Set (ι → Γ₀)}
    (h : ∀ b ∈ s, IsDoublyValueBounded (I b)) : IsDoublyValueBounded (⋃ b ∈ s, I b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDoublyValueBounded_empty
  | insert b s hb ih =>
    rw [Finset.set_biUnion_insert]
    exact (h b (Finset.mem_insert_self b s)).union
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem isDoublyValueBounded_iUnion {β : Type*} [Finite β] {I : β → Set (ι → Γ₀)}
    (h : ∀ b, IsDoublyValueBounded (I b)) : IsDoublyValueBounded (⋃ b, I b) := by
  cases nonempty_fintype β
  simpa using isDoublyValueBounded_biUnion Finset.univ (fun b _ => h b)

end ValueBoxes

/-! ### Sets in the field, in `RV_0` and in the signed value group -/

section Sorts

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The tuple `(|val(a)|, |vrv(t)|, |γ|)` of Terminology 2.30, indexed by the three blocks of
coordinates. -/
@[expose]
def absGamma {n m l : Type*}
    (x : (n → K) × (m → RV0 O) × (l → WithZero (SignedValueGroup O))) :
    n ⊕ m ⊕ l → O.ValueGroup :=
  Sum.elim (fun i => O.valuation (x.1 i))
    (Sum.elim (fun j => unsignedValue O (x.2.1 j)) (fun k => signedToUnsignedWithZero O (x.2.2 k)))

/-- `|A|_Γ` for `A ⊆ VF^n × RV_0^m × Γ_0^l`. -/
@[expose]
def absGammaImage {n m l : Type*}
    (A : Set ((n → K) × (m → RV0 O) × (l → WithZero (SignedValueGroup O)))) :
    Set (n ⊕ m ⊕ l → O.ValueGroup) :=
  absGamma O '' A

/-- The coordinatewise valuations of a set of field tuples. -/
@[expose]
def valImage {n : Type*} (A : Set (n → K)) : Set (n → O.ValueGroup) :=
  (fun a i => O.valuation (a i)) '' A

/-- The coordinatewise unsigned values `|vrv(t)|` of a set of `RV_0`-tuples. -/
@[expose]
def rvValImage {m : Type*} (U : Set (m → RV0 O)) : Set (m → O.ValueGroup) :=
  (fun t j => unsignedValue O (t j)) '' U

/-- Terminology 2.30 for a set in the field sort. -/
@[expose]
def IsBoundedVF {n : Type*} (A : Set (n → K)) : Prop :=
  IsValueBounded (valImage O A)

/-- Terminology 2.30 for a set in the field sort. -/
@[expose]
def IsDoublyBoundedVF {n : Type*} (A : Set (n → K)) : Prop :=
  IsDoublyValueBounded (valImage O A)

/-- Terminology 2.30 for a set in the `RV` sort. -/
@[expose]
def IsDoublyBoundedRV {m : Type*} (U : Set (m → RV0 O)) : Prop :=
  IsDoublyValueBounded (rvValImage O U)

/-- Terminology 2.30 for a set `A ⊆ VF^n × RV_0^m × Γ_0^l`. -/
@[expose]
def IsBoundedSet {n m l : Type*}
    (A : Set ((n → K) × (m → RV0 O) × (l → WithZero (SignedValueGroup O)))) : Prop :=
  IsValueBounded (absGammaImage O A)

/-- Terminology 2.30 for a set `A ⊆ VF^n × RV_0^m × Γ_0^l`. -/
@[expose]
def IsDoublyBoundedSet {n m l : Type*}
    (A : Set ((n → K) × (m → RV0 O) × (l → WithZero (SignedValueGroup O)))) : Prop :=
  IsDoublyValueBounded (absGammaImage O A)

variable {O}

theorem isBoundedVF_iff {n : Type*} (A : Set (n → K)) :
    IsBoundedVF O A ↔ ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a ∈ A, ∀ i, O.valuation (a i) ≤ γ := by
  simp [IsBoundedVF, IsValueBounded, IsBoundedBy, valImage]

theorem isDoublyBoundedVF_iff {n : Type*} (A : Set (n → K)) :
    IsDoublyBoundedVF O A ↔ ∃ γ : O.ValueGroup, γ ≠ 0 ∧
      ∀ a ∈ A, ∀ i, γ ≤ O.valuation (a i) ∧ O.valuation (a i) ≤ γ⁻¹ := by
  simp [IsDoublyBoundedVF, IsDoublyValueBounded, IsDoublyBoundedBy, valImage]

theorem isDoublyBoundedRV_iff {m : Type*} (U : Set (m → RV0 O)) :
    IsDoublyBoundedRV O U ↔ ∃ γ : O.ValueGroup, γ ≠ 0 ∧
      ∀ t ∈ U, ∀ j, γ ≤ unsignedValue O (t j) ∧ unsignedValue O (t j) ≤ γ⁻¹ := by
  simp [IsDoublyBoundedRV, IsDoublyValueBounded, IsDoublyBoundedBy, rvValImage]

/-- A field-sort set is bounded in the sense of Terminology 2.30 exactly when the field-sort
part of `|A|_Γ` is, with no `RV`- or `Γ`-coordinates. -/
theorem isBoundedSet_iff_isBoundedVF {n : Type*}
    (A : Set ((n → K) × (Empty → RV0 O) × (Empty → WithZero (SignedValueGroup O)))) :
    IsBoundedSet O A ↔ IsBoundedVF O ((fun x => x.1) '' A) := by
  simp only [IsBoundedSet, IsBoundedVF, IsValueBounded, IsBoundedBy, absGammaImage, valImage,
    mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, absGamma,
    Sum.forall, Sum.elim_inl, IsEmpty.forall_iff, and_true]

end Sorts

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

/-- For a proper order-convex valuation ring, valuative boundedness (Terminology 2.30) is
boundedness in the order: a bound on the values gives a bound on the absolute values and
conversely. -/
theorem isBoundedVF_iff_abs_le (hO : IsOrderConvex O) (hproper : ∃ s : K, s ∉ O)
    {n : Type*} (A : Set (n → K)) :
    IsBoundedVF O A ↔ ∃ c : K, ∀ a ∈ A, ∀ i, |a i| ≤ c := by
  rw [isBoundedVF_iff]
  constructor
  · rintro ⟨γ, hγ, h⟩
    obtain ⟨t, ht⟩ := O.valuation_surjective γ
    obtain ⟨s, hs⟩ := hproper
    have hs1 : 1 < O.valuation s := by
      by_contra! hle
      exact hs ((O.valuation_le_one_iff s).mp hle)
    refine ⟨|t * s|, fun a ha i => ?_⟩
    by_contra! hlt
    have hle := valuation_le_of_abs_le_abs O hO hlt.le
    rw [map_mul, ht] at hle
    have hγs : γ < γ * O.valuation s := by
      calc γ = γ * 1 := (mul_one γ).symm
        _ < γ * O.valuation s := mul_lt_mul_of_pos_left hs1 (zero_lt_iff.mpr hγ)
    exact (lt_of_lt_of_le hγs hle).not_ge (h a ha i)
  · rintro ⟨c, h⟩
    refine ⟨max 1 (O.valuation c), ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
      fun a ha i => ?_⟩
    have hc : |a i| ≤ |c| := (h a ha i).trans (le_abs_self c)
    exact (valuation_le_of_abs_le_abs O hO hc).trans (le_max_right _ _)

end Order

end IntegrationTCVF.Section2
