module

public import TCVFSection4.SpecialMorphisms

/-!
# Remark 4.9 · Preparing a proper invariant set that is not doubly bounded

In the proper case Definition 4.8 asks for doubly bounded sets. A proper `δ`-invariant set `A`
need not be doubly bounded: a `VF`-coordinate may fill the open disc `M_δ` of radius `δ` around
`0`. Remark 4.9 prepares `A`: every `VF`-coordinate lying in `M_δ` is translated by a point `b` of
value `δ`, which maps `M_δ` onto the `RV`-disc `rv(b)^♯` (`boundedPreparation`). New
`RV`-coordinates record which coordinates were moved (`rv(2)`) and which were not (`rv(1)`); this is
the paper's "disjoint union of definable sets", and it makes the map injective
(`boundedPreparation_injective`).

If every `VF`-fiber of `A` is `v(b)`-invariant, the image is proper invariant and doubly bounded
(`isProperInvariant_boundedPreparation_image`, `isDoublyBoundedVF_boundedPreparation_image`), and
it is an `RV`-pullback when `A` is (`rvHull_boundedPreparation_image`). For `b` in the base the
graph is definable over the base (`mixedPred_boundedPreparation_graph`).

`IsProperSpecialCovariant S A f` is the notion of a proper special covariant bijection on a proper
invariant set `A` that Remark 4.9 introduces: a proper special covariant bijection of
Definition 4.8 on `A`, or the preparation followed by one on the prepared (doubly bounded) set.
Such bijections are morphisms of `μVF[k]` (`IsProperSpecialCovariant.toHom`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

/-! ### The preparation map -/

section Map

variable {K : Type*} [Field K] (O : ValuationSubring K) {n r : ℕ}

/-- Remark 4.9: the preparation by `b`. A `VF`-coordinate `a` in the open disc of radius `v(b)`
around `0` (in Lean's order, `O.valuation a < O.valuation b`) becomes `a + b`; the new
`RV`-coordinates are `rv(2)` for the moved coordinates and `rv(1)` for the others. -/
@[expose]
def boundedPreparation (b : K) (y : (Fin n → K) × (Fin r → RV0 O)) :
    (Fin n → K) × (Fin (r + n) → RV0 O) :=
  (fun i => if O.valuation (y.1 i) < O.valuation b then y.1 i + b else y.1 i,
    Fin.append y.2 fun i => if O.valuation (y.1 i) < O.valuation b then rv O 2 else rv O 1)

variable {O}

/-- The preparation is injective: the new coordinates say which coordinates were moved. -/
theorem boundedPreparation_injective [CharZero K] (b : K) :
    Function.Injective (boundedPreparation O (n := n) (r := r) b) := by
  rintro ⟨y, x⟩ ⟨y', x'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hx : x = x' := funext fun j => by
    simpa only [Fin.append_left] using congrFun h2 (Fin.castAdd n j)
  have htag : ∀ i, O.valuation (y i) < O.valuation b ↔ O.valuation (y' i) < O.valuation b := by
    intro i
    have := congrFun h2 (Fin.natAdd r i)
    simp only [Fin.append_right] at this
    constructor
    · intro hi
      by_contra hi'
      rw [ite_eq_left hi, ite_eq_right hi'] at this
      exact rv_two_ne_rv_one O this
    · intro hi'
      by_contra hi
      rw [ite_eq_right hi, ite_eq_left hi'] at this
      exact rv_two_ne_rv_one O this.symm
  refine Prod.ext (funext fun i => ?_) hx
  have := congrFun h1 i
  simp only at this
  by_cases hi : O.valuation (y i) < O.valuation b
  · rw [ite_eq_left hi, ite_eq_left ((htag i).mp hi)] at this
    exact add_right_cancel this
  · rwa [ite_eq_right hi, ite_eq_right fun h => hi ((htag i).mpr h)] at this

/-- The value of a coordinate after the preparation: `v(b)` if it was moved. -/
theorem valuation_boundedPreparation (b : K) (y : (Fin n → K) × (Fin r → RV0 O)) (i : Fin n) :
    O.valuation ((boundedPreparation O b y).1 i) =
      if O.valuation (y.1 i) < O.valuation b then O.valuation b else O.valuation (y.1 i) := by
  simp only [boundedPreparation]
  split_ifs with hi
  · exact Valuation.map_add_eq_of_lt_right _ hi
  · rfl

/-- After the preparation every coordinate has value at least `v(b)` (at most, in Lean's order).
-/
theorem le_valuation_boundedPreparation (b : K) (y : (Fin n → K) × (Fin r → RV0 O)) (i : Fin n) :
    O.valuation b ≤ O.valuation ((boundedPreparation O b y).1 i) := by
  rw [valuation_boundedPreparation]
  split_ifs with hi
  · exact le_rfl
  · exact not_lt.mp hi

/-- A point that agrees with `y` up to the open polydisc of radius `v(b)` is moved in the same
coordinates as `y`. -/
theorem moved_iff_of_close {b : K} {a w : K} (h : O.valuation (w - a) < O.valuation b) :
    O.valuation w < O.valuation b ↔ O.valuation a < O.valuation b := by
  constructor
  · intro hw
    have : a = w - (w - a) := by ring
    rw [this]
    exact Valuation.map_sub_lt _ hw h
  · intro ha
    have : w = (w - a) + a := by ring
    rw [this]
    exact Valuation.map_add_lt _ h ha

/-- The preparation of a point `w` moved in the same coordinates as `y`. -/
theorem boundedPreparation_of_moved_iff {b : K} {y : (Fin n → K) × (Fin r → RV0 O)}
    {w : Fin n → K}
    (h : ∀ i, O.valuation (w i) < O.valuation b ↔ O.valuation (y.1 i) < O.valuation b) :
    boundedPreparation O b (w, y.2) =
      ((fun i => if O.valuation (y.1 i) < O.valuation b then w i + b else w i),
        (boundedPreparation O b y).2) := by
  simp only [boundedPreparation, h]

/-- The graph of the preparation, coordinate by coordinate. -/
theorem boundedPreparation_eq_iff (b : K) (y : (Fin n → K) × (Fin r → RV0 O))
    (z : (Fin n → K) × (Fin (r + n) → RV0 O)) :
    boundedPreparation O b y = z ↔ (∀ j, z.2 (Fin.castAdd n j) = y.2 j) ∧
      ∀ i, (O.valuation (y.1 i) < O.valuation b ∧ z.1 i - y.1 i = b ∧
          z.2 (Fin.natAdd r i) = rv O 2) ∨
        (¬ O.valuation (y.1 i) < O.valuation b ∧ z.1 i = y.1 i ∧
          z.2 (Fin.natAdd r i) = rv O 1) := by
  constructor
  · rintro rfl
    refine ⟨fun j => by simp [boundedPreparation], fun i => ?_⟩
    by_cases hi : O.valuation (y.1 i) < O.valuation b
    · exact Or.inl ⟨hi, by simp [boundedPreparation, hi], by simp [boundedPreparation, hi]⟩
    · exact Or.inr ⟨hi, by simp [boundedPreparation, hi], by simp [boundedPreparation, hi]⟩
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · rcases h2 i with ⟨hi, hz, -⟩ | ⟨hi, hz, -⟩
      · simp only [boundedPreparation, ite_eq_left hi]
        linear_combination -hz
      · simp [boundedPreparation, hi, hz]
    · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
      · simp [boundedPreparation, h1 j]
      · rcases h2 i with ⟨hi, -, ht⟩ | ⟨hi, -, ht⟩ <;> simp [boundedPreparation, hi, ht]

end Map

/-! ### The prepared set -/

section Image

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  {n r : ℕ} {A : Set ((Fin n → K) × (Fin r → RV0 O))} {b : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The prepared set is doubly bounded in the `VF`-coordinates if `A` is bounded. -/
theorem isDoublyBoundedVF_boundedPreparation_image (hb : b ≠ 0)
    (hA : IsBoundedVF O (Prod.fst '' A)) :
    IsDoublyBoundedVF O (Prod.fst '' (boundedPreparation O b '' A)) := by
  obtain ⟨β, hβ, hβb⟩ := (isBoundedVF_iff _).mp hA
  have hvb : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb
  set γ := min (O.valuation b) (min β⁻¹ (O.valuation b)⁻¹) with hγ
  have hγ0 : γ ≠ 0 := (lt_min (zero_lt_iff.mpr hvb) (lt_min (zero_lt_iff.mpr (inv_ne_zero hβ))
    (zero_lt_iff.mpr (inv_ne_zero hvb)))).ne'
  have hγ1 : β ≤ γ⁻¹ := by
    have := inv_anti₀ (zero_lt_iff.mpr hγ0) ((min_le_right _ _).trans (min_le_left _ _) :
      γ ≤ β⁻¹)
    rwa [inv_inv] at this
  have hγ2 : O.valuation b ≤ γ⁻¹ := by
    have := inv_anti₀ (zero_lt_iff.mpr hγ0) ((min_le_right _ _).trans (min_le_right _ _) :
      γ ≤ (O.valuation b)⁻¹)
    rwa [inv_inv] at this
  refine (isDoublyBoundedVF_iff _).mpr ⟨γ, hγ0, ?_⟩
  rintro a ⟨_, ⟨y, hy, rfl⟩, rfl⟩ i
  refine ⟨(min_le_left _ _).trans (le_valuation_boundedPreparation b y i), ?_⟩
  rw [valuation_boundedPreparation]
  split_ifs with hi
  · exact hγ2
  · exact (hβb y.1 ⟨y, hy, rfl⟩ i).trans hγ1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The `RV`-coordinates of the prepared set are doubly bounded if those of `A` are. -/
theorem isDoublyBoundedRV_boundedPreparation_image [CharZero K]
    (hA : IsDoublyBoundedRV O (Prod.snd '' A)) :
    IsDoublyBoundedRV O (Prod.snd '' (boundedPreparation O b '' A)) := by
  obtain ⟨ε, hε, hεb⟩ := (isDoublyBoundedRV_iff _).mp hA
  have hv2 : O.valuation (2 : K) ≤ 1 := by
    have : ((2 : O) : K) = 2 := by norm_cast
    rw [← this]
    exact O.valuation_le_one _
  have hv20 : O.valuation (2 : K) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
  set δ := min ε (min (O.valuation (2 : K)) 1) with hδ
  have hδ0 : δ ≠ 0 := (lt_min (zero_lt_iff.mpr hε) (lt_min (zero_lt_iff.mpr hv20)
    zero_lt_one)).ne'
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h1inv : 1 ≤ δ⁻¹ := one_le_inv₀ (zero_lt_iff.mpr hδ0) |>.mpr hδ1
  refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ0, ?_⟩
  rintro t ⟨_, ⟨y, hy, rfl⟩, rfl⟩ j
  refine Fin.addCases (fun j => ?_) (fun i => ?_) j
  · simp only [boundedPreparation, Fin.append_left]
    have hb := hεb y.2 ⟨y, hy, rfl⟩ j
    exact ⟨(min_le_left _ _).trans hb.1,
      hb.2.trans (inv_anti₀ (zero_lt_iff.mpr hδ0) (min_le_left _ _))⟩
  · simp only [boundedPreparation, Fin.append_right]
    split_ifs
    · rw [unsignedValue_rv]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _), hv2.trans h1inv⟩
    · rw [unsignedValue_rv, map_one]
      exact ⟨hδ1, h1inv⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Remark 4.9**: if every `VF`-fiber of `A` is `v(b)`-invariant, so is every `VF`-fiber of the
prepared set. -/
theorem isInvariant_boundedPreparation_image (hb : b ≠ 0)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin n => O.valuation b) (vfFiber A t))
    (t' : Fin (r + n) → RV0 O) :
    IsInvariant O (fun _ : Fin n => O.valuation b) (vfFiber (boundedPreparation O b '' A) t') := by
  have hvb : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb
  refine (isInvariant_const_iff hvb).mpr ?_
  rintro a' ⟨y, hy, hya⟩ w' hw'
  rw [mem_openPolydisc] at hw'
  -- move `w'` back by the moves of `y`
  set w : Fin n → K := fun i => if O.valuation (y.1 i) < O.valuation b then w' i - b else w' i
  have ha' : a' = (boundedPreparation O b y).1 := (congrArg Prod.fst hya).symm
  have hclose : ∀ i, O.valuation (w i - y.1 i) < O.valuation b := by
    intro i
    have := hw' i
    rw [ha'] at this
    simp only [boundedPreparation, w] at this ⊢
    split_ifs at this ⊢ with hi
    · rwa [show w' i - b - y.1 i = w' i - (y.1 i + b) by ring]
    · exact this
  have hwA : (w, y.2) ∈ A :=
    (isInvariant_const_iff hvb).mp (hinv y.2) y.1 hy (mem_openPolydisc.mpr hclose)
  refine ⟨(w, y.2), hwA, ?_⟩
  rw [boundedPreparation_of_moved_iff fun i => moved_iff_of_close (hclose i)]
  refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd hya :)
  simp only [w]
  split_ifs <;> ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Remark 4.9**: if every `VF`-fiber of the proper invariant set `A` is `v(b)`-invariant, the
prepared set is proper invariant (with the same radius). -/
theorem isProperInvariant_boundedPreparation_image [CharZero K] (hb : b ≠ 0)
    (hA : IsProperInvariant O A)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin n => O.valuation b) (vfFiber A t)) :
    IsProperInvariant O (boundedPreparation O b '' A) := by
  have hvb : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb
  refine ⟨?_, isDoublyBoundedRV_boundedPreparation_image hA.doublyBounded,
    O.valuation b, hvb, isInvariant_boundedPreparation_image hb hinv⟩
  obtain ⟨γ, hγ0, hγ⟩ := (isDoublyBoundedVF_iff _).mp
    (isDoublyBoundedVF_boundedPreparation_image hb hA.bounded)
  exact (isBoundedVF_iff _).mpr ⟨γ⁻¹, inv_ne_zero hγ0, fun a ha i => (hγ a ha i).2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Remark 4.9**: the preparation of a `v(b)`-invariant `RV`-pullback is an `RV`-pullback. -/
theorem rvHull_boundedPreparation_image (hb : b ≠ 0) (hA : rvHull O A = A)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin n => O.valuation b) (vfFiber A t)) :
    rvHull O (boundedPreparation O b '' A) = boundedPreparation O b '' A := by
  have hvb : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb
  refine Subset.antisymm ?_ (subset_rvHull O _)
  rintro z ⟨_, ⟨y, hy, rfl⟩, hz⟩
  have hz1 : ∀ i, rv O (z.1 i) = rv O ((boundedPreparation O b y).1 i) :=
    fun i => (congrFun (congrArg Prod.fst hz) i).symm
  have hz2 : z.2 = (boundedPreparation O b y).2 := (congrArg Prod.snd hz).symm
  -- the moved point
  set w : Fin n → K := fun i => if O.valuation (y.1 i) < O.valuation b then z.1 i - b else z.1 i
  -- the point of `A` with the moved coordinates of `y` and the others of `z`
  set u : Fin n → K := fun i => if O.valuation (y.1 i) < O.valuation b then y.1 i else z.1 i
  have hmv : ∀ i, O.valuation (y.1 i) < O.valuation b →
      O.valuation (z.1 i - b) < O.valuation b := by
    -- `rv(z_i) = rv(y_i + b) = rv(b)`
    intro i hi
    have h1 := hz1 i
    simp only [boundedPreparation, ite_eq_left hi] at h1
    have hyb : rv O (y.1 i + b) = rv O b := (rv_eq_rv_iff_valuation O hb).mpr (by simpa)
    exact (rv_eq_rv_iff_valuation O hb).mp (h1.trans hyb)
  have hunm : ∀ i, ¬ O.valuation (y.1 i) < O.valuation b →
      rv O (z.1 i) = rv O (y.1 i) := by
    intro i hi
    have h1 := hz1 i
    simp only [boundedPreparation, ite_eq_right hi] at h1
    exact h1
  have hu : (u, y.2) ∈ A := by
    rw [← hA]
    refine ⟨y, hy, Prod.ext (funext fun i => ?_) rfl⟩
    change rv O (y.1 i) = rv O (u i)
    simp only [u]
    split_ifs with hi
    · rfl
    · exact (hunm i hi).symm
  have hclose : ∀ i, O.valuation (w i - u i) < O.valuation b := by
    intro i
    simp only [w, u]
    split_ifs with hi
    · exact Valuation.map_sub_lt _ (hmv i hi) hi
    · simpa using zero_lt_iff.mpr hvb
  have hwA : (w, y.2) ∈ A :=
    (isInvariant_const_iff hvb).mp (hinv y.2) u hu (mem_openPolydisc.mpr hclose)
  refine ⟨(w, y.2), hwA, ?_⟩
  have hmoved : ∀ i, O.valuation (w i) < O.valuation b ↔ O.valuation (y.1 i) < O.valuation b := by
    intro i
    simp only [w]
    split_ifs with hi
    · exact iff_of_true (hmv i hi) hi
    · rw [← unsignedValue_rv, hunm i hi, unsignedValue_rv]
  rw [boundedPreparation_of_moved_iff hmoved, ← hz2]
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [w]
  split_ifs <;> ring

end Image

/-! ### Definability and the extended notion -/

section Definable

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Remark 4.9 with Definition 4.8**: `f` is a proper special covariant bijection on the proper
invariant set `A`: a proper special covariant bijection of Definition 4.8 on `A` (which then has to
be doubly bounded as soon as one centripetal transformation occurs), or the preparation by a point
`b` of the base, with every `VF`-fiber of `A` `v(b)`-invariant, followed by a proper special
covariant bijection on the prepared set. -/
inductive IsProperSpecialCovariant (S : SortedSubstructure M₀) {n r : ℕ}
    (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) :
    {r' : ℕ} → ((Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)) →
      Prop
  | special {r' : ℕ}
      {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      (hf : IsSpecialCovariant S .proper A f) : IsProperSpecialCovariant S A f
  | prepared {r' : ℕ} (b : K) (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0) (hA : IsProperInvariant O A)
      (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber A t))
      {g : (Fin (n + 1) → K) × (Fin (r + (n + 1)) → RV0 O) →
        (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      (hg : IsSpecialCovariant S .proper (boundedPreparation O b '' A) g) :
      IsProperSpecialCovariant S A (g ∘ boundedPreparation O b)

/-- A proper special covariant bijection is injective. -/
theorem IsProperSpecialCovariant.injOn {S : SortedSubstructure M₀} {n r r' : ℕ}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsProperSpecialCovariant S A f) : InjOn f A := by
  cases h with
  | special hf => exact hf.injOn
  | prepared b _ _ _ _ hg =>
    exact hg.injOn.comp (boundedPreparation_injective b).injOn (mapsTo_image _ _)

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

open Term in
/-- The graph of the preparation by a point of the base is definable over the base. The auxiliary
field coordinates are `1` and `2` (characterized by `e e = e`, `e ≠ 0` and `e' - e = e`). -/
theorem mixedPred_boundedPreparation_graph {S : SortedSubstructure M₀} {n r : ℕ} {b : K}
    (hb : b ∈ S.carrier .vf) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin (r + n))
      (fun v t => boundedPreparation O b (v ∘ Sum.inl, t ∘ Sum.inl) =
        (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  have hF' := hF.toInterpretsFieldTerms
  have h₀ : (∅ : Set K) ⊆ S.carrier .vf := empty_subset _
  have hc₀ : ({b} : Set K) ⊆ S.carrier .vf := singleton_subset_iff.mpr hb
  let q₀ : ({b} : Set K) := ⟨b, rfl⟩
  have he₁ : MixedPred (O := O) (J := L) (P := P) S (I := (Fin n ⊕ Fin n) ⊕ Fin 2)
      (R := Fin r ⊕ Fin (r + n)) (fun w _ => w (.inr 0) * w (.inr 0) = w (.inr 0)) :=
    (mixedPredS_eq_term hF h₀ (cMul F.toFieldTerms (var (.inr 0)) (var (.inr 0))) (var (.inr 0))
      ![.inr 0]).congr fun w s => by simp [realize_cMul (O := O) hF']
  have he₂ : MixedPred (O := O) (J := L) (P := P) S (I := (Fin n ⊕ Fin n) ⊕ Fin 2)
      (R := Fin r ⊕ Fin (r + n)) (fun w _ => w (.inr 1) - w (.inr 0) = w (.inr 0)) :=
    (mixedPredS_eq_term hF h₀ (cSub F.toFieldTerms (var (.inr 0)) (var (.inr 1))) (var (.inr 1))
      ![.inr 1, .inr 0]).congr fun w s => by simp [realize_cSub (O := O) hF']
  have hmv : ∀ i : Fin n, MixedPred (O := O) (J := L) (P := P) S
      (I := (Fin n ⊕ Fin n) ⊕ Fin 2) (R := Fin r ⊕ Fin (r + n))
      (fun w _ => O.valuation (w (.inl (.inl i))) < O.valuation b) := fun i =>
    (mixedPredS_val_le hF hc₀ (var (.inl q₀)) (var (.inr 0)) ![.inl (.inl i)]).not.congr
      fun w s => by simp [q₀]
  have hz : ∀ i : Fin n, MixedPred (O := O) (J := L) (P := P) S
      (I := (Fin n ⊕ Fin n) ⊕ Fin 2) (R := Fin r ⊕ Fin (r + n))
      (fun w _ => w (.inl (.inr i)) - w (.inl (.inl i)) = b) := fun i =>
    (mixedPredS_eq_term hF hc₀ (cSub F.toFieldTerms (var (.inr 0)) (var (.inr 1)))
      (var (.inl q₀)) ![.inl (.inr i), .inl (.inl i)]).congr
        fun w s => by simp [realize_cSub (O := O) hF', q₀]
  have big := (he₁.and ((MixedPred.eq_zero hF (.inr 0)).not.and he₂)).and
    ((MixedPred.iInter fun j : Fin r => MixedPred.eq_rv (.inr (Fin.castAdd n j)) (.inl j)).and
      (MixedPred.iInter fun i : Fin n =>
        ((hmv i).and ((hz i).and (mixedPred_rv_eq (.inr 1) (.inr (Fin.natAdd r i))))).or
          ((hmv i).not.and ((MixedPred.eq_vf (.inl (.inr i)) (.inl (.inl i))).and
            (mixedPred_rv_eq (.inr 0) (.inr (Fin.natAdd r i)))))))
  refine ((big.comap id
    (Sum.inl : Fin r ⊕ Fin (r + n) → (Fin r ⊕ Fin (r + n)) ⊕ Empty)).exists_mixed
    (Y := Fin 2) (Z := Empty)).congr fun v t => ?_
  rw [boundedPreparation_eq_iff]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · rintro ⟨e, -, ⟨he1, he10, he2⟩, hcs, hcase⟩
    have e1 : e 0 = 1 := mul_left_cancel₀ he10 (he1.trans (mul_one _).symm)
    have e2 : e 1 = 2 := by rw [e1] at he2; linear_combination he2
    rw [e1, e2] at hcase
    exact ⟨hcs, hcase⟩
  · rintro ⟨hcs, hcase⟩
    refine ⟨![1, 2], Empty.elim, ⟨by norm_num, one_ne_zero, by norm_num⟩, hcs, ?_⟩
    simpa using hcase

/-- **The graph of a proper special covariant bijection on a definable set is definable over the
base.** -/
theorem IsProperSpecialCovariant.mixedPred_graph {S : SortedSubstructure M₀} {n r r' : ℕ}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsProperSpecialCovariant S A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn A f) := by
  cases h with
  | special hf => exact hf.mixedPred_graph hF hA
  | prepared b hb _ _ _ hg =>
    have hp : MixedPred (O := O) (J := L) (P := P) S (GraphOn A (boundedPreparation O b)) :=
      (hA.comap Sum.inl Sum.inl).and (mixedPred_boundedPreparation_graph hF hb)
    exact mixedPred_graph_comp hp (hg.mixedPred_graph hF (mixedPred_image hp))

attribute [local instance] Preorder.topology

/-- **The preparation has Jacobian `1`**: near every point the moved coordinates do not change,
and it is a translation. -/
theorem isUnimodularOn_boundedPreparation {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S) (reg : VFRegularity S) {n r : ℕ}
    {A : Set ((Fin n → K) × (Fin r → RV0 O))} {b : K} (hb : b ∈ S.carrier .vf)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    IsUnimodularOn S A (boundedPreparation O b) := by
  have hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A (boundedPreparation O b)) :=
    (hA.comap Sum.inl Sum.inl).and (mixedPred_boundedPreparation_graph hF hb)
  refine isUnimodularOn_of_jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl) hA.to_set
    (mixedPred_image hg).to_set (boundedPreparation_injective b).injOn rfl hg
    (EssentialBijection.ofInjOn_jacobianOne I reg _ _ _ _ _ _ _ sortedDefinableOver_empty
      (vfDimLT_empty n) fun a t _ _ U hU haU hUc J hJ => ?_)
  -- the moved coordinates are constant on `U`
  have hmoved : ∀ a' ∈ U, ∀ i,
      (O.valuation (a' i) < O.valuation b ↔ O.valuation (a i) < O.valuation b) := by
    intro a' ha' i
    have h := congrFun (hUc a' ha').2 (Fin.natAdd r i)
    simp only [boundedPreparation, Fin.append_right] at h
    constructor
    · intro h1
      by_contra h2
      rw [ite_eq_left h1, ite_eq_right h2] at h
      exact rv_two_ne_rv_one O h
    · intro h2
      by_contra h1
      rw [ite_eq_right h1, ite_eq_left h2] at h
      exact rv_two_ne_rv_one O h.symm
  refine jacobian_eq_one_of_translation hU haU
    (fun i => if O.valuation (a i) < O.valuation b then b else 0) (fun a' ha' => ?_) hJ
  funext i
  simp only [boundedPreparation, Pi.add_apply, hmoved a' ha' i]
  split_ifs <;> simp

/-- **Proper special covariant bijections have Jacobian `1`** (they are unimodular on definable
sets). -/
theorem IsProperSpecialCovariant.isUnimodularOn {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S) (reg : VFRegularity S) {n r r' : ℕ}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsProperSpecialCovariant S A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    IsUnimodularOn S A f := by
  cases h with
  | special hf => exact hf.isUnimodularOn hF I reg hA
  | prepared b hb _ _ _ hg =>
    have hp := isUnimodularOn_boundedPreparation hF I reg hb hA
    exact hp.comp I reg (hg.isUnimodularOn hF I reg (mixedPred_image hp.mixedPred_graph))

/-- **Proper special covariant bijections are morphisms of `μVF[k]`**: a proper special
covariant bijection `f` from the points of `(A, ω)` onto those of `(B, σ)` with
`σ(f(x)) = ω(x)`. -/
@[expose]
def IsProperSpecialCovariant.toHom {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {n : ℕ} {𝒜 ℬ : MuVFObject M₀ S (n + 1)}
    {f : (Fin (n + 1) → K) × (Fin 𝒜.rvArity → RV0 O) →
      (Fin (n + 1) → K) × (Fin ℬ.rvArity → RV0 O)}
    (h : IsProperSpecialCovariant S (fromSorted 𝒜.carrier) f)
    (himg : f '' fromSorted 𝒜.carrier = fromSorted ℬ.carrier)
    (hform : ∀ x (hx : x ∈ 𝒜.carrier) y (hy : y ∈ ℬ.carrier),
      mixedPoint (f (x .vf, x .rv)).1 (f (x .vf, x .rv)).2 = y → 𝒜.form ⟨x, hx⟩ = ℬ.form ⟨y, hy⟩) :
    𝒜.Hom ℬ :=
  (h.isUnimodularOn hF I.toVFDimensionInputs I.reg
    (mixedPred_of_sorted mem_fromSorted_iff 𝒜.definable)).toHom himg hform

end Definable

end IntegrationTCVF.Section4
