module

public import TCVFSection3.Remark324Forcing

/-!
# Notation 3.30 · The sets `RV°°_δ`

For an extended radius `δ ∈ |Γ|_∞`, the paper's `𝔐_δ` is the open disc around `0` of radius `δ`
and `RV°°_δ = rv(𝔐_δ ∖ 0)`. In Lean's orientation the extended radii are the elements of
`O.ValueGroup`, whose `0` is the paper's `∞`, and `𝔐_δ = {a : |a| < δ}` (`maxDisc`); the sets
`RV°°_δ` are `RVooRadius`, as subsets of `RV^1` like `RVoo`.

* `mem_RVooRadius_iff`: `RV°°_δ` is the set of nonzero `x` with `|vrv(x)| < δ`.
* `RVooRadius_one`: `RV°°_1 = RV°°`, the paper's `RV°°_0 = RV°° = rv(𝔪 ∖ 0)`.
* `RVooRadius_zero`: `RV°°_0 = ∅`, the paper's `RV°°_∞`.
* `RVooRadius_mono`: `RV°°_δ` grows with `δ` (in the paper's orientation, shrinks as the radius
  grows).
* `RVoo_diff_RVooRadius`: for a unit `u`, `RV°° ∖ RV°°_u` is the set of nonzero `x` with
  `u ≤ |vrv(x)| < 1`, the annulus of Notation 3.30.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

variable (O) in
/-- **`𝔐_δ`**, the open disc around `0` of radius `δ ∈ |Γ|_∞`: the elements of absolute value less
than `δ`, in Lean's orientation. -/
@[expose]
def maxDisc (δ : O.ValueGroup) : Set K := {a | O.valuation a < δ}

variable (O) in
/-- **Notation 3.30, `RV°°_δ = rv(𝔐_δ ∖ 0)`**, for every extended radius `δ ∈ |Γ|_∞`, as a subset
of `RV^1`. -/
@[expose]
def RVooRadius (δ : O.ValueGroup) : Set (Fin 1 → RV0 O) :=
  {x | x 0 ∈ rv O '' (maxDisc O δ \ {0})}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `RV°°_δ` is the set of nonzero `x` with `|vrv(x)| < δ`. -/
theorem mem_RVooRadius_iff {δ : O.ValueGroup} {x : Fin 1 → RV0 O} :
    x ∈ RVooRadius O δ ↔ x 0 ≠ 0 ∧ unsignedValue O (x 0) < δ := by
  constructor
  · rintro ⟨a, ⟨ha, ha0⟩, hax⟩
    rw [← hax, unsignedValue_rv]
    exact ⟨(rv_eq_zero_iff O).not.mpr ha0, ha⟩
  · rintro ⟨h0, hlt⟩
    obtain ⟨a, ha⟩ := rv_surjective O (x 0)
    rw [← ha] at h0 hlt
    refine ⟨a, ⟨?_, fun ha0 => h0 ((rv_eq_zero_iff O).mpr ha0)⟩, ha⟩
    rw [unsignedValue_rv] at hlt
    exact hlt

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `RV°°_δ` as a set given by the unsigned value. -/
theorem RVooRadius_eq (δ : O.ValueGroup) :
    RVooRadius O δ = {x | x 0 ≠ 0 ∧ unsignedValue O (x 0) < δ} :=
  Set.ext fun _ => mem_RVooRadius_iff

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **`RV°°_1 = RV°°`**: the paper's `RV°°_0 = rv(𝔪 ∖ 0)`, in Lean's orientation. -/
theorem RVooRadius_one : RVooRadius O 1 = RVoo O := by
  rw [RVooRadius_eq]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **`RV°°_0 = ∅`**: the paper's `RV°°_∞`, in Lean's orientation. -/
theorem RVooRadius_zero : RVooRadius O 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx =>
    (not_lt_zero (mem_RVooRadius_iff.mp hx).2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `RV°°_δ ⊆ RV°°_δ'` for `δ ≤ δ'`. -/
theorem RVooRadius_mono {δ δ' : O.ValueGroup} (h : δ ≤ δ') :
    RVooRadius O δ ⊆ RVooRadius O δ' := fun _ hx =>
  mem_RVooRadius_iff.mpr ⟨(mem_RVooRadius_iff.mp hx).1, (mem_RVooRadius_iff.mp hx).2.trans_le h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **The annulus `RV°° ∖ RV°°_u`** of Notation 3.30: the nonzero `x` with `u ≤ |vrv(x)| < 1`. -/
theorem RVoo_diff_RVooRadius (u : O.ValueGroup) :
    RVoo O \ RVooRadius O u =
      {x : Fin 1 → RV0 O | x 0 ≠ 0 ∧ u ≤ unsignedValue O (x 0) ∧ unsignedValue O (x 0) < 1} := by
  ext x
  rw [← RVooRadius_one, Set.mem_sdiff, mem_RVooRadius_iff, mem_RVooRadius_iff, not_and, not_lt]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, h2 h0, h1⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h2⟩, fun _ => h1⟩

end IntegrationTCVF.Section3
