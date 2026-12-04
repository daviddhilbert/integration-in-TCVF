module

public import TCVFSection3.WeightedCuts
public import TCVFSection3.FiberedPieces
public import TCVFSection3.LambdaMap
import all Section4.SignedValueGeneration
import all Section4.SignedRectangleFactors
import all Section4.ValueScissors
import all Section4.CanonicalChartMaps
import all Section4.PositiveRectangles
import all Section4.ResidueProducts
import all Section4.ResidueWeights
import all Section4.DefinableResidueMatrices
import all Section4.NormalRectangles
import all Section4.Subrectangles
import all Section4.RectangleClasses
import all Section4.ValueStratification

/-!
# Normalized remainders of weighted rectangles

A remainder of a weighted rectangle `R` is a weighted rectangle whose value set is the support
`B(D)` of an affine piece of rank `n` smaller than the height of `R` (`B` a frame, `D ⊆ |Γ|^n`).
It is the image of a weighted rectangle of height `n` under an explicit monomial map
(`remChart`): the eliminated value coordinates become free unit coordinates, and a point with the
unit coordinates `u` and the value coordinates `z` goes to the point whose free value coordinates
are `z` and whose eliminated coordinates are `c_i u_i Π_j P(b_ij)(z_j)`, the constants `c_i` being
the monomial lifts of the intercepts of `B`. The volume form of the normalized rectangle is the
one transported by this map (`remForm`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Frames

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance remAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance remSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

/-- **The frame of a remainder read on all the coordinates of a rectangle**: the value
coordinates are those of the frame `B`; the residue coordinates are dependent, with zero rows and
intercepts. -/
@[expose]
def bigFrame {k n : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (B : ValueFrame G n R.rect.r) : ValueFrame G n k where
  free := ⟨fun j => R.canon (.inr (B.free j)), fun a b h =>
    B.free.injective (Sum.inr_injective (R.canon.injective h))⟩
  rows i j := Sum.elim (fun _ => 0) (fun b => B.rows b j) (R.canon.symm i)
  shift i := Sum.elim (fun _ => 0) (fun b => B.shift b) (R.canon.symm i)
  freeRow i j := by simpa using B.freeRow i j
  freeShift i := by simpa using B.freeShift i

variable {k n : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
  (B : ValueFrame G n R.rect.r)

theorem bigFrame_free (j : Fin n) : (bigFrame R B).free j = R.canon (.inr (B.free j)) := rfl

theorem bigFrame_rows_inl (a : Fin R.rect.m) (j : Fin n) :
    (bigFrame R B).rows (R.canon (.inl a)) j = 0 := by
  simp [bigFrame]

theorem bigFrame_rows_inr (b : Fin R.rect.r) (j : Fin n) :
    (bigFrame R B).rows (R.canon (.inr b)) j = B.rows b j := by
  simp [bigFrame]

theorem bigFrame_shift_inl (a : Fin R.rect.m) : (bigFrame R B).shift (R.canon (.inl a)) = 0 := by
  simp [bigFrame]

theorem bigFrame_shift_inr (b : Fin R.rect.r) :
    (bigFrame R B).shift (R.canon (.inr b)) = B.shift b := by
  simp [bigFrame]

theorem canon_inl_not_mem (a : Fin R.rect.m) : R.canon (.inl a) ∉ Set.range (bigFrame R B).free := by
  rintro ⟨j, hj⟩
  rw [bigFrame_free] at hj
  exact Sum.inr_ne_inl (R.canon.injective hj)

theorem bigFrame_eval_inl (z : Fin n → Additive O.ValueGroupˣ) (a : Fin R.rect.m) :
    (bigFrame R B).eval z (R.canon (.inl a)) = 0 := by
  simp [ValueFrame.eval, actRows, bigFrame_rows_inl, bigFrame_shift_inl]

theorem bigFrame_eval_inr (z : Fin n → Additive O.ValueGroupˣ) (b : Fin R.rect.r) :
    (bigFrame R B).eval z (R.canon (.inr b)) = B.eval z b := by
  simp [ValueFrame.eval, actRows, bigFrame_rows_inr, bigFrame_shift_inr]

/-- The residue coordinates and the eliminated value coordinates of a rectangle. -/
@[expose]
def depSplit₀ : Fin R.rect.m ⊕ B.dependent ≃
    {x : Fin R.rect.m ⊕ Fin R.rect.r // x ∉ Set.range (Sum.inr ∘ B.free)} where
  toFun := Sum.elim (fun a => ⟨.inl a, fun ⟨_, hj⟩ => Sum.inr_ne_inl hj⟩)
    (fun d => ⟨.inr d.val, fun ⟨j, hj⟩ => d.property ⟨j, Sum.inr_injective hj⟩⟩)
  invFun y := match y with
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, h⟩ => .inr ⟨b, fun ⟨j, hj⟩ => h ⟨j, congrArg Sum.inr hj⟩⟩
  left_inv x := by rcases x with a | d <;> rfl
  right_inv y := by rcases y with ⟨a | b, h⟩ <;> rfl

theorem canon_mem_range_iff (x : Fin R.rect.m ⊕ Fin R.rect.r) :
    R.canon x ∈ Set.range (bigFrame R B).free ↔ x ∈ Set.range (Sum.inr ∘ B.free) := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, R.canon.injective hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, congrArg R.canon hj⟩

/-- The residue coordinates and the eliminated value coordinates, as the dependent coordinates of
`bigFrame`. -/
@[expose]
def depSplit : Fin R.rect.m ⊕ B.dependent ≃ (bigFrame R B).dependent :=
  (depSplit₀ R B).trans (Equiv.subtypeEquiv R.canon fun x => not_congr (canon_mem_range_iff R B x).symm)

/-- The coordinates of the unit tuples of the normalized rectangle: the residue coordinates of
`R`, then the eliminated value coordinates, numbered by `idx`. -/
@[expose]
def bigOmit {l : ℕ} (idx : Fin l ≃ B.dependent) : Fin (R.rect.m + l) ≃ (bigFrame R B).dependent :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) idx).trans (depSplit R B))

theorem bigOmit_castAdd {l : ℕ} (idx : Fin l ≃ B.dependent) (a : Fin R.rect.m) :
    (bigOmit R B idx (Fin.castAdd l a)).val = R.canon (.inl a) := by
  simp [bigOmit, depSplit, depSplit₀]

end Frames

section Normal

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance remAdditiveStructure' : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance remSignedStructure' : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable {k : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
  (p : DefinablePiece JG G R.rect.r)

/-- The number of eliminated value coordinates of a remainder. -/
abbrev remLost : ℕ := R.rect.r - p.rank

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem rank_le_height : p.rank ≤ R.rect.r := by
  simpa using Fintype.card_le_of_injective p.frame.free p.frame.free.injective

open Classical in
/-- The eliminated value coordinates, numbered. -/
@[expose]
def remIdx : Fin (remLost R p) ≃ p.frame.dependent :=
  (Fintype.equivFinOfCardEq (complement_count p.frame.free)).symm

/-- The unit tuples of the normalized remainder: those of `R`, then arbitrary units in the
eliminated coordinates. -/
@[expose]
def remUnits : Set (Fin (R.rect.m + remLost R p) → v.ker) :=
  packedProduct O v (Equiv.refl _) (Equiv.refl _) R.rect.units univ

variable (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))

include hv in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem remUnits_def : isRVSet M₀ S (unitSet O v (Equiv.refl _) (remUnits R p)) := by
  unfold remUnits
  rw [packedProduct_code]
  exact (isRVSet_precomp _ R.rect.unitsDef).inter
    (isRVSet_precomp _ (unit_univ_definable O v hv hO.out P S (Equiv.refl (Fin (remLost R p)))))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem remDegree : R.rect.m + remLost R p + p.rank = k := by
  show R.rect.m + (R.rect.r - p.rank) + p.rank = k
  have h1 := R.rect.degree
  have h2 := rank_le_height R p
  omega

/-- **The normalized remainder**: the unit tuples `remUnits`, the values `D` of the piece. -/
@[expose]
def remRect : NormalRectangle (JG := JG) (G := G) O v hO.out P S k :=
  ⟨R.rect.m + remLost R p, p.rank, remDegree R p, remUnits R p, p.domain, remUnits_def R p hv,
    p.definable⟩

/-- The canonical coordinates of the normalized remainder. -/
@[expose]
def remCanon : Fin (R.rect.m + remLost R p) ⊕ Fin p.rank ≃ Fin k :=
  finSumFinEquiv.trans (finCongr (remDegree R p))

/-- The parameters `(z, b)` of the points of the normalized remainder. -/
@[expose]
def remParams : Set ((Fin p.rank → Additive (PositiveRV O)) × ((bigFrame R p.frame).dependent → v.ker)) :=
  {w | v ∘ w.1 ∈ p.domain ∧ w.2 ∘ bigOmit R p.frame (remIdx R p) ∈ remUnits R p}

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The coded parameters are the points of the normalized remainder. -/
theorem remParams_image :
    codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p =
      (remRect R p hv).points := by
  ext x
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨⟨_, hw2, rfl⟩, ⟨w.1, hw1, rfl⟩⟩
  · rintro ⟨⟨u, hu, hxu⟩, ⟨z, hz, hxz⟩⟩
    refine ⟨(z, u ∘ (bigOmit R p.frame (remIdx R p)).symm), ⟨hz, ?_⟩, ?_⟩
    · have h : (u ∘ (bigOmit R p.frame (remIdx R p)).symm) ∘ bigOmit R p.frame (remIdx R p) = u :=
        funext fun i => by simp
      rw [h]
      exact hu
    · funext i
      rcases i with i | j
      · change positiveRVToRV0 O (u ((bigOmit R p.frame (remIdx R p)).symm
          (bigOmit R p.frame (remIdx R p) i))).val.toMul = x (.inl i)
        rw [Equiv.symm_apply_apply]
        exact congrFun hxu i
      · exact congrFun hxz j

variable {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem bigFrame_lift_inl (z : Fin p.rank → Additive (PositiveRV O)) (a : Fin R.rect.m) :
    (bigFrame R p.frame).lift s z (R.canon (.inl a)) = 0 := by
  simp only [ValueFrame.lift, actRows, Pi.add_apply, bigFrame_rows_inl, bigFrame_shift_inl,
    ZeroMemClass.coe_zero, map_zero, add_zero]
  exact Finset.sum_eq_zero fun x _ => Module.zero_smul (z x)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem bigFrame_assemble_inl (z : Fin p.rank → Additive (PositiveRV O))
    (b : (bigFrame R p.frame).dependent → v.ker) (a : Fin R.rect.m) :
    (bigFrame R p.frame).assemble v s z b (R.canon (.inl a)) =
      (b ⟨R.canon (.inl a), canon_inl_not_mem R p.frame a⟩).val := by
  rw [ValueFrame.assemble, Pi.add_apply, bigFrame_lift_inl, zero_add]
  exact congrArg Subtype.val (ValueFrame.extend_dependent (T := Additive (PositiveRV O))
    (V := Additive O.ValueGroupˣ) v (bigFrame R p.frame) b
    ⟨R.canon (.inl a), canon_inl_not_mem R p.frame a⟩)

include hs in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem bigFrame_assemble_value_inr (z : Fin p.rank → Additive (PositiveRV O))
    (b : (bigFrame R p.frame).dependent → v.ker) (j : Fin R.rect.r) :
    v ((bigFrame R p.frame).assemble v s z b (R.canon (.inr j))) = p.frame.eval (v ∘ z) j := by
  have h := congrFun ((bigFrame R p.frame).assemble_value v s hs z b) (R.canon (.inr j))
  rw [bigFrame_eval_inr] at h
  exact h

include hs in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- **The assembled parameters are the points of the remainder.** -/
theorem remAssembled_image (hsupp : R.rect.values = p.support) :
    (fun w => codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2)) '' remParams R p =
      {y | y ∘ R.canon ∈ R.rect.points} := by
  ext y
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    refine ⟨⟨w.2 ∘ bigOmit R p.frame (remIdx R p) ∘ Fin.castAdd (remLost R p), hw2.1, ?_⟩, ?_⟩
    · funext a
      have he : bigOmit R p.frame (remIdx R p) (Fin.castAdd _ a) =
          ⟨R.canon (.inl a), canon_inl_not_mem R p.frame a⟩ :=
        Subtype.ext (bigOmit_castAdd R p.frame (remIdx R p) a)
      show positiveRVToRV0 O _ = positiveRVToRV0 O _
      rw [bigFrame_assemble_inl]
      simp only [Function.comp_apply, Equiv.refl_apply, he]
      rfl
    · have hval : v ∘ (fun j => (bigFrame R p.frame).assemble v s w.1 w.2 (R.canon (.inr j))) =
          p.frame.eval (v ∘ w.1) :=
        funext fun j => bigFrame_assemble_value_inr R p hs w.1 w.2 j
      have hmem : v ∘ (fun j => (bigFrame R p.frame).assemble v s w.1 w.2 (R.canon (.inr j))) ∈
          R.rect.values := by
        rw [hval, hsupp]
        exact ⟨v ∘ w.1, hw1, rfl⟩
      exact ⟨_, hmem, funext fun j => rfl⟩
  · rintro ⟨⟨u, hu, hyu⟩, ⟨ζ, hζ, hyζ⟩⟩
    rw [hsupp] at hζ
    obtain ⟨z, hz, hzζ⟩ := hζ
    let x : Fin k → Additive (PositiveRV O) := fun i =>
      Sum.elim (fun a => (u a).val) ζ (R.canon.symm i)
    have hxl (a : Fin R.rect.m) : x (R.canon (.inl a)) = (u a).val := by simp [x]
    have hxr (j : Fin R.rect.r) : x (R.canon (.inr j)) = ζ j := by simp [x]
    have hfree : (v ∘ x) ∘ (bigFrame R p.frame).free = z := by
      funext j
      change v (x (R.canon (.inr (p.frame.free j)))) = z j
      rw [hxr]
      have := congrFun hzζ (p.frame.free j)
      change p.frame.eval z (p.frame.free j) = v (ζ (p.frame.free j)) at this
      rw [← this]
      exact congrFun (p.frame.project_eval z) j
    have hframe : v ∘ x = (bigFrame R p.frame).eval ((v ∘ x) ∘ (bigFrame R p.frame).free) := by
      rw [hfree]
      funext i
      obtain ⟨c, rfl⟩ := R.canon.surjective i
      rcases c with a | j
      · change v (x (R.canon (.inl a))) = _
        rw [hxl, bigFrame_eval_inl]
        exact (u a).property
      · change v (x (R.canon (.inr j))) = _
        rw [hxr, bigFrame_eval_inr]
        exact (congrFun hzζ j).symm
    refine ⟨(x ∘ (bigFrame R p.frame).free, (bigFrame R p.frame).normalize v s hs x hframe), ⟨?_, ?_⟩, ?_⟩
    · change (v ∘ x) ∘ (bigFrame R p.frame).free ∈ p.domain
      rw [hfree]
      exact hz
    · refine ⟨?_, mem_univ _⟩
      convert hu using 1
      funext a
      apply Subtype.ext
      change x (bigOmit R p.frame (remIdx R p) (finSumFinEquiv (.inl a))).val -
        (bigFrame R p.frame).lift s (x ∘ (bigFrame R p.frame).free)
          (bigOmit R p.frame (remIdx R p) (finSumFinEquiv (.inl a))).val = (u a).val
      rw [finSumFinEquiv_apply_left, bigOmit_castAdd, bigFrame_lift_inl, hxl, sub_zero]
    · change codeTuple O ((bigFrame R p.frame).assemble v s (x ∘ (bigFrame R p.frame).free)
        ((bigFrame R p.frame).normalize v s hs x hframe)) = y
      rw [(bigFrame R p.frame).assemble_normalize v s hs x hframe]
      funext i
      obtain ⟨c, rfl⟩ := R.canon.surjective i
      rcases c with a | j
      · change positiveRVToRV0 O (x (R.canon (.inl a))).toMul = y (R.canon (.inl a))
        rw [hxl]
        exact congrFun hyu a
      · change positiveRVToRV0 O (x (R.canon (.inr j))).toMul = y (R.canon (.inr j))
        rw [hxr]
        exact congrFun hyζ j

/-! ### The volume form of the normalized remainder -/

/-- The matrix of exponents of the chart of a normalized remainder. -/
@[expose]
def remMatrix : Matrix (Fin k) (Fin k) F :=
  chartMatrix (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) (remCanon R p).symm

/-- The signed values of `R` over a tuple of signed values of the normalized remainder. -/
@[expose]
def remValues (x : Fin p.rank → SignedValueGroup O) : Fin R.rect.r → SignedValueGroup O :=
  positiveValueLabel O ∘ p.frame.eval (fun j => Additive.ofMul (x j).2)

/-- **The volume form of the normalized remainder**, transported by its chart:
`σ(B(x)) · (Π x)⁻¹ Π B(x) · sgn det`. -/
@[expose]
def remForm (x : Fin p.rank → SignedValueGroup O) : SignedValueGroup O :=
  R.form (remValues R p x) * ((∏ j, x j)⁻¹ * ∏ i, remValues R p x i) *
    signElement O (detSign (remMatrix R p))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem remValues_label (z : Fin p.rank → Additive O.ValueGroupˣ) :
    remValues R p (positiveValueLabel O ∘ z) = positiveValueLabel O ∘ p.frame.eval z := by
  unfold remValues positiveValueLabel
  rfl

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)

include interpret in
omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The positive signed values of a definable set of values, with any finite set of coordinates,
are definable. -/
theorem signedImage_definable {I : Type} [Fintype I] {D : Set (I → Additive O.ValueGroupˣ)}
    (hD : (G : Set (Additive O.ValueGroupˣ)).Definable JG D) :
    A.Definable JS ((fun γ => positiveValueLabel O ∘ γ) '' D) := by
  apply (interpret _).mpr
  intro b
  by_cases h : b = fun _ => (1 : SignTypeˣ)
  · subst h
    convert hD using 1
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have e : y = x := funext fun i => congrArg Prod.snd (congrFun hxy i)
      rwa [← e]
    · intro hx
      exact ⟨x, hx, rfl⟩
  · have e : signInsert (V := Additive O.ValueGroupˣ) b ⁻¹'
        ((fun γ => positiveValueLabel O ∘ γ) '' D) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨y, -, hxy⟩
      exact h (funext fun i => (congrArg Prod.fst (congrFun hxy i)).symm)
    rw [e]
    exact Set.definable_empty

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem init_comp_lastCases {α β : Type*} {r : ℕ} (g : α → β) (a : α) (f : Fin r → α) :
    Fin.init (g ∘ fun i => Fin.lastCases a f i) = g ∘ f := by
  funext b
  simp [Fin.init]

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem svg_form_identity (a P Q c : SignedValueGroup O) :
    a * (P⁻¹ * Q) * c * P = a * Q * c := by
  calc a * (P⁻¹ * Q) * c * P = a * Q * c * (P⁻¹ * P) := by ac_rfl
    _ = a * Q * c := by rw [inv_mul_cancel, mul_one]

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem svg_form_identity' {a' a P Q c : SignedValueGroup O} (h : a' * P = a * Q * c) :
    a' = a * (P⁻¹ * Q) * c := by
  calc a' = a' * P * P⁻¹ := by rw [mul_inv_cancel_right]
    _ = a * Q * c * P⁻¹ := by rw [h]
    _ = a * (P⁻¹ * Q) * c := by ac_rfl

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (lang : ValueLanguage (J := JG) G)

include interpret hmul lang in
omit [IsStrictOrderedRing F] in
/-- **The volume form of the normalized remainder is definable.** -/
theorem remForm_def (hsupp : R.rect.values = p.support) :
    A.Definable JS {w : Fin (p.rank + 1) → SignedValueGroup O |
      ∃ x : signedSet p.domain, x.val = Fin.init w ∧ w (Fin.last p.rank) = remForm R p x.val} := by
  classical
  let I := Fin (p.rank + 1) ⊕ (Fin R.rect.r ⊕ Fin 4)
  let Gr : Set (Fin p.rank ⊕ Fin R.rect.r → Additive O.ValueGroupˣ) :=
    {x | x ∘ Sum.inl ∈ p.domain ∧ p.frame.eval (x ∘ Sum.inl) = x ∘ Sum.inr}
  have hGr : (G : Set (Additive O.ValueGroupˣ)).Definable JG Gr :=
    ValueObject.graph_of_map p.frame.eval (lang.frame p.frame) p.domain p.definable
  let f1 : Fin p.rank ⊕ Fin R.rect.r → I := Sum.elim (fun j => .inl j.castSucc) (fun b => .inr (.inl b))
  have S1 := (signedImage_definable interpret hGr).preimage_comp f1
  let f2 : Fin (R.rect.r + 1) → I := Fin.lastCases (.inr (.inr 0)) (fun b => .inr (.inl b))
  have S2 := R.form_def.preimage_comp f2
  have S3 := gdef_mul_prod hmul (I := I) R.rect.r (fun b => .inr (.inl b)) (.inr (.inr 0)) (.inr (.inr 1))
  have S4 := gdef_mul_prod hmul (I := I) p.rank (fun j => .inl j.castSucc) (.inl (Fin.last p.rank))
    (.inr (.inr 2))
  have S5 := (gdef_signElement hmul (detSign (remMatrix R p))).preimage_comp
    (fun _ : Fin 1 => (.inr (.inr 3) : I))
  have S6 := gdef_mul hmul (I := I) (.inr (.inr 1)) (.inr (.inr 3)) (.inr (.inr 2))
  have h := (S1.inter (S2.inter (S3.inter (S4.inter (S5.inter S6))))).exists_of_finite
  convert h using 1
  ext w
  constructor
  · rintro ⟨⟨x, hx⟩, hxw, hlast⟩
    obtain ⟨z, hz, rfl⟩ := hx
    let γ := remValues R p (positiveValueLabel O ∘ z)
    have hγ : γ ∈ signedSet R.rect.values := by
      rw [hsupp]
      exact ⟨p.frame.eval z, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨Sum.elim γ ![R.form γ, R.form γ * ∏ i, γ i,
      w (Fin.last p.rank) * ∏ j : Fin p.rank, w (Fin.castSucc j),
      signElement O (detSign (remMatrix R p))], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine ⟨Sum.elim z (p.frame.eval z), ⟨hz, rfl⟩, ?_⟩
      funext i
      rcases i with j | b
      · exact congrFun hxw j
      · rfl
    · refine ⟨⟨γ, hγ⟩, ?_, ?_⟩
      · change γ = Fin.init (Sum.elim w _ ∘ fun i => Fin.lastCases (.inr (.inr 0) : I)
          (fun b => .inr (.inl b)) i)
        rw [init_comp_lastCases]
        rfl
      · simp [f2]
    · show R.form γ * ∏ i, γ i = R.form γ * ∏ i, γ i
      rfl
    · rfl
    · rfl
    · show w (Fin.last p.rank) * ∏ j : Fin p.rank, w (Fin.castSucc j) =
        (R.form γ * ∏ i, γ i) * signElement O (detSign (remMatrix R p))
      have e : (fun j : Fin p.rank => w (Fin.castSucc j)) = positiveValueLabel O ∘ z := hxw.symm
      rw [show (∏ j : Fin p.rank, w (Fin.castSucc j)) = ∏ j, (positiveValueLabel O ∘ z) j from by
        rw [e], hlast]
      exact svg_form_identity _ _ _ _
  · rintro ⟨u, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ := h1
    have hinit : Fin.init w = positiveValueLabel O ∘ (y ∘ Sum.inl) :=
      funext fun j => (congrFun hyu (.inl j)).symm
    have hγ : (fun b => u (.inl b)) = positiveValueLabel O ∘ p.frame.eval (y ∘ Sum.inl) := by
      funext b
      show _ = positiveValueLabel O (p.frame.eval (y ∘ Sum.inl) b)
      rw [hy2]
      exact (congrFun hyu (.inr b)).symm
    refine ⟨⟨Fin.init w, ?_⟩, rfl, ?_⟩
    · rw [hinit]
      exact ⟨_, hy1, rfl⟩
    obtain ⟨x', hx', hx'σ⟩ := h2
    have hx'γ : x'.val = fun b => u (.inl b) := by
      rw [hx']
      exact init_comp_lastCases (Sum.elim w u) (.inr (.inr 0) : I) (fun b => .inr (.inl b))
    have e2 : (Sum.elim w u ∘ f2) (Fin.last R.rect.r) = u (.inr 0) := by simp [f2]
    have hσ : u (.inr 0) = R.form (fun b => u (.inl b)) :=
      e2.symm.trans (hx'σ.trans (by rw [hx'γ]))
    have h3' : u (.inr 1) = u (.inr 0) * ∏ i, u (.inl i) := h3
    have h4' : u (.inr 2) = w (Fin.last p.rank) * ∏ j : Fin p.rank, w (Fin.castSucc j) := h4
    have h5' : u (.inr 3) = signElement O (detSign (remMatrix R p)) := h5
    have h6' : u (.inr 2) = u (.inr 1) * u (.inr 3) := h6
    have key : w (Fin.last p.rank) * ∏ j, Fin.init w j =
        R.form (fun b => u (.inl b)) * (∏ i, u (.inl i)) * signElement O (detSign (remMatrix R p)) := by
      have := h4'.symm.trans h6'
      rw [h3', h5', hσ] at this
      exact this
    have hrv : remValues R p (Fin.init w) = fun b => u (.inl b) := by
      rw [hinit, remValues_label, hγ]
    unfold remForm
    rw [hrv]
    exact svg_form_identity' key

include hv interpret hmul lang in
/-- **The normalized remainder** as a weighted rectangle. -/
@[expose]
def remWRect (hsupp : R.rect.values = p.support) :
    WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k where
  rect := remRect R p hv
  form := remForm R p
  form_def := remForm_def R p interpret hmul lang hsupp

/-! ### The chart of the normalized remainder -/

variable (s) in
/-- The chart bijection of a remainder. -/
@[expose]
def remEquiv :
    ((fun w => codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2)) '' remParams R p) ≃
      (codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p) :=
  chartEquiv v s (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) (remParams R p)

variable (s) in
/-- **The map of the chart of a normalized remainder**, on tuples: the inverse of the chart
bijection, read in the canonical coordinates. -/
@[expose]
def remMap (t : Fin (R.rect.m + remLost R p) ⊕ Fin p.rank → RV0 O) :
    Fin R.rect.m ⊕ Fin R.rect.r → RV0 O :=
  inverseChart (remEquiv R p s) (remCanon R p).symm (t ∘ (remCanon R p).symm) ∘ R.canon

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem remMap_code (w : (Fin p.rank → Additive (PositiveRV O)) ×
      ((bigFrame R p.frame).dependent → v.ker)) (hw : w ∈ remParams R p) :
    remMap R p s (codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) w) =
      codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2) ∘ R.canon := by
  have e1 : (codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) w ∘
      (remCanon R p).symm) ∘ (remCanon R p).symm.symm =
      codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) w :=
    funext fun x => by simp
  have h : (codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) w ∘
      (remCanon R p).symm) ∘ (remCanon R p).symm.symm ∈
      codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p := by
    rw [e1]
    exact ⟨w, hw, rfl⟩
  unfold remMap
  rw [inverseChart_of_mem _ _ h]
  have e2 : (⟨_, h⟩ : codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) ''
      remParams R p) = ⟨codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) w,
        w, hw, rfl⟩ := Subtype.ext e1
  rw [e2]
  unfold remEquiv
  rw [chartEquiv_symm_apply v s _ _ _ w hw]

include hs in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem remMap_mem (hsupp : R.rect.values = p.support) {t : Fin (R.rect.m + remLost R p) ⊕ Fin p.rank → RV0 O}
    (ht : t ∈ (remRect R p hv).points) : remMap R p s t ∈ R.rect.points := by
  rw [← remParams_image R p hv] at ht
  obtain ⟨w, hw, rfl⟩ := ht
  rw [remMap_code R p w hw]
  have h : codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2) ∈
      (fun w => codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2)) '' remParams R p :=
    ⟨w, hw, rfl⟩
  rw [remAssembled_image R p hs hsupp] at h
  exact h

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem remMap_injOn : Set.InjOn (remMap R p s) (remRect R p hv).points := by
  intro t ht t' ht' h
  have hm (t : Fin (R.rect.m + remLost R p) ⊕ Fin p.rank → RV0 O) (ht : t ∈ (remRect R p hv).points) :
      t ∘ (remCanon R p).symm ∈ {t' : Fin k → RV0 O | t' ∘ (remCanon R p).symm.symm ∈
        codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p} := by
    show (t ∘ (remCanon R p).symm) ∘ (remCanon R p).symm.symm ∈
      codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p
    rw [remParams_image R p hv]
    have e : (t ∘ (remCanon R p).symm) ∘ (remCanon R p).symm.symm = t := funext fun x => by simp
    rw [e]
    exact ht
  have h2 : inverseChart (remEquiv R p s) (remCanon R p).symm (t ∘ (remCanon R p).symm) =
      inverseChart (remEquiv R p s) (remCanon R p).symm (t' ∘ (remCanon R p).symm) := by
    have := congrArg (fun f => f ∘ R.canon.symm) h
    simpa [remMap, Function.comp_def] using this
  have h3 := injOn_inverseChart (remEquiv R p s) (remCanon R p).symm (hm t ht) (hm t' ht') h2
  funext x
  simpa using congrFun h3 (remCanon R p x)

include hs in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem remMap_surjOn (hsupp : R.rect.values = p.support) {q : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O}
    (hq : q ∈ R.rect.points) : ∃ t ∈ (remRect R p hv).points, remMap R p s t = q := by
  have h : q ∘ R.canon.symm ∈
      (fun w => codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2)) '' remParams R p := by
    rw [remAssembled_image R p hs hsupp]
    show (q ∘ R.canon.symm) ∘ R.canon ∈ R.rect.points
    convert hq using 1
    funext x
    simp
  obtain ⟨w, hw, hwq⟩ := h
  have hmem : codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) w ∈
      (remRect R p hv).points := by
    rw [← remParams_image R p hv]
    exact ⟨w, hw, rfl⟩
  refine ⟨_, hmem, ?_⟩
  rw [remMap_code R p w hw]
  have hwq' : codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2) = q ∘ R.canon.symm := hwq
  rw [hwq']
  funext x
  simp

variable (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

include powers in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem remMap_coord {t : Fin (R.rect.m + remLost R p) ⊕ Fin p.rank → RV0 O}
    (ht : t ∈ (remRect R p hv).points) :
    remMap R p s t ∘ R.canon.symm = scaledMonomial O P (chartConst s (bigFrame R p.frame))
      (remMatrix R p) 1 (t ∘ (remCanon R p).symm) := by
  have hm : t ∘ (remCanon R p).symm ∈ {t' : Fin k → RV0 O | t' ∘ (remCanon R p).symm.symm ∈
      codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p} := by
    show (t ∘ (remCanon R p).symm) ∘ (remCanon R p).symm.symm ∈
      codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p
    rw [remParams_image R p hv]
    have e : (t ∘ (remCanon R p).symm) ∘ (remCanon R p).symm.symm = t := funext fun x => by simp
    rw [e]
    exact ht
  funext i
  rw [scaledMonomial_one]
  have e := congrFun (inverseChart_eq_monomial P powers v s (bigFrame R p.frame)
    (bigOmit R p.frame (remIdx R p)) (remParams R p) (remCanon R p).symm _ hm) i
  simp only [remMap, Function.comp_apply, Equiv.apply_symm_apply]
  exact e

variable (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))

include hs powers reps pull in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The graph of the chart of a normalized remainder is definable. -/
theorem remMap_graph (hsupp : R.rect.values = p.support) :
    isRVSet M₀ S {w : (Fin (R.rect.m + remLost R p) ⊕ Fin p.rank) ⊕ (Fin R.rect.m ⊕ Fin R.rect.r) →
      RV0 O | ∃ q : (remRect R p hv).points, q.val = w ∘ Sum.inl ∧
        remMap R p s q.val = w ∘ Sum.inr} := by
  have hd : isRVSet M₀ S
      ((fun w => codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2)) '' remParams R p) := by
    rw [remAssembled_image R p hs hsupp]
    exact isRVSet_precomp R.canon (R.rect.points_definable pull)
  have he := definable_chartEquiv_graph P powers v s (bigFrame R p.frame)
    (bigOmit R p.frame (remIdx R p)) (remParams R p) S (fun i => reps _) hd
  have hG := isRVSet_restrictedGraph_inverseChart S (remEquiv R p s) (remCanon R p).symm he
  have h := isRVSet_precomp (M := M₀) (S := S)
    (Sum.map (remCanon R p).symm R.canon.symm :
      Fin k ⊕ Fin k → (Fin (R.rect.m + remLost R p) ⊕ Fin p.rank) ⊕ (Fin R.rect.m ⊕ Fin R.rect.r)) hG
  convert h using 1
  ext w
  have e1 : (w ∘ Sum.map (remCanon R p).symm R.canon.symm) ∘ Sum.inl = w ∘ Sum.inl ∘ (remCanon R p).symm :=
    rfl
  have e2 : (w ∘ Sum.inl ∘ (remCanon R p).symm) ∘ (remCanon R p).symm.symm = w ∘ Sum.inl :=
    funext fun x => by simp
  constructor
  · rintro ⟨q, hq1, h2⟩
    have h1 : w ∘ Sum.inl ∈ (remRect R p hv).points := hq1 ▸ q.property
    rw [hq1] at h2
    refine ⟨?_, ?_⟩
    · show (w ∘ Sum.inl ∘ (remCanon R p).symm) ∘ (remCanon R p).symm.symm ∈
        codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p
      rw [e2, remParams_image R p hv]
      exact h1
    · show (w ∘ Sum.inr) ∘ R.canon.symm = inverseChart (remEquiv R p s) (remCanon R p).symm
        (w ∘ Sum.inl ∘ (remCanon R p).symm)
      rw [← h2]
      funext x
      simp only [remMap, Function.comp_apply, Equiv.apply_symm_apply]
      rfl
  · rintro ⟨h1, h2⟩
    refine ⟨⟨w ∘ Sum.inl, ?_⟩, rfl, ?_⟩
    · change (w ∘ Sum.inl ∘ (remCanon R p).symm) ∘ (remCanon R p).symm.symm ∈
        codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) '' remParams R p at h1
      rw [e2, remParams_image R p hv] at h1
      exact h1
    · change w ∘ Sum.inr ∘ R.canon.symm = inverseChart (remEquiv R p s) (remCanon R p).symm
        (w ∘ Sum.inl ∘ (remCanon R p).symm) at h2
      funext x
      have := congrFun h2 (R.canon x)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      simp only [remMap, Function.comp_apply]
      exact this.symm

include hs in
omit [IsStrictOrderedRing F] in
/-- **The identity of volume forms of the chart of a normalized remainder.** -/
theorem remMap_form (hsupp : R.rect.values = p.support)
    {t : Fin (R.rect.m + remLost R p) ⊕ Fin p.rank → RV0 O} (ht : t ∈ (remRect R p hv).points) :
    (remWRect R p hv interpret hmul lang hsupp).formAt t = R.formAt (remMap R p s t) *
      valueJacobian O (fun i => signedLabel O hO.out (t ((remCanon R p).symm i)))
        (fun i => signedLabel O hO.out (remMap R p s t (R.canon.symm i))) *
      signElement O (detSign (remMatrix R p)) := by
  rw [← remParams_image R p hv] at ht
  obtain ⟨w, hw, rfl⟩ := ht
  rw [remMap_code R p w hw]
  have hβ : (fun j => signedLabel O hO.out (codeRectangle O v (bigFrame R p.frame)
      (bigOmit R p.frame (remIdx R p)) w (.inr j))) = positiveValueLabel O ∘ (v ∘ w.1) :=
    funext fun j => signedLabel_codeTuple v hv w.1 j
  have hγ : (fun b => signedLabel O hO.out (codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2)
      (R.canon (.inr b)))) = remValues R p (positiveValueLabel O ∘ (v ∘ w.1)) := by
    rw [remValues_label]
    funext b
    rw [signedLabel_codeTuple v hv, bigFrame_assemble_value_inr R p hs]
    rfl
  have hP1 : ∏ i, signedLabel O hO.out (codeRectangle O v (bigFrame R p.frame)
      (bigOmit R p.frame (remIdx R p)) w ((remCanon R p).symm i)) =
      ∏ j, (positiveValueLabel O ∘ (v ∘ w.1)) j := by
    rw [Fintype.prod_equiv (remCanon R p).symm _ (fun x => signedLabel O hO.out
      (codeRectangle O v (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) w x))
      (fun _ => rfl), Fintype.prod_sum_type]
    have h1 (a : Fin (R.rect.m + remLost R p)) : signedLabel O hO.out (codeRectangle O v
        (bigFrame R p.frame) (bigOmit R p.frame (remIdx R p)) w (.inl a)) = 1 := by
      have e := signedLabel_codeTuple v hv (fun a => (w.2 (bigOmit R p.frame (remIdx R p) a)).val) a
      refine e.trans ?_
      show positiveValueLabel O (v (w.2 (bigOmit R p.frame (remIdx R p) a)).val) = 1
      rw [(w.2 (bigOmit R p.frame (remIdx R p) a)).property]
      rfl
    rw [Finset.prod_eq_one fun a _ => h1 a, one_mul]
    exact Finset.prod_congr rfl fun j _ => congrFun hβ j
  have hP2 : ∏ i, signedLabel O hO.out ((codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2) ∘
      R.canon) (R.canon.symm i)) = ∏ b, remValues R p (positiveValueLabel O ∘ (v ∘ w.1)) b := by
    rw [Fintype.prod_equiv R.canon.symm _ (fun x => signedLabel O hO.out
      (codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2) (R.canon x))) (fun i => by simp),
      Fintype.prod_sum_type]
    have h1 (a : Fin R.rect.m) : signedLabel O hO.out (codeTuple O
        ((bigFrame R p.frame).assemble v s w.1 w.2) (R.canon (.inl a))) = 1 := by
      rw [signedLabel_codeTuple v hv, bigFrame_assemble_inl]
      show positiveValueLabel O (v (w.2 _).val) = 1
      rw [(w.2 _).property]
      rfl
    rw [Finset.prod_eq_one fun a _ => h1 a, one_mul]
    exact Finset.prod_congr rfl fun b _ => congrFun hγ b
  unfold WRect.formAt valueJacobian
  show remForm R p (fun j => signedLabel O hO.out (codeRectangle O v (bigFrame R p.frame)
      (bigOmit R p.frame (remIdx R p)) w (.inr j))) = R.form (fun b => signedLabel O hO.out
      (codeTuple O ((bigFrame R p.frame).assemble v s w.1 w.2) (R.canon (.inr b)))) * _ * _
  rw [hβ, hγ, hP1, hP2]
  rfl

include hs powers reps pull in
/-- **The chart of a normalized remainder**: a monomial map from the normalized remainder onto the
remainder, with the identity of volume forms. -/
@[expose]
def remChart (hsupp : R.rect.values = p.support) :
    RChart (remWRect R p hv interpret hmul lang hsupp) R where
  toFun q := ⟨remMap R p s q.val, remMap_mem R p hv hs hsupp q.property⟩
  injective q q' h := Subtype.ext (remMap_injOn R p hv q.property q'.property
    (congrArg Subtype.val h))
  graph := remMap_graph R p hv hs powers reps pull hsupp
  c := chartConst s (bigFrame R p.frame)
  c_pos := chartConst_pos s _
  M := remMatrix R p
  det_ne := chartMatrix_det_ne _ _ _
  coord q := remMap_coord R p hv powers q.property
  form q := remMap_form R p hv hs interpret hmul lang hsupp q.property

include hs powers reps pull in
omit [IsStrictOrderedRing F] in
/-- The chart of a normalized remainder is onto the remainder. -/
theorem remChart_surjective (hsupp : R.rect.values = p.support) :
    Function.Surjective (remChart R p hv hs interpret hmul lang powers reps pull hsupp).toFun := by
  intro q
  obtain ⟨t, ht, htq⟩ := remMap_surjOn R p hv hs hsupp q.property
  exact ⟨⟨t, ht⟩, Subtype.ext htq⟩

end Normal

end IntegrationTCVF.Section3
