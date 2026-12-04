module

public import TCVFSection3.Remark324
public import Section2.FixedBaseResidueFormulas
public import Section5.FixedBaseResidueCalculus

/-!
# Remark 3.24 · `[K^+] = -[1]`

Remark 3.24 uses `[T] = -[1]` in `K μΓRES[1]`, where `T = K^+`. In the residue field, an ordered
field, `K^+` is cut into `(0, 1)`, `{1}` and `(1, ∞)`, and `x ↦ x/(1 - x)`, `x ↦ x - 1` map the two
open pieces onto `K^+`; their normalized derivatives `1/(1 - x)` and `x/(x - 1)` are positive.
This module proves the lifted relation `[K^+] + [1] = 0` in `K μΓRV[1]`, both with the volume form
`1` (`rcls_Tobj_add_one`).

The definability in `RV` of residue-field sets defined by ordered-field terms is the first paper's
(`fixedBase_embedded_residue_definable`). It assumes a theory `T` of the residue field with
quantifier elimination, in a language whose only relation is the order and which names the
ordered-field operations; `ResidueFieldQE` bundles these hypotheses.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder
open FirstOrder.Language Set Filter Topology

/-! ### Derivatives of the two maps -/

section Derivatives

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R]
  [OrderTopology R]

/-- The normalized derivative of `x ↦ x/(1 - x)` at `r ∈ (0, 1)` is `1/(1 - r)`. -/
theorem hasOrderDerivAt_lowRatio {r : R} (h0 : 0 < r) (h1 : r < 1) :
    IntegrationTCVF.Section2.HasOrderDerivAt (fun s => r * s / (1 - r * s) / (r / (1 - r)))
      (1 - r)⁻¹ 1 := by
  have hr : r ≠ 0 := h0.ne'
  have hr1 : (1 : R) - r ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hnum := hasOrderDerivAt_const_mul r (hasOrderDerivAt_id' (1 : R))
  have hden := hasOrderDerivAt_add (hasOrderDerivAt_const (1 : R) 1)
    (hasOrderDerivAt_const_mul (-r) (hasOrderDerivAt_id' (1 : R)))
  have hden1 : (1 : R) + -r * 1 ≠ 0 := by rw [mul_one, ← sub_eq_add_neg]; exact hr1
  have hq := hasOrderDerivAt_div hnum hden hden1
  have hc : r / (1 - r) ≠ 0 := div_ne_zero hr hr1
  have h := hasOrderDerivAt_div hq (hasOrderDerivAt_const (r / (1 - r)) 1) hc
  convert h using 1
  · funext s
    ring
  · simp only [mul_one, mul_zero, sub_zero, ← sub_eq_add_neg]
    field_simp
    ring

/-- The normalized derivative of `x ↦ x - 1` at `r > 1` is `r/(r - 1)`. -/
theorem hasOrderDerivAt_highShift {r : R} (h1 : 1 < r) :
    IntegrationTCVF.Section2.HasOrderDerivAt (fun s => (r * s - 1) / (r - 1)) (r / (r - 1)) 1 := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hnum := hasOrderDerivAt_add (hasOrderDerivAt_const_mul r (hasOrderDerivAt_id' (1 : R)))
    (hasOrderDerivAt_const (-1 : R) 1)
  have h := hasOrderDerivAt_div hnum (hasOrderDerivAt_const (r - 1) 1) hr1
  convert h using 1
  · funext s
    ring
  · field_simp
    ring

end Derivatives

/-! ### Definability in the residue field -/

section ResidueDefinability

variable {k : Type*} [Field k] [LinearOrder k] {L : Language} [L.Structure k]
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := k) F)

include hF

theorem empty_definableFun_mul {I : Type*} {f g : (I → k) → k}
    (hf : (∅ : Set k).DefinableFun L f) (hg : (∅ : Set k).DefinableFun L g) :
    (∅ : Set k).DefinableFun L (fun x => f x * g x) := by
  have hMap : (∅ : Set k).DefinableMap L (fun x => ![f x, g x]) := by
    intro i
    fin_cases i <;> assumption
  have h := (F.mul.definableFun_realize (M := k)).comp hMap
  simpa only [hF.mul, Matrix.cons_val_zero, Matrix.cons_val_one] using h

theorem empty_definableFun_sub {I : Type*} {f g : (I → k) → k}
    (hf : (∅ : Set k).DefinableFun L f) (hg : (∅ : Set k).DefinableFun L g) :
    (∅ : Set k).DefinableFun L (fun x => f x - g x) := by
  have hMap : (∅ : Set k).DefinableMap L (fun x => ![f x, g x]) := by
    intro i
    fin_cases i <;> assumption
  have h := (F.sub.definableFun_realize (M := k)).comp hMap
  simpa only [hF.sub, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end ResidueDefinability

/-! ### The cut of `K^+` -/

section Canonical

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

variable (L O) in
/-- The first paper's hypotheses on the residue field, under which residue-field sets defined
without parameters are definable in `RV` over every base: a theory `T` of the residue field with
quantifier elimination, in a language whose only relation is the order and which names the
ordered-field operations. -/
@[expose]
def ResidueFieldQE : Prop :=
  ∃ (T : L.Theory) (_ : Residue O ⊨ T) (F : OrderedFieldTerms L), EliminatesQuantifiers T ∧
    (∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le) ∧
    InterpretsOrderedFieldTerms (A := Residue O) F

/-- The embedded image of a residue-field set defined without parameters is definable. -/
theorem isRVSet_embedded (hres : ResidueFieldQE O L) {I : Type} [Finite I]
    {D : Set (I → Residue O)}
    (hD : ∀ F : OrderedFieldTerms L, InterpretsOrderedFieldTerms (A := Residue O) F →
      (∅ : Set (Residue O)).Definable L D) :
    isRVSet M₀ S (embeddedResidueSet O D) := by
  obtain ⟨T, hT, F, qe, only, terms⟩ := hres
  exact fixedBase_embedded_residue_definable O hO.out P qe S only ∅ (fun _ h => h.elim) D
    (hD F terms) terms

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem mem_embedded_fin_one {D : Set (Fin 1 → Residue O)} {x : Fin 1 → RV0 O} :
    x ∈ embeddedResidueSet O D ↔ ∃ r, (fun _ : Fin 1 => r) ∈ D ∧ residueRV O r = x 0 := by
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v 0, ?_, rfl⟩
    convert hv using 1
    funext i
    rw [Fin.fin_one_eq_zero i]
  · rintro ⟨r, hr, hx⟩
    refine ⟨_, hr, funext fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact hx

theorem isPositiveRV_residueRV_iff {r : Residue O} : IsPositiveRV O (residueRV O r) ↔ 0 < r := by
  let _ := rvLinearOrder O hO.out
  rw [isPositiveRV_iff_pos O hO.out]
  conv_lhs => rw [← residueRV_zero (O := O)]
  exact (residueRV_strictMono O hO.out).lt_iff_lt

/-- `vrv` of a positive residue is `1`. -/
theorem signedValue_residueRV_of_pos {d : Residue O} (hd : 0 < d) :
    signedValue O hO.out (residueRV O d) = (signElement O 1 : WithZero (SignedValueGroup O)) := by
  rw [map_one, ← signedLabel_coe O hO.out (residueRV_ne_zero hd.ne'),
    signedLabel_of_unit (isPositiveRV_residueRV_iff.mpr hd)
      (unsignedValue_residueRV_of_ne_zero O hd.ne')]

variable (O) in
/-- The point `1` of `RV`. -/
@[expose]
def Oneset : Set (Fin 1 → RV0 O) := {x | x 0 = 1}

variable (O) in
/-- The lift of `(0, 1) ⊆ K^+`. -/
@[expose]
def Tlow : Set (Fin 1 → RV0 O) := embeddedResidueSet O {v | 0 < v 0 ∧ v 0 < 1}

variable (O) in
/-- The lift of `(1, ∞) ⊆ K^+`. -/
@[expose]
def Thigh : Set (Fin 1 → RV0 O) := embeddedResidueSet O {v | 1 < v 0}

theorem Tset_eq_embedded : Tset O = embeddedResidueSet O {v : Fin 1 → Residue O | 0 < v 0} := by
  ext x
  rw [mem_embedded_fin_one]
  constructor
  · rintro ⟨hpos, h1⟩
    have hr : x 0 ∈ range (residueRV O) := by
      rw [range_residueRV (O := O)]
      exact Or.inr h1
    obtain ⟨r, hr⟩ := hr
    refine ⟨r, ?_, hr⟩
    change 0 < r
    rw [← isPositiveRV_residueRV_iff, hr]
    exact hpos
  · rintro ⟨r, hr, hx⟩
    have hr' : 0 < r := hr
    refine ⟨?_, ?_⟩
    · rw [← hx]
      exact isPositiveRV_residueRV_iff.mpr hr'
    · rw [← hx]
      exact unsignedValue_residueRV_of_ne_zero O hr'.ne'

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem Oneset_eq_embedded :
    Oneset O = embeddedResidueSet O {v : Fin 1 → Residue O | v 0 = 1} := by
  ext x
  rw [mem_embedded_fin_one]
  constructor
  · intro hx
    exact ⟨1, rfl, by rw [residueRV_one]; exact (hx : x 0 = 1).symm⟩
  · rintro ⟨r, hr, hx⟩
    have hr' : r = 1 := hr
    change x 0 = 1
    rw [← hx, hr', residueRV_one]

theorem mem_Tset_iff {x : Fin 1 → RV0 O} :
    x ∈ Tset O ↔ ∃ r : Residue O, 0 < r ∧ residueRV O r = x 0 := by
  rw [Tset_eq_embedded, mem_embedded_fin_one]
  rfl

theorem mem_Tlow_iff {x : Fin 1 → RV0 O} :
    x ∈ Tlow O ↔ ∃ r : Residue O, (0 < r ∧ r < 1) ∧ residueRV O r = x 0 :=
  mem_embedded_fin_one

theorem mem_Thigh_iff {x : Fin 1 → RV0 O} :
    x ∈ Thigh O ↔ ∃ r : Residue O, 1 < r ∧ residueRV O r = x 0 :=
  mem_embedded_fin_one

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem embedded_injective {I : Type} :
    Function.Injective (fun x : I → Residue O => residueRV O ∘ x) :=
  (residueRV_injective O).comp_left

/-- `K^+ = (0, 1) ⊔ ({1} ⊔ (1, ∞))`, lifted to `RV`. -/
theorem Tset_eq_cut : Tset O = Tlow O ∪ (Oneset O ∪ Thigh O) := by
  rw [Tset_eq_embedded, Oneset_eq_embedded, Tlow, Thigh]
  simp only [embeddedResidueSet_eq_image, ← image_union]
  congr 1
  ext v
  simp only [mem_ofPred_eq, mem_union]
  constructor
  · intro h
    rcases lt_trichotomy (v 0) 1 with h1 | h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · rintro (⟨h, _⟩ | h | h)
    · exact h
    · rw [h]
      exact one_pos
    · exact zero_lt_one.trans h

theorem disjoint_Tlow_rest : Disjoint (Tlow O) (Oneset O ∪ Thigh O) := by
  rw [Oneset_eq_embedded, Tlow, Thigh]
  simp only [embeddedResidueSet_eq_image, ← image_union]
  rw [disjoint_image_iff embedded_injective, Set.disjoint_left]
  rintro v ⟨_, h1⟩ (h | h)
  · exact h1.ne h
  · exact lt_asymm h1 h

theorem disjoint_Oneset_Thigh : Disjoint (Oneset O) (Thigh O) := by
  rw [Oneset_eq_embedded, Thigh]
  simp only [embeddedResidueSet_eq_image]
  rw [disjoint_image_iff embedded_injective, Set.disjoint_left]
  intro v h h'
  have h1 : v 0 = 1 := h
  have h2 : 1 < v 0 := h'
  exact h2.ne' h1

theorem Tlow_subset : Tlow O ⊆ Tset O := fun x hx => by
  rw [Tset_eq_cut]
  exact Or.inl hx

theorem Thigh_subset : Thigh O ⊆ Tset O := fun x hx => by
  rw [Tset_eq_cut]
  exact Or.inr (Or.inr hx)

theorem Tlow_ne_zero : ∀ x ∈ Tlow O, ∀ i, x i ≠ 0 := fun x hx =>
  Tset_ne_zero x (Tlow_subset hx)

theorem Thigh_ne_zero : ∀ x ∈ Thigh O, ∀ i, x i ≠ 0 := fun x hx =>
  Tset_ne_zero x (Thigh_subset hx)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem Oneset_ne_zero : ∀ x ∈ Oneset O, ∀ i, x i ≠ 0 := fun x hx i => by
  rw [Fin.fin_one_eq_zero i, show x 0 = 1 from hx]
  exact rv_one_ne_zero

theorem OneThigh_ne_zero : ∀ x ∈ Oneset O ∪ Thigh O, ∀ i, x i ≠ 0 := by
  rintro x (hx | hx)
  · exact Oneset_ne_zero x hx
  · exact Thigh_ne_zero x hx

/-! #### Definability -/

theorem isRVSet_Oneset : isRVSet M₀ S (Oneset O) :=
  isRVSet_eq_param (S := S) (0 : Fin 1) 1 one_mem_base

theorem isRVSet_Tlow (hres : ResidueFieldQE O L) : isRVSet M₀ S (Tlow O) :=
  isRVSet_embedded hres fun F hF =>
    (empty_definable_const_lt F hF 0 (Or.inl rfl) 0).inter
      (empty_definable_lt_const F hF 1 (Or.inr rfl) 0)

theorem isRVSet_Thigh (hres : ResidueFieldQE O L) : isRVSet M₀ S (Thigh O) :=
  isRVSet_embedded hres fun F hF => empty_definable_const_lt F hF 1 (Or.inr rfl) 0

/-! #### The maps -/

/-- `x ↦ x/(1 - x)` on residues. -/
@[expose]
def lowMap (y : Fin 1 → RV0 O) : Fin 1 → RV0 O :=
  fun _ => residueRV O (rvResidue O (y 0) / (1 - rvResidue O (y 0)))

/-- `z ↦ z/(1 + z)` on residues. -/
@[expose]
def lowInv (y : Fin 1 → RV0 O) : Fin 1 → RV0 O :=
  fun _ => residueRV O (rvResidue O (y 0) / (1 + rvResidue O (y 0)))

/-- `x ↦ x - 1` on residues. -/
@[expose]
def highMap (y : Fin 1 → RV0 O) : Fin 1 → RV0 O :=
  fun _ => residueRV O (rvResidue O (y 0) - 1)

/-- `z ↦ z + 1` on residues. -/
@[expose]
def highInv (y : Fin 1 → RV0 O) : Fin 1 → RV0 O :=
  fun _ => residueRV O (rvResidue O (y 0) + 1)

theorem lowMap_mem {x : Fin 1 → RV0 O} (hx : x ∈ Tlow O) : lowMap x ∈ Tset O := by
  obtain ⟨r, ⟨h0, h1⟩, hr⟩ := mem_Tlow_iff.mp hx
  refine mem_Tset_iff.mpr ⟨r / (1 - r), div_pos h0 (sub_pos.mpr h1), ?_⟩
  simp only [lowMap, ← hr, rvResidue_residueRV]

theorem lowInv_mem {y : Fin 1 → RV0 O} (hy : y ∈ Tset O) : lowInv y ∈ Tlow O := by
  obtain ⟨r, h0, hr⟩ := mem_Tset_iff.mp hy
  have h1 : (0 : Residue O) < 1 + r := by linarith
  refine mem_Tlow_iff.mpr ⟨r / (1 + r), ⟨div_pos h0 h1, (div_lt_one h1).mpr (by linarith)⟩, ?_⟩
  simp only [lowInv, ← hr, rvResidue_residueRV]

theorem highMap_mem {x : Fin 1 → RV0 O} (hx : x ∈ Thigh O) : highMap x ∈ Tset O := by
  obtain ⟨r, h1, hr⟩ := mem_Thigh_iff.mp hx
  refine mem_Tset_iff.mpr ⟨r - 1, sub_pos.mpr h1, ?_⟩
  simp only [highMap, ← hr, rvResidue_residueRV]

theorem highInv_mem {y : Fin 1 → RV0 O} (hy : y ∈ Tset O) : highInv y ∈ Thigh O := by
  obtain ⟨r, h0, hr⟩ := mem_Tset_iff.mp hy
  refine mem_Thigh_iff.mpr ⟨r + 1, by linarith, ?_⟩
  simp only [highInv, ← hr, rvResidue_residueRV]

theorem lowInv_lowMap {x : Fin 1 → RV0 O} (hx : x ∈ Tlow O) : lowInv (lowMap x) = x := by
  obtain ⟨r, ⟨h0, h1⟩, hr⟩ := mem_Tlow_iff.mp hx
  have hr1 : (1 : Residue O) - r ≠ 0 := sub_ne_zero.mpr h1.ne'
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [lowInv, lowMap, ← hr, rvResidue_residueRV]
  congr 1
  field_simp
  ring

theorem lowMap_lowInv {y : Fin 1 → RV0 O} (hy : y ∈ Tset O) : lowMap (lowInv y) = y := by
  obtain ⟨r, h0, hr⟩ := mem_Tset_iff.mp hy
  have hr1 : (1 : Residue O) + r ≠ 0 := by linarith
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [lowInv, lowMap, ← hr, rvResidue_residueRV]
  congr 1
  field_simp
  ring

theorem highInv_highMap {x : Fin 1 → RV0 O} (hx : x ∈ Thigh O) : highInv (highMap x) = x := by
  obtain ⟨r, _, hr⟩ := mem_Thigh_iff.mp hx
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [highInv, highMap, ← hr, rvResidue_residueRV, sub_add_cancel]

theorem highMap_highInv {y : Fin 1 → RV0 O} (hy : y ∈ Tset O) : highMap (highInv y) = y := by
  obtain ⟨r, _, hr⟩ := mem_Tset_iff.mp hy
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [highInv, highMap, ← hr, rvResidue_residueRV, add_sub_cancel_right]

/-! #### Partial derivatives -/

/-- The normalized Jacobian `1/(1 - x)` of `x ↦ x/(1 - x)`. -/
@[expose]
def lowJac (y : Fin 1 → RV0 O) : Matrix (Fin 1) (Fin 1) (Residue O) :=
  !![(1 - rvResidue O (y 0))⁻¹]

/-- The normalized Jacobian `x/(x - 1)` of `x ↦ x - 1`. -/
@[expose]
def highJac (y : Fin 1 → RV0 O) : Matrix (Fin 1) (Fin 1) (Residue O) :=
  !![rvResidue O (y 0) / (rvResidue O (y 0) - 1)]

theorem lowMap_partials {a : Fin 1 → RV0 O} (ha : a ∈ Tlow O) :
    HasNormalizedPartials O lowMap a !![(1 - rvResidue O (a 0))⁻¹] := by
  obtain ⟨r, ⟨h0, h1⟩, hr⟩ := mem_Tlow_iff.mp ha
  have hra : rvResidue O (a 0) = r := by rw [← hr, rvResidue_residueRV]
  rw [hra]
  refine hasNormalizedPartials_of_eventually _ a
    (fun _ _ s => r * s / (1 - r * s) / (r / (1 - r)))
    (fun i j => Eventually.of_forall fun s => ?_) _ (fun i j => ?_)
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    change rvResidue O (residueRV O (rvResidue O (a 0 * residueRV O
        (Function.update (1 : Fin 1 → Residue O) 0 s 0)) /
        (1 - rvResidue O (a 0 * residueRV O (Function.update (1 : Fin 1 → Residue O) 0 s 0)))) /
        residueRV O (rvResidue O (a 0) / (1 - rvResidue O (a 0)))) = _
    rw [Function.update_self, ← hr, ← residueRV_mul, rvResidue_residueRV, rvResidue_residueRV,
      ← residueRV_div, rvResidue_residueRV]
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    exact hasOrderDerivAt_lowRatio h0 h1

theorem highMap_partials {a : Fin 1 → RV0 O} (ha : a ∈ Thigh O) :
    HasNormalizedPartials O highMap a !![rvResidue O (a 0) / (rvResidue O (a 0) - 1)] := by
  obtain ⟨r, h1, hr⟩ := mem_Thigh_iff.mp ha
  have hra : rvResidue O (a 0) = r := by rw [← hr, rvResidue_residueRV]
  rw [hra]
  refine hasNormalizedPartials_of_eventually _ a (fun _ _ s => (r * s - 1) / (r - 1))
    (fun i j => Eventually.of_forall fun s => ?_) _ (fun i j => ?_)
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    change rvResidue O (residueRV O (rvResidue O (a 0 * residueRV O
        (Function.update (1 : Fin 1 → Residue O) 0 s 0)) - 1) /
        residueRV O (rvResidue O (a 0) - 1)) = _
    rw [Function.update_self, ← hr, ← residueRV_mul, rvResidue_residueRV, rvResidue_residueRV,
      ← residueRV_div, rvResidue_residueRV]
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    exact hasOrderDerivAt_highShift h1

theorem lowDet_pos {a : Fin 1 → RV0 O} (ha : a ∈ Tlow O) : 0 < (1 - rvResidue O (a 0))⁻¹ := by
  obtain ⟨r, ⟨_, h1⟩, hr⟩ := mem_Tlow_iff.mp ha
  rw [← hr, rvResidue_residueRV]
  exact inv_pos.mpr (sub_pos.mpr h1)

theorem highDet_pos {a : Fin 1 → RV0 O} (ha : a ∈ Thigh O) :
    0 < rvResidue O (a 0) / (rvResidue O (a 0) - 1) := by
  obtain ⟨r, h1, hr⟩ := mem_Thigh_iff.mp ha
  rw [← hr, rvResidue_residueRV]
  exact div_pos (by linarith) (sub_pos.mpr h1)

/-! #### The graphs -/

theorem definable_lowMap_graph (hres : ResidueFieldQE O L) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : Tlow O => (lowMap x.val : Fin 1 → RV0 O)) := by
  have hD : ∀ F : OrderedFieldTerms L, InterpretsOrderedFieldTerms (A := Residue O) F →
      (∅ : Set (Residue O)).Definable L {v : Fin 1 ⊕ Fin 1 → Residue O |
        (0 < v (.inl 0) ∧ v (.inl 0) < 1) ∧
          v (.inr 0) - v (.inr 0) * v (.inl 0) = v (.inl 0)} := fun F hF =>
    ((empty_definable_const_lt F hF 0 (Or.inl rfl) (Sum.inl 0 : Fin 1 ⊕ Fin 1)).inter
      (empty_definable_lt_const F hF 1 (Or.inr rfl) (Sum.inl 0 : Fin 1 ⊕ Fin 1))).inter
      (DefinableFun.ofPred_eq (empty_definableFun_sub F hF
        (DefinableFun.proj L (i := (Sum.inr 0 : Fin 1 ⊕ Fin 1)))
        (empty_definableFun_mul F hF (DefinableFun.proj L (i := (Sum.inr 0 : Fin 1 ⊕ Fin 1)))
          (DefinableFun.proj L (i := (Sum.inl 0 : Fin 1 ⊕ Fin 1)))))
        (DefinableFun.proj L (i := (Sum.inl 0 : Fin 1 ⊕ Fin 1))))
  have h := isRVSet_embedded (S := S) hres hD
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : Tlow O, x.val = a .rv ∘ Sum.inl ∧ lowMap x.val = a .rv ∘ Sum.inr) ↔
    a .rv ∈ embeddedResidueSet O _
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨⟨x, hx⟩, hxa, hmap⟩
    obtain ⟨r, ⟨h0, h1⟩, hr⟩ := mem_Tlow_iff.mp hx
    have hr1 : (1 : Residue O) - r ≠ 0 := sub_ne_zero.mpr h1.ne'
    refine ⟨Sum.elim (fun _ => r) (fun _ => r / (1 - r)), ⟨⟨h0, h1⟩, ?_⟩, funext fun j => ?_⟩
    · change r / (1 - r) - r / (1 - r) * r = r
      field_simp
    · rcases j with j | j <;> rw [Fin.fin_one_eq_zero j]
      · change residueRV O r = a .rv (.inl 0)
        rw [hr]
        exact congrFun hxa 0
      · change residueRV O (r / (1 - r)) = a .rv (.inr 0)
        refine Eq.trans ?_ (congrFun hmap 0)
        simp only [lowMap, ← hr, rvResidue_residueRV]
  · rintro ⟨v, ⟨⟨h0, h1⟩, heq⟩, hv⟩
    have hv0 : a .rv (.inl 0) = residueRV O (v (.inl 0)) := (congrFun hv (.inl 0)).symm
    have hv1 : a .rv (.inr 0) = residueRV O (v (.inr 0)) := (congrFun hv (.inr 0)).symm
    have hx : a .rv ∘ Sum.inl ∈ Tlow O := mem_Tlow_iff.mpr ⟨v (.inl 0), ⟨h0, h1⟩, hv0.symm⟩
    refine ⟨⟨_, hx⟩, rfl, funext fun j => ?_⟩
    rw [Fin.fin_one_eq_zero j]
    change residueRV O (rvResidue O (a .rv (.inl 0)) / (1 - rvResidue O (a .rv (.inl 0)))) =
      a .rv (.inr 0)
    rw [hv0, hv1, rvResidue_residueRV]
    congr 1
    have : (1 : Residue O) - v (.inl 0) ≠ 0 := sub_ne_zero.mpr h1.ne'
    field_simp
    linear_combination -heq

theorem definable_highMap_graph (hres : ResidueFieldQE O L) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : Thigh O => (highMap x.val : Fin 1 → RV0 O)) := by
  have hD : ∀ F : OrderedFieldTerms L, InterpretsOrderedFieldTerms (A := Residue O) F →
      (∅ : Set (Residue O)).Definable L {v : Fin 1 ⊕ Fin 1 → Residue O |
        1 < v (.inl 0) ∧ v (.inl 0) - v (.inr 0) = 1} := fun F hF => by
    have hmap : (∅ : Set (Residue O)).DefinableMap L
        (fun v : Fin 1 ⊕ Fin 1 → Residue O => fun _ : Fin 1 => v (.inl 0) - v (.inr 0)) :=
      fun _ => empty_definableFun_sub F hF (DefinableFun.proj L (i := (Sum.inl 0 : Fin 1 ⊕ Fin 1)))
        (DefinableFun.proj L (i := (Sum.inr 0 : Fin 1 ⊕ Fin 1)))
    exact (empty_definable_const_lt F hF 1 (Or.inr rfl) (Sum.inl 0 : Fin 1 ⊕ Fin 1)).inter
      ((empty_definable_eq_const F hF 1 (Or.inr rfl) (0 : Fin 1)).preimage_map hmap)
  have h := isRVSet_embedded (S := S) hres hD
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : Thigh O, x.val = a .rv ∘ Sum.inl ∧ highMap x.val = a .rv ∘ Sum.inr) ↔
    a .rv ∈ embeddedResidueSet O _
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨⟨x, hx⟩, hxa, hmap⟩
    obtain ⟨r, h1, hr⟩ := mem_Thigh_iff.mp hx
    refine ⟨Sum.elim (fun _ => r) (fun _ => r - 1), ⟨h1, ?_⟩, funext fun j => ?_⟩
    · change r - (r - 1) = 1
      ring
    · rcases j with j | j <;> rw [Fin.fin_one_eq_zero j]
      · change residueRV O r = a .rv (.inl 0)
        rw [hr]
        exact congrFun hxa 0
      · change residueRV O (r - 1) = a .rv (.inr 0)
        refine Eq.trans ?_ (congrFun hmap 0)
        simp only [highMap, ← hr, rvResidue_residueRV]
  · rintro ⟨v, ⟨h1, heq⟩, hv⟩
    have heq' : v (.inl 0) - v (.inr 0) = 1 := heq
    have hv0 : a .rv (.inl 0) = residueRV O (v (.inl 0)) := (congrFun hv (.inl 0)).symm
    have hv1 : a .rv (.inr 0) = residueRV O (v (.inr 0)) := (congrFun hv (.inr 0)).symm
    have hx : a .rv ∘ Sum.inl ∈ Thigh O := mem_Thigh_iff.mpr ⟨v (.inl 0), h1, hv0.symm⟩
    refine ⟨⟨_, hx⟩, rfl, funext fun j => ?_⟩
    rw [Fin.fin_one_eq_zero j]
    change residueRV O (rvResidue O (a .rv (.inl 0)) - 1) = a .rv (.inr 0)
    rw [hv0, hv1, rvResidue_residueRV]
    congr 1
    linear_combination heq'

/-! #### The objects and the relation -/

/-- The object `{1}` of `μΓRV[1]` with the volume form `1`. -/
abbrev oneObj : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet (Oneset O) isRVSet_Oneset Oneset_ne_zero (fun _ => 1)
    (isRVSet_unitForm isRVSet_Oneset)

/-- The lift of `(0, 1)` with the volume form `1`. -/
abbrev TlowObj (hres : ResidueFieldQE O L) : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet (Tlow O) (isRVSet_Tlow hres) Tlow_ne_zero (fun _ => 1)
    (isRVSet_unitForm (isRVSet_Tlow hres))

/-- The lift of `(1, ∞)` with the volume form `1`. -/
abbrev ThighObj (hres : ResidueFieldQE O L) : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet (Thigh O) (isRVSet_Thigh hres) Thigh_ne_zero (fun _ => 1)
    (isRVSet_unitForm (isRVSet_Thigh hres))

/-- A positive leading term of value `1` and its image have the signed label `1`, so the identity
of the volume forms `1` holds with the sign `1`. -/
theorem unit_form_identity {x y : Fin 1 → RV0 O} (hx : x ∈ Tset O) (hy : y ∈ Tset O) :
    ((fun _ => 1 : (Fin 1 → RV0 O) → SignedValueGroup O) x) =
      (fun _ => 1 : (Fin 1 → RV0 O) → SignedValueGroup O) y *
        valueJacobian O (fun i => signedLabel O hO.out (x i))
          (fun i => signedLabel O hO.out (y i)) * signElement O 1 := by
  have hx1 : signedLabel O hO.out (x 0) = 1 := signedLabel_of_unit hx.1 hx.2
  have hy1 : signedLabel O hO.out (y 0) = 1 := signedLabel_of_unit hy.1 hy.2
  simp only [valueJacobian, Fin.prod_univ_one, hx1, hy1, map_one, inv_one, mul_one]

theorem Tlow_isomorphic (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (hres : ResidueFieldQE O L) : (TlowObj (S := S) hres).Isomorphic (Tobj (S := S)) := by
  let F : (Tlow O) ≃ (Tset O) :=
    { toFun := fun x => ⟨lowMap x.val, lowMap_mem x.property⟩
      invFun := fun y => ⟨lowInv y.val, lowInv_mem y.property⟩
      left_inv := fun x => Subtype.ext (lowInv_lowMap x.property)
      right_inv := fun y => Subtype.ext (lowMap_lowInv y.property) }
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ F (definable_lowMap_graph hres) lowMap
    (fun _ => rfl) (fun x => lowJac x.val) (fun _ => 1)
    (fun x _ => lowMap_partials x.property) (fun x _ => ?_) (fun x => ?_)
  · simp only [lowJac, Matrix.det_fin_one_of]
    exact signedValue_residueRV_of_pos (lowDet_pos x.property)
  · exact unit_form_identity (Tlow_subset x.property) (lowMap_mem x.property)

theorem Thigh_isomorphic (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (hres : ResidueFieldQE O L) : (ThighObj (S := S) hres).Isomorphic (Tobj (S := S)) := by
  let F : (Thigh O) ≃ (Tset O) :=
    { toFun := fun x => ⟨highMap x.val, highMap_mem x.property⟩
      invFun := fun y => ⟨highInv y.val, highInv_mem y.property⟩
      left_inv := fun x => Subtype.ext (highInv_highMap x.property)
      right_inv := fun y => Subtype.ext (highMap_highInv y.property) }
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ F (definable_highMap_graph hres)
    highMap (fun _ => rfl) (fun x => highJac x.val)
    (fun _ => 1) (fun x _ => highMap_partials x.property) (fun x _ => ?_) (fun x => ?_)
  · simp only [highJac, Matrix.det_fin_one_of]
    exact signedValue_residueRV_of_pos (highDet_pos x.property)
  · exact unit_form_identity (Thigh_subset x.property) (highMap_mem x.property)

/-- `[K^+] = [(0, 1)] + ([1] + [(1, ∞)])` in `K₊ μΓRV[1]`, all with the volume form `1`. -/
theorem cls_Tobj_cut (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (hres : ResidueFieldQE O L) :
    (muGammaRV M₀ S).cls (Tobj (S := S)) =
      (muGammaRV M₀ S).cls (TlowObj (S := S) hres) +
        ((muGammaRV M₀ S).cls (oneObj (S := S)) + (muGammaRV M₀ S).cls (ThighObj (S := S) hres)) := by
  have hOT : isRVSet M₀ S (Oneset O ∪ Thigh O) :=
    SortedDefinableOver.union isRVSet_Oneset (isRVSet_Thigh hres)
  have h1 := cls_ofSet_union laws sat isRVSet_Tset (isRVSet_Tlow hres) hOT Tset_ne_zero
    disjoint_Tlow_rest Tset_eq_cut.symm (fun _ => 1) (isRVSet_unitForm isRVSet_Tset)
    (isRVSet_unitForm (isRVSet_Tlow hres)) (isRVSet_unitForm hOT)
  have h2 := cls_ofSet_union laws sat hOT isRVSet_Oneset (isRVSet_Thigh hres) OneThigh_ne_zero
    disjoint_Oneset_Thigh rfl (fun _ => 1) (isRVSet_unitForm hOT)
    (isRVSet_unitForm isRVSet_Oneset) (isRVSet_unitForm (isRVSet_Thigh hres))
  exact h1.trans (congrArg _ h2)

/-- **`[K^+] = -[1]`** (used in Remark 3.24), in `K μΓRV[1]` with the volume form `1`. -/
theorem rcls_Tobj_add_one (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (hres : ResidueFieldQE O L) :
    (muGammaRV M₀ S).rcls (Tobj (S := S)) + (muGammaRV M₀ S).rcls (oneObj (S := S)) = 0 := by
  have hcut := cls_Tobj_cut laws sat hres
  rw [GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S) (Tlow_isomorphic laws sat hres),
    GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S) (Thigh_isomorphic laws sat hres)] at hcut
  have h := congrArg (muGammaRV M₀ S).toRing hcut
  simp only [map_add] at h
  have e1 : (muGammaRV M₀ S).rcls (Tobj (S := S)) =
      (muGammaRV M₀ S).toRing ((muGammaRV M₀ S).cls (Tobj (S := S))) :=
    (GradedScissors.toRing_cls (C := muGammaRV M₀ S) (Tobj (S := S))).symm
  have e2 : (muGammaRV M₀ S).rcls (oneObj (S := S)) =
      (muGammaRV M₀ S).toRing ((muGammaRV M₀ S).cls (oneObj (S := S))) :=
    (GradedScissors.toRing_cls (C := muGammaRV M₀ S) (oneObj (S := S))).symm
  rw [e1, e2, add_comm]
  exact add_eq_left.mp h.symm

end Canonical

end IntegrationTCVF.Section3
