module

public import TCVFSection3.Proposition323
public import TCVFSection3.PlainClasses
import all Section4.SignedValueGeneration

/-!
# §3.2 · The values of `λ` on `±H` and `±H_*`

The interval `H = (0, 1)` of the signed value group `Γ` (Notation 3.15) and its negative `-H` are
the signed values of sign `s = ±1` and unsigned value `< 1` in Lean's order (`halfSet`, with
`halfSet O 1 = HvalSet O`). The objects `±H` and `±H_*` of `μΓ[1]` are these sets with the
constant volume form `1` (`halfVal`) and with the volume form `γ ↦ γ⁻¹` (`halfInvVal`, definable
by `invForm_definable`).

* `λ([±H]) = q₀ X` (`lambdaHom_halfVal`): the weight of a point `γ` is `γ`, so the level set at `t`
  is the point `t` of the sheet `s` when `t < 0` (Lean's orientation of `|Γ|`) and empty otherwise.
* `λ([±H_*]) = χ(0, ∞) p₀ X` (`lambdaHom_halfInvVal`): the weight is `γ⁻¹ γ = 1`, so the level set
  at `0` is the whole of `±H`. Hence `λ_g([±H_*]) = -p₀ X` for `χ(0, ∞) = -1`
  (`lambdaHom_halfInvVal_geometric`) and `λ_b([±H_*]) = 0` for `χ(0, ∞) = 0`
  (`lambdaHom_halfInvVal_bounded`).
* These are consistent with the values of `λ` on the value objects with both signs used in
  Proposition 3.23: `rvooVal` and `ghVal` are the set `{α ∈ Γ : |α| < 1}` (in Lean's order;
  its lift to `RV` has carrier `RV°°`) with the volume forms `1` and `γ ↦ γ⁻¹`. On these
  degree-one classes, `[rvooVal] = [H] + [-H]` and `[ghVal] = [H_*] + [-H_*]` in the total
  semiring `K₊ μΓ[*]` (`cls_rvooVal_eq`, `cls_ghVal_eq`), and the values on `±H` and `±H_*`
  give again `λ([rvooVal]) = 2 q₀ X` and `λ([ghVal]) = 2 χ(0, ∞) p₀ X` (`lambdaHom_rvooVal`,
  `lambdaHom_ghVal`), as `lamE_rvooVal` and `lamE_ghVal`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set Polynomial

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section HalfLines

variable [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (O) in
/-- `±H`: the signed values of sign `s` and unsigned value `< 1` (`H = (0, 1)` for `s = 1`, `-H`
for `s = -1`). -/
@[expose]
def halfSet (s : SignTypeˣ) : Set (Fin 1 → SignedValueGroup O) := {x | (x 0).1 = s ∧ (x 0).2 < 1}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem halfSet_one : halfSet O 1 = HvalSet O :=
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `rvooSet`, the signed values of unsigned value `< 1` (those of `RV°°`), is `H ∪ -H`. -/
theorem rvooSet_eq_union : rvooSet O = halfSet O 1 ∪ halfSet O (-1) := by
  ext x
  have hs : ∀ c : SignTypeˣ, c = 1 ∨ c = -1 := by decide
  refine ⟨fun hx => (hs (x 0).1).imp (fun h => ⟨h, hx⟩) (fun h => ⟨h, hx⟩), ?_⟩
  rintro (h | h)
  exacts [h.2, h.2]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem disjoint_halfSet : Disjoint (halfSet O 1) (halfSet O (-1)) :=
  Set.disjoint_left.mpr fun _ h1 h2 => absurd (h1.1.symm.trans h2.1) (by decide)

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include interpret hV in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem halfSet_definable (s : SignTypeˣ) : A.Definable JS (halfSet O s) := by
  apply (interpret _).mpr
  intro b
  by_cases h : b 0 = s
  · convert (hV.lt' le_rfl (Set.DefinableFun.proj JG) (JG.definableFun_const _ Gm.zero_mem) :
      (Gm : Set (Additive O.ValueGroupˣ)).Definable JG
        {x : Fin 1 → Additive O.ValueGroupˣ | x 0 < 0}) using 1
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨h, hx⟩⟩
  · convert (Set.definable_empty :
      (Gm : Set (Additive O.ValueGroupˣ)).Definable JG (∅ : Set (Fin 1 → Additive O.ValueGroupˣ)))
      using 1
    ext x
    exact iff_of_false (fun hx => h hx.1) id

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- The volume form `γ ↦ γ⁻¹` on a definable subset of `Γ` is definable. -/
theorem invForm_definable {D : Set (Fin 1 → SignedValueGroup O)} (hD : A.Definable JS D) :
    A.Definable JS {w : Fin (1 + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last 1) = (x.val 0)⁻¹} := by
  have hprod : A.Definable JS {w : Fin 2 → SignedValueGroup O | w 0 * w 1 = 1} := by
    have h := Definable.exists_of_finite (β := Fin 1)
      (((gdef_one (J := JS) (A := A) hmul).preimage_comp
        fun _ : Fin 1 => (Sum.inr 0 : Fin 2 ⊕ Fin 1)).inter
        (gdef_mul hmul (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inl 1) (Sum.inr 0)))
    convert h using 1
    ext w
    change w 0 * w 1 = 1 ↔ ∃ u : Fin 1 → SignedValueGroup O, u 0 = 1 ∧ u 0 = w 0 * w 1
    exact ⟨fun h => ⟨fun _ => 1, rfl, h.symm⟩, fun ⟨u, hu, h⟩ => h ▸ hu⟩
  have h := (hD.preimage_comp Fin.castSucc).inter hprod
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨show Fin.init w ∈ D from hx ▸ x.property, ?_⟩
    change w 0 * w (Fin.last 1) = 1
    rw [hw, show x.val 0 = w 0 from congrFun hx 0, mul_inv_cancel]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨Fin.init w, h1⟩, rfl, ?_⟩
    change w (Fin.last 1) = (w 0)⁻¹
    exact eq_inv_of_mul_eq_one_right h2

/-- `±H` with the volume form `1`, in `μΓ[1]`. -/
@[expose]
def halfVal (s : SignTypeˣ) : MuValueObject (J := JS) A 1 :=
  MuValueObject.single (halfSet O s) (halfSet_definable hV interpret s) (fun _ => 1)
    (definable_constValueForm (halfSet_definable hV interpret s) 1 (gdef_one hmul))

/-- `±H_* = (±H, γ ↦ γ⁻¹)` in `μΓ[1]`. -/
@[expose]
def halfInvVal (s : SignTypeˣ) : MuValueObject (J := JS) A 1 :=
  MuValueObject.single (halfSet O s) (halfSet_definable hV interpret s) (fun x => (x.val 0)⁻¹)
    (invForm_definable hmul (halfSet_definable hV interpret s))

private theorem sum_signs_one {M : Type*} [AddCommMonoid M] (f : SignTypeˣ → M) :
    ∑ b : Fin 1 → SignTypeˣ, f (b 0) = ∑ s, f s :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) SignTypeˣ) _ _ fun _ => rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- `λ_{±H} = q₀`. -/
theorem lamE_halfVal (s : SignTypeˣ) :
    (halfVal hV interpret hmul s).lamE hmul χ interpret hV =
      EulerFn.lowRay 0 Gm.toAddSubgroup.zero_mem := by
  classical
  ext x
  rw [EulerFn.lowRay_toFun]
  have h1 : (∑ t, signedChi χ ((halfVal hV interpret hmul s).levelSet t x)) =
      signedChi χ ((halfVal hV interpret hmul s).levelSet ⟨0, Nat.one_pos⟩ x) := Fin.sum_univ_one _
  change ∑ t, signedChi χ ((halfVal hV interpret hmul s).levelSet t x) = _
  rw [h1]
  unfold signedChi
  have hstr (b : Fin 1 → SignTypeˣ) : stratum b ((halfVal hV interpret hmul s).levelSet
      ⟨0, Nat.one_pos⟩ x) =
      if b 0 = s ∧ x < 0 then {z : Fin 1 → Additive O.ValueGroupˣ | z 0 = x} else ∅ := by
    ext z
    change (∃ h : (fun i => ((b i, (z i).toMul) : SignedValueGroup O)) ∈ halfSet O s,
      Additive.ofMul ((1 : SignedValueGroup O) * ∏ i, ((b i, (z i).toMul) : SignedValueGroup O)).2 =
          x) ↔ _
    simp only [Fin.prod_univ_one, one_mul]
    split_ifs with hx
    · refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨hx.1, ?_⟩, h⟩⟩
      change (z 0).toMul < 1
      rw [show z 0 = x from h]
      exact hx.2
    · refine ⟨fun ⟨⟨hb, h1⟩, h2⟩ => hx ⟨hb, by rw [← h2]; exact h1⟩, fun h => absurd h id⟩
  simp only [hstr]
  rw [sum_signs_one (fun c => χ.chi (if c = s ∧ x < 0 then
    {z : Fin 1 → Additive O.ValueGroupˣ | z 0 = x} else ∅))]
  by_cases hx : x < 0
  · simp only [hx, and_true]
    rw [Finset.sum_eq_single s (fun c _ hc => by rw [ite_neg_eq hc, χ.chi_empty]) (by simp),
      ite_pos_eq rfl, EulerCharacteristic.chi_singleton₁, ite_pos_eq trivial]
  · simp [hx, χ.chi_empty]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- `λ_{±H_*} = χ(0, ∞) p₀`. -/
theorem lamE_halfInvVal (s : SignTypeˣ) :
    (halfInvVal hV interpret hmul s).lamE hmul χ interpret hV =
      χ.rayValue • (1 : EulerFn χ hV) := by
  classical
  ext x
  rw [EulerFn.zsmul_toFun, EulerFn.one_toFun]
  have h1 : (∑ t, signedChi χ ((halfInvVal hV interpret hmul s).levelSet t x)) =
      signedChi χ ((halfInvVal hV interpret hmul s).levelSet ⟨0, Nat.one_pos⟩ x) :=
    Fin.sum_univ_one _
  change ∑ t, signedChi χ ((halfInvVal hV interpret hmul s).levelSet t x) = _
  rw [h1]
  unfold signedChi
  have hstr (b : Fin 1 → SignTypeˣ) : stratum b ((halfInvVal hV interpret hmul s).levelSet
      ⟨0, Nat.one_pos⟩ x) =
      if b 0 = s ∧ x = 0 then {z : Fin 1 → Additive O.ValueGroupˣ | z 0 < 0} else ∅ := by
    ext z
    change (∃ h : (fun i => ((b i, (z i).toMul) : SignedValueGroup O)) ∈ halfSet O s,
      Additive.ofMul (((b 0, (z 0).toMul) : SignedValueGroup O)⁻¹ *
        ∏ i, ((b i, (z i).toMul) : SignedValueGroup O)).2 = x) ↔ _
    simp only [Fin.prod_univ_one, inv_mul_cancel]
    split_ifs with hx
    · exact ⟨fun ⟨h, _⟩ => h.2, fun h => ⟨⟨hx.1, h⟩, hx.2.symm⟩⟩
    · exact ⟨fun ⟨⟨hb, _⟩, h⟩ => absurd ⟨hb, h.symm⟩ hx, fun h => absurd h id⟩
  simp only [hstr]
  rw [sum_signs_one (fun c => χ.chi (if c = s ∧ x = 0 then
    {z : Fin 1 → Additive O.ValueGroupˣ | z 0 < 0} else ∅))]
  by_cases hx : x = 0
  · simp only [hx, and_true]
    rw [Finset.sum_eq_single s (fun c _ hc => by rw [ite_neg_eq hc, χ.chi_empty]) (by simp),
      ite_pos_eq rfl, χ.chi_lowerRay hV]
    simp
  · simp [hx, χ.chi_empty]

end HalfLines

section Lambda

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {Gm : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ Gm)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `[rvooVal] = [H] + [-H]` in the total semiring `K₊ μΓ[*]`, for the degree-one value object
`rvooVal` on `{α : |α| < 1}` (whose lift has carrier `RV°°`) with the volume form `1`. -/
theorem cls_rvooVal_eq :
    (muGamma (J := JS) A F).cls (rvooVal hV interpret hmul) =
      (muGamma (J := JS) A F).cls (halfVal hV interpret hmul 1) +
        (muGamma (J := JS) A F).cls (halfVal hV interpret hmul (-1)) :=
  GradedScissors.cls_eq_add ⟨fun _ => halfSet O 1, fun _ => halfSet O (-1),
    fun _ => halfSet_definable hV interpret 1, fun _ => halfSet_definable hV interpret (-1),
    fun _ _ hx => hx.2, fun _ _ hx => hx.2, fun _ => disjoint_halfSet,
    fun _ => rvooSet_eq_union.symm, MuValueObject.isomorphic_refl F _,
    MuValueObject.isomorphic_refl F _⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `[ghVal] = [H_*] + [-H_*]` in the total semiring `K₊ μΓ[*]`, for the degree-one value object
`ghVal` on `{α : |α| < 1}` (whose lift has carrier `RV°°`) with the volume form `γ ↦ γ⁻¹`. -/
theorem cls_ghVal_eq :
    (muGamma (J := JS) A F).cls (ghVal hV interpret hmul) =
      (muGamma (J := JS) A F).cls (halfInvVal hV interpret hmul 1) +
        (muGamma (J := JS) A F).cls (halfInvVal hV interpret hmul (-1)) :=
  GradedScissors.cls_eq_add ⟨fun _ => halfSet O 1, fun _ => halfSet O (-1),
    fun _ => halfSet_definable hV interpret 1, fun _ => halfSet_definable hV interpret (-1),
    fun _ _ hx => hx.2, fun _ _ hx => hx.2, fun _ => disjoint_halfSet,
    fun _ => rvooSet_eq_union.symm, MuValueObject.isomorphic_refl F _,
    MuValueObject.isomorphic_refl F _⟩

/-- **§3.2: `λ([H]) = λ([-H]) = q₀ X`.** -/
theorem lambdaHom_halfVal (s : SignTypeˣ) :
    lambdaHom defSharp witness base hmul χ interpret hV
        ((muGamma (J := JS) A F).cls (halfVal hV interpret hmul s)) =
      homogElt 1 one_ne_zero (EulerFn.lowRay 0 Gm.toAddSubgroup.zero_mem) := by
  rw [lambdaHom_cls]
  apply Subtype.ext
  change ((halfVal hV interpret hmul s).deg0 Gm,
    Polynomial.monomial 1 ((halfVal hV interpret hmul s).lamE hmul χ interpret hV)) = _
  rw [MuValueObject.deg0_of_ne _ one_ne_zero, lamE_halfVal]
  rfl

/-- **§3.2: `λ([H_*]) = λ([-H_*]) = χ(0, ∞) p₀ X`.** -/
theorem lambdaHom_halfInvVal (s : SignTypeˣ) :
    lambdaHom defSharp witness base hmul χ interpret hV
        ((muGamma (J := JS) A F).cls (halfInvVal hV interpret hmul s)) =
      homogElt 1 one_ne_zero (χ.rayValue • (1 : EulerFn χ hV)) := by
  rw [lambdaHom_cls]
  apply Subtype.ext
  change ((halfInvVal hV interpret hmul s).deg0 Gm,
    Polynomial.monomial 1 ((halfInvVal hV interpret hmul s).lamE hmul χ interpret hV)) = _
  rw [MuValueObject.deg0_of_ne _ one_ne_zero, lamE_halfInvVal]
  rfl

/-- **§3.2, for `χ_{Γ,g}`: `λ_g([±H_*]) = -p₀ X`.** -/
theorem lambdaHom_halfInvVal_geometric (hg : χ.rayValue = -1) (s : SignTypeˣ) :
    lambdaHom defSharp witness base hmul χ interpret hV
        ((muGamma (J := JS) A F).cls (halfInvVal hV interpret hmul s)) =
      homogElt 1 one_ne_zero (-1) := by
  rw [lambdaHom_halfInvVal, hg, neg_one_zsmul]

/-- **§3.2, for `χ_{Γ,b}`: `λ_b([±H_*]) = 0`.** -/
theorem lambdaHom_halfInvVal_bounded (hb : χ.rayValue = 0) (s : SignTypeˣ) :
    lambdaHom defSharp witness base hmul χ interpret hV
        ((muGamma (J := JS) A F).cls (halfInvVal hV interpret hmul s)) = 0 := by
  rw [lambdaHom_halfInvVal, hb, zero_zsmul, homogElt_zero]

/-- `λ([rvooVal]) = λ([H]) + λ([-H]) = 2 q₀ X`, as `lamE_rvooVal`. -/
theorem lambdaHom_rvooVal :
    lambdaHom defSharp witness base hmul χ interpret hV
        ((muGamma (J := JS) A F).cls (rvooVal hV interpret hmul)) =
      homogElt 1 one_ne_zero ((2 : ℤ) • EulerFn.lowRay 0 Gm.toAddSubgroup.zero_mem) := by
  rw [cls_rvooVal_eq, map_add, lambdaHom_halfVal, lambdaHom_halfVal, ← homogElt_add, two_zsmul]

/-- `λ([ghVal]) = λ([H_*]) + λ([-H_*]) = 2 χ(0, ∞) p₀ X`, as `lamE_ghVal`. -/
theorem lambdaHom_ghVal :
    lambdaHom defSharp witness base hmul χ interpret hV
        ((muGamma (J := JS) A F).cls (ghVal hV interpret hmul)) =
      homogElt 1 one_ne_zero ((2 * χ.rayValue) • (1 : EulerFn χ hV)) := by
  rw [cls_ghVal_eq, map_add, lambdaHom_halfInvVal, lambdaHom_halfInvVal, ← homogElt_add,
    mul_smul, two_smul]

end Lambda

end IntegrationTCVF.Section3
