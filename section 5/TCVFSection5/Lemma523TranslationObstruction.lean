module

public import TCVFSection5.Lemma523ProperCertified
public import TCVFSection5.Lemma524Translation
public import TCVFSection5.PaperProperHeads

/-!
# Translating proper fiber chains

A proper special covariant map on a zero-free unary domain never increases the valuation of the
field coordinate (`paperProperSpecial_valuation_le_of_zero_free`). Consequently a translation
`x ↦ x + c` by an element of larger value is not the field part of any proper special covariant
map on a nonempty zero-free domain, although the regularization of the translated domain is
(`paperProperSpecial_regularize_translation`).

So the heads of a proper standard contraction of a translate `A + c` do not in general give
proper special covariant heads on `A` when conjugated by the translation: translating the moved
coordinate changes the leading terms required of the foci and the collapse radii. This blocks
deducing the proper case of Lemma 5.23 for pairs that are not doubly bounded from the doubly
bounded case by translation. It does not show that Lemma 5.23 fails for such pairs; the proper
statements of Lemmas 5.21 and 5.23 here assume doubly bounded field coordinates.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "Pt" => fun (r : ℕ) => PreparationPoint O (Fin 1) (Fin r)

private theorem unary_special_valuation_le {r s ℓ : ℕ} {D : Set (Pt r)} {f : Pt r → Pt s}
    (hf : IsSpecialCovariantOfLength S .proper ℓ D f) {p : Pt r} (hp : p ∈ D) :
    O.valuation ((f p).1 0) ≤ O.valuation (p.1 0) := by
  induction hf with
  | id => exact le_rfl
  | regularize => exact le_rfl
  | centripetal _ T hT _ _ =>
    simpa only [Fin.eq_zero T.coord] using T.valuation_lift_le hT hp
  | comp _ _ ihf ihg =>
    exact (ihg (mem_image_of_mem _ hp)).trans (ihf hp)
  | congr _ he ih =>
    rw [← he hp]
    exact ih hp

/-- A proper unary special covariant map weakly decreases the valuation of the field
coordinate on a domain disjoint from zero. -/
theorem paperProperSpecial_valuation_le_of_zero_free {r s : ℕ} {D : Set (Pt r)}
    {f : Pt r → Pt s} (hf : IsPaperProperSpecialCovariant S (fun _ _ => True) D f)
    (hD : ∀ p ∈ D, p.1 0 ≠ 0) {p : Pt r} (hp : p ∈ D) :
    O.valuation ((f p).1 0) ≤ O.valuation (p.1 0) := by
  cases hf with
  | special hf => exact unary_special_valuation_le hf.toOfLength hp
  | prepared prep hg he =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp (prep.cover.symm ▸ hp)
    have hlarge : ¬ O.valuation (p.1 0) < O.valuation (prep.point i) := by
      intro hsmall
      have hclose : (0 : Fin 1 → K) ∈ openPolydisc O p.1 (O.valuation (prep.point i)) := by
        rw [mem_openPolydisc]
        intro j
        simpa only [Fin.eq_zero j, Pi.zero_apply, zero_sub, Valuation.map_neg] using hsmall
      have hzero : ((0 : Fin 1 → K), p.2) ∈ prep.piece i :=
        (isInvariant_const_iff ((map_ne_zero O.valuation).mpr (prep.point_ne_zero i))).mp
          (prep.invariant i p.2) p.1 hi hclose
      exact hD _ (prep.cover ▸ mem_iUnion.mpr ⟨i, hzero⟩) rfl
    have hfield : ((partitionPreparation prep p).1 0) = p.1 0 := by
      rw [partitionPreparation_piece_eq prep hi]
      simp only [boundedPreparation, hlarge, ite_false]
    rw [← he hp]
    exact (unary_special_valuation_le hg.toOfLength (mem_image_of_mem _ hp)).trans_eq
      (congrArg O.valuation hfield)

/-- Regularization on the dominating translate of a nonempty zero-free proper unary
domain has a proper special covariant certificate. Its field map pulled back to the
original domain strictly increases valuation and admits no such certificate. -/
theorem paperProperSpecial_regularize_translation {r : ℕ} {D : Set (Pt r)}
    (hD : IsProperInvariant O D) (hne : D.Nonempty) (hzero : ∀ p ∈ D, p.1 0 ≠ 0)
    {c : K} (hc : c ≠ 0) (hdom : ∀ p ∈ D, O.valuation (p.1 0) < O.valuation c) :
    IsPaperProperSpecialCovariant S (fun _ _ => True) (translateField (fun _ => c) '' D)
        (IntegrationTCVF.Section4.regularize O) ∧
      ¬ ∃ (s : ℕ) (f : Pt r → Pt s),
        IsPaperProperSpecialCovariant S (fun _ _ => True) D f ∧
        ∀ p ∈ D, (f p).1 0 = p.1 0 + c := by
  have htranslated := translateField_proper hD (fun _ => c) (O.valuation c) (fun _ => le_rfl)
  let γ := min (O.valuation c) (O.valuation c)⁻¹
  have hv : O.valuation c ≠ 0 := (map_ne_zero O.valuation).mpr hc
  have hγ : γ ≠ 0 := (lt_min (zero_lt_iff.mpr hv) (zero_lt_iff.mpr (inv_ne_zero hv))).ne'
  have hdb : IsDoublyBoundedVF O (Prod.fst '' (translateField (fun _ => c) '' D)) := by
    refine (isDoublyBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro a ⟨_, ⟨p, hp, rfl⟩, rfl⟩ j
    change γ ≤ O.valuation (p.1 j + c) ∧ O.valuation (p.1 j + c) ≤ γ⁻¹
    rw [Fin.eq_zero j, Valuation.map_add_eq_of_lt_right _ (hdom p hp)]
    exact ⟨min_le_left _ _, by
      simpa only [inv_inv] using inv_anti₀ (zero_lt_iff.mpr hγ)
        (min_le_right (O.valuation c) (O.valuation c)⁻¹)⟩
  refine ⟨.special (.regularize (J' := fun _ => Finset.univ) _
    ⟨htranslated, hdb, htranslated.doublyBounded⟩ (fun _ _ => rfl)), ?_⟩
  rintro ⟨s, f, hf, hfield⟩
  obtain ⟨p, hp⟩ := hne
  have h := paperProperSpecial_valuation_le_of_zero_free hf hzero hp
  rw [hfield p hp, Valuation.map_add_eq_of_lt_right _ (hdom p hp)] at h
  exact (not_le_of_gt (hdom p hp)) h

end IntegrationTCVF.Section5
