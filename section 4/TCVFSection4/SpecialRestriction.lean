module

public import TCVFSection4.SpecialDefinability

/-!
# Restricting a centripetal transformation to a subset

For the restriction of a special covariant bijection to a piece `C ⊆ A` of a partition
(Proposition 4.13): the centripetal transformation with its locus cut down to the `RV`-polydiscs
meeting `C` (`Centripetal.restrictLocus`) agrees with `T` on `C`
(`Centripetal.restrictLocus_lift_eqOn`). It is valid on `C` as soon as `𝔭 ∩ C` is
`(α_𝔭, β_𝔭)`-invariant on these polydiscs and, in the proper case, `C` is proper invariant and
doubly bounded (`Centripetal.Valid.restrictLocus`): covariance passes to subsets. Its data stay
definable over the base if `C` is (`CentripetalDefinable.restrictLocus`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

namespace Centripetal

section Restrict

variable {K : Type*} [Field K] {O : ValuationSubring K} {n r : ℕ} (T : Centripetal O n r)

/-- The centripetal data with the locus cut down to the `RV`-polydiscs meeting `C`. -/
@[expose]
def restrictLocus (C : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) : Centripetal O n r :=
  { T with locus := T.locus ∩ polydiscRVMap O '' C }

variable {T} {C : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}

theorem inLocus_restrictLocus_iff {y : (Fin (n + 1) → K) × (Fin r → RV0 O)} (hy : y ∈ C) :
    (T.restrictLocus C).InLocus y ↔ T.InLocus y :=
  ⟨fun h => h.1, fun h => ⟨h, y, hy, rfl⟩⟩

theorem collapsed_restrictLocus_iff {y : (Fin (n + 1) → K) × (Fin r → RV0 O)} (hy : y ∈ C) :
    (T.restrictLocus C).Collapsed y ↔ T.Collapsed y :=
  and_congr_left' (inLocus_restrictLocus_iff hy)

/-- On `C` the restricted transformation is `T`. -/
theorem restrictLocus_lift_eqOn : EqOn (T.restrictLocus C).lift T.lift C := by
  intro y hy
  have h1 := collapsed_restrictLocus_iff (T := T) hy
  have h2 := inLocus_restrictLocus_iff (T := T) hy
  by_cases hc : T.Collapsed y
  · simp only [lift, ite_eq_left hc, ite_eq_left (h1.mpr hc)]
    rfl
  · by_cases hl : T.InLocus y
    · simp only [lift, ite_eq_right hc, ite_eq_right (fun h => hc (h1.mp h)), ite_eq_left hl,
        ite_eq_left (h2.mpr hl)]
      rfl
    · simp only [lift, ite_eq_right hc, ite_eq_right (fun h => hc (h1.mp h)), ite_eq_right hl,
        ite_eq_right (fun h => hl (h2.mp h))]
      rfl

/-- **The restriction to `C ⊆ A` is valid on `C`** if `𝔭 ∩ C` is `(α_𝔭, β_𝔭)`-invariant on the
polydiscs of the locus meeting `C` and, in the proper case, `C` is proper invariant and doubly
bounded. -/
theorem Valid.restrictLocus [LinearOrder K] {kind : SpecialKind}
    {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (hT : T.Valid kind A) (hCA : C ⊆ A)
    (hinv : ∀ u ∈ T.locus, u ∈ polydiscRVMap O '' C → IsInvariant O
      (fun i => if i = T.coord then T.radiusFocus u else T.radiusOther u)
      {a | (a, u.2) ∈ C ∧ rv O ∘ a = u.1})
    (hprop : kind = .proper → IsProperInvariant O C ∧ IsDoublyBoundedVF O (Prod.fst '' C)) :
    (T.restrictLocus C).Valid kind C where
  regular y hy := hT.regular y (hCA hy)
  locus_subset := fun _ hu => hu.2
  focus_update := hT.focus_update
  focus_rv y hy h := hT.focus_rv y (hCA hy) h.1
  invariant u hu := hinv u hu.1 hu.2
  covariant u hu := (hT.covariant u hu.1).subset fun a ha => ⟨hCA ha.1, ha.2⟩
  aperture_le := hT.aperture_le
  aperture_radius u hu := hT.aperture_radius u hu.1
  center_value := hT.center_value
  liftPoint_rv := hT.liftPoint_rv
  kind_spec := by
    cases kind with
    | pseudo =>
      obtain ⟨h1, h2⟩ := hT.kind_spec
      exact ⟨h1, fun u hu => h2 u hu.1⟩
    | proper =>
      obtain ⟨h1, h2, -, -⟩ := hT.kind_spec
      obtain ⟨h3, h4⟩ := hprop rfl
      exact ⟨h1, fun u hu => h2 u hu.1, h3, h4⟩

end Restrict

section Definable

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

variable {n r : ℕ}

/-- The `RV`-polydiscs meeting a definable set form a definable set. -/
theorem mixedPred_mem_polydiscImage {S : SortedSubstructure M₀}
    {C : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ C)) :
    MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := Fin (n + 1) ⊕ Fin r)
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ polydiscRVMap O '' C) := by
  have h : MixedPred (O := O) (J := L) (P := P) S (I := Empty ⊕ Fin (n + 1))
      (R := (Fin (n + 1) ⊕ Fin r) ⊕ Empty) (fun v t =>
        (v ∘ Sum.inr, t ∘ Sum.inl ∘ Sum.inr) ∈ C ∧
          ∀ i, t (Sum.inl (Sum.inl i)) = rv O (v (Sum.inr i))) :=
    ((hC.comap Sum.inr (Sum.inl ∘ Sum.inr)).congr fun _ _ => Iff.rfl).and
      (MixedPred.iInter fun i => mixedPred_rv_eq (Sum.inr i) (Sum.inl (Sum.inl i)))
  refine (h.exists_mixed (Y := Fin (n + 1)) (Z := Empty)).congr fun v t => ?_
  constructor
  · rintro ⟨a, _, hC', hrv⟩
    refine ⟨(a, t ∘ Sum.inr), hC', Prod.ext (funext fun i => ?_) rfl⟩
    exact (hrv i).symm
  · rintro ⟨⟨a, x⟩, hy, he⟩
    obtain rfl : x = t ∘ Sum.inr := congrArg Prod.snd he
    refine ⟨a, Empty.elim, hy, fun i => ?_⟩
    have := congrFun (congrArg Prod.fst he) i
    simpa [polydiscRVMap] using this.symm

/-- The restricted data are definable over the base if `C` is. -/
theorem _root_.IntegrationTCVF.Section4.CentripetalDefinable.restrictLocus
    {S : SortedSubstructure M₀} {T : Centripetal O n r}
    (hdef : CentripetalDefinable S T) {C : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ C)) :
    CentripetalDefinable S (T.restrictLocus C) where
  locus := (hdef.locus.and (mixedPred_mem_polydiscImage hC)).congr fun _ _ => Iff.rfl
  focus := hdef.focus
  radiusOther :=
    (hdef.radiusOther.and ((mixedPred_mem_polydiscImage hC).comap id Sum.inl)).congr
      fun _ _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  radiusFocus :=
    (hdef.radiusFocus.and ((mixedPred_mem_polydiscImage hC).comap id Sum.inl)).congr
      fun _ _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  center := hdef.center
  liftPoint := hdef.liftPoint

end Definable

end Centripetal

end IntegrationTCVF.Section4
