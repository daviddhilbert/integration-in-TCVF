module

public import TCVFSection5.TwoCellComparison
public import Section5.TaggedProductHeadRuns
public import Section5.TaggedCenterGraphs
public import Section5.TaggedTranslationRefinements
public import Section5.TwoCellFamilyCharts
public import TCVFSection3.ExchangeRV
import all Section3.AffineSlopes

/-!
# Measured labels of two-cell contractions

The measured terminal objects and their comparisons for product and balanced fibers.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped IntegrationTCVF.Section3

variable {m n k : ℕ} {kind : SpecialKind}

namespace ContractionPair

/-- A terminal coordinate recovering the last old tag also reads the form. -/
theorem measured_form_of_tags (A : ContractionPair S 2 m 0)
    {σ : Equiv.Perm (Fin 2)} (C : StandardContraction kind A.graphFamily σ)
    (old : (Fin C.arity → RV0 O) → A.graphFamily.tags → RV0 O)
    (hold : ∀ p ∈ A.graphFamily.carrier, old (C.contract p) = p.2)
    (s : (A.measured C).carrier) :
    (A.measured C).form s = old s.val (Fin.last m) := by
  have hs : s.val ∈ C.terminalObject.carrier := s.property.1
  rw [← C.contract_image] at hs
  obtain ⟨p, hp, he⟩ := hs
  rw [A.measured_form C p hp s he, ← he, hold p hp]

theorem measured_form_of_const (A : ContractionPair S 2 m 0)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    {σ : Equiv.Perm (Fin 2)} (C : StandardContraction kind A.graphFamily σ)
    (s : (A.measured C).carrier) : (A.measured C).form s = w := by
  have hs : s.val ∈ C.terminalObject.carrier := s.property.1
  rw [← C.contract_image] at hs
  obtain ⟨q, ⟨p, hp, rfl⟩, hq⟩ := hs
  rw [A.measured_form C _ (mem_image_of_mem _ hp) s hq]
  simpa [IntegrationTCVF.Section4.formGraph] using hw p hp

theorem mem_measured_iff (A : ContractionPair S 2 m 0)
    {σ : Equiv.Perm (Fin 2)} (C : StandardContraction kind A.graphFamily σ)
    (t : Fin C.arity → RV0 O) :
    t ∈ (A.measured C).carrier ↔ t ∈ C.terminalObject.carrier ∧ ∀ i, t (C.labelIndex i) ≠ 0 := by
  classical
  constructor
  · rintro ⟨ht, hc⟩
    have h := (RVLeObject.support (t ∘ C.labelIndex)).eq_univ_of_card hc
    refine ⟨ht, fun i => (RVLeObject.mem_support (y := t ∘ C.labelIndex)).mp ?_⟩
    rw [h]
    exact Finset.mem_univ i
  · rintro ⟨ht, hn⟩
    refine ⟨ht, ?_⟩
    change (RVLeObject.support (t ∘ C.labelIndex)).card = 2
    rw [show RVLeObject.support (t ∘ C.labelIndex) = Finset.univ from RVLeObject.support_eq_univ hn]
    exact Fintype.card_fin 2

theorem measured_label_eq (A : ContractionPair S 2 m 0)
    {σ : Equiv.Perm (Fin 2)} (C : StandardContraction kind A.graphFamily σ)
    (t : (A.measured C).carrier) : (A.measured C).label t = t.val ∘ C.labelIndex := by
  classical
  let s := RVLeObject.support (t.val ∘ C.labelIndex)
  have hcard : s.card = 2 := t.property.2
  have hs : s = Finset.univ := RVLeObject.support_eq_univ ((mem_measured_iff A C _).mp t.property).2
  have he := Finset.orderEmbOfFin_unique (f := id) hcard
    (fun i => by rw [hs]; exact Finset.mem_univ i) strictMono_id
  exact congrArg (fun e : Fin 2 → Fin 2 => t.val ∘ C.labelIndex ∘ e) he.symm

private theorem proper_measured_bounded (A : ContractionPair S 2 m 0)
    {σ : Equiv.Perm (Fin 2)} (C : StandardContraction .proper A.graphFamily σ) :
    MuRVObject.IsDoublyBounded (A.measured C) := by
  obtain ⟨δ, hδ, hC⟩ := (isDoublyBoundedRV_iff _).mp (A.proper_terminal_doublyBounded C)
  refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x j => abs_le.mpr ?_⟩
  have h := hC x.val x.property.1 (C.labelIndex j)
  constructor
  · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd ((A.measured C).nonzero x j), measured_label_eq, Units.val_mk0]
    exact h.1
  · rw [Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd ((A.measured C).nonzero x j), measured_label_eq,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    exact h.2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem exterior_disc_radius {a c x : K} {r : O.ValueGroup}
    (hc : c ∉ openDisc O a r) (hx : x ∈ openDisc O a r)
    (stable : ∀ y, rv O (y - c) = rv O (x - c) → y ∈ openDisc O a r) :
    r = unsignedValue O (rv O (x - c)) := by
  have hxc : x - c ≠ 0 := fun h => hc (sub_eq_zero.mp h ▸ hx)
  have hdisc : openDisc O x r = openDisc O x (O.valuation (x - c)) := by
    rw [openDisc_change_center O hx]
    ext y
    change y ∈ openDisc O a r ↔ O.valuation (y - x) < O.valuation (x - c)
    rw [← sub_sub_sub_cancel_right y x c, ← rv_eq_rv_iff_valuation O hxc]
    exact ⟨fun hy => rv_sub_eq_of_not_mem_openDisc O hc hy hx, stable y⟩
  have hcuts := congrArg ((fun y : K => O.valuation (y - x)) '' ·) hdisc
  rw [openDisc_difference_values, openDisc_difference_values] at hcuts
  have hlt (v : O.ValueGroup) : v < r ↔ v < O.valuation (x - c) := Set.ext_iff.mp hcuts v
  rw [unsignedValue_rv]
  exact le_antisymm
    (le_of_not_gt fun h => lt_irrefl _ ((hlt _).mp h))
    (le_of_not_gt fun h => lt_irrefl _ ((hlt _).mpr h))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem balanced_exterior_label_weight {a b c d x : K} {r s : O.ValueGroup}
    {f : K → K} {u : RV O} (t : RV0 O) (hr : r ≠ 0) (hx : x ∈ openDisc O a r)
    (hc : c ∉ openDisc O a r) (hd : d ∉ openDisc O b s)
    (hD : ∀ y, rv O (y - c) = rv O (x - c) → y ∈ openDisc O a r)
    (hE : ∀ y, rv O (y - d) = rv O (f x - d) → y ∈ openDisc O b s)
    (himage : f '' openDisc O a r = openDisc O b s)
    (haff : RVAffineOn O (openDisc O a r) f u) :
    unsignedValue O (oppositeParadigm O t u) * unsignedValue O (rv O (f x - d)) =
      unsignedValue O (rv O (x - c)) * unsignedValue O t := by
  have hu := ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero
  have hs := radius_eq_shift_mul O hr hu himage (haff.toValAffine O)
  have hfx : f x ∈ openDisc O b s := himage ▸ mem_image_of_mem f hx
  rw [← exterior_disc_radius hc hx hD, ← exterior_disc_radius hd hfx hE,
    unsignedValue_oppositeParadigm, hs, ← mul_assoc, div_mul_cancel₀ _ hu, mul_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem finite_balanced_slopes_above_value {J : Type*} (center : J → K)
    (radius : J → O.ValueGroup) (position : K → J → K) (slope : J → RV O)
    (hcenter : (range center).Finite) (hposition : ∀ x, (range (position x)).Finite)
    (haff : ∀ q, RVAffineOn O (openDisc O (center q) (radius q)) (fun x => position x q) (slope q))
    {v : RV0 O} (hv : v ≠ 0) :
    {s | ∃ q, unsignedValue O v < radius q ∧ slope q = s}.Finite := by
  obtain ⟨z, hz⟩ := rv_surjective O v
  have hzv : O.valuation z = unsignedValue O v := by rw [← unsignedValue_rv, hz]
  let candidates (c : K) : Set (RV0 O) :=
    (fun p : K × K => rv O (p.1 - p.2) / v) '' (range (position (c + z)) ×ˢ range (position c))
  have hfinite : (⋃ c ∈ range center, candidates c).Finite :=
    hcenter.biUnion fun c _ => ((hposition (c + z)).prod (hposition c)).image _
  apply hfinite.of_injOn (f := fun s : RV O => (s : RV0 O)) _ WithZero.coe_injective.injOn
  rintro s ⟨q, hq, rfl⟩
  have hc : center q ∈ openDisc O (center q) (radius q) :=
    mem_openDisc_center O (ne_of_gt (zero_le.trans_lt hq)) _
  have hcz : center q + z ∈ openDisc O (center q) (radius q) := by
    change O.valuation (center q + z - center q) < radius q
    rwa [add_sub_cancel_left, hzv]
  have h := haff q _ hcz _ hc
  rw [add_sub_cancel_left, hz] at h
  exact mem_iUnion₂.mpr ⟨center q, mem_range_self q,
    (position (center q + z) q, position (center q) q), ⟨mem_range_self q, mem_range_self q⟩,
    (div_eq_iff (G₀ := RV0 O) hv).mpr h⟩

open Filter Topology in
theorem localFunction_of_eventuallyEq {n m : ℕ} {C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))}
    {x : Fin n → RV0 O} {y : Fin m → RV0 O}
    {f g : (Fin n → RV0 O) → Fin m → RV0 O}
    (hf : IsLocalFunctionAt O C x y f) (he : f =ᶠ[𝓝 x] g) : IsLocalFunctionAt O C x y g := by
  obtain ⟨A, B, hA, hB, hx, hy, hmap, hgraph⟩ := hf
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.mp he
  refine ⟨A ∩ W, B, hA.inter hWo, hB, ⟨hx, hxW⟩, hy, ?_, ?_⟩
  · exact fun z hz => (hW hz.2) ▸ hmap hz.1
  · intro z hz w hw
    rw [← hW hz.2]
    exact hgraph z hz.1 w hw

open Filter Topology in
private theorem localFunction_of_finite_balanced_slopes
    {C : Set ((Fin 2 → RV0 O) × (Fin 2 → RV0 O))} {x y : Fin 2 → RV0 O}
    {f : (Fin 2 → RV0 O) → Fin 2 → RV0 O} (hf : IsLocalFunctionAt O C x y f)
    (hcont : ContinuousAt f x) (hx : x 0 ≠ 0) {s : RV O} (hs : f x 1 = (s : RV0 O) * x 0)
    {T : Set (RV O)} (hfinite : T.Finite)
    (hnear : ∀ᶠ z in 𝓝 x, ∃ t ∈ T, f z = ![oppositeParadigm O (z 1) t, (t : RV0 O) * z 0]) :
    IsLocalFunctionAt O C x y (fun z => ![oppositeParadigm O (z 1) s, (s : RV0 O) * z 0]) := by
  let := rvLinearOrder O hO.out
  have : OrderTopology (RV0 O) := ⟨rfl⟩
  have hf₁ : ContinuousAt (fun z => f z 1) x := (continuous_apply 1).continuousAt.comp hcont
  have hnot : ∀ᶠ z in 𝓝 x, ∀ t ∈ T \ {s}, f z 1 ≠ (t : RV0 O) * z 0 := by
    refine ((hfinite.subset sdiff_subset).eventually_all).mpr fun t ht => ?_
    have ht₀ : ContinuousAt (fun z : Fin 2 → RV0 O => (t : RV0 O) * z 0) x :=
      ((continuous_rv_mul (O := O) WithZero.coe_ne_zero).comp (continuous_apply 0)).continuousAt
    apply (hf₁.ne_iff_eventually_ne ht₀).mp
    intro h
    exact ht.2 (mem_singleton_iff.mpr (WithZero.coe_injective
      (rv_mul_left_cancel O hx (by simpa only [mul_comm (G := RV0 O)] using (h.symm.trans hs)))))
  refine localFunction_of_eventuallyEq hf ?_
  filter_upwards [hnear, hnot] with z hz hn
  obtain ⟨t, ht, e⟩ := hz
  have hts : t = s := by
    by_contra h
    apply hn t ⟨ht, fun ht' => h (mem_singleton_iff.mp ht')⟩
    rw [e]
    rfl
  exact hts ▸ e

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem balanced_label_weight (u : RV O) (t v : RV0 O) :
    unsignedValue O (oppositeParadigm O t u) * unsignedValue O ((u : RV0 O) * v) =
      unsignedValue O v * unsignedValue O t := by
  have hu := ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero
  rw [unsignedValue_oppositeParadigm, map_mul, unsignedValue_coe, ← mul_assoc,
    div_mul_cancel₀ _ hu, mul_comm]

private theorem interior_fixed_label (i : Fin 2) (c : RV0 O) :
    interior {x : Fin 2 → RV0 O | x i = c} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  let := rvLinearOrder O hO.out
  have := rv_denselyOrdered (O := O) hO.out
  obtain ⟨a, b, hab, hbox⟩ := (IntegrationTCVF.Section3.mem_interior_iff_box _ _).mp hx
  obtain ⟨z, hxz, hzb⟩ := exists_between (hab i).2
  have hz : Function.update x i z ∈ {x : Fin 2 → RV0 O | x i = c} := hbox _ fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact ⟨(hab j).1.trans hxz, hzb⟩
    · rw [Function.update_of_ne hj]
      exact hab j
  have he : x ∈ {v : Fin 2 → RV0 O | v i = c} := interior_subset hx
  change x i = c at he
  change Function.update x i z i = c at hz
  rw [Function.update_self] at hz
  exact (ne_of_gt hxz) (hz.trans he.symm)

private theorem hasNormalizedPartials_balanced (s : RV O) {u : Fin 2 → RV0 O}
    (hu : ∀ i, u i ≠ 0) :
    HasNormalizedPartials O
      (fun y => ![oppositeParadigm O (y 1) s, (s : RV0 O) * y 0]) u !![0, 1; 1, 0] := by
  let p : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let c : Fin 2 → RV0 O := ![rv O (-1) * (s : RV0 O)⁻¹, (s : RV0 O)]
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    fin_cases i
    · exact mul_ne_zero rv_neg_one_ne_zero (inv_ne_zero (G₀ := RV0 O) WithZero.coe_ne_zero)
    · exact WithZero.coe_ne_zero
  have hfun (y : Fin 2 → RV0 O) :
      (![oppositeParadigm O (y 1) s, (s : RV0 O) * y 0] : Fin 2 → RV0 O) =
        fun i => c i * y (p i) := by
    funext i
    fin_cases i
    · change oppositeParadigm O (y 1) s = c 0 * y (p 0)
      rw [show p 0 = 1 from Equiv.swap_apply_left _ _]
      simp only [c, Matrix.cons_val_zero, oppositeParadigm, div_eq_mul_inv (G := RV0 O)]
      rw [mul_comm (G := RV0 O) (y 1), mul_assoc (G := RV0 O)]
    · change (s : RV0 O) * y 0 = c 1 * y (p 1)
      rw [show p 1 = 0 from Equiv.swap_apply_right _ _]
      rfl
  intro i j
  have hnorm : (fun a : Residue O => rvResidue O
      ((![oppositeParadigm O (normalizedChart O u (Function.update 1 j a) 1) s,
        (s : RV0 O) * normalizedChart O u (Function.update 1 j a) 0] : Fin 2 → RV0 O) i /
        (![oppositeParadigm O (u 1) s, (s : RV0 O) * u 0] : Fin 2 → RV0 O) i)) =
      fun a => Function.update (1 : Fin 2 → Residue O) j a (p i) := by
    funext a
    rw [hfun, hfun]
    change rvResidue O (c i * (u (p i) * residueRV O _) / (c i * u (p i))) = _
    rw [← mul_assoc (G := RV0 O), rvResidue_mul_residueRV_div O (mul_ne_zero (hc i) (hu (p i)))]
  rw [hnorm]
  fin_cases i <;> fin_cases j <;>
    simp [p, Equiv.swap_apply_left, Equiv.swap_apply_right, Function.update_of_ne,
      hasOrderDerivativeAt_const, hasOrderDerivativeAt_id]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rvJacobian_balanced (s : RV O) {u v : Fin 2 → RV0 O}
    (hu : ∀ i, u i ≠ 0) (hv₀ : v 0 = oppositeParadigm O (u 1) s)
    (hv₁ : v 1 = (s : RV0 O) * u 0) : rvJacobian O u v (-1) = 1 := by
  have hprod : v 0 * v 1 = rv O (-1) * (u 0 * u 1) := by
    rw [hv₀, hv₁, oppositeParadigm, mul_assoc (G := RV0 O) (rv O (-1)),
      ← mul_assoc (G := RV0 O) (u 1 / (s : RV0 O)),
      div_mul_cancel₀ (G₀ := RV0 O) _ WithZero.coe_ne_zero, mul_comm (G := RV0 O) (u 1)]
  rw [rvJacobian, Fin.prod_univ_two, Fin.prod_univ_two, hprod, residueRV_neg_one]
  let a := u 0 * u 1
  change a⁻¹ * (rv O (-1) * a) * rv O (-1) = 1
  rw [mul_comm (G := RV0 O) (rv O (-1)) a, ← mul_assoc (G := RV0 O) a⁻¹ a,
    inv_mul_cancel₀ (G₀ := RV0 O) (mul_ne_zero (hu 0) (hu 1)), one_mul (rv O (-1)),
    ← map_mul, neg_mul_neg, mul_one, map_one]

/-- The balanced terminal correspondence is measured if, off a small exceptional set,
its label graph is locally the scaled swap for the slope at the point. -/
private theorem measured_iso_of_locally_constant_slope (U V : MuRVObject M₀ S 2)
    (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hform : ∀ x, U.form x = V.form (e x)) (slope : U.carrier → RV O)
    (hopp : ∀ x, V.label (e x) 0 = oppositeParadigm O (U.label x 1) (slope x))
    (haff : ∀ x, V.label (e x) 1 = (slope x : RV0 O) * U.label x 0)
    {B : Set (Fin U.arity → RV0 O)} (hB : isRVSet M₀ S B) (hsmall : RVDimLT O B 2)
    (hlocal : ∀ x : U.carrier, x.val ∉ B →
      IsLocalFunctionAt O (U.data.correspondence V.data e)
        (U.label x) (V.label (e x))
        (fun y => ![oppositeParadigm O (y 1) (slope x), (slope x : RV0 O) * y 0])) :
    U.Isomorphic V := by
  refine ⟨⟨e, he, ⟨B, hB, hsmall, fun x hx => ⟨-1, ?_, ?_⟩⟩, fun x => ?_⟩⟩
  · exact ⟨_, _, hlocal x hx, hasNormalizedPartials_balanced (slope x) (U.nonzero x),
      by simp [Matrix.det_fin_two_of]⟩
  · change U.form x = V.form (e x) * rvJacobian O (U.label x) (V.label (e x)) (-1)
    rw [rvJacobian_balanced (slope x) (U.nonzero x) (hopp x) (haff x), mul_one (V.form (e x))]
    exact hform x
  · change unsignedValue O (U.form x) = unsignedValue O (V.form (e x)) *
      absGammaJacobian O (U.label x) (V.label (e x))
    have hprod : (∏ i, unsignedValue O (V.label (e x) i)) = ∏ i, unsignedValue O (U.label x i) := by
      rw [Fin.prod_univ_two, Fin.prod_univ_two, hopp x, haff x]
      exact balanced_label_weight (slope x) (U.label x 1) (U.label x 0)
    have hn : (∏ i, unsignedValue O (U.label x i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (U.nonzero x i)
    rw [hform x, absGammaJacobian, hprod, inv_mul_cancel₀ hn, mul_one]

open Filter Topology in
/-- Finitely many slopes at each value of the first label suffice for the
balanced comparison, even when the paradigms vary in two-dimensional families. -/
theorem measured_iso_of_finite_positioning_slopes (I : RVAlgebraInputs S)
    (U V : MuRVObject M₀ S 2)
    (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hform : ∀ x, U.form x = V.form (e x)) (slope : U.carrier → RV O)
    (hopp : ∀ x, V.label (e x) 0 = oppositeParadigm O (U.label x 1) (slope x))
    (haff : ∀ x, V.label (e x) 1 = (slope x : RV0 O) * U.label x 0)
    (hfinite : ∀ γ : O.ValueGroup,
      (slope '' {x | unsignedValue O (U.label x 0) = γ}).Finite) :
    U.Isomorphic V := by
  obtain ⟨B, hB, hdim, hlocal⟩ := rvCorrespondence_isLocalBijectionAt I.laws I.sat I.tsmooth I.section_
    I.separate U.toRVObject V.toRVObject e he
  refine measured_iso_of_locally_constant_slope U V e he hform slope hopp haff hB hdim ?_
  have hl (x : U.carrier) : V.label (e x) = ![oppositeParadigm O (U.label x 1) (slope x),
      (slope x : RV0 O) * U.label x 0] := by
    funext i
    fin_cases i
    · exact hopp x
    · exact haff x
  intro x hx
  obtain ⟨E, F, f, _, hE, hF, hu, hv, hm, _, _, hcont, _, hg⟩ := hlocal x hx
  let γ := unsignedValue O (U.label x 0)
  let T := slope '' {y | unsignedValue O (U.label y 0) = γ}
  let W : Set (Fin 2 → RV0 O) := {u | unsignedValue O (u 0) = γ}
  have hf := (hg _ hu _ hv).mp ⟨x, rfl⟩
  refine localFunction_of_finite_balanced_slopes ⟨E, F, hE, hF, hu, hv, hm, hg⟩
    (hcont.continuousAt (hE.mem_nhds hu)) (U.nonzero x 0) (hf ▸ haff x) (hfinite γ) ?_
  have hW : IsOpen W := by
    let := rvLinearOrder O hO.out
    change IsOpen ((fun u : Fin 2 → RV0 O => u 0) ⁻¹' (unsignedValue O ⁻¹' {γ}))
    exact (unsignedValue_fiber_isOpen O hO.out (unsignedValue_ne_zero O (U.nonzero x 0))).preimage
      (continuous_apply 0)
  filter_upwards [hE.mem_nhds hu, hW.mem_nhds (show U.label x ∈ W from rfl)] with u hEu hWu
  have h := (hg u hEu (f u) (hm hEu)).mpr rfl
  obtain ⟨y, hy⟩ := h
  have hx' : U.label y = u := congrArg Prod.fst hy
  have hy' : V.label (e y) = f u := congrArg Prod.snd hy
  have hyT : unsignedValue O (U.label y 0) = γ := by rw [hx']; exact hWu
  exact ⟨slope y, mem_image_of_mem _ hyT, by rw [← hy', hl y, hx']⟩

/-- A definable bijection preserving the labels and form is measured. -/
theorem measured_iso_of_preserved_labels (I : RVAlgebraInputs S) {k : ℕ}
    (U V : MuRVObject M₀ S k) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (e x).val))
    (hlabel : ∀ x, V.label (e x) = U.label x) (hform : ∀ x, U.form x = V.form (e x)) :
    U.Isomorphic V :=
  rvHom_of_perm I.laws I.sat U V e he 1 hlabel fun x => by
    rw [residueRV_sign_one]
    exact (hform x).trans (mul_one (V.form (e x))).symm

/-- The balanced terminal correspondence is measured if, off a small exceptional set,
its label graph is locally the scaled swap for the slope at the point. -/
theorem measured_iso_of_locally_constant_balanced_slope (A : ContractionPair S 2 m 0)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (C : StandardContraction kind A.graphFamily order21)
    (D : StandardContraction kind A.graphFamily order12)
    (e : (A.measured C).carrier ≃ (A.measured D).carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (slope : (A.measured C).carrier → RV O)
    (hopp : ∀ x, (A.measured D).label (e x) 0 = oppositeParadigm O ((A.measured C).label x 1) (slope x))
    (haff : ∀ x, (A.measured D).label (e x) 1 = (slope x : RV0 O) * (A.measured C).label x 0)
    {B : Set (Fin C.arity → RV0 O)} (hB : isRVSet M₀ S B) (hsmall : RVDimLT O B 2)
    (hlocal : ∀ x : (A.measured C).carrier, x.val ∉ B →
      IsLocalFunctionAt O ((A.measured C).data.correspondence (A.measured D).data e)
        ((A.measured C).label x) ((A.measured D).label (e x))
        (fun y => ![oppositeParadigm O (y 1) (slope x), (slope x : RV0 O) * y 0])) :
    (A.measured C).Isomorphic (A.measured D) :=
  measured_iso_of_locally_constant_slope _ _ e he
    (fun x => (measured_form_of_const A hw C x).trans (measured_form_of_const A hw D (e x)).symm)
    slope hopp haff hB hsmall hlocal

open Filter Topology in
/-- Finitely many slopes at each value of the first label suffice for the
balanced comparison, even when the paradigms vary in two-dimensional families. -/
theorem measured_iso_of_finite_balanced_slopes (I : RVAlgebraInputs S) (A : ContractionPair S 2 m 0)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (C : StandardContraction kind A.graphFamily order21)
    (D : StandardContraction kind A.graphFamily order12)
    (e : (A.measured C).carrier ≃ (A.measured D).carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (slope : (A.measured C).carrier → RV O)
    (hopp : ∀ x, (A.measured D).label (e x) 0 = oppositeParadigm O ((A.measured C).label x 1) (slope x))
    (haff : ∀ x, (A.measured D).label (e x) 1 = (slope x : RV0 O) * (A.measured C).label x 0)
    (hfinite : ∀ γ : O.ValueGroup,
      (slope '' {x | unsignedValue O ((A.measured C).label x 0) = γ}).Finite) :
    (A.measured C).Isomorphic (A.measured D) :=
  measured_iso_of_finite_positioning_slopes I _ _ e he
    (fun x => (measured_form_of_const A hw C x).trans (measured_form_of_const A hw D (e x)).symm)
    slope hopp haff hfinite

/-- The balanced correspondence preserves the constant form when each first projection
has a compatible focus inside its disc. -/
theorem measured_iso_of_balanced_inside (I : RVAlgebraInputs S) (A : ContractionPair S 2 m 0)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (C : StandardContraction kind A.graphFamily order21)
    (D : StandardContraction kind A.graphFamily order12)
    (e : (A.measured C).carrier ≃ (A.measured D).carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    {J : Type*} (tag : (A.measured C).carrier → J) (center : J → K) (radius : J → O.ValueGroup)
    (position : K → J → K) (slope : J → RV O) (hcenter : (range center).Finite)
    (hposition : ∀ x, (range (position x)).Finite)
    (haff : ∀ q, RVAffineOn O (openDisc O (center q) (radius q)) (fun x => position x q) (slope q))
    (hval : ∀ x, unsignedValue O ((A.measured C).label x 0) < radius (tag x))
    (hopp : ∀ x, (A.measured D).label (e x) 0 =
      oppositeParadigm O ((A.measured C).label x 1) (slope (tag x)))
    (hlead : ∀ x, (A.measured D).label (e x) 1 = (slope (tag x) : RV0 O) * (A.measured C).label x 0) :
    (A.measured C).Isomorphic (A.measured D) := by
  refine measured_iso_of_finite_balanced_slopes I A hw C D e he (slope ∘ tag) hopp hlead fun γ => ?_
  let X : Set (A.measured C).carrier := {x | unsignedValue O ((A.measured C).label x 0) = γ}
  change ((slope ∘ tag) '' X).Finite
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX
    have hx' : unsignedValue O ((A.measured C).label x 0) = γ := hx
    refine (finite_balanced_slopes_above_value center radius position slope hcenter hposition haff
      ((A.measured C).nonzero x 0)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : unsignedValue O ((A.measured C).label y 0) = γ := hy
    exact ⟨tag y, (hy'.trans hx'.symm) ▸ hval y, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hX, image_empty]
    exact finite_empty

/-- The balanced terminal correspondence with a fixed paradigm in the source is
measured. Its two labels in the other order record the opposite paradigm and the
leading term multiplied by the slope, respectively. -/
theorem measured_iso_of_balanced_labels (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (A : ContractionPair S 2 m 0)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (C : StandardContraction kind A.graphFamily order21)
    (D : StandardContraction kind A.graphFamily order12)
    (e : (A.measured C).carrier ≃ (A.measured D).carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (t : RV0 O) (hpar : ∀ x, (A.measured C).label x 1 = t)
    (slope : (A.measured C).carrier → RV O)
    (hopp : ∀ x, (A.measured D).label (e x) 0 = oppositeParadigm O t (slope x))
    (haff : ∀ x, (A.measured D).label (e x) 1 = (slope x : RV0 O) * (A.measured C).label x 0) :
    (A.measured C).Isomorphic (A.measured D) := by
  let U := A.measured C
  have hsub : range U.label ⊆ {v : Fin 2 → RV0 O | v 1 = t} := by
    rintro _ ⟨x, rfl⟩
    exact hpar x
  have hinterior : interior (range U.label) = ∅ := by
    exact Set.subset_empty_iff.mp (interior_fixed_label (O := O) 1 t ▸ interior_mono hsub)
  have hdim : RVDimLT O U.carrier 2 := by
    apply RVDimLT.mono O (rvDimLT_labelBoundary laws sat U.toRVObject)
    intro x hx
    change ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ range U.label \ interior (range U.label)
    rw [hinterior, Set.sdiff_empty]
    exact ⟨hx, mem_range_self _⟩
  exact measured_iso_of_locally_constant_balanced_slope A hw C D e he slope
    (fun x => hpar x ▸ hopp x) haff U.definable hdim (fun x hx => (hx x.property).elim)

/-- A measured isomorphism of the endpoints of two proper runs also compares
their classes in the doubly bounded category. -/
theorem proper_orders_of_iso (A : ContractionPair S 2 m 0)
    (C : StandardContraction .proper A.graphFamily order12)
    (D : StandardContraction .proper A.graphFamily order21)
    (h : (A.measured D).Isomorphic (A.measured C)) : A.HasEqualMeasuredOrdersDb := by
  let hC := proper_measured_bounded A C
  let hD := proper_measured_bounded A D
  exact ⟨C, D, hC, hD, (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S)
    (U := ⟨A.measured D, hD⟩) (V := ⟨A.measured C, hC⟩) h).symm⟩

theorem measured_iso_of_reindex_of_form (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (A : ContractionPair S 2 m 0)
    {σ τ : Equiv.Perm (Fin 2)} (C : StandardContraction kind A.graphFamily σ)
    (D : StandardContraction kind A.graphFamily τ) (e : Fin D.arity ≃ Fin C.arity)
    (hm : ∀ t, t ∈ C.terminalObject.carrier ↔ t ∘ e ∈ D.terminalObject.carrier)
    (hl : ∀ i, e (D.labelIndex i) = C.labelIndex i)
    (hform : ∀ (t : (A.measured C).carrier) (s : (A.measured D).carrier),
      s.val = t.val ∘ e → (A.measured C).form t = (A.measured D).form s) :
    (A.measured C).Isomorphic (A.measured D) := by
  have hmem (t : Fin C.arity → RV0 O) :
      t ∈ (A.measured C).carrier ↔ t ∘ e ∈ (A.measured D).carrier := by
    simp only [mem_measured_iff, Function.comp_apply, hl]
    exact and_congr_left' (hm t)
  refine MuRVObject.isomorphic_of_reindex laws sat _ _ e hmem 1 (fun t => ?_) (fun t => ?_)
  · rw [measured_label_eq, measured_label_eq]
    exact funext fun i => congrArg t.val (hl i)
  · let s : (A.measured D).carrier := ⟨t.val ∘ e, (hmem _).mp t.property⟩
    rw [residueRV_sign_one]
    exact (hform t s rfl).trans (mul_one ((A.measured D).form s)).symm

theorem measured_iso_of_reindex (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (A : ContractionPair S 2 m 0)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    {σ τ : Equiv.Perm (Fin 2)} (C : StandardContraction kind A.graphFamily σ)
    (D : StandardContraction kind A.graphFamily τ) (e : Fin D.arity ≃ Fin C.arity)
    (hm : ∀ t, t ∈ C.terminalObject.carrier ↔ t ∘ e ∈ D.terminalObject.carrier)
    (hl : ∀ i, e (D.labelIndex i) = C.labelIndex i) :
    (A.measured C).Isomorphic (A.measured D) :=
  measured_iso_of_reindex_of_form laws sat A C D e hm hl fun t s _ =>
    (measured_form_of_const A hw C t).trans (measured_form_of_const A hw D s).symm

end ContractionPair

end IntegrationTCVF.Section5
