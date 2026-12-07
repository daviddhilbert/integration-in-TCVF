module

public import TCVFSection2.DiscToDiscDerived
public import TCVFSection2.FixedBase
public import Section2.RVMonomials
public import Section2.RecoveredValuedField

/-!
# Lemma 2.41 over a fixed base

The radii of the discs are selected from definable cuts in the value group. A nontrivial
value named on the RV sort supplies the factor used when the supremum of a cut strictly
exceeds every element of the cut.
-/

public section

noncomputable section

set_option linter.style.haveILetI false

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
  GeneralizedEuler.Section5 Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u, u}} [L.Structure K] {E : Type u} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {F : OrderedFieldTerms L} {B : ∀ s, Set (CanonicalSort O s)}

local notation "FD" => FixedDef (L := L) (hO := hO) (power := power) B

/-- Comparison of the valuations of field terms is definable over every base. -/
private theorem fixedDef_valuationLE_terms (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} (s t : L.Term (Fin n)) :
    FD {w : Fin n → K | O.valuation (s.realize w) ≤ O.valuation (t.realize w)} := by
  apply FixedDef.of_def_empty F.minusOne hF.realize_minusOne
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  refine Set.empty_definable_iff.mpr
    ⟨valuationLEFormula (fieldTermsToConvex F.toFieldTerms)
      ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm s)
      ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm t), ?_⟩
  ext w
  simp only [mem_ofPred_eq, realize_valuationLEFormula O
    (interpretsFieldTerms_toConvex hF.toInterpretsFieldTerms O), LHom.realize_onTerm]

/-- Membership in an open disc is definable over every base when a center, a field
representative of its radius and a point are given as coordinates. -/
theorem fixedDef_openDisc (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} (a r x : Fin n) :
    FD {w : Fin n → K | w x ∈ openDisc O (w a) (O.valuation (w r))} := by
  convert
    (fixedDef_valuationLE_terms (B := B) hF (Term.var r) (F.sub.relabel ![x, a])).compl
    using 1
  ext w
  simp only [openDisc, mem_ofPred_eq, mem_compl_iff, Term.realize_var,
    Term.realize_relabel, hF.sub, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, not_le]

/-- The order relation between two field coordinates is definable over every base. -/
private theorem fixedDef_fieldLE (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} (i j : Fin n) : FD {w : Fin n → K | w i ≤ w j} := by
  apply FixedDef.of_def_empty F.minusOne hF.realize_minusOne
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  refine Set.empty_definable_iff.mpr
    ⟨(LHom.sumInl : L →ᴸ convexLanguage L).onFormula
      (Relations.formula₂ F.le (Term.var i) (Term.var j)), ?_⟩
  ext w
  simp only [mem_ofPred_eq, LHom.realize_onFormula, Formula.realize_rel₂,
    hF.le, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A nonzero field coordinate is definable over every base. -/
private theorem fixedDef_field_ne_zero (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} (i : Fin n) : FD {w : Fin n → K | w i ≠ 0} := by
  apply FixedDef.of_def_empty F.minusOne hF.realize_minusOne
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  refine Set.empty_definable_iff.mpr
    ⟨(LHom.sumInl : L →ᴸ convexLanguage L).onFormula
      (∼((Term.var i).equal (F.zero.relabel Empty.elim))), ?_⟩
  ext w
  simp only [mem_ofPred_eq, LHom.realize_onFormula, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, Term.realize_relabel]
  rw [show w ∘ (Empty.elim : Empty → Fin n) = Empty.elim from Subsingleton.elim _ _, hF.zero]

/-- An implication between two field-tuple conditions definable over the base is definable
over that base. -/
theorem fixedDef_imp {n : ℕ} {P Q : (Fin n → K) → Prop}
    (hP : FD {w | P w}) (hQ : FD {w | Q w}) : FD {w | P w → Q w} := by
  convert hP.compl.union hQ using 1
  ext w
  exact imp_iff_not_or

/-- A quantifier over one final coordinate preserves fixed-base definability. -/
theorem fixedDef_exists_last {n : ℕ} {P : (Fin (n + 1) → K) → Prop}
    (hP : FD {w | P w}) : FD {w : Fin n → K | ∃ z : K, P (Fin.snoc w z)} := by
  convert hP.exists_coords (n := n) (k := 1) using 1
  ext w
  simp only [mem_ofPred_eq, Fin.append_right_eq_snoc]
  exact ⟨fun ⟨z, hz⟩ => ⟨fun _ => z, hz⟩, fun ⟨z, hz⟩ => ⟨z 0, hz⟩⟩

/-- A universal quantifier over one final coordinate preserves fixed-base definability. -/
theorem fixedDef_forall_last {n : ℕ} {P : (Fin (n + 1) → K) → Prop}
    (hP : FD {w | P w}) : FD {w : Fin n → K | ∀ z : K, P (Fin.snoc w z)} := by
  convert hP.forall_coords (n := n) (k := 1) using 1
  ext w
  simp only [mem_ofPred_eq, Fin.append_right_eq_snoc]
  exact ⟨fun h z => h (z 0), fun h z => h (fun _ => z)⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reindexing a graph on two field coordinates as a graph on separate input and output
coordinates preserves one-sorted definability. -/
theorem def_graph_sum_of_fin {L' : Language} [L'.Structure K] {A : Set K} {f : K → K}
    (hf : Def L' {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1}) :
    Def L' {w : Fin 1 ⊕ Fin 1 → K |
      w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)} :=
  hf.preimage ![Sum.inl 0, Sum.inr 0]

/-- The intermediate value and constant quotient-value conditions on a disc of Lemma 2.41. -/
@[expose]
def GoodQuotientDisc (O : ValuationSubring K) (f : K → K) (J : Set K) : Prop :=
  HasIVTOn f J ∧ ∃ α : O.ValueGroup, α ≠ 0 ∧
    ∀ x ∈ J, ∀ y ∈ J, O.valuation (f y - f x) = O.valuation (y - x) * α

/-- Multiplying a represented field value by the unsigned value of a named RV element
defines a relation on field tuples over the same base. -/
theorem fixedDef_valuation_mul_unsignedValue {t₀ : RV0 O} (ht₀ : t₀ ∈ B .rv) :
    FixedDef (L := L) (hO := hO) (power := power) B
      {w : Fin 2 → K | O.valuation (w 1) = O.valuation (w 0) * unsignedValue O t₀} := by
  let Var (s : TCsort) := (B s : Type u) ⊕ MixedVariables 2 Empty s
  let x : SortedTerm L E Var .rv := rvOfVF (.var (.inr 0))
  let y : SortedTerm L E Var .rv := rvOfVF (.var (.inr 1))
  let t : SortedTerm L E Var .rv := .var (.inl ⟨t₀, ht₀⟩)
  refine ⟨rvSameUnsignedValueFormula y (rvMulTerm x t), fun w => ?_⟩
  refine Iff.trans ?_ (realize_rvSameUnsignedValueFormula O hO power y (rvMulTerm x t) _).symm
  rw [realize_rvMulTerm, map_mul (M := RV0 O) (N := O.ValueGroup) (unsignedValue O)]
  change O.valuation (w .vf 1) = O.valuation (w .vf 0) * unsignedValue O t₀ ↔
    unsignedValue O (rv O (w .vf 1)) =
      unsignedValue O (rv O (w .vf 0)) * unsignedValue O t₀
  simp only [unsignedValue_rv]

/-- The smaller of a named nonzero unsigned value and its inverse can scale a represented
field value in a definition over the same base. -/
theorem fixedDef_valuation_mul_small_unsignedValue {t₀ : RV0 O} (ht₀ : t₀ ∈ B .rv)
    (ht₀0 : t₀ ≠ 0) :
    FixedDef (L := L) (hO := hO) (power := power) B
      {w : Fin 2 → K | O.valuation (w 1) =
        O.valuation (w 0) * min (unsignedValue O t₀) (unsignedValue O t₀)⁻¹} := by
  have hm := fixedDef_valuation_mul_unsignedValue (L := L) (hO := hO) (power := power) ht₀
  rcases le_total (unsignedValue O t₀) (unsignedValue O t₀)⁻¹ with h | h
  · simpa only [min_eq_left h] using hm
  · rw [min_eq_right h]
    convert hm.preimage (![1, 0] : Fin 2 → Fin 2) using 1
    ext w
    change (O.valuation (w 1) = O.valuation (w 0) * (unsignedValue O t₀)⁻¹) ↔
      O.valuation (w 0) = O.valuation (w 1) * unsignedValue O t₀
    have ht : unsignedValue O t₀ ≠ 0 :=
      (map_ne_zero (G₀ := RV0 O) (M₀' := O.ValueGroup) (unsignedValue O)).mpr ht₀0
    exact (eq_mul_inv_iff_mul_eq₀ ht).trans eq_comm

/-- A nonempty set of nonzero values whose field ray has an upper end disc has a least upper
bound in the value group. -/
private theorem isLUB_of_allowedBelow {S : Set O.ValueGroup} (hO : IsOrderConvex O)
    [DenselyOrdered O.ValueGroup] (hne : S.Nonempty) (hS0 : 0 ∉ S)
    (e : ValuativeIntervalEnd (K := K)) (he : IsEndDisc O e.disc)
    (hS : ∀ x : K, (x ≤ 0 ∨ O.valuation x ∈ S) ↔ allowedBelow (some e) x) :
    ∃ s, IsLUB S s := by
  have representative {s : O.ValueGroup} (hs : s ≠ 0) :
      ∃ x : K, 0 < x ∧ O.valuation x = s := by
    obtain ⟨x, hx⟩ := O.valuation_surjective s
    exact ⟨|x|, abs_pos.mpr ((map_ne_zero _).mp (hx.symm ▸ hs)),
      (valuation_abs O x).trans hx⟩
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨x₀, hx₀, hv₀⟩ := representative (fun h => hS0 (h ▸ hs₀))
  have hx₀S := (hS x₀).mp (Or.inr (hv₀.symm ▸ hs₀))
  have hpositive : ∃ d ∈ e.disc, 0 < d := by
    obtain ⟨D, b⟩ := e
    cases b
    · obtain ⟨d, hd⟩ : D.Nonempty := by
        rcases he with ⟨c, rfl⟩ | ⟨c, r, hr, rfl | rfl⟩
        · exact ⟨c, mem_singleton c⟩
        · exact ⟨c, mem_openDisc_center O hr c⟩
        · exact ⟨c, mem_closedDisc_center O r c⟩
      exact ⟨d, hd, hx₀.trans (hx₀S d hd)⟩
    · obtain ⟨d, hd, hxd⟩ := hx₀S
      exact ⟨d, hd, hx₀.trans_le hxd⟩
  have lub (s : O.ValueGroup)
      (hub : ∀ x : K, 0 < x → allowedBelow (some e) x → O.valuation x ≤ s)
      (hlb : ∀ x : K, 0 < x → O.valuation x < s → allowedBelow (some e) x) :
      IsLUB S s := by
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨x, hx, hval⟩ := representative (fun h => hS0 (h ▸ hr))
      rw [← hval]
      exact hub x hx ((hS x).mp (Or.inr (hval.symm ▸ hr)))
    · intro b hb
      by_contra! hbs
      obtain ⟨r, hbr, hrs⟩ := exists_between hbs
      obtain ⟨x, hx, hval⟩ := representative (zero_lt_iff.mp (zero_le.trans_lt hbr))
      have hmem := ((hS x).mpr (hlb x hx (hval ▸ hrs))).resolve_left hx.not_ge
      exact hbr.not_ge (hb (hval ▸ hmem))
  have constant (s : O.ValueGroup) (hs : ∀ d ∈ e.disc, O.valuation d = s) : IsLUB S s := by
    obtain ⟨d₀, hd₀, hpos₀⟩ := hpositive
    refine lub s (fun x hx h => ?_) (fun x hx h => ?_)
    · obtain ⟨D, b⟩ := e
      have hle : ∃ d ∈ D, x ≤ d := by
        cases b
        · exact ⟨d₀, hd₀, (h d₀ hd₀).le⟩
        · exact h
      obtain ⟨d, hd, hxd⟩ := hle
      rw [← hs d hd]
      exact valuation_le_of_abs_le_abs O hO (by
        simpa [abs_of_pos hx, abs_of_pos (hx.trans_le hxd)] using hxd)
    · have hlt (d : K) (hd : d ∈ e.disc) (hpos : 0 < d) : x < d := by
        rw [← hs d hd] at h
        simpa [abs_of_pos hx, abs_of_pos hpos] using abs_lt_abs_of_valuation_lt hO h
      obtain ⟨D, b⟩ := e
      cases b
      · intro d hd
        exact hlt d hd (hx₀.trans (hx₀S d hd))
      · exact ⟨d₀, hd₀, (hlt d₀ hd₀ hpos₀).le⟩
  have centered (r : O.ValueGroup) (hzero : 0 ∈ e.disc)
      (hsub : openDisc O 0 r ⊆ e.disc) (hsup : e.disc ⊆ closedDisc O 0 r) :
      IsLUB S r := by
    obtain ⟨D, b⟩ := e
    cases b
    · exact False.elim (hx₀.not_gt (hx₀S 0 hzero))
    · refine lub r (fun x hx h => ?_) (fun x hx h => ?_)
      · obtain ⟨d, hd, hxd⟩ := h
        apply le_trans (valuation_le_of_abs_le_abs O hO ?_) (show O.valuation d ≤ r by
          simpa [closedDisc] using hsup hd)
        simpa [abs_of_pos hx, abs_of_pos (hx.trans_le hxd)] using hxd
      · obtain ⟨s, hxs, hsr⟩ := exists_between h
        obtain ⟨d, hd, hv⟩ := representative (zero_lt_iff.mp (zero_le.trans_lt hxs))
        refine ⟨d, hsub (by simpa [openDisc, hv] using hsr), ?_⟩
        exact (show x < d by
          simpa [abs_of_pos hx, abs_of_pos hd, hv] using
            (abs_lt_abs_of_valuation_lt hO (show O.valuation x < O.valuation d by rwa [hv]))).le
  rcases he with ⟨c, hc⟩ | ⟨c, r, -, hc | hc⟩
  · exact ⟨O.valuation c, constant _ (fun d hd => by rw [hc, mem_singleton_iff] at hd; rw [hd])⟩
  · by_cases hzero : 0 ∈ e.disc
    · have hD : e.disc = openDisc O 0 r := hc.trans
        (openDisc_change_center O (hc ▸ hzero)).symm
      exact ⟨r, centered r hzero hD.symm.subset (hD.subset.trans (openDisc_subset_closedDisc O))⟩
    · have hrc : r ≤ O.valuation c := by
        rw [hc] at hzero
        simpa [openDisc, Valuation.map_neg, not_lt] using hzero
      refine ⟨O.valuation c, constant _ fun d hd => O.valuation.map_eq_of_sub_lt ?_⟩
      rw [hc] at hd
      exact (show O.valuation (d - c) < r from hd).trans_le hrc
  · by_cases hzero : 0 ∈ e.disc
    · have hD : e.disc = closedDisc O 0 r := hc.trans
        (closedDisc_change_center O (hc ▸ hzero)).symm
      exact ⟨r, centered r hzero ((openDisc_subset_closedDisc O).trans hD.symm.subset) hD.subset⟩
    · have hrc : r < O.valuation c := by
        rw [hc] at hzero
        simpa [closedDisc, Valuation.map_neg, not_le] using hzero
      refine ⟨O.valuation c, constant _ fun d hd => O.valuation.map_eq_of_sub_lt ?_⟩
      rw [hc] at hd
      exact (show O.valuation (d - c) ≤ r from hd).trans_lt hrc

variable [TopologicalSpace K] [OrderTopology K]

omit [OrderTopology K] in
/-- A nonempty definable initial segment of the field is the lower closure of a valuative
interval. The upper end disc of that interval determines the cut. -/
private theorem exists_allowedBelow_of_isLowerSet (h : Section2Inputs K L O hO power F)
    {R : Set K} (hR : IsLowerSet R) (hne : R.Nonempty)
    (hdef : letI := convexStructure O L
      Def (convexLanguage L) {v : Fin 1 → K | v 0 ∈ R}) :
    ∃ hi : Option (ValuativeIntervalEnd (K := K)),
      (∀ e ∈ hi, IsEndDisc O e.disc) ∧ ∀ x : K, x ∈ R ↔ allowedBelow hi x := by
  classical
  letI := convexStructure O L
  have hG : Def (convexLanguage L) {v : Fin 1 ⊕ Fin 1 → K |
      v (Sum.inl 0) ∈ R ∧ v (Sum.inl 0) = v (Sum.inr 0)} :=
    (hdef.preimage Sum.inl).inter (def_rel₂ (R := (· = ·)) def_eq_diagonal
      (isDefTerm_coord _) (isDefTerm_coord _))
  have hm := definableRelation_of_convexDefinable (hO := hO) (power := power)
    F.minusOne h.terms.realize_minusOne hG
    (topSubstructure (L := L) (O := O) (hO := hO) (power := power)).carrier (subset_univ _)
  obtain ⟨m, D, hcov, hD⟩ := h.mono R id (hm.congr fun _ _ => Iff.rfl)
  have hi : (Finset.univ : Finset (Fin m)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, _⟩ := (hcov x hx).exists
    exact ⟨i, Finset.mem_univ _⟩
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => lowerClosure (D j)) hi
  have hRD : R = (lowerClosure (D i) : Set K) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hj⟩ := (hcov x hx).exists
      exact hmax j (Finset.mem_univ _) (subset_lowerClosure hj)
    · exact lowerClosure_min (hD i).1 hR
  obtain ⟨hiD, lo, hi, -, hhi, hDi⟩ := (hD i).2.1
  refine ⟨hi, hhi, fun x => ?_⟩
  rw [hRD, hDi]
  change (x ∈ {x | ∃ y ∈ valuativeInterval lo hi, x ≤ y}) ↔ _
  rw [lowerClosure_valuativeInterval (hDi ▸ hiD)]
  rfl

omit [OrderTopology K] in
/-- A nonempty, bounded family of positive radii has a least upper bound if its field
representatives form a definable lower cut after including nonpositive field elements. -/
private theorem exists_isLUB_of_definable_radiusCut
    (h : Section2Inputs K L O hO power F) [DenselyOrdered O.ValueGroup]
    {S : Set O.ValueGroup} (hne : S.Nonempty) (hS0 : 0 ∉ S)
    (hdown : ∀ {r s : O.ValueGroup}, r ≠ 0 → r ≤ s → s ∈ S → r ∈ S)
    (hb : BddAbove S)
    (hdef : letI := convexStructure O L
      Def (convexLanguage L) {v : Fin 1 → K | O.valuation (v 0) ∈ S}) :
    ∃ s, IsLUB S s := by
  letI := convexStructure O L
  let R : Set K := {x | x ≤ 0 ∨ O.valuation x ∈ S}
  have hR : IsLowerSet R := by
    intro x y hyx hx
    rcases le_or_gt y 0 with hy | hy
    · exact Or.inl hy
    have hx0 := hy.trans_le hyx
    exact Or.inr (hdown ((map_ne_zero O.valuation).mpr hy.ne')
      (valuation_le_of_nonneg_le O hO hy.le hyx) (hx.resolve_left hx0.not_ge))
  have hRdef : Def (convexLanguage L) {v : Fin 1 → K | v 0 ∈ R} :=
    (h.curve.def_le (isDefTerm_coord 0) (isDefTerm_const 0)).union hdef
  obtain ⟨hi, hhi, hRh⟩ :=
    exists_allowedBelow_of_isLowerSet h hR ⟨0, Or.inl le_rfl⟩ hRdef
  cases hi with
  | none =>
    obtain ⟨ub, hub⟩ := hb
    obtain ⟨t, ht⟩ := hne
    have hub0 : 0 < ub := (zero_lt_iff.mpr (fun h => hS0 (h ▸ ht))).trans_le (hub ht)
    obtain ⟨c, hc0, hc⟩ := h.nontrivial
    let r := ub / O.valuation c
    have hlt : ub < r := (lt_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hc0))).mpr
      (mul_lt_of_lt_one_right hub0 hc)
    obtain ⟨y, hy⟩ := O.valuation_surjective r
    have hyv : O.valuation |y| = r := by rwa [valuation_abs]
    have hypos : 0 < |y| := abs_pos.mpr ((map_ne_zero O.valuation).mp
      (hy.symm ▸ (hub0.trans hlt).ne' : O.valuation y ≠ 0))
    have hyR := (hRh |y|).mpr trivial
    have hyS : O.valuation |y| ∈ S := hyR.resolve_left hypos.not_ge
    exact (hlt.not_ge (hyv ▸ hub hyS)).elim
  | some e =>
    exact isLUB_of_allowedBelow hO hne hS0 e (hhi e (by simp)) hRh

omit [OrderTopology K] in
/-- The good radii in Lemma 2.41 are definable over the base of the original graph.
The two coordinates represent the center and the radius. -/
theorem fixedDef_goodQuotientDisc (h : Section2Inputs K L O hO power F)
    {A : Set K} {f : K → K} (hf : FD {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1}) :
    FD {w : Fin 2 → K |
      O.valuation (w 1) ∈ goodRadii₁ (O := O) A (GoodQuotientDisc O f) (w 0)} := by
  have hd {n : ℕ} (a r x : Fin n) :=
    fixedDef_openDisc (B := B) (hO := hO) (power := power) h.terms a r x
  have hg {n : ℕ} (i j : Fin n) : FD {w : Fin n → K | w i ∈ A ∧ f (w i) = w j} :=
    hf.preimage ![i, j]
  have hle {n : ℕ} (i j : Fin n) : FD {w : Fin n → K | w i ≤ w j} :=
    fixedDef_fieldLE h.terms i j
  have huIcc {n : ℕ} (i j x : Fin n) : FD {w : Fin n → K | w x ∈ uIcc (w i) (w j)} := by
    convert ((hle i x).inter (hle x j)).union ((hle j x).inter (hle x i)) using 1
    ext w
    exact mem_uIcc
  have hsub : FD {w : Fin 2 → K | openDisc O (w 0) (O.valuation (w 1)) ⊆ A} := by
    have hA : FD {w : Fin 3 → K | w 2 ∈ A} := by
      convert fixedDef_exists_last (hg (2 : Fin 4) 3) using 1
      ext w
      change w 2 ∈ A ↔ ∃ y, w 2 ∈ A ∧ f (w 2) = y
      exact ⟨fun hw => ⟨_, hw, rfl⟩, fun ⟨_, hw, _⟩ => hw⟩
    exact fixedDef_forall_last (fixedDef_imp (hd (0 : Fin 3) 1 2) hA)
  -- The tuple records the two endpoints, their images, and the intermediate value.
  have hivt : FD {w : Fin 2 → K |
      ∀ z : Fin 5 → K, z 0 ∈ openDisc O (w 0) (O.valuation (w 1)) →
        z 1 ∈ openDisc O (w 0) (O.valuation (w 1)) →
        (z 0 ∈ A ∧ f (z 0) = z 2) → (z 1 ∈ A ∧ f (z 1) = z 3) →
        z 0 ≤ z 1 → z 4 ∈ uIcc (z 2) (z 3) →
        ∃ c, (c ∈ A ∧ f c = z 4) ∧ z 0 ≤ c ∧ c ≤ z 1} := by
    have hex := fixedDef_exists_last ((hg (7 : Fin 8) 6).inter
      ((hle (2 : Fin 8) 7).inter (hle (7 : Fin 8) 3)))
    exact (fixedDef_imp (hd (0 : Fin 7) 1 2)
      (fixedDef_imp (hd (0 : Fin 7) 1 3)
        (fixedDef_imp (hg (2 : Fin 7) 4) (fixedDef_imp (hg (3 : Fin 7) 5)
          (fixedDef_imp (hle (2 : Fin 7) 3) (fixedDef_imp (huIcc (4 : Fin 7) 5 6) hex)))))).forall_coords
      (n := 2) (k := 5)
  -- A nonzero field element represents the common value of the difference quotients.
  have hquot : FD {w : Fin 2 → K |
      ∃ d : K, d ≠ 0 ∧ ∀ z : Fin 4 → K,
        z 0 ∈ openDisc O (w 0) (O.valuation (w 1)) →
        z 1 ∈ openDisc O (w 0) (O.valuation (w 1)) →
        (z 0 ∈ A ∧ f (z 0) = z 2) → (z 1 ∈ A ∧ f (z 1) = z 3) →
        O.valuation (z 3 - z 2) = O.valuation ((z 1 - z 0) * d)} := by
    let s : L.Term (Fin 7) := F.sub.relabel ![6, 5]
    let t : L.Term (Fin 7) := F.mul.subst ![F.sub.relabel ![4, 3], Term.var 2]
    have heq : FD {w : Fin 7 → K |
        O.valuation (w 6 - w 5) = O.valuation ((w 4 - w 3) * w 2)} := by
      convert (fixedDef_valuationLE_terms (B := B) (hO := hO) (power := power) h.terms s t).inter
        (fixedDef_valuationLE_terms (B := B) (hO := hO) (power := power) h.terms t s) using 1
      ext w
      simp only [s, t, mem_ofPred_eq, mem_inter_iff, Term.realize_subst, h.terms.mul,
        Term.realize_relabel, h.terms.sub, Term.realize_var, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, le_antisymm_iff]
    have hbody := (fixedDef_imp (hd (0 : Fin 7) 1 3)
      (fixedDef_imp (hd (0 : Fin 7) 1 4)
        (fixedDef_imp (hg (3 : Fin 7) 5) (fixedDef_imp (hg (4 : Fin 7) 6) heq)))).forall_coords
      (n := 3) (k := 4)
    exact fixedDef_exists_last ((fixedDef_field_ne_zero (B := B) (hO := hO) (power := power) h.terms (2 : Fin 3)).inter hbody)
  convert (fixedDef_field_ne_zero (B := B) (hO := hO) (power := power) h.terms (1 : Fin 2)).inter
    (hsub.inter (hivt.inter hquot)) using 1
  ext w
  simp only [mem_ofPred_eq, goodRadii₁, GoodQuotientDisc, mem_inter_iff]
  let J := openDisc O (w 0) (O.valuation (w 1))
  have hJ : J.OrdConnected :=
    valuativeDisc_ordConnected O hO (w 0) (Iio (O.valuation (w 1)))
      (fun _ _ hxy hy => hxy.trans_lt hy)
  constructor
  · rintro ⟨hr, hsub, hivt, α, hα, hquot⟩
    obtain ⟨d, hd⟩ := O.valuation_surjective α
    refine ⟨(map_ne_zero O.valuation).mp hr, hsub, ?_, d, ?_, ?_⟩
    · intro z hx hy hxG hyG hxy hw
      obtain ⟨c, hc, hfc⟩ := hivt (z 0) hx (z 1) hy hxy (hJ.out hx hy) (z 4)
        (by simpa only [hxG.2, hyG.2] using hw)
      exact ⟨c, ⟨hsub (hJ.out hx hy hc), hfc⟩, hc.1, hc.2⟩
    · exact (map_ne_zero O.valuation).mp (hd.symm ▸ hα)
    · intro z hx hy hxG hyG
      rw [map_mul, hd, ← hxG.2, ← hyG.2]
      exact hquot _ hx _ hy
  · rintro ⟨hr, hsub, hivt, d, hd, hquot⟩
    refine ⟨(map_ne_zero O.valuation).mpr hr, hsub, ?_, O.valuation d,
      (map_ne_zero O.valuation).mpr hd, ?_⟩
    · intro x hx y hy hxy _ t ht
      obtain ⟨c, hcG, hxc, hcy⟩ :=
        hivt ![x, y, f x, f y, t] hx hy ⟨hsub hx, rfl⟩ ⟨hsub hy, rfl⟩ hxy ht
      exact ⟨c, ⟨hxc, hcy⟩, hcG.2⟩
    · intro x hx y hy
      rw [← map_mul]
      exact hquot ![x, y, f x, f y] hx hy ⟨hsub hx, rfl⟩ ⟨hsub hy, rfl⟩

/-- Every point in the domain of Lemma 2.41 has a positive good radius. -/
theorem goodQuotientDisc_radii_nonempty (h : Section2Inputs K L O hO power F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
        w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    (hcont : ContinuousOn f A) (hinj : InjOn f A)
    (hloc : ∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : O.ValueGroup,
      ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∀ a ∈ A, (goodRadii₁ (O := O) A (GoodQuotientDisc O f) a).Nonempty := by
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F h.terms h.omin hx) hc0 hc
  intro a ha
  obtain ⟨l, u, hlu₀, hlu, α, hα⟩ := hloc a ha
  obtain ⟨ε, hε, hJlu, hα0, hivt, -, hQ⟩ := local_quotient_data h hA hf hcont hinj ha hlu₀ hlu hα
  obtain ⟨r, hr, hsub⟩ := exists_openDisc_subset_of_isOpen hO isOpen_Ioo
    (a := a) (show a ∈ Ioo (a - ε) (a + ε) from ⟨by linarith, by linarith⟩)
  exact ⟨r, hr, hsub.trans (hJlu.trans hlu), hivt.mono hsub, α, hα0,
    fun x hx y hy => hQ x (hsub hx) y (hsub hy)⟩

omit [OrderTopology K] in
/-- A definable family of nonempty downward-closed sets of positive radii admits a
selector over the same base. The selector depends only on the cut and uses an RV
parameter from the base to scale a supremum strictly above the entire cut. -/
theorem exists_fixedDef_radius_of_cut (h : Section2Inputs K L O hO power F)
    {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L
      RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    {t₀ : RV0 O} (ht₀ : t₀ ∈ B .rv) (ht₀0 : t₀ ≠ 0) (ht₀1 : unsignedValue O t₀ ≠ 1)
    {A : Set K} {S : K → Set O.ValueGroup}
    (hAdef : FD {w : Fin 1 → K | w 0 ∈ A})
    (hSdef : FD {w : Fin 2 → K | O.valuation (w 1) ∈ S (w 0)})
    (hne : ∀ a ∈ A, (S a).Nonempty) (hzero : ∀ a ∈ A, 0 ∉ S a)
    (hdown : ∀ a ∈ A, ∀ {r s : O.ValueGroup}, r ≠ 0 → r ≤ s → s ∈ S a → r ∈ S a) :
    ∃ p : K → O.ValueGroup,
      FD {w : Fin 2 → K | w 0 ∈ A ∧ O.valuation (w 1) = p (w 0)} ∧
      (∀ a ∈ A, p a ∈ S a) ∧ (∀ a b, S a = S b → p a = p b) := by
  classical
  letI := convexStructure O L
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  haveI : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F h.terms h.omin hx) hc0 hc
  let γ := min (unsignedValue O t₀) (unsignedValue O t₀)⁻¹
  have ht : unsignedValue O t₀ ≠ 0 :=
    (map_ne_zero (G₀ := RV0 O) (M₀' := O.ValueGroup) (unsignedValue O)).mpr ht₀0
  have hγ0 : γ ≠ 0 := by
    rcases le_total (unsignedValue O t₀) (unsignedValue O t₀)⁻¹ with h | h
    · simpa only [γ, min_eq_left h] using ht
    · simpa only [γ, min_eq_right h] using inv_ne_zero ht
  have hγ1 : γ < 1 := by
    rcases lt_or_gt_of_ne ht₀1 with h | h
    · exact (min_le_left _ _).trans_lt h
    · exact (min_le_right _ _).trans_lt (inv_lt_one_of_one_lt₀ h)
  let select (T : Set O.ValueGroup) (r : O.ValueGroup) : Prop :=
    (¬BddAbove T ∧ r = 1) ∨
      ∃ s, IsLUB T s ∧ ((s ∈ T ∧ r = s) ∨ (s ∉ T ∧ r = s * γ))
  let p (a : K) := Classical.epsilon (select (S a))
  have huni {T : Set O.ValueGroup} {r t : O.ValueGroup}
      (hr : select T r) (ht : select T t) : r = t := by
    rcases hr with ⟨hr, rfl⟩ | ⟨s, hs, hr⟩
    · rcases ht with ⟨-, rfl⟩ | ⟨t, ht, -⟩
      · rfl
      · exact (hr ⟨t, ht.1⟩).elim
    · rcases ht with ⟨ht, -⟩ | ⟨s', hs', ht⟩
      · exact (ht ⟨s, hs.1⟩).elim
      · rw [← hs.unique hs'] at ht
        rcases hr with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;>
          rcases ht with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ <;> first | rfl | contradiction
  have hsel (a : K) (ha : a ∈ A) : select (S a) (p a) := by
    apply Classical.epsilon_spec
    by_cases hb : BddAbove (S a)
    · have hG : Def (convexLanguage L) {v : Option (Fin 1) → K |
          O.valuation (v (some 0)) ∈ S (v none)} :=
        (hSdef.toDef R repVF).preimage ![none, some 0]
      have hcut : Def (convexLanguage L) {w : Fin 1 → K | O.valuation (w 0) ∈ S a} :=
        def_subst (isDefTerm_const a) hG
      obtain ⟨s, hs⟩ := exists_isLUB_of_definable_radiusCut h (hne a ha) (hzero a ha)
        (hdown a ha) hb hcut
      by_cases hsS : s ∈ S a
      · exact ⟨s, Or.inr ⟨s, hs, Or.inl ⟨hsS, rfl⟩⟩⟩
      · exact ⟨s * γ, Or.inr ⟨s, hs, Or.inr ⟨hsS, rfl⟩⟩⟩
    · exact ⟨1, Or.inl ⟨hb, rfl⟩⟩
  have hp (a : K) (ha : a ∈ A) : p a ∈ S a := by
    rcases hsel a ha with ⟨hunb, hr⟩ | ⟨s, hs, hmax | ⟨-, hr⟩⟩
    · have hex : ∃ r ∈ S a, 1 < r := by
        by_contra! hn
        exact hunb ⟨1, hn⟩
      obtain ⟨r, hrS, hlt⟩ := hex
      rw [hr]
      exact hdown a ha one_ne_zero hlt.le hrS
    · rw [hmax.2]
      exact hmax.1
    · obtain ⟨t, htS⟩ := hne a ha
      have hs0 : 0 < s :=
        (zero_lt_iff.mpr (fun he => hzero a ha (he ▸ htS))).trans_le (hs.1 htS)
      obtain ⟨r, hrS, hsr⟩ := (lt_isLUB_iff hs).mp (mul_lt_of_lt_one_right hs0 hγ1)
      rw [hr]
      exact hdown a ha (mul_ne_zero hs0.ne' hγ0) hsr.le hrS
  refine ⟨p, ?_, hp, fun a b hab => congrArg (fun T => Classical.epsilon (select T)) hab⟩
  have hGood {n : ℕ} (a r : Fin n) :
      FD {w : Fin n → K | O.valuation (w r) ∈ S (w a)} :=
    hSdef.preimage ![a, r]
  have hLe {n : ℕ} (r s : Fin n) :
      FD {w : Fin n → K | O.valuation (w r) ≤ O.valuation (w s)} :=
    fixedDef_valuationLE_terms h.terms (Term.var r) (Term.var s)
  have hEq {n : ℕ} (r s : Fin n) :
      FD {w : Fin n → K | O.valuation (w r) = O.valuation (w s)} := by
    simpa only [le_antisymm_iff, Set.ofPred_and] using (hLe r s).inter (hLe s r)
  have hUpper {n : ℕ} (a s : Fin n) :
      FD {w : Fin n → K | O.valuation (w s) ∈ upperBounds (S (w a))} := by
    have hd := fixedDef_forall_last (fixedDef_imp (hGood a.castSucc (Fin.last n))
      (hLe (Fin.last n) s.castSucc))
    convert hd using 1
    ext w
    simp only [mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, mem_upperBounds]
    exact O.valuation_surjective.forall
  have hBdd {n : ℕ} (a : Fin n) : FD {w : Fin n → K | BddAbove (S (w a))} := by
    convert fixedDef_exists_last (hUpper a.castSucc (Fin.last n)) using 1
    ext w
    simp only [mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, BddAbove, Set.Nonempty]
    exact O.valuation_surjective.exists
  have hLUB {n : ℕ} (a s : Fin n) :
      FD {w : Fin n → K | IsLUB (S (w a)) (O.valuation (w s))} := by
    refine (hUpper a s).inter ?_
    change FD {w : Fin n → K | O.valuation (w s) ∈ lowerBounds (upperBounds (S (w a)))}
    have hd := fixedDef_forall_last (fixedDef_imp (hUpper a.castSucc (Fin.last n))
      (hLe s.castSucc (Fin.last n)))
    convert hd using 1
    ext w
    simp only [mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, mem_lowerBounds]
    exact O.valuation_surjective.forall
  have hscale : FD {w : Fin 3 → K | O.valuation (w 1) = O.valuation (w 2) * γ} :=
    (fixedDef_valuation_mul_small_unsignedValue (L := L) (hO := hO) (power := power)
      ht₀ ht₀0).preimage ![2, 1]
  have hone : FD {w : Fin 2 → K | O.valuation (w 1) = 1} := by
    let o : L.Term (Fin 2) := F.one.relabel Empty.elim
    have ho (w : Fin 2 → K) : o.realize w = 1 := by
      change (F.one.relabel Empty.elim).realize w = 1
      rw [Term.realize_relabel,
        show w ∘ (Empty.elim : Empty → Fin 2) = Empty.elim from Subsingleton.elim _ _, h.terms.one]
    simpa only [ho, Term.realize_var, map_one, le_antisymm_iff, Set.ofPred_and] using
      (fixedDef_valuationLE_terms (B := B) h.terms (Term.var 1) o).inter
        (fixedDef_valuationLE_terms (B := B) h.terms o (Term.var 1))
  have hbounded : FD {w : Fin 2 → K | ∃ s, IsLUB (S (w 0)) s ∧
      ((s ∈ S (w 0) ∧ O.valuation (w 1) = s) ∨
        (s ∉ S (w 0) ∧ O.valuation (w 1) = s * γ))} := by
    have hmax := (hGood (0 : Fin 3) 2).inter (hEq 1 2)
    have hbelow := (hGood (0 : Fin 3) 2).compl.inter hscale
    convert fixedDef_exists_last ((hLUB 0 2).inter (hmax.union hbelow)) using 1
    ext w
    change (∃ s, IsLUB (S (w 0)) s ∧ ((s ∈ S (w 0) ∧ O.valuation (w 1) = s) ∨
      (s ∉ S (w 0) ∧ O.valuation (w 1) = s * γ))) ↔
      ∃ z : K, IsLUB (S (w 0)) (O.valuation z) ∧
        ((O.valuation z ∈ S (w 0) ∧ O.valuation (w 1) = O.valuation z) ∨
          (O.valuation z ∉ S (w 0) ∧ O.valuation (w 1) = O.valuation z * γ))
    exact O.valuation_surjective.exists
  have hselect : FD {w : Fin 2 → K | select (S (w 0)) (O.valuation (w 1))} :=
    ((hBdd 0).compl.inter hone).union hbounded
  have hA₂ : FD {w : Fin 2 → K | w 0 ∈ A} := hAdef.preimage (fun _ => 0)
  convert hA₂.inter hselect using 1
  ext w
  change (_ ∧ O.valuation (w 1) = p (w 0)) ↔ _ ∧ select (S (w 0)) (O.valuation (w 1))
  exact and_congr_right fun ha => ⟨fun he => he.symm ▸ hsel _ ha, fun hs => huni hs (hsel _ ha)⟩

/-- **Lemma 2.41.** Under the local derivative-value hypothesis, a continuous injection
with graph definable over `B` has the disc-to-disc property on every disc of an
𝔬-partition whose radius graph is definable over `B`. -/
theorem exists_fixedDef_isOPartition₁_discToDisc_of_derivative (h : Section2Inputs K L O hO power F)
    {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L
      RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    {t₀ : RV0 O} (ht₀ : t₀ ∈ B .rv) (ht₀0 : t₀ ≠ 0) (ht₀1 : unsignedValue O t₀ ≠ 1)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : FD {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1})
    (hcont : ContinuousOn f A) (hinj : InjOn f A)
    (hloc : ∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : O.ValueGroup,
      ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∃ p : K → O.ValueGroup, IsOPartition₁ O A p ∧
      FD {w : Fin 2 → K | w 0 ∈ A ∧ O.valuation (w 1) = p (w 0)} ∧
      ∀ a ∈ A, openDisc O a (p a) ⊆ A ∧
        DiscToDiscOn O (openDisc O a (p a)) (f '' openDisc O a (p a)) f
          (Function.invFunOn f (openDisc O a (p a))) := by
  letI := convexStructure O L
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F h.terms h.omin hx) hc0 hc
  have hP {J J' : Set K} (hJ : GoodQuotientDisc O f J) (hsub : J' ⊆ J) :
      GoodQuotientDisc O f J' := by
    obtain ⟨hivt, α, hα, hQ⟩ := hJ
    exact ⟨hivt.mono hsub, α, hα, fun x hx y hy => hQ x (hsub hx) y (hsub hy)⟩
  let S := goodRadii₁ (O := O) A (GoodQuotientDisc O f)
  have hdom : FD {w : Fin 1 → K | w 0 ∈ A} := by
    convert fixedDef_exists_last hf using 1
    ext w
    change w 0 ∈ A ↔ ∃ y, w 0 ∈ A ∧ f (w 0) = y
    exact ⟨fun hw => ⟨_, hw, rfl⟩, fun ⟨_, hw, _⟩ => hw⟩
  have hgood : ∀ a ∈ A, (S a).Nonempty :=
    goodQuotientDisc_radii_nonempty h hA (def_graph_sum_of_fin (hf.toDef R repVF)) hcont hinj hloc
  have hdown (a : K) (_ : a ∈ A) {r s : O.ValueGroup}
      (hr : r ≠ 0) (hrs : r ≤ s) (hs : s ∈ S a) : r ∈ S a := by
    have hsub := openDisc_mono' a hrs
    exact ⟨hr, hsub.trans hs.2.1, hP hs.2.2 hsub⟩
  obtain ⟨p, hpdef, hp, heq⟩ := exists_fixedDef_radius_of_cut h R repVF ht₀ ht₀0 ht₀1
    hdom (fixedDef_goodQuotientDisc h hf) hgood (fun _ _ hzero => hzero.1 rfl) hdown
  refine ⟨p, ⟨fun a ha => (hp a ha).1, fun a ha b _ hab => ?_⟩, hpdef, fun a ha => ?_⟩
  · exact heq b a (goodRadii₁_eq (fun _ _ _ _ => hP) (hp a ha) hab)
  obtain ⟨hr, hsub, hivt, α, hα, hQ⟩ := hp a ha
  have hconv : (openDisc O a (p a)).OrdConnected :=
    valuativeDisc_ordConnected O hO a (Iio (p a)) (fun _ _ hxy hy => hxy.trans_lt hy)
  have hmono := strictMonoOn_or_strictAntiOn_of_injOn hconv (hinj.mono hsub) hivt
  exact ⟨hsub, discToDiscOn_of_quotients hO hα hQ hmono hivt hr Subset.rfl⟩

end IntegrationTCVF.Section2
