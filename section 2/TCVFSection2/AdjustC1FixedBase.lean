module

public import TCVFSection2.AdjustC1Derived
public import TCVFSection2.DiscToDiscFixedBase

/-!
# Lemma 2.42 over a fixed base

The adjustment replaces the function on disjoint open discs around the finitely many
exceptional points of the function. Each affine replacement has slope the right-hand limit
of the derivative at its center.
-/

public section

noncomputable section

set_option linter.style.haveILetI false

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
  GeneralizedEuler.Section5 Set Filter Topology SignType

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u, u}} [L.Structure K]
  {E : Type u} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}
  {B : ∀ s, Set (CanonicalSort O s)}

local notation "FD" => FixedDef (L := L) (hO := hO) (power := power) B

private theorem adjustFixed_and {n : ℕ} {P Q : (Fin n → K) → Prop}
    (hP : FD {w | P w}) (hQ : FD {w | Q w}) : FD {w | P w ∧ Q w} :=
  hP.inter hQ

set_option linter.style.haveILetI false in
/-- An ordered-field formula gives a definition over any two-sorted base. -/
private theorem adjustFixed_formula (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} (φ : L.Formula (Fin n)) {P : (Fin n → K) → Prop}
    (hφ : ∀ w, P w ↔ φ.Realize w) : FD {w | P w} := by
  apply FixedDef.of_def_empty F.minusOne hF.realize_minusOne
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  exact Set.empty_definable_iff.mpr ⟨(LHom.sumInl : L →ᴸ convexLanguage L).onFormula φ,
    Set.ext fun w => by
      simpa only [mem_ofPred_eq, LHom.realize_onFormula] using hφ w⟩

/-- Equality of two ordered field terms is definable over every base. -/
private theorem adjustFixed_equal_terms (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} (s t : L.Term (Fin n)) : FD {w | s.realize w = t.realize w} :=
  adjustFixed_formula hF (s.equal t) (fun w => by rw [Formula.realize_equal])

/-- A strict order comparison of coordinates is definable over every base. -/
private theorem adjustFixed_lt (hF : InterpretsOrderedFieldTerms (A := K) F) {n : ℕ}
    (i j : Fin n) : FD {w | w i < w j} := by
  apply adjustFixed_formula hF (∼(Relations.formula₂ F.le (.var j) (.var i)))
  intro w
  simp [hF.le]

private theorem adjustFixed_zero (hF : InterpretsOrderedFieldTerms (A := K) F) {n : ℕ}
    (i : Fin n) : FD {w | w i = 0} := by
  convert adjustFixed_equal_terms (B := B) hF (.var i) (F.zero.relabel Empty.elim) using 1
  ext w
  simp only [mem_ofPred_eq, Term.realize_var, Term.realize_relabel]
  rw [show w ∘ (Empty.elim : Empty → Fin n) = Empty.elim from Subsingleton.elim _ _, hF.zero]

/-- The secant quotient in the order derivative condition is a field term. -/
private theorem adjustFixed_secant (hF : InterpretsOrderedFieldTerms (A := K) F) :
    FD {w : Fin 7 → K | |(w 6 - w 2) / (w 5 - w 0) - w 1| < w 3} := by
  let q : L.Term (Fin 7) := F.mul.subst ![F.sub.relabel ![6, 2],
    F.inv.subst (fun _ => F.sub.relabel ![5, 0])]
  apply adjustFixed_formula hF (∼(Relations.formula₂ F.le (.var 3)
    (F.sub.subst ![q, .var 1])) ⊓ ∼(Relations.formula₂ F.le (.var 3) (F.sub.subst ![.var 1, q])))
  intro w
  simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_rel₂, Term.realize_var,
    Term.realize_subst, Term.realize_relabel, hF.le, Matrix.cons_val_zero, Matrix.cons_val_one,
    hF.sub, hF.mul, hF.inv, Function.comp_apply, not_le, q, div_eq_mul_inv]
  exact abs_sub_lt_iff

private theorem adjustFixed_domain {A : Set K} {f : K → K}
    (hf : FD {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1}) :
    FD {w : Fin 1 → K | w 0 ∈ A} := by
  convert fixedDef_exists_last hf using 1
  ext w
  simp only [mem_ofPred_eq, Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl,
    Fin.snoc_last, exists_and_left]
  exact ⟨fun h => ⟨h, _, rfl⟩, And.left⟩

variable [TopologicalSpace K] [OrderTopology K]

/-- At a point of an open set, the order derivative condition uses only secants in that set. -/
private theorem orderDerivativeAt_iff_on_open {A : Set K} (hA : IsOpen A)
    {f : K → K} {a d : K} (ha : a ∈ A) :
    HasOrderDerivativeAt f a d ↔ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, x ≠ a → |x - a| < δ →
      |(f x - f a) / (x - a) - d| < ε := by
  rw [hasOrderDerivativeAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hlim⟩ := h ε hε
    refine ⟨δ, hδ, fun x _ hxa hxδ => ?_⟩
    simpa only [add_sub_cancel] using hlim (x-a) (sub_ne_zero.mpr hxa) hxδ
  · intro h ε hε
    obtain ⟨η, hη, hsub⟩ := (nhds_basis_Ioo_pos a).mem_iff.mp (hA.mem_nhds ha)
    obtain ⟨δ, hδ, hlim⟩ := h ε hε
    refine ⟨min η δ, lt_min hη hδ, fun t ht htδ => ?_⟩
    have hsmall := htδ.trans_le (min_le_left η δ)
    have hxA : a + t ∈ A := by
      apply hsub
      obtain ⟨hl, hr⟩ := abs_lt.mp hsmall
      exact ⟨by linarith, by linarith⟩
    simpa only [add_sub_cancel_left] using
      (hlim (a+t) hxA (by simpa using ht) (by simpa using htδ.trans_le (min_le_right η δ)))

/-- The order derivative relation of a function on an open set is definable over the base
of its graph. -/
private theorem fixedDef_orderDerivative (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : FD {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1}) :
    FD {w : Fin 2 → K | w 0 ∈ A ∧ HasOrderDerivativeAt f (w 0) (w 1)} := by
  have hg {n : ℕ} (i j : Fin n) :
      FD {w : Fin n → K | w i ∈ A ∧ f (w i) = w j} := by
    simpa [Function.comp_def] using hf.preimage (![i, j] : Fin 2 → Fin n)
  have htest : FD {w : Fin 7 → K |
      (w 5 ∈ A ∧ f (w 5) = w 6) → w 5 ≠ w 0 → |w 5 - w 0| < w 4 →
      |(w 6 - w 2) / (w 5 - w 0) - w 1| < w 3} := by
    have hne : FD {w : Fin 7 → K | w 5 ≠ w 0} := by
      convert (adjustFixed_equal_terms (B := B) hF (.var (5 : Fin 7)) (.var 0)).compl using 1
      ext w
      simp only [mem_ofPred_eq, mem_compl_iff, Term.realize_var]
    exact fixedDef_imp (hg 5 6) (fixedDef_imp hne
      (fixedDef_imp (fixedDef_abs_sub_lt hF 5 0 4) (adjustFixed_secant hF)))
  have hall : FD {w : Fin 5 → K | ∀ x y, (x ∈ A ∧ f x = y) → x ≠ w 0 →
      |x - w 0| < w 4 → |(y - w 2) / (x - w 0) - w 1| < w 3} :=
    fixedDef_forall_last (fixedDef_forall_last htest)
  have hsome : FD {w : Fin 4 → K | ∃ δ > 0, ∀ x y, (x ∈ A ∧ f x = y) → x ≠ w 0 →
      |x - w 0| < δ → |(y - w 2) / (x - w 0) - w 1| < w 3} :=
    fixedDef_exists_last (adjustFixed_and (fixedDef_positive hF 4) hall)
  have hlimit : FD {w : Fin 3 → K | ∀ ε > 0, ∃ δ > 0, ∀ x y,
      (x ∈ A ∧ f x = y) → x ≠ w 0 → |x - w 0| < δ →
      |(y - w 2) / (x - w 0) - w 1| < ε} :=
    fixedDef_forall_last (fixedDef_imp (fixedDef_positive hF 3) hsome)
  convert fixedDef_exists_last (adjustFixed_and (hg 0 2) hlimit) using 1
  ext w
  change (w 0 ∈ A ∧ HasOrderDerivativeAt f (w 0) (w 1)) ↔
    ∃ y, (w 0 ∈ A ∧ f (w 0) = y) ∧ ∀ ε > 0, ∃ δ > 0, ∀ x z,
      (x ∈ A ∧ f x = z) → x ≠ w 0 → |x - w 0| < δ →
      |(z - y) / (x - w 0) - w 1| < ε
  constructor
  · rintro ⟨hx, hd⟩
    refine ⟨f (w 0), ⟨hx, rfl⟩, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hlim⟩ := (orderDerivativeAt_iff_on_open hA hx).mp hd ε hε
    exact ⟨δ, hδ, fun x z ⟨hx, hz⟩ hne hnear => hz ▸ hlim x hx hne hnear⟩
  · rintro ⟨y, ⟨hx, hy⟩, h⟩
    refine ⟨hx, (orderDerivativeAt_iff_on_open hA hx).mpr fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hlim⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx' hne hnear => hy ▸ hlim x (f x) ⟨hx', rfl⟩ hne hnear⟩

/-- Extending a definable derivative by zero at the points without a derivative gives a
graph definable over the same base. -/
private theorem fixedDef_derivFun (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : FD {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1}) :
    FD {w : Fin 2 → K | w 0 ∈ A ∧ derivFun f (w 0) = w 1} := by
  have hd := fixedDef_orderDerivative hF hA hf
  have hex : FD {w : Fin 1 → K | w 0 ∈ A ∧ ∃ d, HasOrderDerivativeAt f (w 0) d} := by
    convert fixedDef_exists_last hd using 1
    ext w
    simp only [mem_ofPred_eq, Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl,
      Fin.snoc_last, exists_and_left]
  have hA' := (adjustFixed_domain hf).preimage (fun _ => 0 : Fin 1 → Fin 2)
  have hno := (hex.preimage (fun _ => 0 : Fin 1 → Fin 2)).compl
  convert hd.union (hA'.inter (hno.inter (adjustFixed_zero hF 1))) using 1
  ext w
  change (w 0 ∈ A ∧ derivFun f (w 0) = w 1) ↔ (w 0 ∈ A ∧ HasOrderDerivativeAt f (w 0) (w 1)) ∨
    (w 0 ∈ A ∧ ¬ (w 0 ∈ A ∧ ∃ d, HasOrderDerivativeAt f (w 0) d) ∧ w 1 = 0)
  by_cases hx : w 0 ∈ A
  · simp only [hx, true_and]
    by_cases hd : ∃ d, HasOrderDerivativeAt f (w 0) d
    · simp only [hd, not_true_eq_false, false_and, or_false]
      exact ⟨fun he => he ▸ derivFun_spec hd, derivFun_eq⟩
    · rw [derivFun_eq_zero hd]
      simp only [hd, not_false_eq_true, true_and]
      exact ⟨fun h => Or.inr h.symm, fun h => h.elim (fun h => False.elim (hd ⟨_, h⟩)) Eq.symm⟩
  · simp [hx]

/-- At a point of an open set, convergence within a set can be tested locally on its
intersection with the open set. -/
private theorem adjust_tendsto_iff_on_open {A : Set K} (hA : IsOpen A) {s : Set K}
    {g : K → K} {a d : K} (ha : a ∈ A) :
    Tendsto g (𝓝[s] a) (𝓝 d) ↔ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, x ∈ s → |x - a| < δ →
      |g x - d| < ε := by
  constructor
  · intro h ε hε
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (h (Ioo_mem_nhds (sub_lt_self d hε) (lt_add_of_pos_right d hε)))
    obtain ⟨δ, hδ, hI⟩ := (nhds_basis_Ioo_pos a).mem_iff.mp hU
    refine ⟨δ, hδ, fun x _ hxs hxa => ?_⟩
    obtain ⟨hl, hr⟩ := abs_lt.mp hxa
    have hgx : g x ∈ Ioo (d - ε) (d + ε) :=
      hsub ⟨hI ⟨by linarith, by linarith⟩, hxs⟩
    exact abs_lt.mpr ⟨by linarith [hgx.1], by linarith [hgx.2]⟩
  · rw [(nhds_basis_Ioo_pos d).tendsto_right_iff]
    intro h ε hε
    obtain ⟨δ, hδ, hlim⟩ := h ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.mem_nhds ha), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (sub_lt_self a hδ) (lt_add_of_pos_right a hδ))] with x hxA hxs hxa
    obtain ⟨hl, hr⟩ := abs_lt.mp (hlim x hxA hxs (abs_lt.mpr ⟨by linarith [hxa.1], by linarith [hxa.2]⟩))
    exact ⟨by linarith, by linarith⟩

/-- Both the right limit and the two-sided limit use first-order conditions on the graph. -/
private theorem adjustFixed_limit (hF : InterpretsOrderedFieldTerms (A := K) F) (right : Bool)
    {A : Set K} (hA : IsOpen A) {g : K → K}
    (hg : FD {w : Fin 2 → K | w 0 ∈ A ∧ g (w 0) = w 1}) :
    FD {w : Fin 2 → K | w 0 ∈ A ∧ Tendsto g (𝓝[if right then Ioi (w 0) else univ] (w 0)) (𝓝 (w 1))} := by
  have hdir : FD {w : Fin 6 → K | w 4 ∈ if right then Ioi (w 0) else univ} := by
    cases right
    · simpa using (FixedDef.univ (L := L) (hO := hO) (power := power) (B := B) (n := 6))
    · exact adjustFixed_lt hF 0 4
  have hg' : FD {w : Fin 6 → K | w 4 ∈ A ∧ g (w 4) = w 5} := by
    simpa [Function.comp_def] using hg.preimage (![4, 5] : Fin 2 → Fin 6)
  have hall : FD {w : Fin 4 → K | ∀ x y, (x ∈ A ∧ g x = y) →
      x ∈ (if right then Ioi (w 0) else univ) → |x - w 0| < w 3 → |y - w 1| < w 2} :=
    fixedDef_forall_last (fixedDef_forall_last (fixedDef_imp hg'
      (fixedDef_imp hdir (fixedDef_imp (fixedDef_abs_sub_lt hF 4 0 3) (fixedDef_abs_sub_lt hF 5 1 2)))))
  have hsome : FD {w : Fin 3 → K | ∃ δ > 0, ∀ x y, (x ∈ A ∧ g x = y) →
      x ∈ (if right then Ioi (w 0) else univ) → |x - w 0| < δ → |y - w 1| < w 2} :=
    fixedDef_exists_last (adjustFixed_and (fixedDef_positive hF 3) hall)
  have hlim : FD {w : Fin 2 → K | ∀ ε > 0, ∃ δ > 0, ∀ x y, (x ∈ A ∧ g x = y) →
      x ∈ (if right then Ioi (w 0) else univ) → |x - w 0| < δ → |y - w 1| < ε} :=
    fixedDef_forall_last (fixedDef_imp (fixedDef_positive hF 2) hsome)
  convert adjustFixed_and ((adjustFixed_domain hg).preimage (fun _ => 0 : Fin 1 → Fin 2)) hlim using 1
  ext w
  change (w 0 ∈ A ∧ Tendsto g (𝓝[if right then Ioi (w 0) else univ] (w 0)) (𝓝 (w 1))) ↔
    (w 0 ∈ A ∧ _)
  refine and_congr_right fun ha => (adjust_tendsto_iff_on_open hA ha).trans ?_
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hclose⟩ := h ε hε
    exact ⟨δ, hδ, fun x y ⟨hx, hy⟩ hxs hxa => hy ▸ hclose x hx hxs hxa⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hclose⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx hxs hxa => hclose x (g x) ⟨hx, rfl⟩ hxs hxa⟩

/-- The graph of the right limit on an open domain is definable over the base of the
original graph. -/
private theorem fixedDef_rightLimit (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set K} (hA : IsOpen A) {g : K → K}
    (hg : FD {w : Fin 2 → K | w 0 ∈ A ∧ g (w 0) = w 1}) :
    FD {w : Fin 2 → K | w 0 ∈ A ∧ Tendsto g (𝓝[>] (w 0)) (𝓝 (w 1))} :=
  adjustFixed_limit hF true hA hg

/-- The exceptional set in Lemma 2.42 is definable over the base of the original graph. It
consists of the points without a derivative or where the derivative extended by zero is
discontinuous. -/
private theorem fixedDef_nonC1 (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : FD {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1}) :
    FD {w : Fin 1 → K | w 0 ∈ A ∧
      ¬ ((∃ d, HasOrderDerivativeAt f (w 0) d) ∧ ContinuousAt (derivFun f) (w 0))} := by
  have hex := fixedDef_exists_last (fixedDef_orderDerivative hF hA hf)
  have hg := fixedDef_derivFun hF hA hf
  have hlimit : FD {w : Fin 2 → K | w 0 ∈ A ∧ Tendsto (derivFun f) (𝓝 (w 0)) (𝓝 (w 1))} := by
    simpa only [Bool.false_eq_true, ite_false, nhdsWithin_univ] using adjustFixed_limit hF false hA hg
  have hc := fixedDef_exists_last (adjustFixed_and hg hlimit)
  convert (adjustFixed_domain hf).inter (hex.inter hc).compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Fin.snoc_apply_zero,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  by_cases h : w 0 ∈ A
  · simp [h, ContinuousAt]
  · simp [h]

omit [TopologicalSpace K] [OrderTopology K] in
/-- Each element of a finite set of field points definable over a base is itself definable
over that base, by the ordering of the set. -/
private theorem fixedDef_finite_singleton (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : Set K} (hfin : S.Finite) (hS : FD {w : Fin 1 → K | w 0 ∈ S})
    {a : K} (ha : a ∈ S) : FD {w : Fin 1 → K | w 0 = a} := by
  classical
  have aux (s : Finset K) : (FD {w : Fin 1 → K | w 0 ∈ s}) →
      ∀ a ∈ s, FD {w : Fin 1 → K | w 0 = a} := by
    refine Finset.strongInductionOn s ?_
    intro s ih hs a ha
    let m := s.min' ⟨a, ha⟩
    have hm : m ∈ s := s.min'_mem _
    have hS₂ : FD {w : Fin 2 → K | w 1 ∈ s} :=
      hs.preimage (fun _ => 1 : Fin 1 → Fin 2)
    have hMin := hs.inter (fixedDef_exists_last (adjustFixed_and hS₂ (adjustFixed_lt hF 1 0))).compl
    have hM : FD {w : Fin 1 → K | w 0 = m} := by
      convert hMin using 1
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Fin.snoc_apply_zero,
        show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
      refine ⟨fun he => ⟨he ▸ hm, ?_⟩, fun ⟨hw, hn⟩ => ?_⟩
      · rintro ⟨z, hz, hzlt⟩
        rw [he] at hzlt
        exact (not_lt_of_ge (s.min'_le z hz)) hzlt
      · exact le_antisymm (le_of_not_gt fun h => hn ⟨m, hm, h⟩) (s.min'_le _ hw)
    by_cases he : a = m
    · simpa only [he] using hM
    · have hErase : FD {w : Fin 1 → K | w 0 ∈ s.erase m} := by
        convert hs.inter hM.compl using 1
        ext w
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Finset.mem_erase, and_comm]
      exact ih _ (Finset.erase_ssubset hm) hErase a (Finset.mem_erase.mpr ⟨he, ha⟩)
  have ht : FD {w : Fin 1 → K | w 0 ∈ hfin.toFinset} := by
    simpa only [hfin.mem_toFinset] using hS
  exact aux hfin.toFinset ht a (hfin.mem_toFinset.mpr ha)

omit [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- The image of a bounded interval under a function definable in the language of `T`. -/
private theorem def_image_openInterval (hF : InterpretsOrderedFieldTerms (A := K) F)
    {g : K → K} (hg : (Set.univ : Set K).DefinableFun L (fun v : Unit → K => g (v ())))
    (a b : K) : (Set.univ : Set K).Definable₁ L (g '' Ioo a b) := by
  have hgraph : Def L {w : Fin 1 ⊕ Unit → K | g (w (Sum.inr ())) = w (Sum.inl 0)} := by
    have h := Set.Definable.preimage_comp
      (fun o : Option Unit => o.elim (Sum.inl 0 : Fin 1 ⊕ Unit) (fun _ => Sum.inr ())) hg
    convert h using 1
    ext w
    rfl
  have ha : Def L {w : Fin 1 ⊕ Unit → K | a < w (Sum.inr ())} :=
    def_rel₂ (R := (· < ·)) (def_lt_of_terms F hF) (isDefTerm_const a) (isDefTerm_coord _)
  have hb : Def L {w : Fin 1 ⊕ Unit → K | w (Sum.inr ()) < b} :=
    def_rel₂ (R := (· < ·)) (def_lt_of_terms F hF) (isDefTerm_coord _) (isDefTerm_const b)
  unfold Set.Definable₁
  convert ((ha.inter hb).inter hgraph).exists_of_finite (β := Unit) using 1
  ext w
  simp only [mem_image, mem_Ioo, mem_ofPred_eq, mem_inter_iff, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨y, hy, hgy⟩
    exact ⟨fun _ => y, hy, hgy⟩
  · rintro ⟨y, hy, hgy⟩
    exact ⟨y (), hy, hgy⟩

/-- A definable function that is bounded on a right neighbourhood has a right-hand limit.
On a smaller interval it is monotone and agrees with a pure definable branch. -/
private theorem tendsto_right_of_definable_bounded (h : Section2Inputs K L O hO power F)
    {A : Set K} {g : K → K}
    (hg : letI := convexStructure O L; Def (convexLanguage L)
      {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ g (w (Sum.inl 0)) = w (Sum.inr 0)})
    {a b M : K} (hab : a < b) (hsub : Ioo a b ⊆ A) (hb : ∀ x ∈ Ioo a b, |g x| ≤ M) :
    ∃ d, Tendsto g (𝓝[>] a) (𝓝 d) := by
  obtain ⟨m, D, hcov, hD⟩ := h.mono A g (graph_relation h hg)
  have hconv (i : Fin m) : (D i).OrdConnected := by
    obtain ⟨-, lo, hi, -, -, hD'⟩ := (hD i).2.1
    rw [hD']
    exact valuativeInterval_ordConnected lo hi
  obtain ⟨i, ε, hε, hDi⟩ := exists_Ioo_right_subset_of_cover hconv hab
    (fun x hx => mem_iUnion.mpr (hcov x (hsub hx)).exists)
  let δ := min ε (b - a)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hab)
  have hJ : Ioo a (a + δ) ⊆ Ioo a b :=
    Ioo_subset_Ioo_right (by linarith [min_le_right ε (b - a)])
  have hJD : Ioo a (a + δ) ⊆ D i :=
    (Ioo_subset_Ioo_right (by linarith [min_le_left ε (b - a)])).trans hDi
  obtain ⟨p, hp, hpg⟩ := (hD i).2.2.1
  have hImg : p '' Ioo a (a + δ) = g '' Ioo a (a + δ) :=
    image_congr (fun x hx => hpg (hJD hx))
  have himgDef : (Set.univ : Set K).Definable₁ L (g '' Ioo a (a + δ)) :=
    hImg ▸ def_image_openInterval h.terms hp a (a + δ)
  have hNE : (g '' Ioo a (a + δ)).Nonempty :=
    (nonempty_Ioo.mpr (lt_add_of_pos_right _ hδ)).image g
  have hBelow : BddBelow (g '' Ioo a (a + δ)) :=
    ⟨-M, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hb x (hJ hx))).1⟩
  have hAbove : BddAbove (g '' Ioo a (a + δ)) :=
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hb x (hJ hx))).2⟩
  obtain ⟨s, hs⟩ := exists_isLUB_of_isOMinimal h.omin himgDef hNE hAbove
  obtain ⟨r, hr⟩ := exists_isGLB_of_isOMinimal h.omin himgDef hNE hBelow
  exact tendsto_right_of_monotonePiece (hD i).2.2.2 hδ hJD hs hr

/-- The fiber of a signed value is closed in the order topology. -/
private theorem isClosed_signedValuation_fiber (hO : IsOrderConvex O)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) (d : K) :
    IsClosed {x : K | signedValuation O hO x = signedValuation O hO d} := by
  by_cases hd : d = 0
  · have h : {x : K | signedValuation O hO x = signedValuation O hO d} = {0} := by
      ext x
      simp [hd]
    rw [h]
    exact isClosed_singleton
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    obtain ⟨s, hs0, hs⟩ := exists_valuation_lt hc0 hc ((map_ne_zero O.valuation).mpr hd)
    refine mem_of_superset
      (Ioo_mem_nhds (neg_lt_zero.mpr (abs_pos.mpr hs0)) (abs_pos.mpr hs0)) ?_
    intro y hy hEq
    have hle := valuation_le_of_abs_le_abs O hO (abs_lt.mpr hy).le
    have hv := (signedValuation_eq_iff O hO y d).mp hEq
    exact lt_irrefl _ (hv.2 ▸ hle.trans_lt hs)
  have hsign : ∀ᶠ y in 𝓝 x, sign y = sign x := by
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · filter_upwards [gt_mem_nhds hn] with y hy
      rw [sign_eq_neg_one_iff.mpr hy, sign_eq_neg_one_iff.mpr hn]
    · filter_upwards [lt_mem_nhds hp] with y hy
      rw [sign_eq_one_iff.mpr hy, sign_eq_one_iff.mpr hp]
  filter_upwards [hsign, eventually_valuation_eq hO hc0 hc hx0] with y hsy hvy
  exact fun hy => hx (((signedValuation_eq_iff O hO y x).mpr ⟨hsy, hvy⟩).symm.trans hy)

/-- A strictly monotone or antitone function with quotients of value `α` on an open disc has the same
signed derivative value wherever its derivative exists there. -/
private theorem derivative_sign_value_on_openDisc (hO : IsOrderConvex O)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) {a : K} {ρ α : O.ValueGroup}
    (hρ : ρ ≠ 0) (hα : α ≠ 0) {f : K → K}
    (hQ : ∀ x ∈ openDisc O a ρ, ∀ y ∈ openDisc O a ρ,
      O.valuation (f y - f x) = O.valuation (y - x) * α)
    (hmono : StrictMonoOn f (openDisc O a ρ) ∨ StrictAntiOn f (openDisc O a ρ)) :
    ∃ s : SignType, ∀ x ∈ openDisc O a ρ, ∀ e, HasOrderDerivativeAt f x e →
      sign e = s ∧ O.valuation e = α := by
  have hopen := isOpen_openDisc hO hc0 hc a hρ
  have hval (x : K) (hx : x ∈ openDisc O a ρ) (e : K) (he : HasOrderDerivativeAt f x e) :
      O.valuation e = α := by
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hx)
    let ε := min (x - l) (u - x)
    have hε : 0 < ε := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
    have hεsub : Ioo (x - ε) (x + ε) ⊆ openDisc O a ρ := by
      intro y hy
      apply hsub
      exact ⟨by linarith [hy.1, min_le_left (x - l) (u - x)],
        by linarith [hy.2, min_le_right (x - l) (u - x)]⟩
    exact valuation_deriv_eq_of_quotients hO hc0 hc hε hα
      (fun y hy z hz => hQ y (hεsub hy) z (hεsub hz)) he
  have hright (x : K) (hx : x ∈ openDisc O a ρ) :
      ∀ᶠ t in 𝓝[>] (0 : K), 0 < t ∧ x + t ∈ openDisc O a ρ := by
    have hT : Tendsto (fun t : K => x + t) (𝓝[>] 0) (𝓝 x) := by
      have ht : Tendsto (fun t : K => x + t) (𝓝 0) (𝓝 (x + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      simpa using ht.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : K)),
      hT.eventually (hopen.mem_nhds hx)] with t ht hxt
    exact ⟨ht, hxt⟩
  have hT (x e : K) (he : HasOrderDerivativeAt f x e) :
      Tendsto (fun t => (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 e) :=
    (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr he).mono_left
      (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
  have hne (x : K) (hx : x ∈ openDisc O a ρ) (e : K) (he : HasOrderDerivativeAt f x e) :
      e ≠ 0 := by
    intro h
    exact hα (by simpa [h] using (hval x hx e he).symm)
  rcases hmono with hinc | hdec
  · refine ⟨1, fun x hx e he => ⟨?_, hval x hx e he⟩⟩
    apply sign_eq_one_iff.mpr
    refine lt_of_le_of_ne (ge_of_tendsto (hT x e he) ?_) (hne x hx e he).symm
    filter_upwards [hright x hx] with t ht
    exact (div_pos (sub_pos.mpr (hinc hx ht.2 (lt_add_of_pos_right x ht.1))) ht.1).le
  · refine ⟨-1, fun x hx e he => ⟨?_, hval x hx e he⟩⟩
    apply sign_eq_neg_one_iff.mpr
    refine lt_of_le_of_ne (le_of_tendsto (hT x e he) ?_) (hne x hx e he)
    filter_upwards [hright x hx] with t ht
    exact (div_neg_of_neg_of_pos (sub_neg.mpr (hdec hx ht.2 (lt_add_of_pos_right x ht.1))) ht.1).le

/-- The right limit of the derivative on an adjustment disc has its common signed value.
The existence of the derivative off the center ensures that the right-hand germ of
`derivFun f` takes values in this fiber. -/
private theorem exists_rightDerivativeLimit_of_disc (h : Section2Inputs K L O hO power F)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) {A : Set K} {f : K → K}
    (hg : letI := convexStructure O L; Def (convexLanguage L)
      {w : Fin 1 ⊕ Fin 1 → K |
        w (Sum.inl 0) ∈ A ∧ derivFun f (w (Sum.inl 0)) = w (Sum.inr 0)})
    {a : K} {ρ α : O.ValueGroup} (hρ : ρ ≠ 0) (hα : α ≠ 0) (hsub : openDisc O a ρ ⊆ A)
    (hQ : ∀ x ∈ openDisc O a ρ, ∀ y ∈ openDisc O a ρ,
      O.valuation (f y - f x) = O.valuation (y - x) * α)
    (hmono : StrictMonoOn f (openDisc O a ρ) ∨ StrictAntiOn f (openDisc O a ρ))
    (hex : ∀ x ∈ openDisc O a ρ, x ≠ a → ∃ e, HasOrderDerivativeAt f x e) :
    ∃ d, Tendsto (derivFun f) (𝓝[>] a) (𝓝 d) ∧ O.valuation d = α ∧
      ∀ x ∈ openDisc O a ρ, ∀ e, HasOrderDerivativeAt f x e →
        signedValuation O hO d = signedValuation O hO e := by
  obtain ⟨s, hs⟩ := derivative_sign_value_on_openDisc hO hc0 hc hρ hα hQ hmono
  have hnhds := (isOpen_openDisc hO hc0 hc a hρ).mem_nhds (mem_openDisc_center O hρ a)
  obtain ⟨l, b, ⟨hl, hb⟩, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  have hJ : Ioo a b ⊆ openDisc O a ρ := fun _ hx => hI ⟨hl.trans hx.1, hx.2⟩
  have hder (x : K) (hx : x ∈ Ioo a b) : HasOrderDerivativeAt f x (derivFun f x) :=
    derivFun_spec (hex x (hJ hx) hx.1.ne')
  obtain ⟨q, hq⟩ := O.valuation_surjective α
  have hq' : α < O.valuation (q / c) := by
    rw [map_div₀, hq, lt_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hc0))]
    simpa using mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hα)
  obtain ⟨d, hd⟩ := tendsto_right_of_definable_bounded h hg hb (hJ.trans hsub)
    (fun x hx => (abs_lt_abs_of_valuation_lt hO ((hs x (hJ hx) _ (hder x hx)).2 ▸ hq')).le)
  obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.mpr hb
  have hDx := hs x₀ (hJ hx₀) _ (hder x₀ hx₀)
  have hlim : signedValuation O hO d = signedValuation O hO (derivFun f x₀) := by
    apply (isClosed_signedValuation_fiber hO hc0 hc (derivFun f x₀)).mem_of_tendsto hd
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    have hDx' := hs x (hJ hx) _ (hder x hx)
    exact (signedValuation_eq_iff O hO _ _).mpr ⟨hDx'.1.trans hDx.1.symm, hDx'.2.trans hDx.2.symm⟩
  refine ⟨d, hd, ((signedValuation_eq_iff O hO _ _).mp hlim).2.trans hDx.2, ?_⟩
  intro x hx e he
  have hE := hs x hx e he
  exact hlim.trans ((signedValuation_eq_iff O hO _ _).mpr
    ⟨hDx.1.trans hE.1.symm, hDx.2.trans hE.2.symm⟩)

/-- **Lemma 2.42.** A continuous definable injection whose derivative has locally constant
unsigned value away from each center agrees off finitely many pairwise disjoint open discs
with a `C¹` bijection onto its image. The center set, each disc and the graph of the
bijection are definable over the base of the original graph. The derivative on each disc
is constant, and the adjustment preserves the signed value wherever the original derivative
exists. -/
theorem adjust_C1_of_derivative_fixedBase (h : Section2Inputs K L O hO power F)
    {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L
      RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    {t₀ : RV0 O} (ht₀ : t₀ ∈ B .rv) (ht₀ne : t₀ ≠ 0) (ht₀val : unsignedValue O t₀ ≠ 1)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : FD {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1})
    (hcont : ContinuousOn f A) (hinj : InjOn f A)
    (hloc : ∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : O.ValueGroup,
      ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∃ (N : Finset K) (ρ : K → O.ValueGroup) (d : K → K) (fs fs' : K → K),
      (∀ a ∈ N, ρ a ≠ 0 ∧ openDisc O a (ρ a) ⊆ A) ∧
      (∀ a ∈ N, ∀ b ∈ N, a ≠ b → Disjoint (openDisc O a (ρ a)) (openDisc O b (ρ b))) ∧
      (∀ x, (∀ a ∈ N, x ∉ openDisc O a (ρ a)) → fs x = f x) ∧
      BijOn fs A (f '' A) ∧
      (∀ x ∈ A, HasOrderDerivativeAt fs x (fs' x)) ∧ ContinuousOn fs' A ∧
      (∀ a ∈ N, ∀ x ∈ openDisc O a (ρ a), fs' x = d a) ∧
      (∀ x ∈ A, ∀ e, HasOrderDerivativeAt f x e → O.valuation (fs' x) = O.valuation e) ∧
      (letI := convexStructure O L; Def (convexLanguage L)
          {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ fs (w (Sum.inl 0)) = w (Sum.inr 0)}) ∧
      (∀ x ∈ A, ∀ e, HasOrderDerivativeAt f x e →
        signedValuation O hO (fs' x) = signedValuation O hO e) ∧
      FD {w : Fin 1 → K | w 0 ∈ (N : Set K)} ∧
      (∀ a ∈ N, FD {w : Fin 1 → K | w 0 ∈ openDisc O a (ρ a)}) ∧
      FD {w : Fin 2 → K | w 0 ∈ A ∧ fs (w 0) = w 1} := by
  classical
  letI := convexStructure O L
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  letI : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F h.terms h.omin hx) hc0 hc
  let G (x : K) : Prop := (∃ d, HasOrderDerivativeAt f x d) ∧ ContinuousAt (derivFun f) x
  let S : Set K := {x ∈ A | ¬ G x}
  have hSdef : FD {w : Fin 1 → K | w 0 ∈ S} := fixedDef_nonC1 h.terms hA hf
  have hSsub : S ⊆ A := fun _ hx => hx.1
  have hf' := def_graph_sum_of_fin (hf.toDef R repVF)
  obtain ⟨T, hT, hG⟩ := exists_finite_nonC1 h hf' hinj
  have hSfin : S.Finite := hT.subset fun x hx => by
    by_contra hxT
    exact hx.2 (hG x hx.1 hxT)
  let N := hSfin.toFinset
  have hN (x : K) : x ∈ N ↔ x ∈ S := hSfin.mem_toFinset
  have hgood (x : K) (hx : x ∈ A) (hxn : x ∉ S) : G x :=
    Classical.byContradiction fun hbad => hxn ⟨hx, hbad⟩

  -- The cut keeps only discs containing no other exceptional point.
  let C (a : K) : Set O.ValueGroup :=
    {r | r ∈ goodRadii₁ (O := O) A (GoodQuotientDisc O f) a ∧
      ∀ b ∈ S, b ≠ a → b ∉ openDisc O a r}
  have hCdef : FD {w : Fin 2 → K | O.valuation (w 1) ∈ C (w 0)} := by
    have hne : FD {w : Fin 3 → K | w 2 ≠ w 0} := by
      convert (adjustFixed_equal_terms (B := B) h.terms (Term.var (2 : Fin 3)) (Term.var 0)).compl
        using 1
      ext w
      rfl
    have hguard : FD {w : Fin 3 → K | w 2 ∈ S ∧ w 2 ≠ w 0} :=
      (hSdef.preimage (fun _ => (2 : Fin 3))).inter hne
    have hp := fixedDef_imp hguard (fixedDef_openDisc (B := B) h.terms (0 : Fin 3) 1 2).compl
    have hAvoid : FD {w : Fin 2 → K | ∀ b ∈ S, b ≠ w 0 → b ∉ openDisc O (w 0) (O.valuation (w 1))} := by
      convert fixedDef_forall_last (n := 2) hp using 1
      ext w
      change (∀ b ∈ S, b ≠ w 0 → b ∉ openDisc O (w 0) (O.valuation (w 1))) ↔
        ∀ b, (b ∈ S ∧ b ≠ w 0) → b ∉ openDisc O (w 0) (O.valuation (w 1))
      simp only [and_imp]
    exact (fixedDef_goodQuotientDisc h hf).inter hAvoid
  have hCdown {a : K} {r s : O.ValueGroup} (hr : r ∈ C a) (hs : s ≠ 0) (hle : s ≤ r) :
      s ∈ C a := by
    obtain ⟨⟨-, hA', hIVT, α, hα, hQ⟩, hav⟩ := hr
    have hsub := openDisc_mono' (O := O) a hle
    exact ⟨⟨hs, hsub.trans hA', hIVT.mono hsub, α, hα, fun x hx y hy => hQ x (hsub hx) y (hsub hy)⟩,
      fun b hb hba hmem => hav b hb hba (hsub hmem)⟩
  have hCne (a : K) (ha : a ∈ S) : (C a).Nonempty := by
    obtain ⟨r, hr⟩ := goodQuotientDisc_radii_nonempty h hA hf' hcont hinj hloc a (hSsub ha)
    let s := (N.erase a).fold min r (fun b => O.valuation (b - a))
    have hle : s ≤ r ∧ ∀ b ∈ N.erase a, s ≤ O.valuation (b - a) :=
      (Finset.le_fold_min s).mp le_rfl
    have hs : 0 < s := (Finset.lt_fold_min 0).mpr
      ⟨zero_lt_iff.mpr hr.1, fun b hb =>
        zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb)))⟩
    have hsub := openDisc_mono' (O := O) a hle.1
    obtain ⟨-, hrA, hIVT, α, hα, hQ⟩ := hr
    exact ⟨s, ⟨hs.ne', hsub.trans hrA, hIVT.mono hsub, α, hα,
      fun x hx y hy => hQ x (hsub hx) y (hsub hy)⟩, fun b hb hba hmem =>
      (not_lt_of_ge (hle.2 b (Finset.mem_erase.mpr ⟨hba, (hN b).mpr hb⟩))) hmem⟩
  obtain ⟨ρ, hρdef, hρ, -⟩ := exists_fixedDef_radius_of_cut h R repVF ht₀ ht₀ne ht₀val
    hSdef hCdef hCne (fun a _ hr => hr.1.1 rfl)
    (fun _ _ _ _ hs hle hr => hCdown hr hs hle)
  let D (a : K) := openDisc O a (ρ a)
  have hr (a : K) (ha : a ∈ N) := hρ a ((hN a).mp ha)
  have hρ0 (a : K) (ha : a ∈ N) : ρ a ≠ 0 := (hr a ha).1.1
  have hDsub (a : K) (ha : a ∈ N) : D a ⊆ A := (hr a ha).1.2.1
  have hDcenter (a : K) (ha : a ∈ N) : a ∈ D a := mem_openDisc_center O (hρ0 a ha) a
  have hdisj (a : K) (ha : a ∈ N) (b : K) (hb : b ∈ N) (hab : a ≠ b) :
      Disjoint (D a) (D b) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hsub (i j : K) (hi : x ∈ D i) (hj : x ∈ D j) (hle : ρ i ≤ ρ j) : D i ⊆ D j := by
      dsimp only [D] at *
      rw [← openDisc_change_center O hi, ← openDisc_change_center O hj]
      exact openDisc_mono' x hle
    rcases le_total (ρ a) (ρ b) with hle | hle
    · exact (hr b hb).2 a ((hN a).mp ha) hab (hsub a b hx hy hle (hDcenter a ha))
    · exact (hr a ha).2 b ((hN b).mp hb) hab.symm (hsub b a hy hx hle (hDcenter b hb))
  have hDdef : FD {w : Fin 2 → K | w 0 ∈ S ∧ w 1 ∈ D (w 0)} := by
    have hφ : FD {w : Fin 3 → K |
        (w 0 ∈ S ∧ O.valuation (w 2) = ρ (w 0)) ∧
          w 1 ∈ openDisc O (w 0) (O.valuation (w 2))} :=
      (hρdef.preimage ![0, 2]).inter (fixedDef_openDisc h.terms 0 2 1)
    convert fixedDef_exists_last (n := 2) hφ using 1
    ext w
    change (w 0 ∈ S ∧ w 1 ∈ D (w 0)) ↔
      ∃ r, (w 0 ∈ S ∧ O.valuation r = ρ (w 0)) ∧ w 1 ∈ openDisc O (w 0) (O.valuation r)
    constructor
    · rintro ⟨ha, hx⟩
      obtain ⟨r, hr'⟩ := O.valuation_surjective (ρ (w 0))
      exact ⟨r, ⟨ha, hr'⟩, by simpa only [hr'] using hx⟩
    · rintro ⟨r, ⟨ha, hr'⟩, hx⟩
      exact ⟨ha, by simpa only [hr'] using hx⟩
  have hDsingle (a : K) (ha : a ∈ N) : FD {w : Fin 1 → K | w 0 ∈ D a} := by
    have haDef := fixedDef_finite_singleton h.terms hSfin hSdef ((hN a).mp ha)
    have hφ : FD {w : Fin 2 → K | w 1 = a ∧ w 1 ∈ S ∧ w 0 ∈ D (w 1)} :=
      (haDef.preimage (fun _ => (1 : Fin 2))).inter (hDdef.preimage ![1, 0])
    convert fixedDef_exists_last (n := 1) hφ using 1
    ext w
    change w 0 ∈ D a ↔ ∃ b, b = a ∧ b ∈ S ∧ w 0 ∈ D b
    exact ⟨fun hw => ⟨a, rfl, (hN a).mp ha, hw⟩, by rintro ⟨_, rfl, _, hw⟩; exact hw⟩

  -- The right-hand derivative limit determines the affine slope.
  have hGdef := fixedDef_derivFun h.terms hA hf
  have hGdef' := def_graph_sum_of_fin (hGdef.toDef R repVF)
  have hData (a : K) (ha : a ∈ N) : ∃ (d : K),
      Tendsto (derivFun f) (𝓝[>] a) (𝓝 d) ∧ d ≠ 0 ∧
      f '' D a = openDisc O (f a) (ρ a * O.valuation d) ∧
      ∀ x ∈ D a, ∀ e, HasOrderDerivativeAt f x e → signedValuation O hO d = signedValuation O hO e := by
    obtain ⟨hIVT, α, hα, hQ⟩ := (hr a ha).1.2.2
    have hDconv : (D a).OrdConnected :=
      valuativeDisc_ordConnected O hO a (Iio (ρ a)) (fun _ _ hxy hy => hxy.trans_lt hy)
    have hm := strictMonoOn_or_strictAntiOn_of_injOn hDconv (hinj.mono (hDsub a ha)) hIVT
    obtain ⟨d, hlim, hval, hsign⟩ := exists_rightDerivativeLimit_of_disc h hc0 hc hGdef'
      (hρ0 a ha) hα (hDsub a ha) hQ hm
      (fun x hx hxa => (hgood x (hDsub a ha hx) (fun hxs => (hr a ha).2 x hxs hxa hx)).1)
    have hdne : d ≠ 0 := (map_ne_zero O.valuation).mp (hval ▸ hα)
    refine ⟨d, hlim, hdne, ?_, hsign⟩
    rw [hval]
    exact image_openDisc_eq_of_quotients hO hα hQ hm hIVT (hρ0 a ha) (Subset.rfl)
  choose! d hdlim hd0 hImg hSigned using hData
  have hddef : FD {w : Fin 2 → K | w 0 ∈ S ∧ d (w 0) = w 1} := by
    have hRight := fixedDef_rightLimit h.terms hA hGdef
    convert (hSdef.preimage (fun _ => (0 : Fin 2))).inter hRight using 1
    ext w
    change (w 0 ∈ S ∧ d (w 0) = w 1) ↔
      w 0 ∈ S ∧ w 0 ∈ A ∧ Tendsto (derivFun f) (𝓝[>] (w 0)) (𝓝 (w 1))
    constructor
    · rintro ⟨ha, heq⟩
      exact ⟨ha, hSsub ha, heq ▸ hdlim _ ((hN _).mpr ha)⟩
    · rintro ⟨ha, -, hlim⟩
      exact ⟨ha, tendsto_nhds_unique (hdlim _ ((hN _).mpr ha)) hlim⟩

  let ι := {a // a ∈ N}
  have hOffGood (x : K) (hx : x ∈ A) (hoff : ∀ i : ι, x ∉ D i.1) : G x :=
    hgood x hx fun hxs => hoff ⟨x, (hN x).mpr hxs⟩ (hDcenter x ((hN x).mpr hxs))
  obtain ⟨fs, fs', hfsin, hout, hbij, hderfs, hcontfs, hconst, hvalfs⟩ :=
    adjust_C1_deriv hO hc0 hc (ι := ι) hA (f' := derivFun f) Subtype.val (fun i => ρ i.1)
      (fun i => d i.1) (fun i => hρ0 i.1 i.2) (fun i => hd0 i.1 i.2)
      (fun i => hDsub i.1 i.2)
      (fun i j hij => hdisj i.1 i.2 j.1 j.2 (fun he => hij (Subtype.ext he)))
      hinj (fun i => hImg i.1 i.2)
      (fun x hx hoff => hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr
        (derivFun_spec (hOffGood x hx hoff).1))
      (fun x hx => ((hOffGood x hx.1 (fun i hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩))).2).continuousWithinAt)
      (fun i x hx e he => ((signedValuation_eq_iff O hO _ _).mp
        (hSigned i.1 i.2 x hx e (hasOrderDerivAt_iff_hasOrderDerivativeAt.mp he))).2.symm)
  have hsigned (x : K) (hx : x ∈ A) (e : K) (he : HasOrderDerivativeAt f x e) :
      signedValuation O hO (fs' x) = signedValuation O hO e := by
    by_cases hon : ∃ i : ι, x ∈ D i.1
    · obtain ⟨i, hi⟩ := hon
      rw [hconst i x hi]
      exact hSigned i.1 i.2 x hi e he
    · push Not at hon
      have hcl : IsClosed (⋃ i : ι, D i.1) :=
        isClosed_iUnion_of_finite fun i => isClosed_openDisc hO hc0 hc i.1 (hρ0 i.1 i.2)
      have hxn : x ∉ ⋃ i : ι, D i.1 := by simpa only [mem_iUnion, not_exists] using hon
      have heq : f =ᶠ[𝓝 x] fs := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hxn] with y hy
        exact (hout y (by simpa only [mem_compl_iff, mem_iUnion, not_exists] using hy)).symm
      have hfs := (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr he).congr_of_eventuallyEq heq
      rw [(hderfs x hx).unique hfs]

  -- The affine equations use graph coordinates for the center, its image and the slope.
  have haff : FD {w : Fin 5 → K | w 1 - w 3 = w 4 * (w 0 - w 2)} := by
    let left : L.Term (Fin 5) := F.sub.relabel ![1, 3]
    let right : L.Term (Fin 5) := F.mul.subst ![Term.var 4, (F.sub.relabel ![0, 2])]
    convert adjustFixed_equal_terms (B := B) h.terms left right using 1
    ext w
    simp only [mem_ofPred_eq, left, right, Term.realize_subst, Term.realize_relabel,
      h.terms.sub, h.terms.mul, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Term.realize_var]
  have hon : FD {w : Fin 2 → K | ∃ a ∈ S, w 0 ∈ D a ∧ w 1 - f a = d a * (w 0 - a)} := by
    have hφ : FD {w : Fin 5 → K | (w 2 ∈ S ∧ w 0 ∈ D (w 2)) ∧
        (w 2 ∈ A ∧ f (w 2) = w 3) ∧ (w 2 ∈ S ∧ d (w 2) = w 4) ∧
        w 1 - w 3 = w 4 * (w 0 - w 2)} :=
      (hDdef.preimage ![2, 0]).inter
        ((hf.preimage ![2, 3]).inter ((hddef.preimage ![2, 4]).inter haff))
    convert hφ.exists_coords (n := 2) (k := 3) using 1
    ext w
    change (∃ a ∈ S, w 0 ∈ D a ∧ w 1 - f a = d a * (w 0 - a)) ↔
      ∃ z : Fin 3 → K, (z 0 ∈ S ∧ w 0 ∈ D (z 0)) ∧ (z 0 ∈ A ∧ f (z 0) = z 1) ∧
        (z 0 ∈ S ∧ d (z 0) = z 2) ∧ w 1 - z 1 = z 2 * (w 0 - z 0)
    constructor
    · rintro ⟨a, ha, hx, he⟩
      exact ⟨![a, f a, d a], ⟨ha, hx⟩, ⟨hSsub ha, rfl⟩, ⟨ha, rfl⟩, he⟩
    · rintro ⟨z, ⟨ha, hx⟩, ⟨-, hz₁⟩, ⟨-, hz₂⟩, he⟩
      exact ⟨z 0, ha, hx, by simpa only [hz₁, hz₂] using he⟩
  have hoff : FD {w : Fin 2 → K | ∀ a ∈ S, w 0 ∉ D a} := by
    have hφ : FD {w : Fin 3 → K | w 2 ∈ S ∧ w 0 ∈ D (w 2)} := hDdef.preimage ![2, 0]
    convert (fixedDef_exists_last (n := 2) hφ).compl using 1
    ext w
    change (∀ a ∈ S, w 0 ∉ D a) ↔ ¬ ∃ a ∈ S, w 0 ∈ D a
    exact ⟨fun h ⟨a, ha, hx⟩ => h a ha hx, fun h a ha hx => h ⟨a, ha, hx⟩⟩
  have hfsdef : FD {w : Fin 2 → K | w 0 ∈ A ∧ fs (w 0) = w 1} := by
    convert (hf.inter hoff).union hon using 1
    ext w
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨hx, he⟩
      by_cases hDmem : ∃ a ∈ S, w 0 ∈ D a
      · obtain ⟨a, ha, hw⟩ := hDmem
        refine Or.inr ⟨a, ha, hw, ?_⟩
        rw [← he, hfsin ⟨a, (hN a).mpr ha⟩ (w 0) hw]
        ring
      · push Not at hDmem
        exact Or.inl ⟨⟨hx, (hout (w 0) (fun i => hDmem i.1 ((hN i.1).mp i.2))).symm.trans he⟩, hDmem⟩
    · rintro (⟨⟨hx, he⟩, hnot⟩ | ⟨a, ha, hx, he⟩)
      · exact ⟨hx, (hout (w 0) (fun i => hnot i.1 ((hN i.1).mp i.2))).trans he⟩
      · refine ⟨hDsub a ((hN a).mpr ha) hx, ?_⟩
        rw [hfsin ⟨a, (hN a).mpr ha⟩ (w 0) hx]
        change f a + d a * (w 0 - a) = w 1
        linear_combination -he
  refine ⟨N, ρ, d, fs, fs', fun a ha => ⟨hρ0 a ha, hDsub a ha⟩, hdisj,
    fun x hx => hout x (fun i => hx i.1 i.2), hbij,
    fun x hx => hasOrderDerivAt_iff_hasOrderDerivativeAt.mp (hderfs x hx), hcontfs,
    fun a ha x hx => hconst ⟨a, ha⟩ x hx,
    fun x hx e he => hvalfs x hx e (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr he),
    def_graph_sum_of_fin (hfsdef.toDef R repVF), hsigned, ?_, hDsingle, hfsdef⟩
  simpa only [Finset.mem_coe, hN] using hSdef

end IntegrationTCVF.Section2
