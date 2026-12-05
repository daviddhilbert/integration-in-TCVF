module

public import Section2.ResidueCells
public import Section3.TorsorRegularity
public import Section3.PureResidueLifts
public import TCVFSection3.OrderDerivatives
public import Mathlib.LinearAlgebra.Matrix.Block
import all Section3.TorsorRegularity

/-!
# Orientation-reversing self-bijections of definable sets in an o-minimal field

The main result, `exists_orientation_reversal`, is the residue-field input to the statement,
made before Notation 3.15, that multiplication by `[-1]` is trivial on `K₊ μΓRES[k]` for `k > 0`
(module `NegOneTrivial`, `ofSet_isomorphic_negForm`). It is stated for an ordered field `K` with a
structure naming `≤` and the field operations (`InterpretsOrderedFieldTerms`), and it uses two
consequences of o-minimality, taken as hypotheses as in the first paper:

* cell decomposition over a set of parameters `B` (van den Dries, *Tame topology and o-minimal
  structures*, Chapter 3, (2.11)), for the cells `IsOMinimalCell` of the first paper
  (`HasCellDecomposition`);
* generic smoothness of definable maps (van den Dries, §7.3; the first paper's
  `HasOMinimalGenericSmoothness`).

`exists_orientation_reversal` asserts: every `B`-definable `X ⊆ K^{n+1}` whose points have
positive coordinates carries an involution `R : X → X` with `B`-definable graph such that, off
finitely many `B`-definable sets with empty interior, the partial derivatives of `R` exist and
their matrix has negative determinant. It is assembled cell by cell from `cell_reflection`, which
gives such an involution on a single cell: the identity when the cell has empty interior
(the whole cell is then exceptional), and otherwise `reflectLast`, which changes only the last
coordinate by `bandReflect`, an order-reversing involution of each fiber of the cell.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set Topology

/-! ### Definability over parameters with named ordered-field operations -/

section Definability

variable {K : Type*} [Field K] [LinearOrder K] {L : Language} [L.Structure K] {A : Set K}
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)

include hF

theorem definable_le_of_fun {I : Type*} {f g : (I → K) → K}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {x | f x ≤ g x} := by
  have hRel : A.Definable L {x : Fin 2 → K | x 0 ≤ x 1} := by
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨F.le.formula (fun i => .var (.inr i)), ?_⟩
    ext x
    exact (hF.le x).symm
  have hMap : A.DefinableMap L (fun x => ![f x, g x]) := by
    intro i
    fin_cases i <;> assumption
  exact hRel.preimage_map hMap

theorem definable_lt_of_fun {I : Type*} {f g : (I → K) → K}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {x | f x < g x} := by
  simpa only [Set.compl_ofPred, not_le] using (definable_le_of_fun F hF hg hf).compl

theorem fieldDefinableFun_sub {I : Type*} {f g : (I → K) → K}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun x => f x - g x) := by
  have hMap : A.DefinableMap L (fun x => ![f x, g x]) := by
    intro i
    fin_cases i <;> assumption
  have h := (F.sub.definableFun_realize.of_empty (A := A)).comp hMap
  simpa only [hF.sub, Matrix.cons_val_zero, Matrix.cons_val_one] using h

theorem fieldDefinableFun_mul {I : Type*} {f g : (I → K) → K}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun x => f x * g x) := by
  have hMap : A.DefinableMap L (fun x => ![f x, g x]) := by
    intro i
    fin_cases i <;> assumption
  have h := (F.mul.definableFun_realize.of_empty (A := A)).comp hMap
  simpa only [hF.mul, Matrix.cons_val_zero, Matrix.cons_val_one] using h

theorem fieldDefinableFun_inv {I : Type*} {f : (I → K) → K} (hf : A.DefinableFun L f) :
    A.DefinableFun L (fun x => (f x)⁻¹) := by
  have hMap : A.DefinableMap L (fun x => ![f x]) := by
    intro i
    fin_cases i
    exact hf
  have h := (F.inv.definableFun_realize.of_empty (A := A)).comp hMap
  simpa only [hF.inv, Matrix.cons_val_zero] using h

omit hF in
omit [Field K] [LinearOrder K] in
theorem definableFun_const_of_term {I : Type*} (t : L.Term Empty) (b : K)
    (ht : t.realize (Empty.elim : Empty → K) = b) : A.DefinableFun L (fun _ : I → K => b) := by
  have h := (t.relabel (Empty.elim : Empty → I)).definableFun_realize (M := K)
  have hEq (v : I → K) : t.realize (v ∘ Empty.elim) = b :=
    Subsingleton.elim (v ∘ Empty.elim) (Empty.elim : Empty → K) ▸ ht
  simpa only [Term.realize_relabel, hEq] using h.of_empty (A := A)

theorem fieldDefinableFun_zero {I : Type*} : A.DefinableFun L (fun _ : I → K => (0 : K)) :=
  definableFun_const_of_term F.zero 0 hF.zero

theorem fieldDefinableFun_one {I : Type*} : A.DefinableFun L (fun _ : I → K => (1 : K)) :=
  definableFun_const_of_term F.one 1 hF.one

theorem fieldDefinableFun_add {I : Type*} {f g : (I → K) → K}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun x => f x + g x) := by
  have h := fieldDefinableFun_sub F hF hf (fieldDefinableFun_sub F hF (fieldDefinableFun_zero F hF) hg)
  simpa only [zero_sub, sub_neg_eq_add] using h

end Definability

/-! ### Open cells and cells with empty interior -/

section Cells

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language} [L.Structure K]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
/-- `Fin.init` is an open map. -/
theorem isOpenMap_init {n : ℕ} : IsOpenMap (fun x : Fin (n + 1) → K => Fin.init x) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hU' := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hU'
  obtain ⟨I, t, ht, hsub⟩ := hU'
  rw [nhds_pi, Filter.mem_pi']
  refine ⟨I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn, fun i => t i.castSucc,
    fun i => ht i.castSucc, fun y hy => ?_⟩
  refine ⟨Fin.snoc y (x (Fin.last n)), hsub fun i hi => ?_, Fin.init_snoc _ _⟩
  refine Fin.lastCases ?_ (fun j hj => ?_) i hi
  · intro _
    simp only [Fin.snoc_last]
    exact mem_of_mem_nhds (ht (Fin.last n))
  · simp only [Fin.snoc_castSucc]
    exact hy j (Finset.mem_preimage.mpr hj)

/-- A graph over a set has empty interior. -/
theorem interior_graphOver {n : ℕ} (C : Set (Fin n → K)) (f : (Fin n → K) → K) :
    interior (graphOver C f) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let φ : K → Fin (n + 1) → K := fun t => Function.update x (Fin.last n) t
  have hφ : Continuous φ := continuous_const.update (Fin.last n) continuous_id
  have hopen := (isOpen_interior.preimage hφ).mem_nhds
    (show x (Fin.last n) ∈ φ ⁻¹' interior (graphOver C f) by simpa [φ] using hx)
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
  obtain ⟨t, hxt, htb⟩ := exists_between hb
  have h1 := interior_subset (hsub ⟨ha, hb⟩)
  have h2 := interior_subset (hsub ⟨ha.trans hxt, htb⟩)
  simp only [graphOver, mem_ofPred_eq, φ] at h1 h2
  have hinit : Fin.init (Function.update x (Fin.last n) t) = Fin.init x := by
    funext i
    simp [Fin.init]
  have hinit' : Fin.init (Function.update x (Fin.last n) (x (Fin.last n))) = Fin.init x := by
    simp
  rw [Function.update_self, hinit] at h2
  rw [Function.update_self, hinit'] at h1
  exact hxt.ne (h1.2.trans h2.2.symm)

omit [Field K] [IsStrictOrderedRing K] [OrderTopology K] in
/-- A band over a set with empty interior has empty interior. -/
theorem interior_bandOver_of_interior_eq_empty {n : ℕ} {C : Set (Fin n → K)}
    (hC : interior C = ∅) (lo hi : Option ((Fin n → K) → K)) :
    interior (bandOver C lo hi) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have himage : (fun y : Fin (n + 1) → K => Fin.init y) '' interior (bandOver C lo hi) ⊆
      interior C :=
    interior_maximal (fun _ ⟨y, hy, hyx⟩ => hyx ▸ (interior_subset hy).1)
      (isOpenMap_init _ isOpen_interior)
  rw [hC] at himage
  exact himage ⟨x, hx, rfl⟩

omit [Field K] [IsStrictOrderedRing K] in
/-- A band over an open set between continuous bounds is open. -/
theorem isOpen_bandOver {n : ℕ} {C : Set (Fin n → K)} (hC : IsOpen C)
    (lo hi : Option ((Fin n → K) → K)) (hlo : ∀ f ∈ lo, ContinuousOn f C)
    (hhi : ∀ g ∈ hi, ContinuousOn g C) : IsOpen (bandOver C lo hi) := by
  have hinit : Continuous (fun y : Fin (n + 1) → K => Fin.init y) :=
    continuous_pi fun i => continuous_apply _
  have hlast : Continuous (fun y : Fin (n + 1) → K => y (Fin.last n)) := continuous_apply _
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxC, hxlo, hxhi⟩
  have hCn : (fun y : Fin (n + 1) → K => Fin.init y) ⁻¹' C ∈ 𝓝 x :=
    hinit.continuousAt.preimage_mem_nhds (hC.mem_nhds hxC)
  have hlo' : ∀ f ∈ lo, {y : Fin (n + 1) → K | f (Fin.init y) < y (Fin.last n)} ∈ 𝓝 x := by
    intro f hf
    have hcont : ContinuousAt (fun y : Fin (n + 1) → K => f (Fin.init y)) x :=
      ((hlo f hf).continuousAt (hC.mem_nhds hxC)).comp hinit.continuousAt
    exact hcont.eventually_lt hlast.continuousAt (hxlo f hf)
  have hhi' : ∀ g ∈ hi, {y : Fin (n + 1) → K | y (Fin.last n) < g (Fin.init y)} ∈ 𝓝 x := by
    intro g hg
    have hcont : ContinuousAt (fun y : Fin (n + 1) → K => g (Fin.init y)) x :=
      ((hhi g hg).continuousAt (hC.mem_nhds hxC)).comp hinit.continuousAt
    exact hlast.continuousAt.eventually_lt hcont (hxhi g hg)
  have hall : {y : Fin (n + 1) → K | (∀ f ∈ lo, f (Fin.init y) < y (Fin.last n)) ∧
      (∀ g ∈ hi, y (Fin.last n) < g (Fin.init y))} ∈ 𝓝 x := by
    cases lo with
    | none =>
      cases hi with
      | none => simp
      | some g => filter_upwards [hhi' g rfl] with y hy using ⟨by simp, by simpa using hy⟩
    | some f =>
      cases hi with
      | none => filter_upwards [hlo' f rfl] with y hy using ⟨by simpa using hy, by simp⟩
      | some g =>
        filter_upwards [hlo' f rfl, hhi' g rfl] with y hy hy' using
          ⟨by simpa using hy, by simpa using hy'⟩
  filter_upwards [hCn, hall] with y hy hy'
  exact ⟨hy, hy'.1, hy'.2⟩

/-- A cell is open or has empty interior. -/
theorem IsOMinimalCell.isOpen_or_interior_eq_empty {n : ℕ} {C : Set (Fin n → K)}
    (hC : IsOMinimalCell L n C) : IsOpen C ∨ interior C = ∅ := by
  induction hC with
  | zero => exact Or.inl isOpen_univ
  | graph f _ _ _ _ => exact Or.inr (interior_graphOver _ f)
  | band lo hi _ hlo hhi _ ih =>
    rcases ih with h | h
    · exact Or.inl (isOpen_bandOver h lo hi (fun f hf => (hlo f hf).1) (fun g hg => (hhi g hg).1))
    · exact Or.inr (interior_bandOver_of_interior_eq_empty h lo hi)

/-- A nonempty open cell of positive dimension is a band over an open cell. -/
theorem IsOMinimalCell.exists_band {n : ℕ} {C : Set (Fin (n + 1) → K)}
    (hC : IsOMinimalCell L (n + 1) C) (hopen : IsOpen C) (hne : C.Nonempty) :
    ∃ (C' : Set (Fin n → K)) (lo hi : Option ((Fin n → K) → K)), C = bandOver C' lo hi ∧
      IsOMinimalCell L n C' ∧ IsOpen C' ∧ (∀ f ∈ lo, ContinuousOn f C') ∧
      (∀ g ∈ hi, ContinuousOn g C') ∧ (∀ f ∈ lo, ∀ g ∈ hi, ∀ x ∈ C', f x < g x) := by
  cases hC with
  | graph f _ _ _ =>
    have := hopen.interior_eq
    rw [interior_graphOver] at this
    exact absurd this.symm hne.ne_empty
  | band lo hi hC' hlo hhi hlohi =>
    refine ⟨_, lo, hi, rfl, hC', ?_, fun f hf => (hlo f hf).1, fun g hg => (hhi g hg).1, hlohi⟩
    rcases IsOMinimalCell.isOpen_or_interior_eq_empty hC' with h | h
    · exact h
    · have := interior_bandOver_of_interior_eq_empty h lo hi
      rw [hopen.interior_eq] at this
      exact absurd this hne.ne_empty

end Cells

/-! ### The reflection of the last coordinate of a band -/

section Reflection

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K]

/-- The reflection of the fiber `(f y, g y)` of a band, `s ↦ f y + g y - s`, or
`s ↦ f y + 1/(s - f y)` on `(f y, ∞)`. -/
@[expose]
def bandReflect {n : ℕ} (f : (Fin n → K) → K) (hi : Option ((Fin n → K) → K))
    (y : Fin n → K) (s : K) : K :=
  hi.elim (f y + (s - f y)⁻¹) (fun g => f y + g y - s)

/-- The reflection of the last coordinate in the band over the lower bound `f`. -/
@[expose]
def reflectLast {n : ℕ} (f : (Fin n → K) → K) (hi : Option ((Fin n → K) → K))
    (x : Fin (n + 1) → K) : Fin (n + 1) → K :=
  Fin.snoc (Fin.init x) (bandReflect f hi (Fin.init x) (x (Fin.last n)))

omit [TopologicalSpace K] [OrderTopology K] in
theorem bandReflect_mem {n : ℕ} {f : (Fin n → K) → K} {hi : Option ((Fin n → K) → K)}
    {y : Fin n → K} {s : K} (hs : f y < s) (hg : ∀ g ∈ hi, s < g y) :
    f y < bandReflect f hi y s ∧ ∀ g ∈ hi, bandReflect f hi y s < g y := by
  cases hi with
  | none =>
    refine ⟨?_, fun g hg' => absurd hg' (by simp)⟩
    have : 0 < (s - f y)⁻¹ := inv_pos.mpr (sub_pos.mpr hs)
    simp only [bandReflect, Option.elim]
    linarith
  | some g =>
    have hsg := hg g rfl
    refine ⟨?_, fun g' hg' => ?_⟩
    · simp only [bandReflect, Option.elim]
      linarith
    · obtain rfl : g = g' := Option.some_injective _ hg'
      simp only [bandReflect, Option.elim]
      linarith

omit [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem bandReflect_bandReflect {n : ℕ} {f : (Fin n → K) → K} {hi : Option ((Fin n → K) → K)}
    {y : Fin n → K} {s : K} (_hs : f y < s) :
    bandReflect f hi y (bandReflect f hi y s) = s := by
  cases hi with
  | none =>
    simp only [bandReflect, Option.elim, add_sub_cancel_left, inv_inv]
    ring
  | some g =>
    simp only [bandReflect, Option.elim]
    ring

omit [TopologicalSpace K] [OrderTopology K] in
theorem reflectLast_mem {n : ℕ} {C : Set (Fin n → K)} {f : (Fin n → K) → K}
    {hi : Option ((Fin n → K) → K)} {x : Fin (n + 1) → K} (hx : x ∈ bandOver C (some f) hi) :
    reflectLast f hi x ∈ bandOver C (some f) hi := by
  obtain ⟨hC, hlo, hhi⟩ := hx
  have hs : f (Fin.init x) < x (Fin.last n) := hlo f rfl
  obtain ⟨h1, h2⟩ := bandReflect_mem hs hhi
  refine ⟨?_, fun f' hf' => ?_, fun g hg => ?_⟩
  · simp only [reflectLast, Fin.init_snoc]
    exact hC
  · obtain rfl : f = f' := Option.some_injective _ hf'
    simp only [reflectLast, Fin.init_snoc, Fin.snoc_last]
    exact h1
  · simp only [reflectLast, Fin.init_snoc, Fin.snoc_last]
    exact h2 g hg

omit [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem reflectLast_reflectLast {n : ℕ} {C : Set (Fin n → K)} {f : (Fin n → K) → K}
    {hi : Option ((Fin n → K) → K)} {x : Fin (n + 1) → K} (hx : x ∈ bandOver C (some f) hi) :
    reflectLast f hi (reflectLast f hi x) = x := by
  have hs : f (Fin.init x) < x (Fin.last n) := hx.2.1 f rfl
  simp only [reflectLast, Fin.init_snoc, Fin.snoc_last, bandReflect_bandReflect hs]
  exact Fin.snoc_init_self x

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem reflectLast_castSucc {n : ℕ} (f : (Fin n → K) → K) (hi : Option ((Fin n → K) → K))
    (x : Fin (n + 1) → K) (i : Fin n) : reflectLast f hi x i.castSucc = x i.castSucc := by
  simp only [reflectLast, Fin.snoc_castSucc]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem reflectLast_last {n : ℕ} (f : (Fin n → K) → K) (hi : Option ((Fin n → K) → K))
    (x : Fin (n + 1) → K) :
    reflectLast f hi x (Fin.last n) = bandReflect f hi (Fin.init x) (x (Fin.last n)) := by
  simp only [reflectLast, Fin.snoc_last]

/-- The partial derivatives of the reflection: the matrix is lower triangular with diagonal
`(1, …, 1, d)`, `d = -1` or `d = -(s - f y)⁻²`, so its determinant is negative. -/
theorem hasPartials_reflectLast {n : ℕ} {f : (Fin n → K) → K} {hi : Option ((Fin n → K) → K)}
    {x : Fin (n + 1) → K} (hs : f (Fin.init x) < x (Fin.last n))
    (hf : ∀ j, ∃ d, IntegrationTCVF.Section2.HasOrderDerivAt
      (fun t => f (Function.update (Fin.init x) j t)) d (Fin.init x j))
    (hg : ∀ g ∈ hi, ∀ j, ∃ d, IntegrationTCVF.Section2.HasOrderDerivAt
      (fun t => g (Function.update (Fin.init x) j t)) d (Fin.init x j)) :
    ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      (∀ i j, IntegrationTCVF.Section2.HasOrderDerivAt
        (fun t => reflectLast f hi (Function.update x j t) i) (D i j) (x j)) ∧ D.det < 0 := by
  classical
  choose df hdf using hf
  set y := Fin.init x with hy
  set s := x (Fin.last n) with hs'
  have ha : s - f y ≠ 0 := (sub_pos.mpr hs).ne'
  -- the last row: derivatives in the coordinates of `y`, and in the last coordinate
  obtain ⟨e, dlast, hneg, he, hlast⟩ : ∃ (e : Fin n → K) (dlast : K), dlast < 0 ∧
      (∀ j, IntegrationTCVF.Section2.HasOrderDerivAt
        (fun t => bandReflect f hi (Function.update y j t) s) (e j) (y j)) ∧
      IntegrationTCVF.Section2.HasOrderDerivAt (fun t => bandReflect f hi y t) dlast s := by
    cases hi with
    | none =>
      refine ⟨fun j => df j + -(-df j) / (s - f y) ^ 2, -1 / (s - f y) ^ 2, ?_, fun j => ?_, ?_⟩
      · exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (sub_pos.mpr hs) 2)
      · have hsub : IntegrationTCVF.Section2.HasOrderDerivAt
            (fun t => s - f (Function.update y j t)) (-df j) (y j) := by
          have := hasOrderDerivAt_add (hasOrderDerivAt_const s (y j))
            (hasOrderDerivAt_const_mul (-1) (hdf j))
          simpa [sub_eq_add_neg] using this
        have hinv := hasOrderDerivAt_inv hsub (by simpa using ha)
        have := hasOrderDerivAt_add (hdf j) hinv
        simpa [bandReflect, Option.elim] using this
      · have hsub : IntegrationTCVF.Section2.HasOrderDerivAt (fun t => t - f y) 1 s := by
          have := hasOrderDerivAt_add (hasOrderDerivAt_id' s) (hasOrderDerivAt_const (-f y) s)
          simpa [sub_eq_add_neg] using this
        have hinv := hasOrderDerivAt_inv hsub ha
        have := hasOrderDerivAt_add (hasOrderDerivAt_const (f y) s) hinv
        simpa [bandReflect, Option.elim] using this
    | some g =>
      choose dg hdg using hg g rfl
      refine ⟨fun j => df j + dg j, -1, by norm_num, fun j => ?_, ?_⟩
      · have := hasOrderDerivAt_add (hasOrderDerivAt_add (hdf j) (hdg j))
          (hasOrderDerivAt_const (-s) (y j))
        simpa [bandReflect, Option.elim, sub_eq_add_neg] using this
      · have := hasOrderDerivAt_add (hasOrderDerivAt_const (f y + g y) s)
          (hasOrderDerivAt_const_mul (-1) (hasOrderDerivAt_id' s))
        simpa [bandReflect, Option.elim, sub_eq_add_neg] using this
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases dlast e j) (fun i' => if j = i'.castSucc then 1 else 0) i
  refine ⟨D, fun i j => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hfun : (fun t => reflectLast f hi (Function.update x (Fin.last n) t) (Fin.last n)) =
            fun t => bandReflect f hi y t := by
          funext t
          rw [reflectLast_last, Fin.init_update_last, Function.update_self]
        rw [hfun]
        simpa [D] using hlast
      · have hfun : (fun t => reflectLast f hi (Function.update x j'.castSucc t) (Fin.last n)) =
            fun t => bandReflect f hi (Function.update y j' t) s := by
          funext t
          rw [reflectLast_last, Fin.init_update_castSucc,
            Function.update_of_ne (Fin.castSucc_lt_last j').ne']
        rw [hfun]
        simpa [D, y, Fin.init] using he j'
    · have hfun : (fun t => reflectLast f hi (Function.update x j t) i'.castSucc) =
          fun t => Function.update x j t i'.castSucc := by
        funext t
        rw [reflectLast_castSucc]
      rw [hfun]
      by_cases hj : j = i'.castSucc
      · subst hj
        simpa [D] using hasOrderDerivAt_id' (x i'.castSucc)
      · have hc : (fun t => Function.update x j t i'.castSucc) = fun _ => x i'.castSucc := by
          funext t
          rw [Function.update_of_ne (Ne.symm hj)]
        rw [hc]
        simpa [D, hj] using hasOrderDerivAt_const (x i'.castSucc) (x j)
  · have hlow : D.IsLowerTriangular := by
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      refine Fin.lastCases ?_ (fun i' hij => ?_) i hij
      · intro h
        exact absurd h (not_lt.mpr (Fin.le_last j))
      · simp only [D, Matrix.of_apply, Fin.lastCases_castSucc]
        exact ite_eq_right_iff.mpr fun h => absurd h (ne_of_lt hij).symm
    rw [Matrix.det_of_isLowerTriangular D hlow, Fin.prod_univ_castSucc]
    have hdiag (i' : Fin n) : D i'.castSucc i'.castSucc = 1 := by simp [D]
    simp only [hdiag, Finset.prod_const_one, one_mul]
    simpa [D] using hneg

end Reflection

/-! ### The bounds of a band as definable functions -/

section Bounds

variable {K : Type*} [Field K] [LinearOrder K] {L : Language} [L.Structure K] {A : Set K}
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)

omit [Field K] [LinearOrder K] in
/-- Membership of `(y, t)` in a definable set, with `y` and `t` read off coordinates. -/
theorem definable_snoc_mem {n : ℕ} {I : Type*} {C : Set (Fin (n + 1) → K)}
    (hC : A.Definable L C) (ι : Fin n → I) (t : I) :
    A.Definable L {v : I → K | Fin.snoc (v ∘ ι) (v t) ∈ C} := by
  convert hC.preimage_comp (Fin.lastCases t ι) using 1
  ext v
  simp only [mem_ofPred_eq, mem_preimage]
  have : (v ∘ Fin.lastCases t ι) = Fin.snoc (v ∘ ι) (v t) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [this]

omit [Field K] [LinearOrder K] in
/-- A universal quantifier over one more coordinate keeps definability. -/
theorem definable_forall_one {I : Type*} {P : (I → K) → K → Prop}
    (hP : A.Definable L {u : I ⊕ Unit → K | P (u ∘ Sum.inl) (u (.inr ()))}) :
    A.Definable L {v | ∀ r, P v r} := by
  convert hP.forall_of_finite using 1
  ext v
  constructor
  · intro h r
    exact h (r ())
  · intro h r
    exact h (fun _ => r)

include hF

/-- `v a` is a lower bound of the fiber of `C` over the coordinates `v ∘ ι`. -/
theorem definable_lowerBound_fiber {n : ℕ} {I : Type*} {C : Set (Fin (n + 1) → K)}
    (hC : A.Definable L C) (ι : Fin n → I) (a : I) :
    A.Definable L {v : I → K | ∀ t, Fin.snoc (v ∘ ι) t ∈ C → v a ≤ t} := by
  apply definable_forall_one
  have h1 := definable_snoc_mem hC (Sum.inl ∘ ι : Fin n → I ⊕ Unit) (.inr ())
  have h2 := definable_le_of_fun F hF (Set.DefinableFun.proj (A := A) L (i := (Sum.inl a : I ⊕ Unit)))
    (Set.DefinableFun.proj L (i := (Sum.inr () : I ⊕ Unit)))
  convert h1.compl.union h2 using 1
  ext u
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
  rw [imp_iff_not_or]
  rfl

/-- `v a` is the greatest lower bound of the fiber of `C` over the coordinates `v ∘ ι`. -/
theorem definable_isGLB_fiber {n : ℕ} {I : Type*} {C : Set (Fin (n + 1) → K)}
    (hC : A.Definable L C) (ι : Fin n → I) (a : I) :
    A.Definable L {v : I → K | IsGLB {t | Fin.snoc (v ∘ ι) t ∈ C} (v a)} := by
  have h1 := definable_lowerBound_fiber F hF hC ι a
  have h2 : A.Definable L {v : I → K | ∀ r, (∀ t, Fin.snoc (v ∘ ι) t ∈ C → r ≤ t) → r ≤ v a} := by
    apply definable_forall_one
    have hlb := definable_lowerBound_fiber F hF hC (Sum.inl ∘ ι : Fin n → I ⊕ Unit) (.inr ())
    have hle := definable_le_of_fun F hF (Set.DefinableFun.proj (A := A) L (i := (Sum.inr () : I ⊕ Unit)))
      (Set.DefinableFun.proj L (i := (Sum.inl a : I ⊕ Unit)))
    convert hlb.compl.union hle using 1
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    rw [imp_iff_not_or]
    rfl
  convert h1.inter h2 using 1
  ext v
  exact Iff.rfl

/-- `v a` is an upper bound of the fiber of `C` over the coordinates `v ∘ ι`. -/
theorem definable_upperBound_fiber {n : ℕ} {I : Type*} {C : Set (Fin (n + 1) → K)}
    (hC : A.Definable L C) (ι : Fin n → I) (a : I) :
    A.Definable L {v : I → K | ∀ t, Fin.snoc (v ∘ ι) t ∈ C → t ≤ v a} := by
  apply definable_forall_one
  have h1 := definable_snoc_mem hC (Sum.inl ∘ ι : Fin n → I ⊕ Unit) (.inr ())
  have h2 := definable_le_of_fun F hF (Set.DefinableFun.proj (A := A) L (i := (Sum.inr () : I ⊕ Unit)))
    (Set.DefinableFun.proj L (i := (Sum.inl a : I ⊕ Unit)))
  convert h1.compl.union h2 using 1
  ext u
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
  rw [imp_iff_not_or]
  rfl

/-- `v a` is the least upper bound of the fiber of `C` over the coordinates `v ∘ ι`. -/
theorem definable_isLUB_fiber {n : ℕ} {I : Type*} {C : Set (Fin (n + 1) → K)}
    (hC : A.Definable L C) (ι : Fin n → I) (a : I) :
    A.Definable L {v : I → K | IsLUB {t | Fin.snoc (v ∘ ι) t ∈ C} (v a)} := by
  have h1 := definable_upperBound_fiber F hF hC ι a
  have h2 : A.Definable L {v : I → K | ∀ r, (∀ t, Fin.snoc (v ∘ ι) t ∈ C → t ≤ r) → v a ≤ r} := by
    apply definable_forall_one
    have hub := definable_upperBound_fiber F hF hC (Sum.inl ∘ ι : Fin n → I ⊕ Unit) (.inr ())
    have hle := definable_le_of_fun F hF (Set.DefinableFun.proj (A := A) L (i := (Sum.inl a : I ⊕ Unit)))
      (Set.DefinableFun.proj L (i := (Sum.inr () : I ⊕ Unit)))
    convert hub.compl.union hle using 1
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    rw [imp_iff_not_or]
    rfl
  convert h1.inter h2 using 1
  ext v
  exact Iff.rfl

omit hF in
/-- The greatest lower bound of the fiber of `C` over `y`, or `0` if there is none. -/
@[expose]
def fiberGLB {n : ℕ} (C : Set (Fin (n + 1) → K)) (y : Fin n → K) : K := by
  classical
  exact if h : ∃ a, IsGLB {t | Fin.snoc y t ∈ C} a then h.choose else 0

omit hF in
/-- The least upper bound of the fiber of `C` over `y`, or `0` if there is none. -/
@[expose]
def fiberLUB {n : ℕ} (C : Set (Fin (n + 1) → K)) (y : Fin n → K) : K := by
  classical
  exact if h : ∃ a, IsLUB {t | Fin.snoc y t ∈ C} a then h.choose else 0

omit hF in
theorem fiberGLB_eq {n : ℕ} {C : Set (Fin (n + 1) → K)} {y : Fin n → K} {a : K}
    (h : IsGLB {t | Fin.snoc y t ∈ C} a) : fiberGLB C y = a := by
  classical
  have hex : ∃ a, IsGLB {t | Fin.snoc y t ∈ C} a := ⟨a, h⟩
  simp only [fiberGLB, hex, ↓reduceDIte]
  exact hex.choose_spec.unique h

omit hF in
theorem fiberLUB_eq {n : ℕ} {C : Set (Fin (n + 1) → K)} {y : Fin n → K} {a : K}
    (h : IsLUB {t | Fin.snoc y t ∈ C} a) : fiberLUB C y = a := by
  classical
  have hex : ∃ a, IsLUB {t | Fin.snoc y t ∈ C} a := ⟨a, h⟩
  simp only [fiberLUB, hex, ↓reduceDIte]
  exact hex.choose_spec.unique h

theorem definableFun_fiberGLB {n : ℕ} {C : Set (Fin (n + 1) → K)} (hC : A.Definable L C) :
    A.DefinableFun L (fiberGLB C) := by
  classical
  unfold Set.DefinableFun
  have hglb := definable_isGLB_fiber F hF hC (some : Fin n → Option (Fin n)) none
  have hno : A.Definable L {w : Option (Fin n) → K |
      ∀ r, ¬ IsGLB {t | Fin.snoc (w ∘ some) t ∈ C} r} := by
    apply definable_forall_one
    have := definable_isGLB_fiber F hF hC (Sum.inl ∘ some : Fin n → Option (Fin n) ⊕ Unit)
      (.inr ())
    convert this.compl using 1
    ext u
    exact Iff.rfl
  have hzero := (Set.DefinableFun.proj (A := A) L (i := (none : Option (Fin n)))).ofPred_eq
    (fieldDefinableFun_zero F hF)
  convert hglb.union (hno.inter hzero) using 1
  ext w
  simp only [Function.tupleGraph, mem_ofPred_eq, mem_union, mem_inter_iff]
  by_cases hex : ∃ a, IsGLB {t | Fin.snoc (w ∘ some) t ∈ C} a
  · obtain ⟨a, ha⟩ := hex
    rw [fiberGLB_eq ha]
    constructor
    · rintro rfl
      exact Or.inl ha
    · rintro (h | ⟨h, _⟩)
      · exact ha.unique h
      · exact absurd ha (h a)
  · have hno' : ∀ r, ¬ IsGLB {t | Fin.snoc (w ∘ some) t ∈ C} r := fun r hr => hex ⟨r, hr⟩
    have : fiberGLB C (w ∘ some) = 0 := by simp [fiberGLB, hex]
    rw [this]
    constructor
    · intro h
      exact Or.inr ⟨hno', h.symm⟩
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (hno' _)
      · exact h.symm

theorem definableFun_fiberLUB {n : ℕ} {C : Set (Fin (n + 1) → K)} (hC : A.Definable L C) :
    A.DefinableFun L (fiberLUB C) := by
  classical
  unfold Set.DefinableFun
  have hlub := definable_isLUB_fiber F hF hC (some : Fin n → Option (Fin n)) none
  have hno : A.Definable L {w : Option (Fin n) → K |
      ∀ r, ¬ IsLUB {t | Fin.snoc (w ∘ some) t ∈ C} r} := by
    apply definable_forall_one
    have := definable_isLUB_fiber F hF hC (Sum.inl ∘ some : Fin n → Option (Fin n) ⊕ Unit)
      (.inr ())
    convert this.compl using 1
    ext u
    exact Iff.rfl
  have hzero := (Set.DefinableFun.proj (A := A) L (i := (none : Option (Fin n)))).ofPred_eq
    (fieldDefinableFun_zero F hF)
  convert hlub.union (hno.inter hzero) using 1
  ext w
  simp only [Function.tupleGraph, mem_ofPred_eq, mem_union, mem_inter_iff]
  by_cases hex : ∃ a, IsLUB {t | Fin.snoc (w ∘ some) t ∈ C} a
  · obtain ⟨a, ha⟩ := hex
    rw [fiberLUB_eq ha]
    constructor
    · rintro rfl
      exact Or.inl ha
    · rintro (h | ⟨h, _⟩)
      · exact ha.unique h
      · exact absurd ha (h a)
  · have hno' : ∀ r, ¬ IsLUB {t | Fin.snoc (w ∘ some) t ∈ C} r := fun r hr => hex ⟨r, hr⟩
    have : fiberLUB C (w ∘ some) = 0 := by simp [fiberLUB, hex]
    rw [this]
    constructor
    · intro h
      exact Or.inr ⟨hno', h.symm⟩
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (hno' _)
      · exact h.symm

end Bounds

/-! ### One cell -/

section OneCell

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language} [L.Structure K] {B : Set K}
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)

/-- The partial derivatives of `φ` exist at `y`. -/
@[expose]
def PartialsExist {n : ℕ} (φ : (Fin n → K) → K) (y : Fin n → K) : Prop :=
  ∀ j, ∃ d, HasOrderDerivativeAt (fun t => φ (Function.update y j t)) (y j) d

include hF in
omit [TopologicalSpace K] [OrderTopology K] in
theorem definable_partialsExist {n : ℕ} {φ : (Fin n → K) → K} (hφ : B.DefinableFun L φ) :
    B.Definable L {y | PartialsExist φ y} := by
  have := definable_iInter_of_finite fun j : Fin n =>
    definable_exists_orderPartial F hF φ hφ j
  convert this using 1
  ext y
  simp [PartialsExist]

/-- Generic smoothness: the partial derivatives of a definable function exist on a dense open
set. -/
theorem exists_dense_partialsExist (smooth : HasOMinimalGenericSmoothness L K) {n : ℕ}
    {φ : (Fin n → K) → K} (hφ : (univ : Set K).DefinableFun L φ) :
    ∃ V : Set (Fin n → K), IsOpen V ∧ interior Vᶜ = ∅ ∧ ∀ y ∈ V, PartialsExist φ y := by
  obtain ⟨V, -, hVopen, hVint, ⟨J⟩⟩ := smooth 1 (fun y (_ : Fin 1) => φ y) (fun _ => hφ)
  refine ⟨V, hVopen, hVint, fun y hy j => ⟨J.entry [j] y 0, ?_⟩⟩
  have h := J.derivative [] (by simp) y hy j 0
  rw [J.base] at h
  exact h

omit [Field K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- The fiber of a band over a point of its base. -/
theorem fiber_bandOver {n : ℕ} {C : Set (Fin n → K)} {f : (Fin n → K) → K}
    {hi : Option ((Fin n → K) → K)} {y : Fin n → K} (hy : y ∈ C) :
    {t | Fin.snoc y t ∈ bandOver C (some f) hi} = {t | f y < t ∧ ∀ g ∈ hi, t < g y} := by
  ext t
  simp only [bandOver, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Option.mem_def,
    Option.some.injEq, forall_eq', hy, true_and]

omit [TopologicalSpace K] [OrderTopology K] in
theorem isGLB_fiber_bandOver {n : ℕ} {C : Set (Fin n → K)} {f : (Fin n → K) → K}
    {hi : Option ((Fin n → K) → K)} (hlohi : ∀ g ∈ hi, ∀ x ∈ C, f x < g x)
    {y : Fin n → K} (hy : y ∈ C) :
    IsGLB {t | Fin.snoc y t ∈ bandOver C (some f) hi} (f y) := by
  rw [fiber_bandOver hy]
  cases hi with
  | none =>
    convert isGLB_Ioi (a := f y) using 1
    ext t
    simp
  | some g =>
    convert isGLB_Ioo (hlohi g rfl y hy) using 1
    ext t
    simp

omit [TopologicalSpace K] [OrderTopology K] in
theorem isLUB_fiber_bandOver {n : ℕ} {C : Set (Fin n → K)} {f g : (Fin n → K) → K}
    (hlohi : ∀ x ∈ C, f x < g x) {y : Fin n → K} (hy : y ∈ C) :
    IsLUB {t | Fin.snoc y t ∈ bandOver C (some f) (some g)} (g y) := by
  rw [fiber_bandOver hy]
  convert isLUB_Ioo (hlohi y hy) using 1
  ext t
  simp

omit [TopologicalSpace K] [OrderTopology K] in
/-- A band in the positive orthant has a lower bound. -/
theorem band_lower_isSome {n : ℕ} {C : Set (Fin n → K)} {lo hi : Option ((Fin n → K) → K)}
    (hpos : ∀ x ∈ bandOver C lo hi, ∀ i, 0 < x i) (hne : (bandOver C lo hi).Nonempty) :
    ∃ f, lo = some f := by
  cases lo with
  | some f => exact ⟨f, rfl⟩
  | none =>
    exfalso
    obtain ⟨x, hxC, -, hxhi⟩ := hne
    let t := min (x (Fin.last n)) 0 - 1
    have ht : t < x (Fin.last n) := by
      have := min_le_left (x (Fin.last n)) 0
      simp only [t]
      linarith
    have hmem : Fin.snoc (Fin.init x) t ∈ bandOver C none hi := by
      refine ⟨by simpa using hxC, by simp, fun g hg => ?_⟩
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact ht.trans (hxhi g hg)
    have := hpos _ hmem (Fin.last n)
    simp only [Fin.snoc_last] at this
    have h0 := min_le_right (x (Fin.last n)) 0
    simp only [t] at this
    linarith

include hF in
/-- On one cell of the positive orthant: a definable involution of the cell, the identity on a
cell with empty interior and the reflection of the last coordinate on an open cell, whose partial
derivatives exist and have negative determinant outside a definable set with empty interior. -/
theorem cell_reflection (smooth : HasOMinimalGenericSmoothness L K) {n : ℕ}
    {C : Set (Fin (n + 1) → K)} (hCdef : B.Definable L C) (hC : IsOMinimalCell L (n + 1) C)
    (hpos : ∀ x ∈ C, ∀ i, 0 < x i) :
    ∃ (Rc : (Fin (n + 1) → K) → Fin (n + 1) → K) (Ec : Set (Fin (n + 1) → K)),
      (∀ x ∈ C, Rc x ∈ C) ∧ (∀ x ∈ C, Rc (Rc x) = x) ∧ B.DefinableMap L Rc ∧
      B.Definable L Ec ∧ interior Ec = ∅ ∧
      ∀ x ∈ C, x ∉ Ec → IsOpen C ∧ ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
        (∀ i j, IntegrationTCVF.Section2.HasOrderDerivAt
          (fun t => Rc (Function.update x j t) i) (D i j) (x j)) ∧ D.det < 0 := by
  classical
  by_cases hgood : IsOpen C ∧ C.Nonempty
  swap
  · -- the identity, with the whole cell as exceptional set
    refine ⟨id, C, fun x hx => hx, fun x _ => rfl, fun i => Set.DefinableFun.proj L, hCdef,
      ?_, fun x hx hx' => absurd hx hx'⟩
    rcases IsOMinimalCell.isOpen_or_interior_eq_empty hC with h | h
    · by_cases hne : C.Nonempty
      · exact absurd ⟨h, hne⟩ hgood
      · rw [not_nonempty_iff_eq_empty.mp hne, interior_empty]
    · exact h
  obtain ⟨hopen, hne⟩ := hgood
  obtain ⟨C', lo, hi, rfl, -, hC'open, hlo, hhi, hlohi⟩ := IsOMinimalCell.exists_band hC hopen hne
  obtain ⟨f, rfl⟩ := band_lower_isSome hpos hne
  set C := bandOver C' (some f) hi with hCdefn
  let fb := fiberGLB C
  let gb := fiberLUB C
  let hib : Option ((Fin n → K) → K) := hi.map fun _ => gb
  have hfb (y : Fin n → K) (hy : y ∈ C') : fb y = f y :=
    fiberGLB_eq (isGLB_fiber_bandOver (fun g hg => hlohi f rfl g hg) hy)
  have hgb (g : (Fin n → K) → K) (hg : g ∈ hi) (y : Fin n → K) (hy : y ∈ C') : gb y = g y := by
    obtain rfl : hi = some g := hg
    exact fiberLUB_eq (isLUB_fiber_bandOver (fun x hx => hlohi f rfl g rfl x hx) hy)
  have hCb : C = bandOver C' (some fb) hib := by
    ext x
    simp only [C, bandOver, mem_ofPred_eq, Option.mem_def, Option.some.injEq, forall_eq', hib]
    constructor
    · rintro ⟨hx, hxlo, hxhi⟩
      refine ⟨hx, by rw [hfb _ hx]; exact hxlo, fun g hg => ?_⟩
      obtain ⟨g', hg', rfl⟩ := Option.mem_map.mp hg
      rw [hgb g' hg' _ hx]
      exact hxhi g' hg'
    · rintro ⟨hx, hxlo, hxhi⟩
      refine ⟨hx, by rw [← hfb _ hx]; exact hxlo, fun g hg => ?_⟩
      rw [← hgb g hg _ hx]
      exact hxhi gb (Option.mem_map.mpr ⟨g, hg, rfl⟩)
  have hfbdef : B.DefinableFun L fb := definableFun_fiberGLB F hF hCdef
  have hgbdef : B.DefinableFun L gb := definableFun_fiberLUB F hF hCdef
  -- the exceptional set: the partial derivatives of a bound fail to exist
  let Ec : Set (Fin (n + 1) → K) :=
    C ∩ {x | ¬ PartialsExist fb (Fin.init x) ∨ (hi.isSome ∧ ¬ PartialsExist gb (Fin.init x))}
  have hinitmap : B.DefinableMap L (fun x : Fin (n + 1) → K => Fin.init x) :=
    fun i => Set.DefinableFun.proj L
  have hEcdef : B.Definable L Ec := by
    have h1 := (definable_partialsExist F hF hfbdef).preimage_map hinitmap
    have h2 := (definable_partialsExist F hF hgbdef).preimage_map hinitmap
    refine hCdef.inter ?_
    by_cases hs : hi.isSome
    · convert h1.compl.union h2.compl using 1
      ext x
      simp [hs]
    · convert h1.compl using 1
      ext x
      simp [hs]
  -- reflection map
  let Rc : (Fin (n + 1) → K) → Fin (n + 1) → K := reflectLast fb hib
  have hRcdef : B.DefinableMap L Rc := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · have hlast : B.DefinableFun L (fun x : Fin (n + 1) → K => x (Fin.last n)) :=
        Set.DefinableFun.proj L
      have hfbx : B.DefinableFun L (fun x : Fin (n + 1) → K => fb (Fin.init x)) :=
        hfbdef.comp hinitmap
      have hgbx : B.DefinableFun L (fun x : Fin (n + 1) → K => gb (Fin.init x)) :=
        hgbdef.comp hinitmap
      cases hi with
      | none =>
        have := fieldDefinableFun_add F hF hfbx
          (fieldDefinableFun_inv F hF (fieldDefinableFun_sub F hF hlast hfbx))
        simpa [Rc, reflectLast, bandReflect, hib] using this
      | some g =>
        have := fieldDefinableFun_sub F hF (fieldDefinableFun_add F hF hfbx hgbx) hlast
        simpa [Rc, reflectLast, bandReflect, hib] using this
    · have : B.DefinableFun L (fun x : Fin (n + 1) → K => x i'.castSucc) :=
        Set.DefinableFun.proj L
      simpa [Rc, reflectLast_castSucc] using this
  refine ⟨Rc, Ec, fun x hx => ?_, fun x hx => ?_, hRcdef, hEcdef, ?_, fun x hx hxE => ⟨hopen, ?_⟩⟩
  · rw [hCb] at hx ⊢
    exact reflectLast_mem hx
  · rw [hCb] at hx
    exact reflectLast_reflectLast hx
  · -- interior: generic smoothness of the bounds
    obtain ⟨Vf, hVfopen, hVfint, hVf⟩ := exists_dense_partialsExist smooth
      (hfbdef.mono (subset_univ B))
    obtain ⟨Vg, hVgopen, hVgint, hVg⟩ := exists_dense_partialsExist smooth
      (hgbdef.mono (subset_univ B))
    have hdense : Dense (Vf ∩ Vg) := by
      have hf' : Dense Vf := by
        rw [dense_iff_closure_eq, ← compl_compl (closure Vf), ← interior_compl, hVfint,
          compl_empty]
      have hg' : Dense Vg := by
        rw [dense_iff_closure_eq, ← compl_compl (closure Vg), ← interior_compl, hVgint,
          compl_empty]
      exact hf'.inter_of_isOpen_left hg' hVfopen
    have hsub : Ec ⊆ (fun x : Fin (n + 1) → K => Fin.init x) ⁻¹' (Vf ∩ Vg)ᶜ := by
      rintro x ⟨-, hx⟩ ⟨hxf, hxg⟩
      rcases hx with h | ⟨_, h⟩
      · exact h (hVf _ hxf)
      · exact h (hVg _ hxg)
    by_contra hne'
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    have hopenimg := isOpenMap_init _ (isOpen_interior (s := Ec))
    have hmem : Fin.init x ∈ (fun x : Fin (n + 1) → K => Fin.init x) '' interior Ec :=
      ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzV⟩ := hdense.inter_open_nonempty _ hopenimg ⟨_, hmem⟩
    obtain ⟨w, hw, rfl⟩ := hz
    exact hsub (interior_subset hw) hzV
  · -- partial derivatives off the exceptional set
    have hxC := hx
    rw [hCb] at hxC
    have hs : fb (Fin.init x) < x (Fin.last n) := hxC.2.1 fb rfl
    have hpf : PartialsExist fb (Fin.init x) := by
      by_contra h
      exact hxE ⟨hx, Or.inl h⟩
    refine hasPartials_reflectLast hs (fun j => ?_) (fun g hg j => ?_)
    · obtain ⟨d, hd⟩ := hpf j
      exact ⟨d, IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr hd⟩
    · obtain ⟨g', hg', rfl⟩ := Option.mem_map.mp hg
      have hpg : PartialsExist gb (Fin.init x) := by
        by_contra h
        exact hxE ⟨hx, Or.inr ⟨Option.isSome_iff_exists.mpr ⟨g', hg'⟩, h⟩⟩
      obtain ⟨d, hd⟩ := hpg j
      exact ⟨d, IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr hd⟩

end OneCell

/-! ### Cell decomposition and the global reflection -/

section Global

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language} [L.Structure K]

variable (L) in
/-- Cell decomposition over the parameters `B` (van den Dries, *Tame topology and o-minimal
structures*, Chapter 3, (2.11)), for the cells of the first paper (`IsOMinimalCell`): every
`B`-definable set is a finite disjoint union of `B`-definable cells. -/
@[expose]
def HasCellDecomposition (B : Set K) : Prop :=
  ∀ {n : ℕ} (X : Set (Fin n → K)), B.Definable L X →
    ∃ (m : ℕ) (C : Fin m → Set (Fin n → K)), (∀ i, B.Definable L (C i)) ∧
      (∀ i, IsOMinimalCell L n (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = X

variable {B : Set K} (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)

include hF in
/-- Every definable set in the positive orthant of `K^{n+1}` has a definable involution whose
partial derivatives exist and have negative determinant outside finitely many definable sets
with empty interior. -/
theorem exists_orientation_reversal (cells : HasCellDecomposition L B)
    (smooth : HasOMinimalGenericSmoothness L K) {n : ℕ} (X : Set (Fin (n + 1) → K))
    (hX : B.Definable L X) (hpos : ∀ x ∈ X, ∀ i, 0 < x i) :
    ∃ (R : (Fin (n + 1) → K) → Fin (n + 1) → K) (m : ℕ) (E : Fin m → Set (Fin (n + 1) → K)),
      (∀ x ∈ X, R x ∈ X) ∧ (∀ x ∈ X, R (R x) = x) ∧
      B.Definable L {w : Fin (n + 1) ⊕ Fin (n + 1) → K |
        w ∘ Sum.inl ∈ X ∧ ∀ j, w (Sum.inr j) = R (w ∘ Sum.inl) j} ∧
      (∀ i, B.Definable L (E i) ∧ interior (E i) = ∅) ∧
      ∀ x ∈ X, (∀ i, x ∉ E i) → ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
        (∀ i j, IntegrationTCVF.Section2.HasOrderDerivAt
          (fun t => R (Function.update x j t) i) (D i j) (x j)) ∧ D.det < 0 := by
  classical
  obtain ⟨m, C, hCdef, hCcell, hdisj, hcover⟩ := cells X hX
  have hCX (i : Fin m) : C i ⊆ X := hcover ▸ subset_iUnion C i
  choose Rc Ec hmem hinv hRdef hEdef hEint hpart using fun i =>
    cell_reflection F hF smooth (hCdef i) (hCcell i) (fun x hx => hpos x (hCX i hx))
  have hunique {i j : Fin m} {x : Fin (n + 1) → K} (hi : x ∈ C i) (hj : x ∈ C j) : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hi hj
  let R : (Fin (n + 1) → K) → Fin (n + 1) → K := fun x =>
    if h : ∃ i, x ∈ C i then Rc h.choose x else x
  have hR {i : Fin m} {x : Fin (n + 1) → K} (hx : x ∈ C i) : R x = Rc i x := by
    have h : ∃ i, x ∈ C i := ⟨i, hx⟩
    simp only [R, h, ↓reduceDIte]
    rw [hunique h.choose_spec hx]
  have hXC {x : Fin (n + 1) → K} (hx : x ∈ X) : ∃ i, x ∈ C i := by
    rw [← hcover] at hx
    exact mem_iUnion.mp hx
  refine ⟨R, m, Ec, fun x hx => ?_, fun x hx => ?_, ?_, fun i => ⟨hEdef i, hEint i⟩,
    fun x hx hxE => ?_⟩
  · obtain ⟨i, hi⟩ := hXC hx
    rw [hR hi]
    exact hCX i (hmem i x hi)
  · obtain ⟨i, hi⟩ := hXC hx
    rw [hR hi, hR (hmem i x hi), hinv i x hi]
  · have hpiece (i : Fin m) : B.Definable L {w : Fin (n + 1) ⊕ Fin (n + 1) → K |
        w ∘ Sum.inl ∈ C i ∧ ∀ j, w (Sum.inr j) = Rc i (w ∘ Sum.inl) j} := by
      have hin : B.DefinableMap L (fun w : Fin (n + 1) ⊕ Fin (n + 1) → K => w ∘ Sum.inl) :=
        fun j => Set.DefinableFun.proj L
      have := definable_iInter_of_finite fun j : Fin (n + 1) =>
        (Set.DefinableFun.proj (A := B) L (i := (Sum.inr j : Fin (n + 1) ⊕ Fin (n + 1)))).ofPred_eq
          ((hRdef i j).comp hin)
      have hset : {w : Fin (n + 1) ⊕ Fin (n + 1) → K | w ∘ Sum.inl ∈ C i ∧
          ∀ j, w (Sum.inr j) = Rc i (w ∘ Sum.inl) j} =
          (fun w : Fin (n + 1) ⊕ Fin (n + 1) → K => w ∘ Sum.inl) ⁻¹' C i ∩
            ⋂ j, {v | v (Sum.inr j) = Rc i (v ∘ Sum.inl) j} := by
        ext w
        simp
      rw [hset]
      exact ((hCdef i).preimage_comp Sum.inl).inter this
    convert definable_iUnion_of_finite hpiece using 1
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hw, hj⟩
      obtain ⟨i, hi⟩ := hXC hw
      exact ⟨i, hi, fun j => (hj j).trans (by rw [hR hi])⟩
    · rintro ⟨i, hi, hj⟩
      exact ⟨hCX i hi, fun j => (hj j).trans (by rw [hR hi])⟩
  · obtain ⟨i, hi⟩ := hXC hx
    obtain ⟨hopen, D, hD, hdet⟩ := hpart i x hi (hxE i)
    refine ⟨D, fun i' j => ?_, hdet⟩
    refine hasOrderDerivAt_congr_nhds (hD i' j) ?_
    have hcont : Continuous (fun t : K => Function.update x j t) :=
      continuous_const.update j continuous_id
    have hnhds : (fun t : K => Function.update x j t) ⁻¹' C i ∈ 𝓝 (x j) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hopen.mem_nhds hi)
    filter_upwards [hnhds] with t ht
    rw [hR ht]

end Global

end IntegrationTCVF.Section3
