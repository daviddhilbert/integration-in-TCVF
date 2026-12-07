module

public import TCVFSection3.ResidueReflections
public import TCVFSection2.CurveLimits
public import Section3.RegularOrientation
import all Section3.RegularOrientation

/-!
# Open cells are definably connected

In an o-minimal ordered field (`IsOMinimal`: every definable set of the line is a finite union of
points and open intervals), a definable subset of an open interval that is open and closed in it
is empty or the whole interval (`dichotomy_of_isClopen`): otherwise the supremum of the points up
to which it contains the interval would be a boundary point. By induction on the cell, an open cell
is definably connected in the sense of the first paper (`DefinablyConnectedDomain`): a definable
set that is open and closed in the cell contains every fiber it meets, and its projection is open
and closed in the base (`definablyConnectedDomain_of_cell`). Open cells on which a definable map is
continuous (`exists_continuous_cells`) are the setting of Peterzil–Starchenko's orientation theorem;
the orientation of residue bijections in this section (`cls_res_eq_of_bijection`) uses instead the
Jacobian sign pieces (`HasJacobianSignPieces`), which need neither cells nor connectedness.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set Filter
open scoped Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language} [L.Structure K]
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)

omit [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
include hF in
theorem definable₁_le_const {A : Set K} {a : K} (ha : a ∈ A) :
    A.Definable L {v : Fin 1 → K | a ≤ v 0} :=
  definable_le_of_fun F hF (L.definableFun_const _ ha) (Set.DefinableFun.proj L)

omit [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
include hF in
theorem definable₁_le_const' {A : Set K} {a : K} (ha : a ∈ A) :
    A.Definable L {v : Fin 1 → K | v 0 ≤ a} :=
  definable_le_of_fun F hF (Set.DefinableFun.proj L) (L.definableFun_const _ ha)

/-- A relatively open set contains an interval around each of its points in an open set. -/
theorem exists_Ioo_of_isOpen_preimage {I B : Set K} (hIo : IsOpen I)
    (hB : IsOpen ((Subtype.val : I → K) ⁻¹' B)) {z : K} (hzI : z ∈ I) (hzB : z ∈ B) :
    ∃ δ > 0, ∀ t, z - δ < t → t < z + δ → t ∈ I ∧ t ∈ B := by
  obtain ⟨W, hW, hWB⟩ := isOpen_induced_iff.mp hB
  have hzW : z ∈ W := by
    have : (⟨z, hzI⟩ : I) ∈ (Subtype.val : I → K) ⁻¹' W := by
      rw [hWB]
      exact hzB
    exact this
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (hW.mem_nhds hzW) (hIo.mem_nhds hzI))
  refine ⟨min (z - l) (u - z), lt_min (sub_pos.mpr hl) (sub_pos.mpr hu), fun t h1 h2 => ?_⟩
  have ht := hlu ⟨by linarith [min_le_left (z - l) (u - z)],
    by linarith [min_le_right (z - l) (u - z)]⟩
  refine ⟨ht.2, ?_⟩
  have : (⟨t, ht.2⟩ : I) ∈ (Subtype.val : I → K) ⁻¹' W := ht.1
  rw [hWB] at this
  exact this

include hF in
/-- The core of the dichotomy: a relatively clopen definable set cannot contain `x` and miss a
larger point `y` of an order-connected open set. -/
theorem false_of_isClopen_lt (hom : IsOMinimal (K := K) L) {I B : Set K} (hI : I.OrdConnected)
    (hIo : IsOpen I) (hB : (univ : Set K).Definable₁ L B)
    (hcl : IsClopen ((Subtype.val : I → K) ⁻¹' B)) {x y : K} (hxI : x ∈ I) (hxB : x ∈ B)
    (hyI : y ∈ I) (hyB : y ∉ B) (hxy : x < y) : False := by
  classical
  let T : Set K := {t | x ≤ t ∧ t ≤ y ∧ ∀ s, x ≤ s → s ≤ t → s ∈ B}
  have hT : (univ : Set K).Definable₁ L T := by
    let Good : Set (Fin 1 ⊕ Fin 1 → K) :=
      {w | ¬ x ≤ w (.inr 0) ∨ ¬ w (.inr 0) ≤ w (.inl 0) ∨ w (.inr 0) ∈ B}
    have hGood : (univ : Set K).Definable L Good :=
      ((definable₁_le_const F hF (mem_univ x)).preimage_comp
        (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 1))).compl.union
        ((definable_le_of_fun F hF (Set.DefinableFun.proj L) (Set.DefinableFun.proj L)).compl.union
          (hB.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 1))))
    have hall := Set.Definable.forall_of_finite hGood
    have h := ((definable₁_le_const F hF (mem_univ x)).inter
      (definable₁_le_const' F hF (mem_univ y))).inter hall
    unfold Set.Definable₁
    convert h using 1
    ext v
    simp only [T, Good, mem_ofPred_eq, mem_inter_iff, Sum.elim_inr, Sum.elim_inl, not_le]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun u => ?_⟩
      by_cases hu1 : x ≤ u 0
      · by_cases hu2 : u 0 ≤ v 0
        · exact Or.inr (Or.inr (h3 _ hu1 hu2))
        · exact Or.inr (Or.inl (not_le.mp hu2))
      · exact Or.inl (not_le.mp hu1)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun s hs1 hs2 => ?_⟩
      rcases h3 (fun _ => s) with h | h | h
      · exact absurd hs1 (not_le.mpr h)
      · exact absurd hs2 (not_le.mpr h)
      · exact h
  have hxT : x ∈ T := ⟨le_rfl, hxy.le, fun s h1 h2 => le_antisymm h2 h1 ▸ hxB⟩
  obtain ⟨s₀, hs₀⟩ := IntegrationTCVF.Section2.exists_isLUB_of_isOMinimal hom hT ⟨x, hxT⟩ ⟨y, fun t ht => ht.2.1⟩
  have hxs : x ≤ s₀ := hs₀.1 hxT
  have hsy : s₀ ≤ y := hs₀.2 fun t ht => ht.2.1
  have hsI : s₀ ∈ I := hI.out hxI hyI ⟨hxs, hsy⟩
  have below (t : K) (h1 : x ≤ t) (h2 : t < s₀) : t ∈ B := by
    obtain ⟨t', ht', htt'⟩ := (lt_isLUB_iff hs₀).mp h2
    exact ht'.2.2 t h1 htt'.le
  by_cases hsB : s₀ ∈ B
  · have hsy' : s₀ < y := lt_of_le_of_ne hsy fun h => hyB (h ▸ hsB)
    obtain ⟨δ, hδ, hball⟩ := exists_Ioo_of_isOpen_preimage hIo hcl.isOpen hsI hsB
    set t := min (s₀ + δ / 2) ((s₀ + y) / 2) with htdef
    have hst : s₀ < t := lt_min (by linarith) (by linarith)
    have hty : t ≤ y := (min_le_right _ _).trans (by linarith)
    have htT : t ∈ T := by
      refine ⟨hxs.trans hst.le, hty, fun s h1 h2 => ?_⟩
      rcases lt_or_ge s s₀ with h | h
      · exact below s h1 h
      · exact (hball s (by linarith) (by linarith [min_le_left (s₀ + δ / 2) ((s₀ + y) / 2)])).2
    exact absurd (hs₀.1 htT) (not_le.mpr hst)
  · have hxs' : x < s₀ := lt_of_le_of_ne hxs fun h => hsB (h ▸ hxB)
    have hcompl : IsOpen ((Subtype.val : I → K) ⁻¹' Bᶜ) := by
      rw [preimage_compl]
      exact hcl.isClosed.isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := exists_Ioo_of_isOpen_preimage hIo hcompl hsI hsB
    set t := max x (s₀ - δ / 2) with htdef
    have hts : t < s₀ := max_lt hxs' (by linarith)
    have htB := below t (le_max_left _ _) hts
    exact (hball t (by linarith [le_max_right x (s₀ - δ / 2)]) (by linarith)).2 htB

include hF in
/-- **A definable subset of an order-connected open set of the line that is open and closed in it
is empty or everything.** -/
theorem dichotomy_of_isClopen (hom : IsOMinimal (K := K) L) {I B : Set K} (hI : I.OrdConnected)
    (hIo : IsOpen I) (hB : (univ : Set K).Definable₁ L B)
    (hcl : IsClopen ((Subtype.val : I → K) ⁻¹' B)) : Disjoint I B ∨ I ⊆ B := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnd, hns⟩ := hcon
  obtain ⟨x, hxI, hxB⟩ := not_disjoint_iff.mp hnd
  obtain ⟨y, hyI, hyB⟩ := not_subset.mp hns
  rcases lt_or_gt_of_ne (fun h : x = y => hyB (h ▸ hxB)) with hxy | hyx
  · exact false_of_isClopen_lt F hF hom hI hIo hB hcl hxI hxB hyI hyB hxy
  · have hBc : (univ : Set K).Definable₁ L Bᶜ := by
      unfold Set.Definable₁ at hB ⊢
      exact hB.compl
    have hclc : IsClopen ((Subtype.val : I → K) ⁻¹' Bᶜ) := by
      rw [preimage_compl]
      exact hcl.compl
    exact false_of_isClopen_lt F hF hom hI hIo hBc hclc hyI hyB hxI (not_not.mpr hxB) hyx

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- Appending a coordinate to a fixed point is a definable map. -/
theorem definableMap_snoc_const {A : Set K} {n : ℕ} (y : Fin n → K) (hy : ∀ i, y i ∈ A) :
    A.DefinableMap L (fun v : Fin 1 → K => (Fin.snoc y (v 0) : Fin (n + 1) → K)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact Set.DefinableFun.proj L
  · simp only [Fin.snoc_castSucc]
    exact L.definableFun_const _ (hy j)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem continuous_snoc_left {n : ℕ} (t : K) :
    Continuous (fun y : Fin n → K => (Fin.snoc y t : Fin (n + 1) → K)) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_const
  · simp only [Fin.snoc_castSucc]
    exact continuous_apply j

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem continuous_snoc_right {n : ℕ} (y : Fin n → K) :
    Continuous (fun t : K => (Fin.snoc y t : Fin (n + 1) → K)) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_id
  · simp only [Fin.snoc_castSucc]
    exact continuous_const

/-- The fiber of a band over a point of its base. -/
@[expose]
def bandFiber {n : ℕ} (lo hi : Option ((Fin n → K) → K)) (y : Fin n → K) : Set K :=
  {t | (∀ f ∈ lo, f y < t) ∧ (∀ g ∈ hi, t < g y)}

omit [Field K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem snoc_mem_bandOver {n : ℕ} {C : Set (Fin n → K)} {lo hi : Option ((Fin n → K) → K)}
    {y : Fin n → K} {t : K} :
    (Fin.snoc y t : Fin (n + 1) → K) ∈ bandOver C lo hi ↔ y ∈ C ∧ t ∈ bandFiber lo hi y := by
  simp [bandOver, bandFiber, Fin.init_snoc, Fin.snoc_last]

omit [Field K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem bandFiber_ordConnected {n : ℕ} (lo hi : Option ((Fin n → K) → K)) (y : Fin n → K) :
    (bandFiber lo hi y).OrdConnected := by
  refine ⟨fun a ha b hb t ht => ⟨fun f hf => ?_, fun g hg => ?_⟩⟩
  · exact lt_of_lt_of_le (ha.1 f hf) ht.1
  · exact lt_of_le_of_lt ht.2 (hb.2 g hg)

omit [Field K] [IsStrictOrderedRing K] in
theorem bandFiber_isOpen {n : ℕ} (lo hi : Option ((Fin n → K) → K)) (y : Fin n → K) :
    IsOpen (bandFiber lo hi y) := by
  have h1 : IsOpen {t : K | ∀ f ∈ lo, f y < t} := by
    cases lo with
    | none => simp
    | some f =>
      have : {t : K | ∀ f' ∈ some f, f' y < t} = Ioi (f y) := by
        ext t
        simp
      rw [this]
      exact isOpen_Ioi
  have h2 : IsOpen {t : K | ∀ g ∈ hi, t < g y} := by
    cases hi with
    | none => simp
    | some g =>
      have : {t : K | ∀ g' ∈ some g, t < g' y} = Iio (g y) := by
        ext t
        simp
      rw [this]
      exact isOpen_Iio
  exact h1.inter h2

omit [TopologicalSpace K] [OrderTopology K] in
theorem bandFiber_nonempty {n : ℕ} {lo hi : Option ((Fin n → K) → K)} {y : Fin n → K}
    (h : ∀ f ∈ lo, ∀ g ∈ hi, f y < g y) : (bandFiber lo hi y).Nonempty := by
  cases lo with
  | none =>
    cases hi with
    | none => exact ⟨0, by simp [bandFiber]⟩
    | some g => exact ⟨g y - 1, by simp [bandFiber]⟩
  | some f =>
    cases hi with
    | none => exact ⟨f y + 1, by simp [bandFiber]⟩
    | some g =>
      have hfg := h f rfl g rfl
      refine ⟨(f y + g y) / 2, fun f' hf' => ?_, fun g' hg' => ?_⟩
      · simp only [Option.mem_def, Option.some.injEq] at hf'
        subst hf'
        linarith
      · simp only [Option.mem_def, Option.some.injEq] at hg'
        subst hg'
        linarith

omit [Field K] [IsStrictOrderedRing K] in
/-- The points of the base over which a relatively open set of a band meets the fiber form an
open set. -/
theorem isOpen_base_of_isOpen {n : ℕ} {C : Set (Fin n → K)} (hC : IsOpen C)
    {lo hi : Option ((Fin n → K) → K)} (hlo : ∀ f ∈ lo, ContinuousOn f C)
    (hhi : ∀ g ∈ hi, ContinuousOn g C) {D : Set (Fin (n + 1) → K)}
    (hD : IsOpen ((Subtype.val : bandOver C lo hi → _) ⁻¹' D)) :
    IsOpen {y | y ∈ C ∧ ∃ t ∈ bandFiber lo hi y, (Fin.snoc y t : Fin (n + 1) → K) ∈ D} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hyC, t, ht, htD⟩
  obtain ⟨W, hW, hWD⟩ := isOpen_induced_iff.mp hD
  have hband : (Fin.snoc y t : Fin (n + 1) → K) ∈ bandOver C lo hi :=
    snoc_mem_bandOver.mpr ⟨hyC, ht⟩
  have hW' : (Fin.snoc y t : Fin (n + 1) → K) ∈ W := by
    have : (⟨_, hband⟩ : bandOver C lo hi) ∈ (Subtype.val : bandOver C lo hi → _) ⁻¹' W := by
      rw [hWD]
      exact htD
    exact this
  have hN : (fun y' : Fin n → K => (Fin.snoc y' t : Fin (n + 1) → K)) ⁻¹' W ∈ 𝓝 y :=
    (continuous_snoc_left t).continuousAt.preimage_mem_nhds (hW.mem_nhds hW')
  have hlo' : {y' | ∀ f ∈ lo, f y' < t} ∈ 𝓝 y := by
    cases lo with
    | none => simp
    | some f =>
      have hc : ContinuousAt f y := (hlo f rfl).continuousAt (hC.mem_nhds hyC)
      filter_upwards [hc.eventually_lt continuousAt_const (ht.1 f rfl)] with y' hy' f' hf'
      simp only [Option.mem_def, Option.some.injEq] at hf'
      subst hf'
      exact hy'
  have hhi' : {y' | ∀ g ∈ hi, t < g y'} ∈ 𝓝 y := by
    cases hi with
    | none => simp
    | some g =>
      have hc : ContinuousAt g y := (hhi g rfl).continuousAt (hC.mem_nhds hyC)
      filter_upwards [continuousAt_const.eventually_lt hc (ht.2 g rfl)] with y' hy' g' hg'
      simp only [Option.mem_def, Option.some.injEq] at hg'
      subst hg'
      exact hy'
  filter_upwards [hC.mem_nhds hyC, hN, hlo', hhi'] with y' h1 h2 h3 h4
  refine ⟨h1, t, ⟨h3, h4⟩, ?_⟩
  have hb' : (Fin.snoc y' t : Fin (n + 1) → K) ∈ bandOver C lo hi :=
    snoc_mem_bandOver.mpr ⟨h1, h3, h4⟩
  have : (⟨_, hb'⟩ : bandOver C lo hi) ∈ (Subtype.val : bandOver C lo hi → _) ⁻¹' W := h2
  rw [hWD] at this
  exact this

include hF in
/-- **An open definable cell of an o-minimal ordered field is definably connected.** -/
theorem definablyConnectedDomain_of_cell (hom : IsOMinimal (K := K) L) :
    ∀ {n : ℕ} {C : Set (Fin n → K)}, IsOMinimalCell L n C → (univ : Set K).Definable L C →
      IsOpen C → DefinablyConnectedDomain L C := by
  intro n C hC
  induction hC with
  | zero =>
    intro _ _
    unfold DefinablyConnectedDomain
    intro B _ _
    by_cases h : (Fin.elim0 : Fin 0 → K) ∈ B
    · right
      intro x _
      rwa [show x = Fin.elim0 from funext fun i => i.elim0]
    · left
      rw [Set.disjoint_left]
      intro x _ hx
      rw [show x = Fin.elim0 from funext fun i => i.elim0] at hx
      exact h hx
  | @graph k C₀ f _ _ _ _ =>
    intro _ hopen
    unfold DefinablyConnectedDomain
    intro B _ _
    left
    have : graphOver C₀ f = ∅ := by
      rw [← hopen.interior_eq]
      exact interior_graphOver C₀ f
    rw [this]
    exact Set.empty_disjoint _
  | @band m C' lo hi hC' hlo hhi hlohi ih =>
    intro hdef hopen
    unfold DefinablyConnectedDomain
    intro B hBdef hcl
    rcases (bandOver C' lo hi).eq_empty_or_nonempty with hemp | hne
    · left
      rw [hemp]
      exact Set.empty_disjoint _
    have hC'open : IsOpen C' := by
      rcases IsOMinimalCell.isOpen_or_interior_eq_empty hC' with h | h
      · exact h
      · have := interior_bandOver_of_interior_eq_empty h lo hi
        rw [hopen.interior_eq] at this
        exact absurd this hne.ne_empty
    let g : Fin (m + 1) → Fin m ⊕ Fin 1 := Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j)
    have hg (w : Fin m ⊕ Fin 1 → K) : w ∘ g = Fin.snoc (w ∘ Sum.inl) (w (Sum.inr 0)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [g]
      · simp [g]
    have hproj (D : Set (Fin (m + 1) → K)) (hD : (univ : Set K).Definable L D) :
        (univ : Set K).Definable L {y : Fin m → K | ∃ t, (Fin.snoc y t : Fin (m + 1) → K) ∈ D} := by
      have h := (hD.preimage_comp g).exists_of_finite (β := Fin 1)
      convert h using 1
      ext y
      simp only [mem_ofPred_eq, mem_preimage, hg, Sum.elim_comp_inl, Sum.elim_inr]
      exact ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨u, hu⟩ => ⟨u 0, hu⟩⟩
    have hfib (y : Fin m → K) (hy : y ∈ C') :
        Disjoint (bandFiber lo hi y) {t | (Fin.snoc y t : Fin (m + 1) → K) ∈ B} ∨
          bandFiber lo hi y ⊆ {t | (Fin.snoc y t : Fin (m + 1) → K) ∈ B} := by
      have hBy : (univ : Set K).Definable₁ L {t | (Fin.snoc y t : Fin (m + 1) → K) ∈ B} :=
        hBdef.preimage_map (definableMap_snoc_const y fun i => mem_univ _)
      let ι : bandFiber lo hi y → bandOver C' lo hi :=
        fun t => ⟨Fin.snoc y t.val, snoc_mem_bandOver.mpr ⟨hy, t.property⟩⟩
      have hι : Continuous ι :=
        ((continuous_snoc_right y).comp continuous_subtype_val).subtype_mk _
      exact dichotomy_of_isClopen F hF hom (bandFiber_ordConnected lo hi y)
        (bandFiber_isOpen lo hi y) hBy (hcl.preimage hι)
    let B' : Set (Fin m → K) := {y | y ∈ C' ∧ ∃ t ∈ bandFiber lo hi y,
      (Fin.snoc y t : Fin (m + 1) → K) ∈ B}
    have hB'eq : B' = {y : Fin m → K | ∃ t, (Fin.snoc y t : Fin (m + 1) → K) ∈ B ∩ bandOver C' lo hi} := by
      ext y
      simp only [B', mem_ofPred_eq, mem_inter_iff, snoc_mem_bandOver]
      exact ⟨fun ⟨h1, t, ht, htB⟩ => ⟨t, htB, h1, ht⟩, fun ⟨t, htB, h1, ht⟩ => ⟨h1, t, ht, htB⟩⟩
    have hB'def : (univ : Set K).Definable L B' := by
      rw [hB'eq]
      exact hproj _ (hBdef.inter hdef)
    have hC'def : (univ : Set K).Definable L C' := by
      have h := hproj _ hdef
      convert h using 1
      ext y
      simp only [mem_ofPred_eq, snoc_mem_bandOver]
      constructor
      · intro hy
        obtain ⟨t, ht⟩ := bandFiber_nonempty (y := y) fun f hf g hg => hlohi f hf g hg y hy
        exact ⟨t, hy, ht⟩
      · rintro ⟨t, hy, -⟩
        exact hy
    have hB'open : IsOpen B' :=
      isOpen_base_of_isOpen hC'open (fun f hf => (hlo f hf).1) (fun g hg => (hhi g hg).1)
        hcl.isOpen
    have hcompl : C' \ B' = {y | y ∈ C' ∧ ∃ t ∈ bandFiber lo hi y,
        (Fin.snoc y t : Fin (m + 1) → K) ∈ Bᶜ} := by
      ext y
      constructor
      · rintro ⟨hy, hno⟩
        obtain ⟨t, ht⟩ := bandFiber_nonempty (y := y) fun f hf g hg => hlohi f hf g hg y hy
        exact ⟨hy, t, ht, fun h => hno ⟨hy, t, ht, h⟩⟩
      · rintro ⟨hy, t, ht, htB⟩
        refine ⟨hy, ?_⟩
        rintro ⟨-, t', ht', ht'B⟩
        rcases hfib y hy with hd | hs
        · exact Set.disjoint_left.mp hd ht' ht'B
        · exact htB (hs ht)
    have hcomplOpen : IsOpen (C' \ B') := by
      rw [hcompl]
      refine isOpen_base_of_isOpen hC'open (fun f hf => (hlo f hf).1) (fun g hg => (hhi g hg).1) ?_
      rw [preimage_compl]
      exact hcl.isClosed.isOpen_compl
    have hclB' : IsClopen ((Subtype.val : C' → _) ⁻¹' B') := by
      refine ⟨?_, hB'open.preimage continuous_subtype_val⟩
      have h : (Subtype.val : C' → _) ⁻¹' B' = ((Subtype.val : C' → _) ⁻¹' (C' \ B'))ᶜ := by
        ext y
        simp
      rw [h]
      exact (hcomplOpen.preimage continuous_subtype_val).isClosed_compl
    rcases ih hC'def hC'open B' hB'def hclB' with hd | hs
    · left
      rw [Set.disjoint_left]
      intro w hw hwB
      have hw' := hw
      rw [← Fin.snoc_init_self w, snoc_mem_bandOver] at hw'
      refine Set.disjoint_left.mp hd hw'.1 ⟨hw'.1, w (Fin.last m), hw'.2, ?_⟩
      rw [Fin.snoc_init_self]
      exact hwB
    · right
      intro w hw
      have hw' := hw
      rw [← Fin.snoc_init_self w, snoc_mem_bandOver] at hw'
      obtain ⟨-, t, ht, htB⟩ := hs hw'.1
      rcases hfib _ hw'.1 with hd | hsub
      · exact absurd htB (Set.disjoint_left.mp hd ht)
      · have := hsub hw'.2
        rw [mem_ofPred_eq, Fin.snoc_init_self] at this
        exact this

end IntegrationTCVF.Section3

/-!
# Definable maps are continuous on the cells of their graphs

A cell contained in the graph of a map, over its first `n` coordinates, is the graph of a map that
is continuous on a cell of `Kⁿ` (`IsOMinimalCell.eq_graph_of_unique`): a band has infinite fibers,
so only graphs of continuous functions occur in its last coordinates. Decomposing the graph of a
definable map into cells therefore partitions its domain into definable cells on each of which the
map is continuous (`exists_continuous_cells`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set Filter
open scoped Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language} [L.Structure K]

/-- The first `n` coordinates of a point of `K^{n + m}`. -/
@[expose]
def prefixPart {n m : ℕ} (w : Fin (n + m) → K) : Fin n → K := fun i => w (Fin.castAdd m i)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem prefixPart_snoc {n m : ℕ} (w : Fin (n + m) → K) (t : K) :
    prefixPart (n := n) (m := m + 1) (Fin.snoc w t : Fin (n + m + 1) → K) = prefixPart w := by
  funext i
  simp only [prefixPart]
  have : (Fin.castAdd (m + 1) i : Fin (n + m + 1)) = (Fin.castAdd m i).castSucc := Fin.ext rfl
  rw [this, Fin.snoc_castSucc]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem prefixPart_append {n m : ℕ} (y : Fin n → K) (z : Fin m → K) :
    prefixPart (Fin.append y z) = y := by
  funext i
  simp [prefixPart, Fin.append_left]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem continuousOn_snoc {X : Type*} [TopologicalSpace X] {m : ℕ} {C : Set X}
    {h : X → Fin m → K} {g : X → K} (hh : ContinuousOn h C) (hg : ContinuousOn g C) :
    ContinuousOn (fun y => (Fin.snoc (h y) (g y) : Fin (m + 1) → K)) C := by
  refine continuousOn_pi.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact hg
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp_continuousOn hh

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem continuousOn_append {n m : ℕ} {C : Set (Fin n → K)} {h : (Fin n → K) → Fin m → K}
    (hh : ContinuousOn h C) : ContinuousOn (fun y => Fin.append y (h y)) C := by
  refine continuousOn_pi.mpr fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (continuous_apply j).continuousOn
  · simp only [Fin.append_right]
    exact (continuous_apply j).comp_continuousOn hh

/-- **A nonempty cell inside the graph of a map over the first `n` coordinates is the graph of a
map continuous on a cell.** -/
theorem IsOMinimalCell.eq_graph_of_unique {n : ℕ} : ∀ {m : ℕ} {D : Set (Fin (n + m) → K)},
    IsOMinimalCell L (n + m) D → D.Nonempty →
    (∀ w ∈ D, ∀ w' ∈ D, prefixPart w = prefixPart w' → w = w') →
    ∃ (C : Set (Fin n → K)) (h : (Fin n → K) → Fin m → K), IsOMinimalCell L n C ∧
      ContinuousOn h C ∧ D = {w | ∃ y ∈ C, w = Fin.append y (h y)}
  | 0, D, hD, _, _ => by
    refine ⟨D, fun _ => Fin.elim0, hD, continuousOn_const, ?_⟩
    ext w
    simp only [Fin.append_elim0, mem_ofPred_eq]
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  | m + 1, D, hD, hne, huniq => by
    have hD1 : IsOMinimalCell L (n + m + 1) D := hD
    have hne1 : ∃ w : Fin (n + m + 1) → K, w ∈ D := hne
    cases hD1 with
    | @graph k D' f hD' hf hdef =>
      obtain ⟨w₀, hw₀⟩ := hne
      have hne' : D'.Nonempty := ⟨Fin.init w₀, hw₀.1⟩
      have hmem (w : Fin (n + m) → K) (hw : w ∈ D') :
          (Fin.snoc w (f w) : Fin (n + m + 1) → K) ∈ graphOver D' f := by
        refine ⟨?_, ?_⟩
        · rw [Fin.init_snoc]
          exact hw
        · rw [Fin.init_snoc, Fin.snoc_last]
      have huniq' : ∀ w ∈ D', ∀ w' ∈ D', prefixPart w = prefixPart w' → w = w' := by
        intro w hw w' hw' hpre
        have h := huniq _ (hmem w hw) _ (hmem w' hw') (by rw [prefixPart_snoc, prefixPart_snoc, hpre])
        have h' := congrArg Fin.init h
        simpa only [Fin.init_snoc] using h'
      obtain ⟨C, h', hC, hh', hD'eq⟩ := IsOMinimalCell.eq_graph_of_unique hD' hne' huniq'
      refine ⟨C, fun y => Fin.snoc (h' y) (f (Fin.append y (h' y))), hC, ?_, ?_⟩
      · refine continuousOn_snoc hh' (hf.comp (continuousOn_append hh') ?_)
        intro y hy
        rw [hD'eq]
        exact ⟨y, hy, rfl⟩
      · ext w
        simp only [graphOver, mem_ofPred_eq]
        constructor
        · rintro ⟨hw, hlast⟩
          rw [hD'eq] at hw
          obtain ⟨y, hy, hyw⟩ := hw
          refine ⟨y, hy, ?_⟩
          rw [Fin.append_snoc, ← hyw, ← hlast]
          exact (Fin.snoc_init_self w).symm
        · rintro ⟨y, hy, rfl⟩
          rw [Fin.append_snoc, Fin.init_snoc]
          refine ⟨?_, by simp⟩
          rw [hD'eq]
          exact ⟨y, hy, rfl⟩
    | @band k D' lo hi hD' hlo hhi hlohi =>
      exfalso
      obtain ⟨w, hw⟩ := hne1
      have hw' := hw
      rw [← Fin.snoc_init_self w, snoc_mem_bandOver] at hw'
      obtain ⟨hy, ht⟩ := hw'
      obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        ((bandFiber_isOpen lo hi (Fin.init w)).mem_nhds ht)
      have ht' : (w (Fin.last (n + m)) + u) / 2 ∈ bandFiber lo hi (Fin.init w) :=
        hlu ⟨by linarith, by linarith⟩
      have hmem : (Fin.snoc (Fin.init w) ((w (Fin.last (n + m)) + u) / 2) :
          Fin (n + m + 1) → K) ∈ bandOver D' lo hi := snoc_mem_bandOver.mpr ⟨hy, ht'⟩
      have hpre : prefixPart (n := n) (m := m + 1)
          (Fin.snoc (Fin.init w) ((w (Fin.last (n + m)) + u) / 2) : Fin (n + m + 1) → K) =
          prefixPart (n := n) (m := m + 1) w := by
        rw [prefixPart_snoc]
        conv_rhs => rw [← Fin.snoc_init_self w]
        rw [prefixPart_snoc]
      have heq := congrFun (huniq _ hmem _ hw hpre) (Fin.last (n + m))
      rw [Fin.snoc_last] at heq
      linarith

/-- **The domain of a definable map is partitioned into definable cells on which the map is
continuous**, by a cell decomposition of its graph. Empty pieces may occur. -/
theorem exists_continuous_cells {P : Set K} (cells : HasCellDecomposition L P) {n : ℕ}
    {X : Set (Fin n → K)} (g : (Fin n → K) → Fin n → K)
    (hG : P.Definable L {w : Fin (n + n) → K | prefixPart w ∈ X ∧
      (fun i => w (Fin.natAdd n i)) = g (prefixPart w)}) :
    ∃ (k : ℕ) (C : Fin k → Set (Fin n → K)), (∀ i, P.Definable L (C i)) ∧
      (∀ i, C i = ∅ ∨ IsOMinimalCell L n (C i)) ∧ (∀ i, ContinuousOn g (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ (⋃ i, C i) = X := by
  classical
  set G : Set (Fin (n + n) → K) := {w | prefixPart w ∈ X ∧
    (fun i => w (Fin.natAdd n i)) = g (prefixPart w)} with hGdef
  obtain ⟨k, D, hDdef, hDcell, hDdisj, hDcover⟩ := cells G hG
  have hDG (i : Fin k) : D i ⊆ G := hDcover ▸ subset_iUnion D i
  have hGuniq : ∀ w ∈ G, ∀ w' ∈ G, prefixPart w = prefixPart w' → w = w' := by
    intro w hw w' hw' hpre
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun hpre j
    · have h1 := congrFun hw.2 j
      have h2 := congrFun hw'.2 j
      rw [h1, h2, hpre]
  let C : Fin k → Set (Fin n → K) := fun i => prefixPart '' D i
  have hCdef (i : Fin k) : P.Definable L (C i) := by
    have := (hDdef i).image_comp (Fin.castAdd n : Fin n → Fin (n + n))
    exact this
  have hgD (i : Fin k) (w : Fin (n + n) → K) (hw : w ∈ D i) :
      w = Fin.append (prefixPart w) (g (prefixPart w)) := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp [prefixPart, Fin.append_left]
    · rw [Fin.append_right]
      exact congrFun (hDG i hw).2 l
  refine ⟨k, C, hCdef, fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
  · rcases (D i).eq_empty_or_nonempty with he | hne
    · left
      simp [C, he]
    · right
      obtain ⟨C', h, hC', -, hDeq⟩ := IsOMinimalCell.eq_graph_of_unique (hDcell i) hne
        fun w hw w' hw' => hGuniq w (hDG i hw) w' (hDG i hw')
      have : C i = C' := by
        ext y
        simp only [C, mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [hDeq] at hw
          obtain ⟨y', hy', rfl⟩ := hw
          rwa [prefixPart_append]
        · intro hy
          refine ⟨Fin.append y (h y), ?_, prefixPart_append _ _⟩
          rw [hDeq]
          exact ⟨y, hy, rfl⟩
      rw [this]
      exact hC'
  · rcases (D i).eq_empty_or_nonempty with he | hne
    · have : C i = ∅ := by simp [C, he]
      rw [this]
      exact continuousOn_empty _
    · obtain ⟨C', h, hC', hh, hDeq⟩ := IsOMinimalCell.eq_graph_of_unique (hDcell i) hne
        fun w hw w' hw' => hGuniq w (hDG i hw) w' (hDG i hw')
      refine (hh.congr fun y hy => ?_).mono ?_
      · have hmem : Fin.append y (h y) ∈ D i := by
          rw [hDeq]
          exact ⟨y, hy, rfl⟩
        have h1 := congrArg (fun w => fun l => w (Fin.natAdd n l)) (hgD i _ hmem)
        simp only [Fin.append_right, prefixPart_append] at h1
        exact h1.symm
      · rintro y ⟨w, hw, rfl⟩
        rw [hDeq] at hw
        obtain ⟨y', hy', rfl⟩ := hw
        rwa [prefixPart_append]
  · refine Set.disjoint_left.mpr ?_
    rintro y ⟨w, hw, rfl⟩ ⟨w', hw', hww'⟩
    have := hGuniq w' (hDG j hw') w (hDG i hw) hww'
    subst this
    exact Set.disjoint_left.mp (hDdisj hij) hw hw'
  · ext y
    simp only [mem_iUnion, C, mem_image]
    constructor
    · rintro ⟨i, w, hw, rfl⟩
      exact (hDG i hw).1
    · intro hy
      have hw : Fin.append y (g y) ∈ G := by
        refine ⟨?_, ?_⟩
        · rw [prefixPart_append]
          exact hy
        · funext l
          rw [Fin.append_right, prefixPart_append]
      rw [← hDcover] at hw
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      exact ⟨i, _, hi, prefixPart_append _ _⟩

end IntegrationTCVF.Section3
