module

public import TCVFSection2.AdjustC1Derived
public import TCVFSection2.DoublyBoundedImageDerived

/-!
# Lemma 2.38 · Continuity from continuity on the fibers

Lemma 2.38: let `A ⊆ VF^n` and `f : A → VF` be definable. Suppose that for every `a ∈ A₁`, the
projection of `A` to the first coordinate, the fiber `A_a ⊆ VF^(n-1)` is open and `f_a : A_a → VF`
is continuous. Then there is a definable finite set `B ⊆ A₁` such that `f` is continuous away from
`⋃_{a ∈ B} a × A_a`.

Here `B` is the set of first coordinates of the points at which `f` is not continuous, and the
lemma says that it is finite (`lemma_2_38`); every finite set is definable with parameters.

The paper argues with the dimension of the set of discontinuity points, a continuous
`L_T`-definable section through it, curves approaching it, a uniform family of such curves made
continuous by van den Dries–Lewenberg, Lemma 1.5, and curves inside the fibers. The Lean proof is
shorter and uses only definable choice and the continuity of definable unary functions off a
finite set (`exists_finite_not_continuousAt`, from the first paper's monotonicity theorem and its
calculus input). If infinitely many first coordinates are bad, they contain an open interval `I`,
and definable choice gives, for `a ∈ I`, a bad point `(a, z(a))`, a jump `ε(a)` of `f` there, a
value `η(a)` with `2η(a) < ε(a)`, the value `v(a) = f(a, z(a))`, and a radius `ρ(a)` such that
`f_a` stays within `η(a)` of `v(a)` on the box of radius `ρ(a)` around `z(a)`. These functions are
continuous at some `a₀ ∈ I`. Near `(a₀, z(a₀))` there is a point `(a, z) ∈ A` with
`|f(a, z) - v(a₀)| ≥ ε(a₀)`; but `z` lies in the box of radius `ρ(a)` around `z(a)`, so
`|f(a, z) - v(a₀)| ≤ |f(a, z) - v(a)| + |v(a) - v(a₀)| < η(a) + |v(a) - v(a₀)|`, which is less than
`ε(a₀)` for `a` close to `a₀`.

The argument does not use that the fibers `A_a` are open: continuity of `f_a` on `A_a` suffices.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
  GeneralizedEuler.Section5 Set Filter Topology

section Box

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K]

/-- The open box of radius `δ` around `x` is a neighbourhood of `x`. -/
theorem box_mem_nhds {ι : Type*} [Finite ι] (x : ι → K) {δ : K} (hδ : 0 < δ) :
    {y : ι → K | ∀ i, |y i - x i| < δ} ∈ 𝓝 x := by
  have h : {y : ι → K | ∀ i, |y i - x i| < δ} = Set.pi univ (fun i => Ioo (x i - δ) (x i + δ)) := by
    ext y
    simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, abs_sub_lt_iff]
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  rw [h]
  exact set_pi_mem_nhds finite_univ fun i _ =>
    Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)

/-- Every neighbourhood of `x` contains an open box around `x`. -/
theorem exists_box_subset {k : ℕ} {x : Fin k → K} {U : Set (Fin k → K)} (hU : U ∈ 𝓝 x) :
    ∃ δ, 0 < δ ∧ {y : Fin k → K | ∀ i, |y i - x i| < δ} ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hsub⟩ := hU
  have hδi (i : Fin k) : ∃ δ, 0 < δ ∧ Ioo (x i - δ) (x i + δ) ⊆ t i :=
    (nhds_basis_Ioo_pos (x i)).mem_iff.mp (ht i)
  choose δi hδi hsubi using hδi
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_forall (zero_lt_one : (0 : K) < 1) δi hδi
  refine ⟨δ, hδ, fun y hy => hsub fun i _ => hsubi i ?_⟩
  obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp (hy i)
  constructor <;> linarith [hle i]

/-- Continuity within a set, in boxes. -/
theorem continuousWithinAt_iff_box {k : ℕ} {F : (Fin k → K) → K} {S : Set (Fin k → K)}
    {x : Fin k → K} :
    ContinuousWithinAt F S x ↔
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y ∈ S, (∀ i, |y i - x i| < δ) → |F y - F x| < ε := by
  constructor
  · intro h ε hε
    have hmem := h (Ioo_mem_nhds (sub_lt_self (F x) hε) (lt_add_of_pos_right (F x) hε))
    obtain ⟨U, hU, hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
    obtain ⟨δ, hδ, hbox⟩ := exists_box_subset hU
    refine ⟨δ, hδ, fun y hy hyx => ?_⟩
    have := hUS ⟨hbox hyx, hy⟩
    rw [mem_preimage, mem_Ioo] at this
    rw [abs_sub_lt_iff]
    constructor <;> linarith [this.1, this.2]
  · intro h
    rw [ContinuousWithinAt, (nhds_basis_Ioo_pos (F x)).tendsto_right_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδF⟩ := h ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (box_mem_nhds x hδ)]
      with y hyS hyx
    obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp (hδF y hyS hyx)
    constructor <;> linarith

end Box

section Formulas

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  {L' : Language} [L'.Structure K]

/-- `|v i - v j| < v k` is definable. -/
theorem def_abs_sub_lt (H : CurveInputs K L') {β : Type*} [Finite β] (i j k : β) :
    Def L' {v : β → K | |v i - v j| < v k} := by
  have h1 := H.def_lt (H.isDefTerm_sub (isDefTerm_coord (L' := L') i)
    (isDefTerm_coord (L' := L') j)) (isDefTerm_coord (L' := L') k)
  have h2 := H.def_lt (H.isDefTerm_sub (isDefTerm_coord (L' := L') j)
    (isDefTerm_coord (L' := L') i)) (isDefTerm_coord (L' := L') k)
  convert h1.inter h2 using 1
  ext v
  exact abs_sub_lt_iff

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] in
/-- A universal quantifier over finitely many coordinates. -/
theorem Def.forall_coords {α β : Type*} [Finite β] {S : Set (α ⊕ β → K)} (h : Def L' S) :
    Def L' {v : α → K | ∀ u : β → K, Sum.elim v u ∈ S} := by
  have h' := (Def.exists_coords (Set.Definable.compl h)).compl
  convert h' using 1
  ext v
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_not]

variable {n : ℕ} {A : Set (Fin (n + 1) → K)} {f : (Fin (n + 1) → K) → K}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] in
/-- The graph of `f`, read on coordinates `π` with the value at the coordinate `j`. -/
theorem def_graph_atom
    (hf : Def L' {w : Option (Fin (n + 1)) → K | w ∘ some ∈ A ∧ f (w ∘ some) = w none})
    {β : Type*} (π : Fin (n + 1) → β) (j : β) :
    Def L' {v : β → K | v ∘ π ∈ A ∧ f (v ∘ π) = v j} := by
  have h := hf.preimage (fun o : Option (Fin (n + 1)) => o.elim j π)
  convert h using 1
  ext v
  exact Iff.rfl

/-- The jumps of `f`: the set of tuples whose coordinates `ξ` give a point at which `f` jumps by at
least the coordinate `ie` from the coordinate `iv`. -/
theorem def_jump (H : CurveInputs K L')
    (hf : Def L' {w : Option (Fin (n + 1)) → K | w ∘ some ∈ A ∧ f (w ∘ some) = w none})
    {β : Type*} [Finite β] (ξ : Fin (n + 1) → β) (iv ie : β) :
    Def L' {u : β → K | ∀ δ : K, 0 < δ → ∃ y : Fin (n + 1) → K, ∃ w : K,
      (y ∈ A ∧ f y = w) ∧ (∀ i, |y i - u (ξ i)| < δ) ∧ ¬|w - u iv| < u ie} := by
  -- the variables: the old ones, `δ`, and `(w, y)`
  have h2 : Def L' {t : (β ⊕ Unit) ⊕ Option (Fin (n + 1)) → K |
      (t ∘ (fun i => Sum.inr (some i)) ∈ A ∧
        f (t ∘ (fun i => Sum.inr (some i))) = t (Sum.inr none)) ∧
      (∀ i, |t (Sum.inr (some i)) - t (Sum.inl (Sum.inl (ξ i)))| < t (Sum.inl (Sum.inr ()))) ∧
      ¬|t (Sum.inr none) - t (Sum.inl (Sum.inl iv))| < t (Sum.inl (Sum.inl ie))} :=
    (def_graph_atom hf _ _).inter' ((def_iInter fun i => def_abs_sub_lt H _ _ _).inter'
      (def_abs_sub_lt H _ _ _).compl)
  have hpos : Def L' {t : β ⊕ Unit → K | 0 < t (Sum.inr ())} :=
    H.def_lt (isDefTerm_const (L' := L') 0) (isDefTerm_coord (L' := L') _)
  have h0 := Def.forall_coords (Def.union' (Set.Definable.compl hpos) (Def.exists_coords h2))
  convert h0 using 1
  ext u
  simp only [mem_ofPred_eq, mem_compl_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hu d
    by_cases hd : 0 < d ()
    · right
      obtain ⟨y, w, hyw, hy, hw⟩ := hu (d ()) hd
      exact ⟨fun o => o.elim w y, hyw, hy, hw⟩
    · exact Or.inl hd
  · intro hu δ hδ
    rcases hu (fun _ => δ) with hd | ⟨e, hyw, hy, hw⟩
    · exact absurd hδ hd
    · exact ⟨e ∘ some, e none, hyw, hy, hw⟩

/-- The continuity of `f` on a fiber at a point, with given bounds: the set of tuples such that
`f(a, z')` lies within the coordinate `ih` of the coordinate `iv` for every `(a, z') ∈ A` with `z'`
in the box of radius the coordinate `ir` around the coordinates `iz`, `a` the coordinate `ia`. -/
theorem def_fiber_bound (H : CurveInputs K L')
    (hf : Def L' {w : Option (Fin (n + 1)) → K | w ∘ some ∈ A ∧ f (w ∘ some) = w none})
    {β : Type*} [Finite β] (ia : β) (iz : Fin n → β) (iv ir ih : β) :
    Def L' {u : β → K | ∀ z' : Fin n → K, ∀ w' : K,
      (Fin.cons (u ia) z' ∈ A ∧ f (Fin.cons (u ia) z') = w') →
      (∀ i, |z' i - u (iz i)| < u ir) → |w' - u iv| < u ih} := by
  -- the variables: the old ones and `(w', z')`
  let ξ : Fin (n + 1) → β ⊕ Option (Fin n) := Fin.cons (Sum.inl ia) (fun i => Sum.inr (some i))
  have h1 : Def L' {t : β ⊕ Option (Fin n) → K |
      ¬(t ∘ ξ ∈ A ∧ f (t ∘ ξ) = t (Sum.inr none)) ∨
      ¬(∀ i, |t (Sum.inr (some i)) - t (Sum.inl (iz i))| < t (Sum.inl ir)) ∨
      |t (Sum.inr none) - t (Sum.inl iv)| < t (Sum.inl ih)} :=
    Def.union' (Set.Definable.compl (def_graph_atom hf ξ _))
      (Def.union' (Set.Definable.compl (def_iInter fun i => def_abs_sub_lt H _ _ _))
        (def_abs_sub_lt H _ _ _))
  have h0 := Def.forall_coords h1
  have hξ (u : β → K) (e : Option (Fin n) → K) :
      Sum.elim u e ∘ ξ = Fin.cons (u ia) (e ∘ some) := by
    rw [Fin.comp_cons]
    rfl
  convert h0 using 1
  ext u
  simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hu e
    rw [hξ]
    by_cases hg : Fin.cons (u ia) (e ∘ some) ∈ A ∧ f (Fin.cons (u ia) (e ∘ some)) = e none
    · by_cases hb : ∀ i, |e (some i) - u (iz i)| < u ir
      · exact Or.inr (Or.inr (hu _ _ hg hb))
      · exact Or.inr (Or.inl hb)
    · exact Or.inl hg
  · intro hu z' w' hg hb
    have h := hu (fun o => o.elim w' z')
    rw [hξ] at h
    rcases h with h | h | h
    · exact absurd hg h
    · exact absurd hb h
    · exact h

end Formulas

section Unary

universe w

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language.{w, w}} [L.Structure K] {E : Type w} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {F : OrderedFieldTerms L}

/-- A definable unary function is continuous at all points of its domain outside a finite set:
there the domain is a neighbourhood of the point, and the function agrees near the point with a
branch definable in the language of `T` that is monotone with the intermediate value property. -/
theorem exists_finite_not_continuousAt (h : Section2Inputs K L O hO power F) {A : Set K}
    {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L)
        {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)}) :
    ∃ N : Set K, N.Finite ∧ ∀ x ∈ A, x ∉ N → ContinuousAt f x := by
  classical
  obtain ⟨m, D, hcov, hD⟩ := h.mono A f (graph_relation h hf)
  have hbranch (i : Fin m) : ∃ g : K → K,
      (Set.univ : Set K).DefinableFun L (fun v : Unit → K => g (v ())) ∧ EqOn g f (D i) :=
    (hD i).2.2.1
  choose g hg hgf using hbranch
  have hcal (i : Fin m) := h.calculus (g i) (hg i)
  choose m₁ C d hcov₁ hC using hcal
  have hcells (i : Fin m) (j : Fin (m₁ i)) := h.omin (C i j) (hC i j).1
  choose cells hcellsC hcellsEq using hcells
  let bad (S : Set K) : Set K := {x ∈ S | S ∉ 𝓝 x}
  have hDconv (i : Fin m) : (D i).OrdConnected := by
    obtain ⟨-, lo, hi, -, -, hlohi⟩ := (hD i).2.1
    rw [hlohi]
    exact valuativeInterval_ordConnected lo hi
  refine ⟨(⋃ i, bad (D i)) ∪ (⋃ i, ⋃ j, ⋃ c ∈ cells i j, bad c), ?_, ?_⟩
  · exact (Set.finite_iUnion fun i => finite_nonInterior_of_ordConnected (hDconv i)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
        (cells i j).finite_toSet.biUnion fun c hc =>
          finite_nonInterior_of_ordConnected (IsUnaryCell.ordConnected (hcellsC i j c hc)))
  intro x hxA hxN
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hxN
  obtain ⟨hN₁, hN₂⟩ := hxN
  obtain ⟨i, hxi, -⟩ := hcov x hxA
  have hDi : D i ∈ 𝓝 x := by
    by_contra hn
    exact hN₁ i ⟨hxi, hn⟩
  -- the calculus cell of the branch at `x`
  obtain ⟨j, hxj, -⟩ := hcov₁ i x
  have hxj' := hxj
  rw [hcellsEq i j] at hxj'
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hxj'
  have hcn : c ∈ 𝓝 x := by
    by_contra hn
    exact hN₂ i j c hc ⟨hxc, hn⟩
  have hcC : c ⊆ C i j := by
    intro y hy
    rw [hcellsEq i j]
    exact mem_biUnion hc hy
  obtain ⟨p, q, ⟨hpx, hxq⟩, hpq⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hDi hcn)
  have hmono : MonotonePiece (g i) (Ioo p q) :=
    (hC i j).2.1.restrict fun y hy => hcC (hpq hy).2
  have hivt : HasIVTOn (g i) (Ioo p q) := by
    intro y hy z hz hyz _ w hw
    obtain ⟨c₀, hc₀, hfc⟩ := (hC i j).2.2.2.2 y (hcC (hpq hy).2) z (hcC (hpq hz).2) w hw
    rw [uIcc_of_le hyz] at hc₀
    exact ⟨c₀, hc₀, hfc⟩
  have heq : f =ᶠ[𝓝 x] g i := by
    filter_upwards [hDi] with y hy
    exact (hgf i hy).symm
  exact (continuousAt_of_monotonePiece_ivt ⟨hpx, hxq⟩ hmono hivt).congr heq.symm

set_option linter.style.haveILetI false in
/-- **Lemma 2.38.** Let `f : A → VF` be definable, `A ⊆ VF^(n+1)`, and continuous on every fiber
`A_a = {z | (a, z) ∈ A}`. Then the set `B` of first coordinates of the points at which `f` is not
continuous is finite, and `f` is continuous on `A` away from the fibers over `B`. The paper also
assumes that the fibers are open; the proof does not use it. The inputs are `Section2Inputs`. -/
theorem lemma_2_38 (h : Section2Inputs K L O hO power F) {n : ℕ} {A : Set (Fin (n + 1) → K)}
    {f : (Fin (n + 1) → K) → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Option (Fin (n + 1)) → K | w ∘ some ∈ A ∧ f (w ∘ some) = w none})
    (hfib : ∀ a : K, ContinuousOn (fun z : Fin n → K => f (Fin.cons a z)) {z | Fin.cons a z ∈ A}) :
    ∃ B : Set K, B.Finite ∧ B ⊆ {a | ∃ z : Fin n → K, Fin.cons a z ∈ A} ∧
      ContinuousOn f {x | x ∈ A ∧ x 0 ∉ B} := by
  classical
  letI := convexStructure O L
  have H := h.curve
  have hEq : Def (convexLanguage L) {x : Fin 2 → K | x 0 = x 1} := def_eq_diagonal
  -- the coordinates of the chosen data
  let zI : Fin n → Fin (n + 4) := fun i => Fin.castAdd 4 i
  let eI : Fin (n + 4) := Fin.natAdd n 0
  let hI : Fin (n + 4) := Fin.natAdd n 1
  let vI : Fin (n + 4) := Fin.natAdd n 2
  let rI : Fin (n + 4) := Fin.natAdd n 3
  let ξ : Fin (n + 1) → Unit ⊕ Fin (n + 4) := Fin.cons (Sum.inl ()) (fun i => Sum.inr (zI i))
  have hξ (a : K) (u : Fin (n + 4) → K) :
      Sum.elim (fun _ : Unit => a) u ∘ ξ = Fin.cons a (fun i => u (zI i)) := by
    rw [Fin.comp_cons]
    rfl
  -- a point `x = (a, z)` at which `f` jumps by `ε`, with `2η < ε`, `v = f(x)`, and a radius `ρ`
  -- such that `f_a` stays within `η` of `v` on the box of radius `ρ` around `z`
  let X : Set (Unit ⊕ Fin (n + 4) → K) := {u |
    (u ∘ ξ ∈ A ∧ f (u ∘ ξ) = u (Sum.inr vI)) ∧ 0 < u (Sum.inr eI) ∧
    (∀ δ : K, 0 < δ → ∃ y : Fin (n + 1) → K, ∃ w : K, (y ∈ A ∧ f y = w) ∧
      (∀ i, |y i - u (ξ i)| < δ) ∧ ¬|w - u (Sum.inr vI)| < u (Sum.inr eI)) ∧
    (0 < u (Sum.inr hI) ∧ u (Sum.inr hI) + u (Sum.inr hI) < u (Sum.inr eI)) ∧
    0 < u (Sum.inr rI) ∧
    (∀ z' : Fin n → K, ∀ w' : K,
      (Fin.cons (u (Sum.inl ())) z' ∈ A ∧ f (Fin.cons (u (Sum.inl ())) z') = w') →
      (∀ i, |z' i - u (Sum.inr (zI i))| < u (Sum.inr rI)) →
        |w' - u (Sum.inr vI)| < u (Sum.inr hI))}
  have hpos (j : Fin (n + 4)) :
      Def (convexLanguage L) {u : Unit ⊕ Fin (n + 4) → K | 0 < u (Sum.inr j)} :=
    H.def_lt (isDefTerm_const (L' := convexLanguage L) 0)
      (isDefTerm_coord (L' := convexLanguage L) (Sum.inr j : Unit ⊕ Fin (n + 4)))
  have hsum : Def (convexLanguage L)
      {u : Unit ⊕ Fin (n + 4) → K | u (Sum.inr hI) + u (Sum.inr hI) < u (Sum.inr eI)} := by
    let jh : Unit ⊕ Fin (n + 4) := Sum.inr hI
    let je : Unit ⊕ Fin (n + 4) := Sum.inr eI
    have h1 := H.def_lt (H.isDefTerm_sub (isDefTerm_coord (L' := convexLanguage L) jh)
      (H.isDefTerm_sub (isDefTerm_const (L' := convexLanguage L) 0)
        (isDefTerm_coord (L' := convexLanguage L) jh)))
      (isDefTerm_coord (L' := convexLanguage L) je)
    convert h1 using 1
    ext u
    simp only [mem_ofPred_eq, zero_sub, sub_neg_eq_add]
    exact Iff.rfl
  have hX : Def (convexLanguage L) X :=
    Def.inter' (def_graph_atom hf ξ _) (Def.inter' (hpos eI) (Def.inter' (def_jump H hf ξ _ _)
      (Def.inter' (Def.inter' (hpos hI) hsum) (Def.inter' (hpos rI)
        (def_fiber_bound H hf (Sum.inl ()) (fun i => Sum.inr (zI i)) _ _ _)))))
  -- the first coordinates of the points of `X`
  let B : Set K := {a | ∃ u : Fin (n + 4) → K, Sum.elim (fun _ : Unit => a) u ∈ X}
  have hBdef : Def (convexLanguage L) {v : Unit → K | v () ∈ B} := by
    have h1 := Def.exists_coords hX
    convert h1 using 1
    ext v
    exact Iff.rfl
  -- every point at which `f` is not continuous has its first coordinate in `B`
  have hS1 : ∀ x ∈ A, ¬ContinuousWithinAt f A x → x 0 ∈ B := by
    intro x hxA hx
    rw [continuousWithinAt_iff_box] at hx
    push Not at hx
    obtain ⟨ε, hε, hjump⟩ := hx
    have hxz : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    have hzA : Fin.tail x ∈ {z' : Fin n → K | Fin.cons (x 0) z' ∈ A} := by
      change Fin.cons (x 0) (Fin.tail x) ∈ A
      rw [hxz]
      exact hxA
    have hη : 0 < ε / 4 := div_pos hε (by norm_num)
    obtain ⟨ρ, hρ, hρf⟩ := continuousWithinAt_iff_box.mp (hfib (x 0) _ hzA) (ε / 4) hη
    let u : Fin (n + 4) → K := Fin.addCases (Fin.tail x) ![ε, ε / 4, f x, ρ]
    have huz (i : Fin n) : u (zI i) = Fin.tail x i := by simp [u, zI]
    have hue : u eI = ε := by simp [u, eI]
    have huh : u hI = ε / 4 := by simp [u, hI]
    have huv : u vI = f x := by simp [u, vI]
    have hur : u rI = ρ := by simp [u, rI]
    have hux : Sum.elim (fun _ : Unit => x 0) u ∘ ξ = x := by
      rw [hξ, ← hxz]
      congr 1
      funext i
      exact huz i
    refine ⟨u, ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hux]
      exact hxA
    · rw [hux]
      exact huv.symm
    · change 0 < u eI
      rw [hue]
      exact hε
    · intro δ hδ
      obtain ⟨y, hyA, hy, hfy⟩ := hjump δ hδ
      refine ⟨y, f y, ⟨hyA, rfl⟩, fun i => ?_, ?_⟩
      · have := congrFun hux i
        simp only [Function.comp_apply] at this
        rw [this]
        exact hy i
      · change ¬|f y - u vI| < u eI
        rw [huv, hue]
        exact not_lt.mpr hfy
    · change 0 < u hI
      rw [huh]
      exact hη
    · change u hI + u hI < u eI
      rw [huh, hue]
      linarith
    · change 0 < u rI
      rw [hur]
      exact hρ
    · intro z' w' ⟨hz'A, hz'w⟩ hz'
      change |w' - u vI| < u hI
      rw [huv, huh, ← hz'w, ← hxz]
      refine hρf z' hz'A fun i => ?_
      have := hz' i
      change |z' i - u (zI i)| < u rI at this
      rwa [huz, hur] at this
  -- `B` is finite
  have hBfin : B.Finite := by
    by_contra hinf
    -- an open interval of first coordinates in `B`
    have hBid : Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
        w (Sum.inl 0) ∈ B ∧ id (w (Sum.inl 0)) = w (Sum.inr 0)} := by
      have h1 := hBdef.preimage (fun _ : Unit => (Sum.inl 0 : Fin 1 ⊕ Fin 1))
      have h2 := def_rel₂ (R := (· = ·)) hEq
        (isDefTerm_coord (L' := convexLanguage L) (Sum.inl 0 : Fin 1 ⊕ Fin 1))
        (isDefTerm_coord (L' := convexLanguage L) (Sum.inr 0 : Fin 1 ⊕ Fin 1))
      convert h1.inter h2 using 1
      ext w
      exact Iff.rfl
    obtain ⟨k, D, hcov, hD⟩ := h.mono B id (graph_relation h hBid)
    have hBsub : B ⊆ ⋃ i, D i := fun x hx => by
      obtain ⟨i, hi, -⟩ := hcov x hx
      exact mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨i, hi⟩ : ∃ i, (D i).Infinite := by
      by_contra hall
      push Not at hall
      exact hinf ((Set.finite_iUnion hall).subset hBsub)
    obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ D i, ∃ q ∈ D i, p < q := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hi.nontrivial
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact ⟨x, hx, y, hy, hlt⟩
      · exact ⟨y, hy, x, hx, hlt⟩
    have hconv : (D i).OrdConnected := by
      obtain ⟨-, lo, hi', -, -, hlohi⟩ := (hD i).2.1
      rw [hlohi]
      exact valuativeInterval_ordConnected lo hi'
    have hIB : Ioo p q ⊆ B := fun x hx => (hD i).1 (hconv.out hp hq ⟨hx.1.le, hx.2.le⟩)
    -- definable choice of the data along the interval
    have hIdef : Def (convexLanguage L) {v : Unit → K | v () ∈ Ioo p q} := by
      convert (H.def_lt (isDefTerm_const (L' := convexLanguage L) p)
        (isDefTerm_coord (L' := convexLanguage L) ())).inter
        (H.def_lt (isDefTerm_coord (L' := convexLanguage L) ())
          (isDefTerm_const (L' := convexLanguage L) q)) using 1
      ext v
      simp [mem_Ioo]
    obtain ⟨g, hg, hgX⟩ := H.choice (Ioo p q) X hIdef hX (fun x hx => hIB hx)
    -- a point `a₀` at which all the chosen functions are continuous
    have hcoord (j : Fin (n + 4)) : ∃ N : Set K, N.Finite ∧
        ∀ x ∈ Ioo p q, x ∉ N → ContinuousAt (fun a => g a j) x :=
      exists_finite_not_continuousAt h (def_coordinate_graph hEq hg j)
    choose N hNfin hNcont using hcoord
    obtain ⟨a₀, ha₀I, ha₀N⟩ : (Ioo p q \ ⋃ j, N j).Nonempty :=
      ((Set.Ioo_infinite hpq).sdiff (Set.finite_iUnion hNfin)).nonempty
    simp only [mem_iUnion, not_exists] at ha₀N
    have hcont (j : Fin (n + 4)) : ContinuousAt (fun a => g a j) a₀ :=
      hNcont j a₀ ha₀I (ha₀N j)
    obtain ⟨-, -, hjump, ⟨hη₀, hηε⟩, hρ₀, -⟩ := hgX a₀ ha₀I
    change 0 < g a₀ hI at hη₀
    change g a₀ hI + g a₀ hI < g a₀ eI at hηε
    change 0 < g a₀ rI at hρ₀
    set ρ₀ := g a₀ rI with hρ₀def
    set η₀ := g a₀ hI with hη₀def
    set ε₀ := g a₀ eI with hε₀def
    set v₀ := g a₀ vI with hv₀def
    set κ := (ε₀ - (η₀ + η₀)) / 2 with hκdef
    have hκ : 0 < κ := half_pos (sub_pos.mpr hηε)
    have hκκ : κ + κ = ε₀ - (η₀ + η₀) := by
      rw [hκdef]
      ring
    have hρ4 : 0 < ρ₀ / 4 := div_pos hρ₀ (by norm_num)
    have hρ2 : 0 < ρ₀ / 2 := div_pos hρ₀ (by norm_num)
    have hc (j : Fin (n + 4)) (r : K) (hr : 0 < r) : ∀ᶠ a in 𝓝 a₀, |g a j - g a₀ j| < r := by
      have := (hcont j) (Ioo_mem_nhds (sub_lt_self (g a₀ j) hr) (lt_add_of_pos_right (g a₀ j) hr))
      filter_upwards [this] with a ha
      rw [mem_preimage, mem_Ioo] at ha
      rw [abs_sub_lt_iff]
      constructor <;> linarith [ha.1, ha.2]
    have hev : ∀ᶠ a in 𝓝 a₀, a ∈ Ioo p q ∧ (∀ i, |g a (zI i) - g a₀ (zI i)| < ρ₀ / 4) ∧
        |g a vI - v₀| < κ ∧ |g a hI - η₀| < κ ∧ |g a rI - ρ₀| < ρ₀ / 2 := by
      filter_upwards [Ioo_mem_nhds ha₀I.1 ha₀I.2,
        eventually_all.mpr fun i => hc (zI i) _ hρ4, hc vI κ hκ, hc hI κ hκ, hc rI _ hρ2]
        with a h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := (nhds_basis_Ioo_pos a₀).eventually_iff.mp hev
    -- a point near `(a₀, z(a₀))` where `f` is far from `v₀`
    obtain ⟨y, w, ⟨hyA, hyw⟩, hy, hw⟩ := hjump (min δ₁ (ρ₀ / 4)) (lt_min hδ₁ hρ4)
    change ¬|w - v₀| < ε₀ at hw
    have hy0 : |y 0 - a₀| < min δ₁ (ρ₀ / 4) := hy 0
    have hys (i : Fin n) : |y i.succ - g a₀ (zI i)| < min δ₁ (ρ₀ / 4) := hy i.succ
    have hy₁ : y 0 ∈ Ioo (a₀ - δ₁) (a₀ + δ₁) := by
      obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp hy0
      have := min_le_left δ₁ (ρ₀ / 4)
      constructor <;> linarith
    obtain ⟨hy₁I, hz, hv, hη, hρ⟩ := hδ₁sub hy₁
    -- the bound on the fiber over `y 0`
    obtain ⟨-, -, -, -, -, hbound⟩ := hgX (y 0) hy₁I
    have hyy : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
    have hwb : |w - g (y 0) vI| < g (y 0) hI := by
      refine hbound (Fin.tail y) w ⟨?_, ?_⟩ fun i => ?_
      · change Fin.cons (y 0) (Fin.tail y) ∈ A
        rw [hyy]
        exact hyA
      · change f (Fin.cons (y 0) (Fin.tail y)) = w
        rw [hyy]
        exact hyw
      · change |y i.succ - g (y 0) (zI i)| < g (y 0) rI
        obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp (hys i)
        obtain ⟨h3, h4⟩ := abs_sub_lt_iff.mp (hz i)
        obtain ⟨h5, h6⟩ := abs_sub_lt_iff.mp hρ
        have := min_le_right δ₁ (ρ₀ / 4)
        rw [abs_sub_lt_iff]
        constructor <;> linarith
    apply hw
    obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp hwb
    obtain ⟨h3, h4⟩ := abs_sub_lt_iff.mp hv
    obtain ⟨h5, h6⟩ := abs_sub_lt_iff.mp hη
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  refine ⟨B, hBfin, ?_, ?_⟩
  · rintro a ⟨u, hu⟩
    obtain ⟨⟨hA, -⟩, -⟩ := hu
    rw [hξ] at hA
    exact ⟨_, hA⟩
  · rintro x ⟨hxA, hxB⟩
    by_contra hc
    exact hxB (hS1 x hxA fun hcont => hc (hcont.mono fun y hy => hy.1))

end Unary

end IntegrationTCVF.Section2
