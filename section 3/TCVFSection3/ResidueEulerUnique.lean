module

public import TCVFSection3.ResidueReflections
public import TCVFSection3.EulerIntegration
public import TCVFSection3.StandingModel
public import TCVFSection3.StandingBase
public import Section4.ResidueFamilyEuler

/-!
# Notation 3.20 · There is only one Euler characteristic in the `K`-sort

An Euler characteristic on the sets definable over a parameter set `B` of an ordered field `K`
(`DefinableEulerCharacteristic L B`) is an integer valued function on sets of tuples that is
additive on disjoint unions of `B`-definable sets, invariant under bijections with `B`-definable
graph between `B`-definable sets, and takes the value `1` on the point `K⁰`. The ordinary Euler
characteristic of residue geometry of the first paper (`OrdinaryResidueEuler L B`) and the Euler
characteristics of Section 3 (`EulerCharacteristic`, with `B` the whole structure) are of this
kind (`DefinableEulerCharacteristic.ofOrdinary`, `EulerCharacteristic.toDefinable`).

When the language names the ordered-field operations and `B`-definable sets admit a
decomposition into `B`-definable cells (van den Dries, *Tame topology and o-minimal structures*,
Chapter 3, (2.11)), any two such Euler characteristics agree on every `B`-definable set
(`DefinableEulerCharacteristic.chi_eq`). The proof is the classical one.

* For a `B`-definable `C ⊆ Kⁿ` and the cylinders `C × T`: `C × {c} ≅ C`; the decomposition
  `(0, ∞) = (0, 1) ⊔ {1} ⊔ (1, ∞)` together with `(1, ∞) ≅ (0, ∞)` (by `t ↦ t - 1`)
  forces `χ(C × (0, 1)) = -χ(C)`; `(0, 1) ≅ (1, ∞)` (by `t ↦ t⁻¹`) then gives
  `χ(C × (0, ∞)) = -χ(C)`, and `K = (-∞, 0) ⊔ {0} ⊔ (0, ∞)` gives `χ(C × K) = -χ(C)`.
* A `B`-definable cell is, fiberwise over its `B`-definable projection, in `B`-definable
  bijection with one of the cylinders `C × {0}`, `C × (0, ∞)`, `C × (0, 1)`, `C × K`, using
  the `B`-definable fiber bounds `fiberGLB`, `fiberLUB`. Hence `χ(C) = (-1)^k` with `k`
  independent of `χ`.
* A `B`-definable set is a finite disjoint union of `B`-definable cells.

Consequently an `OrdinaryResidueEuler L B` is unique (`ordinaryResidueEuler_eq`), and in the
standing setting the Euler characteristic `Standing.residueEuler std lit S` of the residue field
over the residues of the base is the only one (`Standing.residueEuler_unique`).
-/

public section

noncomputable section

set_option linter.unusedSectionVars false

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language Set
open scoped IntegrationTCVF.Section3.Standing

/-! ### Euler characteristics on the definable sets -/

section Interface

variable {K : Type*} (L : Language) [L.Structure K]

/-- **Notation 3.20, an Euler characteristic in the `K`-sort**: an integer valued function on the
sets of tuples, additive on disjoint unions of `B`-definable sets, invariant under bijections with
`B`-definable graph between `B`-definable sets, with value `1` on the point `K⁰`. -/
structure DefinableEulerCharacteristic (B : Set K) where
  /-- The Euler characteristic. -/
  chi : ∀ {I : Type} [Finite I], Set (I → K) → ℤ
  chi_point : chi (Set.univ : Set (Fin 0 → K)) = 1
  chi_union : ∀ {I : Type} [Finite I] (D E : Set (I → K)), B.Definable L D →
    B.Definable L E → Disjoint D E → chi (D ∪ E) = chi D + chi E
  chi_iso : ∀ {I I' : Type} [Finite I] [Finite I'] (D : Set (I → K)) (E : Set (I' → K))
    (e : D ≃ E), B.Definable L D → B.Definable L E →
    B.Definable L
      {w : I ⊕ I' → K | ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
    chi D = chi E

variable {L}

/-- The Euler characteristics of Section 3 (`EulerCharacteristic`), on the sets definable with
parameters. -/
@[expose]
def EulerCharacteristic.toDefinable (χ : EulerCharacteristic K L) :
    DefinableEulerCharacteristic L (Set.univ : Set K) where
  chi := χ.chi
  chi_point := χ.chi_point
  chi_union := χ.chi_union
  chi_iso := χ.chi_iso

omit [L.Structure K] in
theorem ResidueEulerUnique.univ_fin_zero_eq_singleton (r : Fin 0 → K) :
    (Set.univ : Set (Fin 0 → K)) = {r} := by
  ext x
  simp only [mem_univ, mem_singleton_iff, true_iff]
  exact Subsingleton.elim x r

/-- The ordinary Euler characteristic of residue geometry of the first paper
(`OrdinaryResidueEuler`), extended by `0` to the sets that are not `B`-definable. -/
@[expose]
def DefinableEulerCharacteristic.ofOrdinary {B : Set K}
    (χ : OrdinaryResidueEuler.{w} L B) : DefinableEulerCharacteristic L B where
  chi D := by
    classical
    exact if h : B.Definable L D then χ.weight D h else 0
  chi_point := by
    have hu : B.Definable L (Set.univ : Set (Fin 0 → K)) := Set.definable_univ
    rw [dite_eq_left hu]
    have hs : B.Definable L ({Fin.elim0} : Set (Fin 0 → K)) :=
      ResidueEulerUnique.univ_fin_zero_eq_singleton (Fin.elim0 : Fin 0 → K) ▸ hu
    have := χ.singleton (Fin.elim0 : Fin 0 → K) hs
    convert this using 2
    exact ResidueEulerUnique.univ_fin_zero_eq_singleton _
  chi_union D E hD hE hDE := by
    rw [dite_eq_left (hD.union hE), dite_eq_left hD, dite_eq_left hE]
    exact χ.cut D E hD hE hDE
  chi_iso D E e hD hE hg := by
    rw [dite_eq_left hD, dite_eq_left hE]
    have h := χ.iso (A := PUnit.{w + 1}) (C := PUnit.{w + 1}) (fun _ => D) (fun _ => E)
      (fun _ => hD) (fun _ => hE) (Equiv.sigmaCongrRight fun _ => e) (fun a c => by
        convert hg using 1
        ext w
        simp only [mem_ofPred_eq, Equiv.sigmaCongrRight_apply]
        constructor
        · rintro ⟨x, y, hx, hy, hxy⟩
          refine ⟨x, hx, ?_⟩
          have : e x = y := congrArg Sigma.snd hxy
          rw [this]
          exact hy
        · rintro ⟨x, hx, hy⟩
          exact ⟨x, e x, hx, hy, rfl⟩)
    simpa using h

end Interface

/-! ### Bijections with definable coordinates -/

section Bijections

variable {K : Type*} {L : Language} [L.Structure K] {B : Set K}

namespace DefinableEulerCharacteristic

variable (χ : DefinableEulerCharacteristic L B)

/-- Invariance under a bijection between `B`-definable sets given by a map with `B`-definable
coordinates. -/
theorem chi_eq_of_bijOn {I H : Type} [Finite I] [Finite H] {D : Set (I → K)} {E : Set (H → K)}
    (hD : B.Definable L D) (hE : B.Definable L E) {Φ : (I → K) → H → K}
    (hΦ : B.DefinableMap L Φ) (h : BijOn Φ D E) : χ.chi D = χ.chi E := by
  refine χ.chi_iso D E (h.equiv Φ) hD hE ?_
  convert (hD.preimage_comp Sum.inl).inter (definable_graph_of_definableMap hΦ) using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨x, hx, hex⟩
    refine ⟨hx ▸ x.2, ?_⟩
    rw [← hex, ← hx]
    rfl
  · rintro ⟨hw, hΦw⟩
    exact ⟨⟨_, hw⟩, rfl, hΦw⟩

theorem chi_empty {I : Type} [Finite I] : χ.chi (∅ : Set (I → K)) = 0 := by
  have h := χ.chi_union (∅ : Set (I → K)) ∅ Set.definable_empty Set.definable_empty
    (disjoint_empty _)
  rw [empty_union] at h
  linarith

/-- Additivity on a finite disjoint union of `B`-definable sets. -/
theorem chi_iUnion {I : Type} [Finite I] {m : ℕ} (C : Fin m → Set (I → K))
    (hC : ∀ i, B.Definable L (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    χ.chi (⋃ i, C i) = ∑ i, χ.chi (C i) := by
  induction m with
  | zero => simp [χ.chi_empty]
  | succ m ih =>
    have hU : (⋃ i, C i) = C 0 ∪ ⋃ i : Fin m, C i.succ := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
      · rintro (h | ⟨j, h⟩)
        · exact ⟨0, h⟩
        · exact ⟨j.succ, h⟩
    rw [hU, χ.chi_union _ _ (hC 0) (definable_iUnion_of_finite fun i => hC i.succ)
      (disjoint_iUnion_right.mpr fun i => hd (Fin.succ_ne_zero i).symm),
      ih (fun i => C i.succ) (fun i => hC i.succ)
        (fun i j hij => hd ((Fin.succ_injective m).ne hij)),
      Fin.sum_univ_succ]

end DefinableEulerCharacteristic

end Bijections

namespace ResidueEulerUnique

/-! ### Fibered sets and cylinders -/

section Cylinders

variable {K : Type*}

/-- The set `{(y, t) : y ∈ C, t ∈ Fib y}`, with the last coordinate on `Fin 1`. -/
@[expose]
def cellFiberCyl {α : Type} (C : Set (α → K)) (Fib : (α → K) → Set K) :
    Set (α ⊕ Fin 1 → K) :=
  {w | w ∘ Sum.inl ∈ C ∧ w (Sum.inr 0) ∈ Fib (w ∘ Sum.inl)}

/-- The set `{x ∈ Kⁿ⁺¹ : x' ∈ C, x_{n+1} ∈ Fib x'}`, with `x' = Fin.init x`. -/
@[expose]
def cellSnocSet {n : ℕ} (C : Set (Fin n → K)) (Fib : (Fin n → K) → Set K) :
    Set (Fin (n + 1) → K) :=
  {x | Fin.init x ∈ C ∧ x (Fin.last n) ∈ Fib (Fin.init x)}

theorem sum_elim_eq_self {α : Type} (w : α ⊕ Fin 1 → K) :
    Sum.elim (w ∘ Sum.inl) (fun _ : Fin 1 => w (Sum.inr 0)) = w := by
  funext i
  rcases i with i | j
  · rfl
  · simp only [Sum.elim_inr]
    rw [Subsingleton.elim j 0]

/-- A fiberwise bijection is a bijection of fibered sets. -/
theorem bijOn_fiberCyl {α : Type} {C : Set (α → K)} {Fib Fib' : (α → K) → Set K}
    {ψ : (α → K) → K → K} (h : ∀ y ∈ C, BijOn (ψ y) (Fib y) (Fib' y)) :
    BijOn (fun w : α ⊕ Fin 1 → K =>
        Sum.elim (w ∘ Sum.inl) (fun _ : Fin 1 => ψ (w ∘ Sum.inl) (w (Sum.inr 0))))
      (cellFiberCyl C Fib) (cellFiberCyl C Fib') := by
  refine ⟨fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun v hv => ?_⟩
  · refine ⟨by simpa [Sum.elim_comp_inl] using hw.1, ?_⟩
    simp only [Sum.elim_comp_inl, Sum.elim_inr]
    exact (h _ hw.1).mapsTo hw.2
  · have hl : w₁ ∘ Sum.inl = w₂ ∘ Sum.inl := by
      simpa [Sum.elim_comp_inl] using congrArg (fun u : α ⊕ Fin 1 → K => u ∘ Sum.inl) heq
    have hr := congrFun heq (Sum.inr 0)
    simp only [Sum.elim_inr] at hr
    rw [hl] at hr
    have ht : w₁ (Sum.inr 0) = w₂ (Sum.inr 0) :=
      (h _ hw₂.1).injOn (hl ▸ hw₁.2) hw₂.2 hr
    rw [← sum_elim_eq_self w₁, ← sum_elim_eq_self w₂, hl, ht]
  · obtain ⟨t, ht, hψ⟩ := (h _ hv.1).surjOn hv.2
    refine ⟨Sum.elim (v ∘ Sum.inl) (fun _ => t), ⟨?_, ?_⟩, ?_⟩
    · simpa [Sum.elim_comp_inl] using hv.1
    · simpa [Sum.elim_comp_inl] using ht
    · conv_rhs => rw [← sum_elim_eq_self v]
      simp only [Sum.elim_comp_inl, Sum.elim_inr, hψ]

/-- Splitting off the last coordinate is a bijection from `cellSnocSet C Fib` onto
`cellFiberCyl C Fib`. -/
theorem bijOn_snocSet {n : ℕ} (C : Set (Fin n → K)) (Fib : (Fin n → K) → Set K) :
    BijOn (fun x : Fin (n + 1) → K =>
        Sum.elim (Fin.init x) (fun _ : Fin 1 => x (Fin.last n)))
      (cellSnocSet C Fib) (cellFiberCyl C Fib) := by
  refine ⟨fun x hx => ?_, fun x₁ _ x₂ _ heq => ?_, fun w hw => ?_⟩
  · simpa [cellFiberCyl, cellSnocSet, Sum.elim_comp_inl] using hx
  · have hl : Fin.init x₁ = Fin.init x₂ := by
      simpa [Sum.elim_comp_inl] using congrArg (fun u : Fin n ⊕ Fin 1 → K => u ∘ Sum.inl) heq
    have hr : x₁ (Fin.last n) = x₂ (Fin.last n) := by
      simpa using congrFun heq (Sum.inr 0)
    rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, hl, hr]
  · refine ⟨Fin.snoc (w ∘ Sum.inl) (w (Sum.inr 0)), ?_, ?_⟩
    · simpa [cellFiberCyl, cellSnocSet, Fin.init_snoc, Fin.snoc_last] using hw
    · conv_rhs => rw [← sum_elim_eq_self w]
      simp only [Fin.init_snoc, Fin.snoc_last]

/-- Forgetting a constant last coordinate is a bijection of `C × {c}` onto `C`. -/
theorem bijOn_fiberCyl_singleton {α : Type} (C : Set (α → K)) (c : K) :
    BijOn (fun w : α ⊕ Fin 1 → K => w ∘ Sum.inl) (cellFiberCyl C fun _ => {c}) C := by
  refine ⟨fun w hw => hw.1, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun y hy => ?_⟩
  · have h1 : w₁ (Sum.inr 0) = w₂ (Sum.inr 0) := by
      rw [show w₁ (Sum.inr 0) = c from hw₁.2, show w₂ (Sum.inr 0) = c from hw₂.2]
    rw [← sum_elim_eq_self w₁, ← sum_elim_eq_self w₂]
    simp only at heq
    rw [heq, h1]
  · exact ⟨Sum.elim y (fun _ => c), ⟨by simpa using hy, by simp⟩, by simp⟩

theorem fiberCyl_union {α : Type} (C : Set (α → K)) (T₁ T₂ : Set K) :
    cellFiberCyl C (fun _ => T₁ ∪ T₂) =
      cellFiberCyl C (fun _ => T₁) ∪ cellFiberCyl C (fun _ => T₂) := by
  ext w
  simp only [cellFiberCyl, mem_ofPred_eq, mem_union]
  tauto

theorem disjoint_fiberCyl {α : Type} (C : Set (α → K)) {T₁ T₂ : Set K}
    (h : Disjoint T₁ T₂) :
    Disjoint (cellFiberCyl C fun _ => T₁) (cellFiberCyl C fun _ => T₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp h h₁.2 h₂.2

end Cylinders

/-! ### Definability -/

section Definability

variable {K : Type*} [Field K] [LinearOrder K] {L : Language} [L.Structure K] {B : Set K}

theorem definableMap_sum_elim {α : Type} [Finite α] {φ : (α ⊕ Fin 1 → K) → K}
    (hφ : B.DefinableFun L φ) :
    B.DefinableMap L
      (fun w : α ⊕ Fin 1 → K => Sum.elim (w ∘ Sum.inl) (fun _ : Fin 1 => φ w)) := by
  intro i
  rcases i with i | j
  · simpa using Set.DefinableFun.proj (A := B) L (i := (Sum.inl i : α ⊕ Fin 1))
  · simpa using hφ

theorem definableMap_snoc_split {n : ℕ} :
    B.DefinableMap L (fun x : Fin (n + 1) → K =>
      Sum.elim (Fin.init x) (fun _ : Fin 1 => x (Fin.last n))) := by
  intro i
  rcases i with i | j
  · simpa [Fin.init] using Set.DefinableFun.proj (A := B) L (i := i.castSucc)
  · simpa using Set.DefinableFun.proj (A := B) L (i := Fin.last n)

theorem definable_fiberCyl_of_snocSet {n : ℕ} {C : Set (Fin n → K)}
    {Fib : (Fin n → K) → Set K}
    (h : B.Definable L (cellSnocSet C Fib)) : B.Definable L (cellFiberCyl C Fib) := by
  convert definable_snoc_mem h (Sum.inl : Fin n → Fin n ⊕ Fin 1) (Sum.inr 0) using 1
  ext w
  simp [cellFiberCyl, cellSnocSet, Fin.init_snoc, Fin.snoc_last]

theorem definable_fiberCyl_const {α : Type} [Finite α] {C : Set (α → K)} {T : Set K}
    (hC : B.Definable L C) (hT : B.Definable L {v : Fin 1 → K | v 0 ∈ T}) :
    B.Definable L (cellFiberCyl C fun _ => T) := by
  convert (hC.preimage_comp Sum.inl).inter (hT.preimage_comp Sum.inr) using 1
  ext w
  rfl

variable (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

theorem definable_lt_const (c : K) (hc : B.DefinableFun L (fun _ : (Fin 1 → K) => c)) :
    B.Definable L {v : Fin 1 → K | c < v 0} :=
  definable_lt_of_fun F hF hc (Set.DefinableFun.proj L)

theorem definable_const_lt (c : K) (hc : B.DefinableFun L (fun _ : (Fin 1 → K) => c)) :
    B.Definable L {v : Fin 1 → K | v 0 < c} :=
  definable_lt_of_fun F hF (Set.DefinableFun.proj L) hc

omit hF in
theorem definable_eq_const (c : K) (hc : B.DefinableFun L (fun _ : (Fin 1 → K) => c)) :
    B.Definable L {v : Fin 1 → K | v 0 = c} :=
  (Set.DefinableFun.proj L).ofPred_eq hc

end Definability

end ResidueEulerUnique

open ResidueEulerUnique

/-! ### The Euler characteristic of the cylinders -/

section CylinderValues

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] {B : Set K} (F : OrderedFieldTerms L)
  (hF : InterpretsOrderedFieldTerms (A := K) F)

namespace DefinableEulerCharacteristic

variable (χ : DefinableEulerCharacteristic L B)

include hF

/-- A fiberwise bijection with `B`-definable last coordinate between a `B`-definable fibered set
and the cylinder over its base. -/
theorem chi_fiberCyl_eq {α : Type} [Finite α] {C : Set (α → K)} {Fib : (α → K) → Set K}
    {T : Set K} (hC : B.Definable L C) (hCF : B.Definable L (cellFiberCyl C Fib))
    (hT : B.Definable L {v : Fin 1 → K | v 0 ∈ T}) {ψ : (α → K) → K → K}
    (hψ : B.DefinableFun L (fun w : α ⊕ Fin 1 → K => ψ (w ∘ Sum.inl) (w (Sum.inr 0))))
    (h : ∀ y ∈ C, BijOn (ψ y) (Fib y) T) :
    χ.chi (cellFiberCyl C Fib) = χ.chi (cellFiberCyl C fun _ => T) :=
  χ.chi_eq_of_bijOn hCF (definable_fiberCyl_const hC hT) (definableMap_sum_elim hψ)
    (bijOn_fiberCyl h)

omit hF in
theorem chi_fiberCyl_singleton {α : Type} [Finite α] {C : Set (α → K)} (hC : B.Definable L C)
    (c : K) (hc : B.Definable L {v : Fin 1 → K | v 0 ∈ ({c} : Set K)}) :
    χ.chi (cellFiberCyl C fun _ => {c}) = χ.chi C :=
  χ.chi_eq_of_bijOn (definable_fiberCyl_const hC hc) hC (fun _ => Set.DefinableFun.proj L)
    (bijOn_fiberCyl_singleton C c)

theorem definable_unary_zero_lt :
    B.Definable L {v : Fin 1 → K | v 0 ∈ Ioi (0 : K)} :=
  definable_lt_const F hF 0 (fieldDefinableFun_zero F hF)

theorem definable_unary_one_lt :
    B.Definable L {v : Fin 1 → K | v 0 ∈ Ioi (1 : K)} :=
  definable_lt_const F hF 1 (fieldDefinableFun_one F hF)

theorem definable_unary_lt_zero :
    B.Definable L {v : Fin 1 → K | v 0 ∈ Iio (0 : K)} :=
  definable_const_lt F hF 0 (fieldDefinableFun_zero F hF)

theorem definable_unary_Ioo :
    B.Definable L {v : Fin 1 → K | v 0 ∈ Ioo (0 : K) 1} :=
  (definable_lt_const F hF 0 (fieldDefinableFun_zero F hF)).inter
    (definable_const_lt F hF 1 (fieldDefinableFun_one F hF))

theorem definable_unary_singleton_zero :
    B.Definable L {v : Fin 1 → K | v 0 ∈ ({0} : Set K)} :=
  definable_eq_const 0 (fieldDefinableFun_zero F hF)

theorem definable_unary_singleton_one :
    B.Definable L {v : Fin 1 → K | v 0 ∈ ({1} : Set K)} :=
  definable_eq_const 1 (fieldDefinableFun_one F hF)

omit hF in
theorem definable_unary_univ :
    B.Definable L {v : Fin 1 → K | v 0 ∈ (univ : Set K)} := by
  simp

/-- `χ(C × (0, 1)) = -χ(C)`. -/
theorem chi_cyl_Ioo {α : Type} [Finite α] {C : Set (α → K)} (hC : B.Definable L C) :
    χ.chi (cellFiberCyl C fun _ => Ioo (0 : K) 1) = -χ.chi C := by
  have hsplit : Ioi (0 : K) = (Ioo 0 1 ∪ {1}) ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · intro ht
      rcases lt_trichotomy t 1 with h | h | h
      · exact Or.inl (Or.inl ⟨ht, h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((⟨h, -⟩ | rfl) | h)
      · exact h
      · exact one_pos
      · exact one_pos.trans h
  have d01 := definable_fiberCyl_const hC (definable_unary_Ioo F hF)
  have d1 := definable_fiberCyl_const hC (definable_unary_singleton_one F hF)
  have dgt := definable_fiberCyl_const hC (definable_unary_one_lt F hF)
  have hunion := χ.chi_union _ _ (d01.union d1) dgt
    (by
      rw [← fiberCyl_union]
      refine disjoint_fiberCyl C (Set.disjoint_left.mpr fun t ht ht' => ?_)
      rcases ht with ⟨-, h⟩ | h
      · exact (h.trans ht').false
      · rw [mem_singleton_iff.mp h] at ht'
        exact lt_irrefl _ ht')
  rw [χ.chi_union _ _ d01 d1 (disjoint_fiberCyl C (Set.disjoint_left.mpr fun t ht ht' => by
      rw [mem_singleton_iff.mp ht'] at ht
      exact lt_irrefl _ ht.2)), ← fiberCyl_union, ← fiberCyl_union, ← hsplit,
    χ.chi_fiberCyl_singleton hC 1 (definable_unary_singleton_one F hF)] at hunion
  have hshift : χ.chi (cellFiberCyl C fun _ => Ioi (1 : K)) =
      χ.chi (cellFiberCyl C fun _ => Ioi (0 : K)) :=
    χ.chi_fiberCyl_eq F hF hC dgt (definable_unary_zero_lt F hF) (ψ := fun _ t => t - 1)
      (fieldDefinableFun_sub F hF (Set.DefinableFun.proj L) (fieldDefinableFun_one F hF))
      (fun _ _ => ⟨fun t ht => by simpa using ht, fun t _ s _ h => by simpa using h,
        fun s hs => ⟨s + 1, by simpa using hs, by simp⟩⟩)
  linarith

/-- `χ(C × (0, ∞)) = -χ(C)`. -/
theorem chi_cyl_Ioi {α : Type} [Finite α] {C : Set (α → K)} (hC : B.Definable L C) :
    χ.chi (cellFiberCyl C fun _ => Ioi (0 : K)) = -χ.chi C := by
  have hinv : χ.chi (cellFiberCyl C fun _ => Ioo (0 : K) 1) =
      χ.chi (cellFiberCyl C fun _ => Ioi (1 : K)) :=
    χ.chi_fiberCyl_eq F hF hC (definable_fiberCyl_const hC (definable_unary_Ioo F hF))
      (definable_unary_one_lt F hF) (ψ := fun _ t => t⁻¹)
      (fieldDefinableFun_inv F hF (Set.DefinableFun.proj L))
      (fun _ _ => ⟨fun t ht => (one_lt_inv₀ ht.1).mpr ht.2,
        fun t _ s _ h => inv_injective h,
        fun s hs => ⟨s⁻¹, ⟨inv_pos.mpr (one_pos.trans hs), inv_lt_one_of_one_lt₀ hs⟩,
          inv_inv s⟩⟩)
  have hshift : χ.chi (cellFiberCyl C fun _ => Ioi (1 : K)) =
      χ.chi (cellFiberCyl C fun _ => Ioi (0 : K)) :=
    χ.chi_fiberCyl_eq F hF hC (definable_fiberCyl_const hC (definable_unary_one_lt F hF))
      (definable_unary_zero_lt F hF) (ψ := fun _ t => t - 1)
      (fieldDefinableFun_sub F hF (Set.DefinableFun.proj L) (fieldDefinableFun_one F hF))
      (fun _ _ => ⟨fun t ht => by simpa using ht, fun t _ s _ h => by simpa using h,
        fun s hs => ⟨s + 1, by simpa using hs, by simp⟩⟩)
  rw [← hshift, ← hinv, χ.chi_cyl_Ioo F hF hC]

/-- `χ(C × K) = -χ(C)`. -/
theorem chi_cyl_univ {α : Type} [Finite α] {C : Set (α → K)} (hC : B.Definable L C) :
    χ.chi (cellFiberCyl C fun _ => (univ : Set K)) = -χ.chi C := by
  have hsplit : (univ : Set K) = (Iio 0 ∪ {0}) ∪ Ioi 0 := by
    ext t
    simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have dneg := definable_fiberCyl_const hC (definable_unary_lt_zero F hF)
  have d0 := definable_fiberCyl_const hC (definable_unary_singleton_zero F hF)
  have dpos := definable_fiberCyl_const hC (definable_unary_zero_lt F hF)
  have hunion := χ.chi_union _ _ (dneg.union d0) dpos
    (by
      rw [← fiberCyl_union]
      refine disjoint_fiberCyl C (Set.disjoint_left.mpr fun t ht ht' => ?_)
      rcases ht with h | h
      · exact (lt_asymm h ht')
      · rw [mem_singleton_iff.mp h] at ht'
        exact lt_irrefl _ ht')
  rw [χ.chi_union _ _ dneg d0 (disjoint_fiberCyl C (Set.disjoint_left.mpr fun t ht ht' => by
      rw [mem_singleton_iff.mp ht'] at ht
      exact lt_irrefl _ ht)), ← fiberCyl_union, ← fiberCyl_union, ← hsplit,
    χ.chi_fiberCyl_singleton hC 0 (definable_unary_singleton_zero F hF)] at hunion
  have hneg : χ.chi (cellFiberCyl C fun _ => Iio (0 : K)) =
      χ.chi (cellFiberCyl C fun _ => Ioi (0 : K)) :=
    χ.chi_fiberCyl_eq F hF hC dneg (definable_unary_zero_lt F hF) (ψ := fun _ t => 0 - t)
      (fieldDefinableFun_sub F hF (fieldDefinableFun_zero F hF) (Set.DefinableFun.proj L))
      (fun _ _ => ⟨fun t ht => by simpa using ht, fun t _ s _ h => by simpa using h,
        fun s hs => ⟨-s, by simpa using hs, by simp⟩⟩)
  rw [hunion, hneg, χ.chi_cyl_Ioi F hF hC]
  ring

end DefinableEulerCharacteristic

end CylinderValues

/-! ### Cells -/

section Cells

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  {L : Language} [L.Structure K] {B : Set K} (F : OrderedFieldTerms L)
  (hF : InterpretsOrderedFieldTerms (A := K) F)

namespace ResidueEulerUnique

/-- A fibered set with nonempty fibers projects onto its base. -/
theorem image_snocSet {n : ℕ} {C : Set (Fin n → K)} {Fib : (Fin n → K) → Set K}
    (h : ∀ y ∈ C, (Fib y).Nonempty) :
    (fun g : Fin (n + 1) → K => g ∘ Fin.castSucc) '' cellSnocSet C Fib = C := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · intro hy
    obtain ⟨t, ht⟩ := h y hy
    refine ⟨Fin.snoc y t, ?_, ?_⟩
    · simpa [cellSnocSet, Fin.init_snoc, Fin.snoc_last] using ⟨hy, ht⟩
    · funext i
      simp

/-- The base of a `B`-definable fibered set with nonempty fibers is `B`-definable. -/
theorem definable_base_of_snocSet {n : ℕ} {C : Set (Fin n → K)} {Fib : (Fin n → K) → Set K}
    (hS : B.Definable L (cellSnocSet C Fib)) (h : ∀ y ∈ C, (Fib y).Nonempty) :
    B.Definable L C := by
  rw [← image_snocSet h]
  exact hS.image_comp Fin.castSucc

end ResidueEulerUnique

namespace DefinableEulerCharacteristic

variable (χ : DefinableEulerCharacteristic L B)

include hF

/-- A `B`-definable fibered set that is fiberwise in bijection with `T`, by a map with
`B`-definable last coordinate, has the Euler characteristic of the cylinder `C × T`. -/
theorem chi_snocSet_eq {n : ℕ} {C : Set (Fin n → K)} {Fib : (Fin n → K) → Set K} {T : Set K}
    (hC : B.Definable L C) (hS : B.Definable L (cellSnocSet C Fib))
    (hT : B.Definable L {v : Fin 1 → K | v 0 ∈ T}) {ψ : (Fin n → K) → K → K}
    (hψ : B.DefinableFun L (fun w : Fin n ⊕ Fin 1 → K => ψ (w ∘ Sum.inl) (w (Sum.inr 0))))
    (h : ∀ y ∈ C, BijOn (ψ y) (Fib y) T) :
    χ.chi (cellSnocSet C Fib) = χ.chi (cellFiberCyl C fun _ => T) :=
  (χ.chi_eq_of_bijOn hS (definable_fiberCyl_of_snocSet hS) definableMap_snoc_split
    (bijOn_snocSet C Fib)).trans
    (χ.chi_fiberCyl_eq F hF hC (definable_fiberCyl_of_snocSet hS) hT hψ h)

end DefinableEulerCharacteristic

namespace ResidueEulerUnique

omit [TopologicalSpace K] in
theorem isLUB_fiber_bandOver_none {n : ℕ} {C : Set (Fin n → K)} {g : (Fin n → K) → K}
    {y : Fin n → K} (hy : y ∈ C) :
    IsLUB {t | Fin.snoc y t ∈ bandOver C none (some g)} (g y) := by
  convert isLUB_Iio (a := g y) using 1
  ext t
  simp [bandOver, Fin.init_snoc, Fin.snoc_last, hy]

include hF

omit [TopologicalSpace K] in
/-- The last coordinate of `w`, minus the greatest lower bound of the fiber of `C` over the other
coordinates, is a `B`-definable function. -/
theorem definableFun_sub_fiberGLB {n : ℕ} {C : Set (Fin (n + 1) → K)} (hC : B.Definable L C) :
    B.DefinableFun L
      (fun w : Fin n ⊕ Fin 1 → K => w (Sum.inr 0) - fiberGLB C (w ∘ Sum.inl)) :=
  fieldDefinableFun_sub F hF (Set.DefinableFun.proj L)
    ((definableFun_fiberGLB F hF hC).comp fun _ => Set.DefinableFun.proj L)

omit [TopologicalSpace K] in
theorem definableFun_fiberLUB_sub {n : ℕ} {C : Set (Fin (n + 1) → K)} (hC : B.Definable L C) :
    B.DefinableFun L
      (fun w : Fin n ⊕ Fin 1 → K => fiberLUB C (w ∘ Sum.inl) - w (Sum.inr 0)) :=
  fieldDefinableFun_sub F hF
    ((definableFun_fiberLUB F hF hC).comp fun _ => Set.DefinableFun.proj L)
    (Set.DefinableFun.proj L)

omit [TopologicalSpace K] in
theorem definableFun_fiber_ratio {n : ℕ} {C : Set (Fin (n + 1) → K)} (hC : B.Definable L C) :
    B.DefinableFun L (fun w : Fin n ⊕ Fin 1 → K =>
      (w (Sum.inr 0) - fiberGLB C (w ∘ Sum.inl)) *
        (fiberLUB C (w ∘ Sum.inl) - fiberGLB C (w ∘ Sum.inl))⁻¹) :=
  fieldDefinableFun_mul F hF (definableFun_sub_fiberGLB F hF hC)
    (fieldDefinableFun_inv F hF (fieldDefinableFun_sub F hF
      ((definableFun_fiberLUB F hF hC).comp fun _ => Set.DefinableFun.proj L)
      ((definableFun_fiberGLB F hF hC).comp fun _ => Set.DefinableFun.proj L)))

end ResidueEulerUnique

include hF

/-- **The Euler characteristic of a cell.** For a `B`-definable cell `C` there is `k` (the
dimension of `C`) with `χ(C) = (-1)^k` for every Euler characteristic `χ` on the `B`-definable
sets. -/
theorem exists_chi_cell {n : ℕ} {C : Set (Fin n → K)} (hC : IsOMinimalCell L n C)
    (hCdef : B.Definable L C) :
    ∃ k : ℕ, ∀ χ : DefinableEulerCharacteristic L B, χ.chi C = (-1) ^ k := by
  revert hCdef
  induction hC with
  | zero =>
    intro _
    exact ⟨0, fun χ => by simpa using χ.chi_point⟩
  | @graph n C' f _ _ _ ih =>
    intro hCdef
    have hS : B.Definable L (cellSnocSet C' fun y => {f y}) := hCdef
    have hC' : B.Definable L C' := definable_base_of_snocSet hS fun y _ => ⟨f y, rfl⟩
    obtain ⟨k, hk⟩ := ih hC'
    refine ⟨k, fun χ => ?_⟩
    have hfb (y : Fin n → K) (hy : y ∈ C') : fiberGLB (graphOver C' f) y = f y := by
      refine fiberGLB_eq ?_
      convert isGLB_singleton (a := f y) using 1
      ext t
      simp [graphOver, Fin.init_snoc, Fin.snoc_last, hy]
    have h := χ.chi_snocSet_eq F hF hC' hS
      (DefinableEulerCharacteristic.definable_unary_singleton_zero F hF)
      (ψ := fun y t => t - fiberGLB (graphOver C' f) y) (definableFun_sub_fiberGLB F hF hCdef)
      (fun y hy => by
        rw [hfb y hy]
        refine ⟨fun t ht => ?_, fun t ht s hs _ => ?_, fun s hs => ⟨f y, rfl, ?_⟩⟩
        · simp [mem_singleton_iff.mp ht]
        · rw [mem_singleton_iff.mp ht, mem_singleton_iff.mp hs]
        · simp [mem_singleton_iff.mp hs])
    change χ.chi (cellSnocSet C' fun y => {f y}) = _
    rw [h, χ.chi_fiberCyl_singleton hC' 0
      (DefinableEulerCharacteristic.definable_unary_singleton_zero F hF), hk χ]
  | @band n C' lo hi _ _ _ hlohi ih =>
    intro hCdef
    -- the fibers of the band
    let Fib : (Fin n → K) → Set K :=
      fun y => {t | (∀ f ∈ lo, f y < t) ∧ ∀ g ∈ hi, t < g y}
    have hS : B.Definable L (cellSnocSet C' Fib) := hCdef
    -- a fiberwise bijection onto a cylinder with `χ(C' × T) = -χ(C')`
    have key : ∀ (T : Set K) (ψ : (Fin n → K) → K → K), T.Nonempty →
        B.Definable L {v : Fin 1 → K | v 0 ∈ T} →
        B.DefinableFun L (fun w : Fin n ⊕ Fin 1 → K => ψ (w ∘ Sum.inl) (w (Sum.inr 0))) →
        (∀ y ∈ C', BijOn (ψ y) (Fib y) T) →
        (∀ (χ : DefinableEulerCharacteristic L B), B.Definable L C' →
          χ.chi (cellFiberCyl C' fun _ => T) = -χ.chi C') →
        ∃ k : ℕ, ∀ χ : DefinableEulerCharacteristic L B,
          χ.chi (bandOver C' lo hi) = (-1) ^ k := by
      intro T ψ hTne hT hψ hbij hcyl
      have hC' : B.Definable L C' := definable_base_of_snocSet hS fun y hy => by
        obtain ⟨t, ht, -⟩ := (hbij y hy).surjOn hTne.some_mem
        exact ⟨t, ht⟩
      obtain ⟨k, hk⟩ := ih hC'
      refine ⟨k + 1, fun χ => ?_⟩
      change χ.chi (cellSnocSet C' Fib) = _
      rw [χ.chi_snocSet_eq F hF hC' hS hT hψ hbij, hcyl χ hC', hk χ, pow_succ]
      ring
    cases lo with
    | none =>
      cases hi with
      | none =>
        refine key univ (fun _ t => t) ⟨0, trivial⟩
          (DefinableEulerCharacteristic.definable_unary_univ)
          (Set.DefinableFun.proj L) (fun y _ => ⟨fun _ _ => trivial, fun _ _ _ _ h => h,
            fun s _ => ⟨s, by simp [Fib], rfl⟩⟩) fun χ hC' => χ.chi_cyl_univ F hF hC'
      | some g =>
        have hgb (y : Fin n → K) (hy : y ∈ C') : fiberLUB (bandOver C' none (some g)) y = g y :=
          fiberLUB_eq (isLUB_fiber_bandOver_none hy)
        refine key (Ioi 0) (fun y t => fiberLUB (bandOver C' none (some g)) y - t)
          ⟨1, one_pos⟩ (DefinableEulerCharacteristic.definable_unary_zero_lt F hF)
          (definableFun_fiberLUB_sub F hF hCdef)
          (fun y hy => ?_) fun χ hC' => χ.chi_cyl_Ioi F hF hC'
        have hFib : Fib y = Iio (g y) := by
          ext t
          simp [Fib]
        rw [hFib, hgb y hy]
        exact ⟨fun t ht => sub_pos.mpr ht, fun t _ s _ h => by simpa using h,
          fun s hs => ⟨g y - s, by simpa using hs, by simp⟩⟩
    | some f =>
      cases hi with
      | none =>
        have hfb (y : Fin n → K) (hy : y ∈ C') : fiberGLB (bandOver C' (some f) none) y = f y :=
          fiberGLB_eq (isGLB_fiber_bandOver (fun g hg => by cases hg) hy)
        refine key (Ioi 0) (fun y t => t - fiberGLB (bandOver C' (some f) none) y)
          ⟨1, one_pos⟩ (DefinableEulerCharacteristic.definable_unary_zero_lt F hF)
          (definableFun_sub_fiberGLB F hF hCdef)
          (fun y hy => ?_) fun χ hC' => χ.chi_cyl_Ioi F hF hC'
        have hFib : Fib y = Ioi (f y) := by
          ext t
          simp [Fib]
        rw [hFib, hfb y hy]
        exact ⟨fun t ht => sub_pos.mpr ht, fun t _ s _ h => by simpa using h,
          fun s hs => ⟨s + f y, by simpa using hs, by simp⟩⟩
      | some g =>
        have hfg (y : Fin n → K) (hy : y ∈ C') : f y < g y := hlohi f rfl g rfl y hy
        have hfb (y : Fin n → K) (hy : y ∈ C') :
            fiberGLB (bandOver C' (some f) (some g)) y = f y :=
          fiberGLB_eq (isGLB_fiber_bandOver (fun g' hg' x hx => by
            cases hg'
            exact hfg x hx) hy)
        have hgb (y : Fin n → K) (hy : y ∈ C') :
            fiberLUB (bandOver C' (some f) (some g)) y = g y :=
          fiberLUB_eq (isLUB_fiber_bandOver hfg hy)
        refine key (Ioo 0 1) (fun y t => (t - fiberGLB (bandOver C' (some f) (some g)) y) *
            (fiberLUB (bandOver C' (some f) (some g)) y -
              fiberGLB (bandOver C' (some f) (some g)) y)⁻¹)
          ⟨2⁻¹, by norm_num, by norm_num⟩
          (DefinableEulerCharacteristic.definable_unary_Ioo F hF)
          (definableFun_fiber_ratio F hF hCdef) (fun y hy => ?_)
          fun χ hC' => χ.chi_cyl_Ioo F hF hC'
        have hFib : Fib y = Ioo (f y) (g y) := by
          ext t
          simp [Fib]
        have hd : 0 < g y - f y := sub_pos.mpr (hfg y hy)
        rw [hFib, hfb y hy, hgb y hy]
        refine ⟨fun t ht => ?_, fun t _ s _ h => ?_, fun s hs => ?_⟩
        · show (t - f y) * (g y - f y)⁻¹ ∈ Ioo 0 1
          rw [← div_eq_mul_inv]
          exact ⟨div_pos (sub_pos.mpr ht.1) hd, (div_lt_one hd).mpr (by linarith [ht.2])⟩
        · have := mul_right_cancel₀ (inv_ne_zero hd.ne') h
          simpa using this
        · refine ⟨f y + s * (g y - f y), ⟨?_, ?_⟩, ?_⟩
          · have := mul_pos hs.1 hd
            linarith
          · have := mul_lt_of_lt_one_left hd hs.2
            linarith
          · simp only
            field_simp
            ring

end Cells

/-! ### Uniqueness -/

section Uniqueness

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language} [L.Structure K] {B : Set K} (F : OrderedFieldTerms L)
  (hF : InterpretsOrderedFieldTerms (A := K) F)

include hF

/-- **Notation 3.20: there is only one Euler characteristic in the `K`-sort.** If the language
names the ordered-field operations and every `B`-definable set is a finite disjoint union of
`B`-definable cells, then any two Euler characteristics on the `B`-definable sets agree on every
`B`-definable set. -/
theorem DefinableEulerCharacteristic.chi_eq (cells : HasCellDecomposition L B)
    (χ χ' : DefinableEulerCharacteristic L B) {I : Type} [Finite I] {D : Set (I → K)}
    (hD : B.Definable L D) : χ.chi D = χ'.chi D := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have hD' : B.Definable L {y : Fin n → K | y ∘ e ∈ D} := hD.preimage_comp e
  have hbij : BijOn (fun x : I → K => x ∘ e.symm) D {y : Fin n → K | y ∘ e ∈ D} := by
    refine ⟨fun x hx => ?_, fun x _ x' _ h => ?_, fun y hy => ⟨y ∘ e, hy, ?_⟩⟩
    · simpa [Function.comp_assoc] using hx
    · have := congrArg (fun z : Fin n → K => z ∘ e) h
      simpa [Function.comp_assoc] using this
    · simp [Function.comp_assoc]
  have hred (χ : DefinableEulerCharacteristic L B) :
      χ.chi D = χ.chi {y : Fin n → K | y ∘ e ∈ D} :=
    χ.chi_eq_of_bijOn hD hD' (fun _ => Set.DefinableFun.proj L) hbij
  obtain ⟨m, C, hCdef, hCcell, hdisj, hcover⟩ := cells _ hD'
  choose k hk using fun i => exists_chi_cell F hF (hCcell i) (hCdef i)
  rw [hred χ, hred χ', ← hcover, χ.chi_iUnion C hCdef hdisj, χ'.chi_iUnion C hCdef hdisj]
  simp only [hk]

/-- The ordinary Euler characteristic of residue geometry on the `B`-definable sets
(`OrdinaryResidueEuler L B`) is unique: any two agree on every `B`-definable set. -/
theorem ordinaryResidueEuler_weight_eq (cells : HasCellDecomposition L B)
    (χ χ' : OrdinaryResidueEuler.{w} L B) {I : Type} [Finite I] (D : Set (I → K))
    (hD : B.Definable L D) : χ.weight D hD = χ'.weight D hD := by
  have h := DefinableEulerCharacteristic.chi_eq F hF cells
    (DefinableEulerCharacteristic.ofOrdinary χ) (DefinableEulerCharacteristic.ofOrdinary χ') hD
  simpa [DefinableEulerCharacteristic.ofOrdinary, hD] using h

/-- **Notation 3.20, uniqueness of `χ_K`**: there is at most one `OrdinaryResidueEuler L B`. -/
theorem ordinaryResidueEuler_eq (cells : HasCellDecomposition L B)
    (χ χ' : OrdinaryResidueEuler.{w} L B) : χ = χ' := by
  have h : ∀ {I : Type} [Finite I] (D : Set (I → K)) (hD : B.Definable L D),
      χ.weight D hD = χ'.weight D hD := fun D hD =>
    ordinaryResidueEuler_weight_eq F hF cells χ χ' D hD
  cases χ with
  | mk w₁ e₁ s₁ c₁ p₁ i₁ =>
    cases χ' with
    | mk w₂ e₂ s₂ c₂ p₂ i₂ =>
      have hw : @w₁ = @w₂ := by
        funext I inst D hD
        exact h D hD
      subst hw
      rfl

theorem subsingleton_ordinaryResidueEuler (cells : HasCellDecomposition L B) :
    Subsingleton (OrdinaryResidueEuler.{w} L B) :=
  ⟨ordinaryResidueEuler_eq F hF cells⟩

end Uniqueness

/-! ### The standing setting -/

namespace Standing

open IntegrationTCVF.Section2 (Section2Standing)

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {Th : L.Theory} [Th.IsUniversal] {Tv : (convexLanguage L).Theory}
  {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}

/-- **Notation 3.20 in the standing setting: `χ_K` is unique.** Every Euler characteristic of
residue geometry on the sets of residue tuples definable over the residues `B d S` of the base
equals `residueEuler std lit S`. -/
theorem residueEuler_unique {d : CanonicalQEModel Th Tv F powerGraph K}
    (std : Section2Standing d) (lit : PaperLiterature d) :
    canonical% d ∀ (S : SortedSubstructure
        (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
      (chi : OrdinaryResidueEuler.{u} L (B d S)), chi = residueEuler std lit S :=
  canonical% d fun S chi => ordinaryResidueEuler_eq F (hFres std) (cells std lit S) chi _

/-- **Notation 3.20 in the standing setting, for every Euler characteristic.** Every integer
valued invariant of the sets of residue tuples that is additive on disjoint unions of
`B d S`-definable sets, invariant under bijections with `B d S`-definable graph and equal to `1`
on a point agrees with `residueEuler std lit S` on every `B d S`-definable set. -/
theorem residueEuler_unique_definable {d : CanonicalQEModel Th Tv F powerGraph K}
    (std : Section2Standing d) (lit : PaperLiterature d) :
    canonical% d ∀ (S : SortedSubstructure
        (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow))
      (χ : DefinableEulerCharacteristic L (B d S)) {I : Type} [Finite I]
      (D : Set (I → Residue d.ring)) (hD : (B d S).Definable L D),
      χ.chi D = (residueEuler std lit S).weight D hD :=
  canonical% d fun S χ {_} _ D hD => by
    rw [DefinableEulerCharacteristic.chi_eq F (hFres std) (cells std lit S) χ
      (DefinableEulerCharacteristic.ofOrdinary (residueEuler std lit S)) hD]
    exact dite_eq_left hD

end Standing

end IntegrationTCVF.Section3
