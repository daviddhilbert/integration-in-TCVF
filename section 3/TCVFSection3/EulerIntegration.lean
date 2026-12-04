module

public import Mathlib.ModelTheory.Definability
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Finite.Sum

/-!
# Notation 3.20 · Euler characteristics and integration against them

The Euler characteristics `χ_{Γ,g}` and `χ_{Γ,b}` of Notation 3.20 are taken from the literature:
the o-minimal Euler characteristic and its behaviour in definable families (van den Dries,
*Tame Topology and O-minimal Structures*, Chapter 4, §2), and the two Euler characteristics of
an o-minimal ordered vector space, which differ on a half-line (Kageyama–Fujita, *Grothendieck
rings of o-minimal expansions of ordered abelian groups*; Hrushovski–Kazhdan, *Integration in
valued fields*, §9). An `EulerCharacteristic` records what is used: additivity, invariance under
definable bijections, finitely many values with definable level sets on the fibers of a
definable family, and the projection formula `χ(D) = Σ_c c χ{y : χ(D_y) = c}`. All sets are
definable with arbitrary parameters, since the convolution product of §3.2 evaluates `χ` on
sets defined with a parameter of `|Γ|`.

From these data we build the integral `∫ f dχ = Σ_c c χ(f = c)` of a constructible function
(finitely many values, definable level sets), and prove its linearity, its invariance under
definable bijections, and the Fubini formula; a fiberwise integral of a function constructible
over `A` is constructible over `A`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open FirstOrder FirstOrder.Language Set

variable {V : Type*} {J : Language} [J.Structure V]

theorem ite_pos_eq {c : Prop} [Decidable c] (h : c) {α : Sort*} {a b : α} :
    (if c then a else b) = a :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

theorem ite_neg_eq {c : Prop} [Decidable c] (h : ¬c) {α : Sort*} {a b : α} :
    (if c then a else b) = b :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

theorem dite_pos_eq {c : Prop} [Decidable c] (h : c) {α : Sort*} {a : c → α} {b : ¬c → α} :
    dite c a b = a h := by
  simp only [h, ↓reduceDIte]

theorem dite_neg_eq {c : Prop} [Decidable c] (h : ¬c) {α : Sort*} {a : c → α} {b : ¬c → α} :
    dite c a b = b h := by
  simp only [h, ↓reduceDIte]

/-- A finite union of definable sets, indexed by a finset, is definable. -/
theorem definable_biUnion_of_mem {A : Set V} {α ι : Type*} (s : Finset ι)
    {f : ι → Set (α → V)} (hf : ∀ i ∈ s, A.Definable J (f i)) :
    A.Definable J (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The fiber `D_y = {x : (x, y) ∈ D}` of a set of pairs. -/
@[expose]
def eulerFiber {I I' : Type} (D : Set (I ⊕ I' → V)) (y : I' → V) : Set (I → V) :=
  {x | Sum.elim x y ∈ D}

variable (V J) in
/-- **Notation 3.20, the Euler characteristics in the `Γ`-sort** (literature: van den Dries,
*Tame Topology*, Ch. 4, §2; Kageyama–Fujita; Hrushovski–Kazhdan, §9). An integer valued
invariant of the sets definable with parameters: additive, invariant under definable bijections,
with finitely many values on the fibers of a definable family, whose level sets are definable
over the parameters of the family, and with the projection formula. -/
structure EulerCharacteristic where
  /-- The Euler characteristic. -/
  chi : ∀ {I : Type} [Finite I], Set (I → V) → ℤ
  chi_empty : ∀ {I : Type} [Finite I], chi (∅ : Set (I → V)) = 0
  chi_point : chi (Set.univ : Set (Fin 0 → V)) = 1
  chi_union : ∀ {I : Type} [Finite I] (D E : Set (I → V)), (Set.univ : Set V).Definable J D →
    (Set.univ : Set V).Definable J E → Disjoint D E → chi (D ∪ E) = chi D + chi E
  chi_iso : ∀ {I I' : Type} [Finite I] [Finite I'] (D : Set (I → V)) (E : Set (I' → V))
    (e : D ≃ E), (Set.univ : Set V).Definable J D → (Set.univ : Set V).Definable J E →
    (Set.univ : Set V).Definable J
      {w : I ⊕ I' → V | ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
    chi D = chi E
  fiber_finite : ∀ {I I' : Type} [Finite I] [Finite I'] (D : Set (I ⊕ I' → V)),
    (Set.univ : Set V).Definable J D → (Set.range fun y : I' → V => chi (eulerFiber D y)).Finite
  fiber_definable : ∀ (A : Set V) {I I' : Type} [Finite I] [Finite I'] (D : Set (I ⊕ I' → V)),
    A.Definable J D → ∀ c : ℤ, A.Definable J {y : I' → V | chi (eulerFiber D y) = c}
  fubini : ∀ {I I' : Type} [Finite I] [Finite I'] (D : Set (I ⊕ I' → V)),
    (Set.univ : Set V).Definable J D → ∀ s : Finset ℤ, (∀ y, chi (eulerFiber D y) ∈ s) →
    chi D = ∑ c ∈ s, c * chi {y : I' → V | chi (eulerFiber D y) = c}

variable (J) in
/-- A constructible function over `A`: finitely many values, each taken on a set definable over
`A`. -/
@[expose]
def IsConstructible (A : Set V) {I : Type} (f : (I → V) → ℤ) : Prop :=
  (Set.range f).Finite ∧ ∀ c, A.Definable J {x | f x = c}

namespace IsConstructible

variable {A : Set V} {I : Type}

theorem mono {B : Set V} {f : (I → V) → ℤ} (h : IsConstructible J A f) (hAB : A ⊆ B) :
    IsConstructible J B f :=
  ⟨h.1, fun c => (h.2 c).mono hAB⟩

theorem const (c : ℤ) : IsConstructible J A (fun _ : I → V => c) := by
  refine ⟨(Set.finite_singleton c).subset (by rintro _ ⟨_, rfl⟩; rfl), fun d => ?_⟩
  by_cases h : c = d
  · convert (Set.definable_univ (L := J) (A := A) (α := I)) using 1
    ext x
    simp [h]
  · convert (Set.definable_empty (L := J) (A := A) (α := I)) using 1
    ext x
    simp [h]

theorem indicator {D : Set (I → V)} [DecidablePred (· ∈ D)]
    (hD : A.Definable J D) : IsConstructible J A (fun x => if x ∈ D then (1 : ℤ) else 0) := by
  refine ⟨((Set.finite_singleton (1 : ℤ)).insert 0).subset ?_, fun c => ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ D <;> simp [hx]
  · by_cases h1 : c = 1
    · subst h1
      convert hD using 1
      ext x
      by_cases hx : x ∈ D <;> simp [hx]
    · by_cases h0 : c = 0
      · subst h0
        convert hD.compl using 1
        ext x
        by_cases hx : x ∈ D <;> simp [hx]
      · convert (Set.definable_empty (L := J) (A := A) (α := I)) using 1
        ext x
        by_cases hx : x ∈ D <;> simp [hx, Ne.symm h1, Ne.symm h0]

/-- The level set of a combination of two constructible functions. -/
theorem definable_level₂ {f g : (I → V) → ℤ} (hf : IsConstructible J A f)
    (hg : IsConstructible J A g) (op : ℤ → ℤ → ℤ) (c : ℤ) :
    A.Definable J {x | op (f x) (g x) = c} := by
  classical
  let s := hf.1.toFinset
  let t := hg.1.toFinset
  have h : {x | op (f x) (g x) = c} =
      ⋃ p ∈ (s ×ˢ t).filter (fun p => op p.1 p.2 = c), {x | f x = p.1} ∩ {x | g x = p.2} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_filter, Finset.mem_product,
      exists_prop]
    constructor
    · intro hx
      exact ⟨(f x, g x), ⟨⟨by simp [s], by simp [t]⟩, hx⟩, rfl, rfl⟩
    · rintro ⟨p, ⟨_, hp⟩, h1, h2⟩
      rw [h1, h2]
      exact hp
  rw [h]
  exact definable_biUnion_of_mem _ fun p _ => (hf.2 p.1).inter (hg.2 p.2)

theorem comb {f g : (I → V) → ℤ} (hf : IsConstructible J A f) (hg : IsConstructible J A g)
    (op : ℤ → ℤ → ℤ) : IsConstructible J A (fun x => op (f x) (g x)) := by
  refine ⟨(hf.1.image2 op hg.1).subset ?_, definable_level₂ hf hg op⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, rfl⟩

theorem add {f g : (I → V) → ℤ} (hf : IsConstructible J A f) (hg : IsConstructible J A g) :
    IsConstructible J A (fun x => f x + g x) := comb hf hg (· + ·)

theorem mul {f g : (I → V) → ℤ} (hf : IsConstructible J A f) (hg : IsConstructible J A g) :
    IsConstructible J A (fun x => f x * g x) := comb hf hg (· * ·)

theorem neg {f : (I → V) → ℤ} (hf : IsConstructible J A f) :
    IsConstructible J A (fun x => -f x) := by
  have h := comb hf (const (A := A) (I := I) 0) (fun a _ => -a)
  exact h

theorem smul (c : ℤ) {f : (I → V) → ℤ} (hf : IsConstructible J A f) :
    IsConstructible J A (fun x => c * f x) :=
  comb (const (A := A) (I := I) c) hf (· * ·)

theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → (I → V) → ℤ}
    (hf : ∀ i ∈ s, IsConstructible J A (f i)) :
    IsConstructible J A (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (A := A) (I := I) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Composition with a definable map. -/
theorem comp {I' : Type} [Finite I'] {f : (I' → V) → ℤ} (hf : IsConstructible J A f)
    {e : (I → V) → (I' → V)} (he : A.DefinableMap J e) : IsConstructible J A (f ∘ e) := by
  refine ⟨hf.1.subset ?_, fun c => (hf.2 c).preimage_map he⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨e x, rfl⟩

end IsConstructible

namespace EulerCharacteristic

variable (χ : EulerCharacteristic V J)

theorem chi_biUnion {I : Type} [Finite I] {ι : Type*} (s : Finset ι) (D : ι → Set (I → V))
    (hD : ∀ i ∈ s, (Set.univ : Set V).Definable J (D i))
    (hdisj : (s : Set ι).PairwiseDisjoint D) :
    χ.chi (⋃ i ∈ s, D i) = ∑ i ∈ s, χ.chi (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using χ.chi_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      χ.chi_union _ _ (hD a (Finset.mem_insert_self a s))
        (definable_biUnion_of_mem s fun i hi => hD i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (by simp))]
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hdisj (by simp) (by simp [hi]) (fun h => ha (h ▸ hi))

/-- The integral `∫ f dχ = Σ_c c χ(f = c)` of a function with finitely many values. -/
@[expose]
def integral {I : Type} [Finite I] (f : (I → V) → ℤ) : ℤ := by
  classical
  exact if h : (Set.range f).Finite then ∑ c ∈ h.toFinset, c * χ.chi {x | f x = c} else 0

theorem integral_eq_sum {I : Type} [Finite I] {f : (I → V) → ℤ}
    (hf : IsConstructible J (Set.univ : Set V) f) (s : Finset ℤ) (hs : ∀ x, f x ∈ s) :
    χ.integral f = ∑ c ∈ s, c * χ.chi {x | f x = c} := by
  classical
  unfold integral
  simp only [hf.1, ↓reduceDIte]
  apply Finset.sum_subset
  · intro c hc
    obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset hf.1).mp hc
    exact hs x
  · intro c _ hc
    have h : {x | f x = c} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx
      exact hc ((Set.Finite.mem_toFinset hf.1).mpr ⟨x, hx⟩)
    rw [h, χ.chi_empty, mul_zero]

/-- The integral over a finite definable partition on whose parts the function is constant. -/
theorem integral_partition {I : Type} [Finite I] {ι : Type*} (s : Finset ι)
    (P : ι → Set (I → V)) (hP : ∀ i ∈ s, (Set.univ : Set V).Definable J (P i))
    (hdisj : (s : Set ι).PairwiseDisjoint P) (hcover : ∀ x, ∃ i ∈ s, x ∈ P i)
    {f : (I → V) → ℤ} (hf : IsConstructible J (Set.univ : Set V) f) (v : ι → ℤ)
    (hv : ∀ i ∈ s, ∀ x ∈ P i, f x = v i) :
    χ.integral f = ∑ i ∈ s, v i * χ.chi (P i) := by
  classical
  have hrange : ∀ x, f x ∈ s.image v := by
    intro x
    obtain ⟨i, hi, hx⟩ := hcover x
    exact Finset.mem_image.mpr ⟨i, hi, (hv i hi x hx).symm⟩
  rw [χ.integral_eq_sum hf _ hrange]
  have hlevel (c : ℤ) (hc : c ∈ s.image v) :
      {x | f x = c} = ⋃ i ∈ s.filter (fun i => v i = c), P i := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := hcover x
      exact ⟨i, ⟨hi, (hv i hi x hxi).symm.trans hx⟩, hxi⟩
    · rintro ⟨i, ⟨hi, hvi⟩, hxi⟩
      exact (hv i hi x hxi).trans hvi
  have hstep : ∀ c ∈ s.image v, c * χ.chi {x | f x = c} =
      ∑ i ∈ s.filter (fun i => v i = c), v i * χ.chi (P i) := by
    intro c hc
    rw [hlevel c hc, χ.chi_biUnion _ _ (fun i hi => hP i (Finset.mem_filter.mp hi).1)
      (hdisj.subset (by intro i hi; exact (Finset.mem_filter.mp hi).1)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hstep]
  exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem v hi) _

theorem integral_add {I : Type} [Finite I] {f g : (I → V) → ℤ}
    (hf : IsConstructible J (Set.univ : Set V) f) (hg : IsConstructible J (Set.univ : Set V) g) :
    χ.integral (fun x => f x + g x) = χ.integral f + χ.integral g := by
  classical
  let s := hf.1.toFinset ×ˢ hg.1.toFinset
  let P : ℤ × ℤ → Set (I → V) := fun p => {x | f x = p.1} ∩ {x | g x = p.2}
  have hP : ∀ p ∈ s, (Set.univ : Set V).Definable J (P p) :=
    fun p _ => (hf.2 p.1).inter (hg.2 p.2)
  have hdisj : (s : Set (ℤ × ℤ)).PairwiseDisjoint P := by
    intro p _ q _ hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have hcover : ∀ x, ∃ p ∈ s, x ∈ P p :=
    fun x => ⟨(f x, g x), Finset.mem_product.mpr ⟨by simp, by simp⟩, rfl, rfl⟩
  rw [χ.integral_partition s P hP hdisj hcover (hf.add hg) (fun p => p.1 + p.2)
      (fun p _ x hx => by rw [hx.1, hx.2]),
    χ.integral_partition s P hP hdisj hcover hf (fun p => p.1) (fun p _ x hx => hx.1),
    χ.integral_partition s P hP hdisj hcover hg (fun p => p.2) (fun p _ x hx => hx.2),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => add_mul _ _ _

theorem integral_smul {I : Type} [Finite I] (c : ℤ) {f : (I → V) → ℤ}
    (hf : IsConstructible J (Set.univ : Set V) f) :
    χ.integral (fun x => c * f x) = c * χ.integral f := by
  classical
  let s := hf.1.toFinset
  let P : ℤ → Set (I → V) := fun a => {x | f x = a}
  have hdisj : (s : Set ℤ).PairwiseDisjoint P := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    exact hab (h1.symm.trans h2)
  have hcover : ∀ x, ∃ a ∈ s, x ∈ P a := fun x => ⟨f x, by simp [s], rfl⟩
  rw [χ.integral_partition s P (fun a _ => hf.2 a) hdisj hcover (hf.smul c) (fun a => c * a)
      (fun a _ x hx => by rw [show f x = a from hx]),
    χ.integral_partition s P (fun a _ => hf.2 a) hdisj hcover hf (fun a => a) (fun a _ x hx => hx),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

theorem integral_neg {I : Type} [Finite I] {f : (I → V) → ℤ}
    (hf : IsConstructible J (Set.univ : Set V) f) :
    χ.integral (fun x => -f x) = -χ.integral f := by
  have h := χ.integral_smul (-1) hf
  simp only [neg_one_mul] at h
  exact h

theorem integral_finset_sum {I : Type} [Finite I] {ι : Type*} (s : Finset ι)
    {f : ι → (I → V) → ℤ} (hf : ∀ i ∈ s, IsConstructible J (Set.univ : Set V) (f i)) :
    χ.integral (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, χ.integral (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := χ.integral_smul 0 (IsConstructible.const (J := J) (A := (Set.univ : Set V))
      (I := I) 0)
    simpa using h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [χ.integral_add (hf a (Finset.mem_insert_self a s))
      (IsConstructible.finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem integral_indicator {I : Type} [Finite I] {D : Set (I → V)} [DecidablePred (· ∈ D)]
    (hD : (Set.univ : Set V).Definable J D) :
    χ.integral (fun x => if x ∈ D then (1 : ℤ) else 0) = χ.chi D := by
  classical
  let s : Finset Bool := {true, false}
  let P : Bool → Set (I → V) := fun b => if b then D else Dᶜ
  have hdisj : (s : Set Bool).PairwiseDisjoint P := by
    intro a _ b _ hab
    rw [Function.onFun]
    cases a <;> cases b <;> simp_all [P, disjoint_compl_left, disjoint_compl_right]
  have hcover : ∀ x, ∃ b ∈ s, x ∈ P b := by
    intro x
    by_cases hx : x ∈ D
    · exact ⟨true, by simp [s], by simp [P, hx]⟩
    · exact ⟨false, by simp [s], by simp [P, hx]⟩
  have hc : IsConstructible J (Set.univ : Set V) (fun x => if x ∈ D then (1 : ℤ) else 0) := by
    have := IsConstructible.indicator (A := (Set.univ : Set V)) hD
    convert this
  rw [χ.integral_partition s P (fun b _ => by cases b <;> simp [P, hD, hD.compl]) hdisj hcover
    hc (fun b => if b then 1 else 0) (fun b _ x hx => by cases b <;> simp_all [P])]
  simp [s, P]

/-- The integral of a function constant on a definable set and zero outside it. -/
theorem integral_const_indicator {I : Type} [Finite I] {D : Set (I → V)} [DecidablePred (· ∈ D)]
    (hD : (Set.univ : Set V).Definable J D) (c : ℤ) {f : (I → V) → ℤ}
    (hf : ∀ x, f x = if x ∈ D then c else 0) : χ.integral f = c * χ.chi D := by
  classical
  have hfun : f = fun x => c * (if x ∈ D then (1 : ℤ) else 0) := by
    funext x
    rw [hf x]
    split_ifs <;> simp
  rw [hfun, χ.integral_smul c (by convert IsConstructible.indicator (A := (Set.univ : Set V)) hD),
    χ.integral_indicator hD]

/-- **Invariance of the integral under a definable bijection.** -/
theorem integral_comp_equiv {I I' : Type} [Finite I] [Finite I'] (e : (I → V) ≃ (I' → V))
    (he : (Set.univ : Set V).Definable J {w : I ⊕ I' → V | e (w ∘ Sum.inl) = w ∘ Sum.inr})
    {f : (I' → V) → ℤ} (hf : IsConstructible J (Set.univ : Set V) f)
    (hfe : IsConstructible J (Set.univ : Set V) (f ∘ e)) :
    χ.integral (f ∘ e) = χ.integral f := by
  classical
  let s := hf.1.toFinset
  have hs : ∀ y, f y ∈ s := fun y => by simp [s]
  rw [χ.integral_eq_sum hfe s (fun x => hs (e x)), χ.integral_eq_sum hf s hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  let D := {x : I → V | (f ∘ e) x = c}
  let E := {y : I' → V | f y = c}
  let eq : D ≃ E :=
    { toFun := fun x => ⟨e x.val, x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        change f (e (e.symm y.val)) = c
        rw [e.apply_symm_apply]
        exact y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  refine χ.chi_iso D E eq (hfe.2 c) (hf.2 c) ?_
  have h := he.inter ((hfe.2 c).preimage_comp Sum.inl)
  convert h using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨x, hx, hex⟩
    refine ⟨?_, ?_⟩
    · rw [← hx]
      exact hex
    · rw [← hx]
      exact x.property
  · rintro ⟨h1, h2⟩
    exact ⟨⟨w ∘ Sum.inl, h2⟩, rfl, h1⟩

/-- A fiberwise integral of a function constructible over `A` is constructible over `A`. -/
theorem fiberIntegral_constructible (A : Set V) {I I' : Type} [Finite I] [Finite I']
    {Φ : (I ⊕ I' → V) → ℤ} (hΦ : IsConstructible J A Φ) :
    IsConstructible J A (fun y : I' → V => χ.integral fun x : I → V => Φ (Sum.elim x y)) := by
  classical
  let s := hΦ.1.toFinset
  have hfun : (fun y : I' → V => χ.integral fun x : I → V => Φ (Sum.elim x y)) =
      fun y => ∑ c ∈ s, c * χ.chi (eulerFiber {w | Φ w = c} y) := by
    funext y
    have hc : IsConstructible J (Set.univ : Set V) (fun x : I → V => Φ (Sum.elim x y)) := by
      refine ⟨hΦ.1.subset ?_, fun c => ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, rfl⟩
      · have h := ((hΦ.2 c).mono (Set.subset_univ A)).preimage_map
          (F := fun x : I → V => Sum.elim x y) (fun i => ?_)
        · exact h
        · cases i with
          | inl i => exact Set.DefinableFun.proj J
          | inr i => exact J.definableFun_const _ (Set.mem_univ _)
    rw [χ.integral_eq_sum hc s (fun x => by simp [s])]
    rfl
  rw [hfun]
  refine IsConstructible.finset_sum s fun c _ => IsConstructible.smul c ⟨?_, fun m => ?_⟩
  · exact χ.fiber_finite _ ((hΦ.2 c).mono (Set.subset_univ A))
  · exact χ.fiber_definable A _ (hΦ.2 c) m

/-- **Fubini's formula for the integral.** -/
theorem integral_sum_elim {I I' : Type} [Finite I] [Finite I'] {Φ : (I ⊕ I' → V) → ℤ}
    (hΦ : IsConstructible J (Set.univ : Set V) Φ) :
    χ.integral Φ = χ.integral fun y : I' → V => χ.integral fun x : I → V => Φ (Sum.elim x y) := by
  classical
  let s := hΦ.1.toFinset
  have hs : ∀ w, Φ w ∈ s := fun w => by simp [s]
  -- the fiberwise integral is a combination of fiberwise Euler characteristics
  have hfib (c : ℤ) : IsConstructible J (Set.univ : Set V)
      (fun y : I' → V => χ.chi (eulerFiber {w | Φ w = c} y)) :=
    ⟨χ.fiber_finite _ (hΦ.2 c), fun m => χ.fiber_definable _ _ (hΦ.2 c) m⟩
  have hinner : (fun y : I' → V => χ.integral fun x : I → V => Φ (Sum.elim x y)) =
      fun y => ∑ c ∈ s, c * χ.chi (eulerFiber {w | Φ w = c} y) := by
    funext y
    have hc : IsConstructible J (Set.univ : Set V) (fun x : I → V => Φ (Sum.elim x y)) := by
      refine ⟨hΦ.1.subset ?_, fun c => ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, rfl⟩
      · have h := (hΦ.2 c).preimage_map (F := fun x : I → V => Sum.elim x y) (fun i => ?_)
        · exact h
        · cases i with
          | inl i => exact Set.DefinableFun.proj J
          | inr i => exact J.definableFun_const _ (Set.mem_univ _)
    rw [χ.integral_eq_sum hc s (fun x => hs _)]
    rfl
  rw [hinner, χ.integral_finset_sum s (fun c _ => (hfib c).smul c), χ.integral_eq_sum hΦ s hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [χ.integral_smul c (hfib c)]
  congr 1
  let t := (hfib c).1.toFinset
  rw [χ.integral_eq_sum (hfib c) t (fun y => by simp [t])]
  exact χ.fubini _ (hΦ.2 c) t (fun y => by simp [t])

/-- A point has Euler characteristic `1`. -/
theorem chi_singleton {I : Type} [Finite I] (x : I → V) : χ.chi ({x} : Set (I → V)) = 1 := by
  rw [← χ.chi_point]
  refine χ.chi_iso ({x} : Set (I → V)) (Set.univ : Set (Fin 0 → V))
    { toFun := fun _ => ⟨Fin.elim0, Set.mem_univ _⟩
      invFun := fun _ => ⟨x, rfl⟩
      left_inv := fun y => Subtype.ext y.property.symm
      right_inv := fun y => Subtype.ext (funext fun i => i.elim0) } ?_ Set.definable_univ ?_
  · have h : ({x} : Set (I → V)) = {y | ∀ i, y i = x i} := by
      ext y
      simp [funext_iff]
    rw [h, Set.ofPred_forall]
    exact Set.definable_iInter_of_finite fun i =>
      (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ (x i))
  · have h : (Set.univ : Set V).Definable J {w : I ⊕ Fin 0 → V | ∀ i, w (Sum.inl i) = x i} := by
      rw [Set.ofPred_forall]
      exact Set.definable_iInter_of_finite fun i =>
        (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ (x i))
    convert h using 1
    ext w
    constructor
    · rintro ⟨y, hy, _⟩ i
      exact (congrFun hy i).symm.trans (congrFun y.property i)
    · intro hw
      exact ⟨⟨x, rfl⟩, funext fun i => (hw i).symm, funext fun i => i.elim0⟩

end EulerCharacteristic

end IntegrationTCVF.Section3
