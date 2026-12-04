module

public import TCVFSection3.EulerIntegration
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Tactic

/-!
# §3.2 · The convolution ring `fn(|Γ|, ℤ)` and Remark 3.21

For an ordered abelian group `V` (in the application `|Γ|`, written additively) with an Euler
characteristic `χ` (Notation 3.20) and a subgroup `G` of parameters (the base), `fn(V, ℤ)` is
the set of functions `f : V → ℤ` with finitely many values, each taken on a set definable over
`G` (`EulerFn`). With pointwise addition and the convolution product
`(f * g)(t) = Σ_m m χ{a : f(a) g(t - a) = m} = ∫ f(a) g(t - a) dχ(a)` it is a commutative ring
(`EulerFn.instCommRing`): commutativity is the change of variables `a ↦ t - a`, associativity is
the Fubini formula together with the change of variables `(b, a) ↦ (a - b, b)`.

Remark 3.21, in the form used in §3.2 (on `|Γ|`): with `p_t`, `q_t`, `r` the characteristic
functions of `{t}`, `(t, ∞)` and `V`, and `c = χ(0, ∞)`,
`p_s p_t = p_{s+t}`, `p_s q_t = q_{s+t}`, `q_s q_t = -q_{s+t}`, `r p_t = r`, `r q_t = c r` and
`r r = (2c + 1) r`. For the geometric Euler characteristic (`c = -1`) this gives `r r = -r` and
`r q_t = -r`; for the bounded one (`c = 0`), `r r = r` and `r q_t = 0`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open FirstOrder FirstOrder.Language Set

variable {V : Type*} [AddCommGroup V] {J : Language} [J.Structure V]

/-! ### Definable maps of `V` -/

section DefinableMaps

variable {A : Set V} {α : Type*}

/-- The sum of two definable functions is definable. -/
theorem definableFun_add
    (hadd : A.DefinableFun J (fun x : Fin 2 → V => x 0 + x 1)) {f g : (α → V) → V}
    (hf : A.DefinableFun J f) (hg : A.DefinableFun J g) :
    A.DefinableFun J (fun x => f x + g x) := by
  have hmap : A.DefinableMap J (fun x : α → V => ![f x, g x]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact Set.DefinableFun.comp hmap hadd

/-- The negative of a definable function is definable. -/
theorem definableFun_neg (hneg : A.DefinableFun J (fun x : Fin 1 → V => -x 0))
    {f : (α → V) → V} (hf : A.DefinableFun J f) : A.DefinableFun J (fun x => -f x) := by
  have hmap : A.DefinableMap J (fun x : α → V => ![f x]) := by
    intro i
    fin_cases i
    exact hf
  exact Set.DefinableFun.comp hmap hneg

end DefinableMaps

/-- Data of an ordered abelian group `V` over a subgroup `G` of parameters: addition, negation
and the order are definable over `G`. -/
structure OrderedValueData [LinearOrder V] (J : Language) [J.Structure V] (G : AddSubgroup V) :
    Prop where
  add : (G : Set V).DefinableFun J (fun x : Fin 2 → V => x 0 + x 1)
  neg : (G : Set V).DefinableFun J (fun x : Fin 1 → V => -x 0)
  lt : (G : Set V).Definable J {x : Fin 2 → V | x 0 < x 1}

variable [LinearOrder V] {G : AddSubgroup V}

namespace OrderedValueData

variable (hV : OrderedValueData J G)
include hV

theorem add' {A : Set V} (hA : (G : Set V) ⊆ A) {α : Type*} {f g : (α → V) → V}
    (hf : A.DefinableFun J f) (hg : A.DefinableFun J g) :
    A.DefinableFun J (fun x => f x + g x) :=
  definableFun_add (hV.add.mono hA) hf hg

theorem neg' {A : Set V} (hA : (G : Set V) ⊆ A) {α : Type*} {f : (α → V) → V}
    (hf : A.DefinableFun J f) : A.DefinableFun J (fun x => -f x) :=
  definableFun_neg (hV.neg.mono hA) hf

theorem sub' {A : Set V} (hA : (G : Set V) ⊆ A) {α : Type*} {f g : (α → V) → V}
    (hf : A.DefinableFun J f) (hg : A.DefinableFun J g) :
    A.DefinableFun J (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hV.add' hA hf (hV.neg' hA hg)

theorem lt' {A : Set V} (hA : (G : Set V) ⊆ A) {α : Type*} {f g : (α → V) → V}
    (hf : A.DefinableFun J f) (hg : A.DefinableFun J g) :
    A.Definable J {x | f x < g x} := by
  have hmap : A.DefinableMap J (fun x : α → V => ![f x, g x]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (hV.lt.mono hA).preimage_map hmap

end OrderedValueData

omit [AddCommGroup V] [LinearOrder V] in
/-- The graph of a definable map of tuples is definable. -/
theorem definable_graph_of_definableMap {A : Set V} {I I' : Type} [Finite I] [Finite I']
    {e : (I → V) → (I' → V)} (he : A.DefinableMap J e) :
    A.Definable J {w : I ⊕ I' → V | e (w ∘ Sum.inl) = w ∘ Sum.inr} := by
  have h : {w : I ⊕ I' → V | e (w ∘ Sum.inl) = w ∘ Sum.inr} =
      ⋂ i, {w : I ⊕ I' → V | e (w ∘ Sum.inl) i = w (Sum.inr i)} := by
    ext w
    simp [funext_iff]
  rw [h]
  refine Set.definable_iInter_of_finite fun i => ?_
  have hi : A.DefinableFun J (fun w : I ⊕ I' → V => e (w ∘ Sum.inl) i) := by
    have hmap : A.DefinableMap J (fun w : I ⊕ I' → V => w ∘ Sum.inl) :=
      fun j => Set.DefinableFun.proj J
    exact Set.DefinableFun.comp hmap (he i)
  exact hi.ofPred_eq (Set.DefinableFun.proj J)

/-! ### Euler characteristic of intervals -/

namespace EulerCharacteristic

variable (χ : EulerCharacteristic V J) (hV : OrderedValueData J G)

omit [AddCommGroup V] [LinearOrder V] in
/-- Invariance of `χ` under a definable bijection of `V^I`, read on preimages. -/
theorem chi_preimage_equiv {I : Type} [Finite I] (e : (I → V) ≃ (I → V))
    (he : (Set.univ : Set V).DefinableMap J e) {E : Set (I → V)}
    (hE : (Set.univ : Set V).Definable J E) : χ.chi (e ⁻¹' E) = χ.chi E := by
  classical
  have hE' : (Set.univ : Set V).Definable J (e ⁻¹' E) := hE.preimage_map he
  have hfun : ((fun y => if y ∈ E then (1 : ℤ) else 0) ∘ e) =
      fun x => if x ∈ e ⁻¹' E then (1 : ℤ) else 0 := by
    funext x
    simp
  have h := χ.integral_comp_equiv e (definable_graph_of_definableMap he)
    (f := fun y => if y ∈ E then (1 : ℤ) else 0)
    (IsConstructible.indicator hE) (by rw [hfun]; exact IsConstructible.indicator hE')
  rw [← χ.integral_indicator hE', ← χ.integral_indicator hE, ← hfun]
  exact h

/-- The translation `x ↦ x + s` of `V`. -/
@[expose]
def translation (s : V) : (Fin 1 → V) ≃ (Fin 1 → V) where
  toFun x := fun _ => x 0 + s
  invFun x := fun _ => x 0 - s
  left_inv x := funext fun i => by fin_cases i; simp
  right_inv x := funext fun i => by fin_cases i; simp

/-- The reflection `x ↦ v - x` of `V`. -/
@[expose]
def reflection (v : V) : (Fin 1 → V) ≃ (Fin 1 → V) where
  toFun x := fun _ => v - x 0
  invFun x := fun _ => v - x 0
  left_inv x := funext fun i => by fin_cases i; simp
  right_inv x := funext fun i => by fin_cases i; simp

include hV in
theorem translation_definable (s : V) :
    (Set.univ : Set V).DefinableMap J (translation s) := fun _ =>
  hV.add' (Set.subset_univ _) (Set.DefinableFun.proj J) (J.definableFun_const _ (Set.mem_univ s))

include hV in
theorem reflection_definable (v : V) :
    (Set.univ : Set V).DefinableMap J (reflection v) := fun _ =>
  hV.sub' (Set.subset_univ _) (J.definableFun_const _ (Set.mem_univ v)) (Set.DefinableFun.proj J)

include hV in
theorem definable_upperRay (s : V) :
    (Set.univ : Set V).Definable J {x : Fin 1 → V | s < x 0} :=
  hV.lt' (Set.subset_univ _) (J.definableFun_const _ (Set.mem_univ s)) (Set.DefinableFun.proj J)

include hV in
theorem definable_lowerRay (s : V) :
    (Set.univ : Set V).Definable J {x : Fin 1 → V | x 0 < s} :=
  hV.lt' (Set.subset_univ _) (Set.DefinableFun.proj J) (J.definableFun_const _ (Set.mem_univ s))

/-- The Euler characteristic `c = χ(0, ∞)` of an open half-line. -/
@[expose]
def rayValue : ℤ := χ.chi {x : Fin 1 → V | 0 < x 0}

variable [IsOrderedAddMonoid V] in
include hV in
theorem chi_upperRay (s : V) : χ.chi {x : Fin 1 → V | s < x 0} = χ.rayValue := by
  have h := χ.chi_preimage_equiv (translation (-s)) (translation_definable hV (-s))
    (definable_upperRay hV 0)
  unfold rayValue
  convert h using 2
  ext x
  simp [translation, ← sub_eq_add_neg, sub_pos]

variable [IsOrderedAddMonoid V] in
include hV in
theorem chi_lowerRay (s : V) : χ.chi {x : Fin 1 → V | x 0 < s} = χ.rayValue := by
  have h := χ.chi_preimage_equiv (reflection s) (reflection_definable hV s)
    (definable_upperRay hV 0)
  unfold rayValue
  convert h using 2
  ext x
  simp [reflection, sub_pos]

omit [AddCommGroup V] [LinearOrder V] in
theorem chi_singleton₁ (s : V) : χ.chi {x : Fin 1 → V | x 0 = s} = 1 := by
  have h : {x : Fin 1 → V | x 0 = s} = {fun _ => s} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => by rw [h]⟩
  rw [h]
  exact χ.chi_singleton _

variable [IsOrderedAddMonoid V] in
include hV in
/-- A bounded open interval has Euler characteristic `-1`. -/
theorem chi_interval {s u : V} (hsu : s < u) :
    χ.chi {x : Fin 1 → V | s < x 0 ∧ x 0 < u} = -1 := by
  have hdef1 : (Set.univ : Set V).Definable J {x : Fin 1 → V | s < x 0 ∧ x 0 < u} :=
    (definable_upperRay hV s).inter (definable_lowerRay hV u)
  have hdef2 : (Set.univ : Set V).Definable J {x : Fin 1 → V | x 0 = u} :=
    (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ u)
  have hsplit : {x : Fin 1 → V | s < x 0} =
      ({x : Fin 1 → V | s < x 0 ∧ x 0 < u} ∪ {x | x 0 = u}) ∪ {x | u < x 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro h
      rcases lt_trichotomy (x 0) u with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
    · rintro ((⟨h, _⟩ | h) | h)
      · exact h
      · rw [h]
        exact hsu
      · exact hsu.trans h
  have h := congrArg χ.chi hsplit
  rw [χ.chi_union _ _ (hdef1.union hdef2) (definable_upperRay hV u)
      (by
        rw [Set.disjoint_left]
        rintro x (⟨_, h⟩ | h) h'
        · exact lt_asymm h h'
        · rw [mem_ofPred_eq] at h h'
          rw [h] at h'
          exact lt_irrefl _ h'),
    χ.chi_union _ _ hdef1 hdef2
      (by
        rw [Set.disjoint_left]
        rintro x ⟨_, h⟩ h'
        rw [mem_ofPred_eq] at h'
        rw [h'] at h
        exact lt_irrefl _ h),
    χ.chi_upperRay hV, χ.chi_upperRay hV, χ.chi_singleton₁] at h
  omega

variable [IsOrderedAddMonoid V] in
include hV in
/-- The whole line has Euler characteristic `2c + 1`. -/
theorem chi_line : χ.chi (Set.univ : Set (Fin 1 → V)) = 2 * χ.rayValue + 1 := by
  have hdef2 : (Set.univ : Set V).Definable J {x : Fin 1 → V | x 0 = 0} :=
    (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ 0)
  have hsplit : (Set.univ : Set (Fin 1 → V)) =
      ({x : Fin 1 → V | x 0 < 0} ∪ {x | x 0 = 0}) ∪ {x | 0 < x 0} := by
    ext x
    simp only [mem_univ, mem_ofPred_eq, mem_union, true_iff]
    rcases lt_trichotomy (x 0) 0 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  rw [hsplit, χ.chi_union _ _ ((definable_lowerRay hV 0).union hdef2) (definable_upperRay hV 0)
      (by
        rw [Set.disjoint_left]
        rintro x (h | h) h'
        · exact lt_asymm h h'
        · rw [mem_ofPred_eq] at h h'
          rw [h] at h'
          exact lt_irrefl _ h'),
    χ.chi_union _ _ (definable_lowerRay hV 0) hdef2
      (by
        rw [Set.disjoint_left]
        intro x h h'
        rw [mem_ofPred_eq] at h h'
        rw [h'] at h
        exact lt_irrefl _ h),
    χ.chi_lowerRay hV, χ.chi_singleton₁]
  unfold rayValue
  ring

end EulerCharacteristic

/-! ### The ring `fn(V, ℤ)` -/

variable (J) in
/-- A function `V → ℤ` with finitely many values, each taken on a set definable over `G`. -/
@[expose]
def IsEulerFn (G : AddSubgroup V) (f : V → ℤ) : Prop :=
  IsConstructible J (G : Set V) (fun x : Fin 1 → V => f (x 0))

/-- §3.2: `fn(V, ℤ)`, the functions `V → ℤ` with finitely many values, each taken on a set
definable over `G`; its product is the convolution with respect to the Euler characteristic
`χ`. -/
structure EulerFn (χ : EulerCharacteristic V J) {G : AddSubgroup V} (_hV : OrderedValueData J G) where
  /-- The function. -/
  toFun : V → ℤ
  constructible : IsEulerFn J G toFun

namespace EulerFn

variable {χ : EulerCharacteristic V J} {hV : OrderedValueData J G}

@[ext]
theorem ext {f g : EulerFn χ hV} (h : ∀ t, f.toFun t = g.toFun t) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem toFun_injective : Function.Injective (toFun : EulerFn χ hV → V → ℤ) :=
  fun _ _ h => ext fun t => congrFun h t

instance : Zero (EulerFn χ hV) := ⟨⟨fun _ => 0, IsConstructible.const 0⟩⟩
instance : Add (EulerFn χ hV) := ⟨fun f g => ⟨fun t => f.toFun t + g.toFun t,
  f.constructible.add g.constructible⟩⟩
instance : Neg (EulerFn χ hV) := ⟨fun f => ⟨fun t => -f.toFun t, f.constructible.neg⟩⟩
instance : Sub (EulerFn χ hV) := ⟨fun f g => ⟨fun t => f.toFun t - g.toFun t, by
  have h := f.constructible.add g.constructible.neg
  simpa [IsEulerFn, sub_eq_add_neg] using h⟩⟩
instance : SMul ℕ (EulerFn χ hV) := ⟨fun n f => ⟨fun t => (n : ℤ) * f.toFun t,
  f.constructible.smul n⟩⟩
instance : SMul ℤ (EulerFn χ hV) := ⟨fun n f => ⟨fun t => n * f.toFun t,
  f.constructible.smul n⟩⟩

instance : AddCommGroup (EulerFn χ hV) :=
  Function.Injective.addCommGroup toFun toFun_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun f n => funext fun t => (nsmul_eq_mul n (f.toFun t)).symm)
    (fun f n => funext fun t => (zsmul_eq_mul (f.toFun t) n).symm)

@[simp] theorem zero_toFun (t : V) : (0 : EulerFn χ hV).toFun t = 0 := rfl
@[simp] theorem add_toFun (f g : EulerFn χ hV) (t : V) : (f + g).toFun t = f.toFun t + g.toFun t :=
  rfl
@[simp] theorem neg_toFun (f : EulerFn χ hV) (t : V) : (-f).toFun t = -f.toFun t := rfl
@[simp] theorem zsmul_toFun (n : ℤ) (f : EulerFn χ hV) (t : V) : (n • f).toFun t = n * f.toFun t :=
  rfl

end EulerFn

/-! ### The convolution product -/

omit [AddCommGroup V] [LinearOrder V] in
theorem integral_zero (χ : EulerCharacteristic V J) {I : Type} [Finite I] :
    χ.integral (fun _ : I → V => (0 : ℤ)) = 0 := by
  have h := χ.integral_smul 0 (IsConstructible.const (J := J) (A := (Set.univ : Set V)) (I := I) 0)
  simpa using h

namespace EulerFn

variable {χ : EulerCharacteristic V J} {hV : OrderedValueData J G}

/-- A function of `fn(V, ℤ)` composed with a definable function is constructible. -/
theorem comp_constructible (f : EulerFn χ hV) {I : Type} {φ : (I → V) → V}
    (hφ : (Set.univ : Set V).DefinableFun J φ) :
    IsConstructible J (Set.univ : Set V) (fun w => f.toFun (φ w)) :=
  (f.constructible.mono (Set.subset_univ _)).comp (e := fun w (_ : Fin 1) => φ w) fun _ => hφ

theorem comp_constructible' (f : EulerFn χ hV) {I : Type} {φ : (I → V) → V}
    (hφ : (G : Set V).DefinableFun J φ) :
    IsConstructible J (G : Set V) (fun w => f.toFun (φ w)) :=
  f.constructible.comp (e := fun w (_ : Fin 1) => φ w) fun _ => hφ

variable (χ) in
/-- The convolution `(f * g)(t) = ∫ f(a) g(t - a) dχ(a)`. -/
@[expose]
def conv (f g : V → ℤ) (t : V) : ℤ :=
  χ.integral fun a : Fin 1 → V => f (a 0) * g (t - a 0)

theorem integrand_constructible (f g : EulerFn χ hV) (t : V) :
    IsConstructible J (Set.univ : Set V) (fun a : Fin 1 → V => f.toFun (a 0) * g.toFun (t - a 0)) :=
  (f.comp_constructible (Set.DefinableFun.proj J)).mul
    (g.comp_constructible (hV.sub' (Set.subset_univ _) (J.definableFun_const _ (Set.mem_univ t))
      (Set.DefinableFun.proj J)))

theorem conv_constructible (f g : EulerFn χ hV) : IsEulerFn J G (conv χ f.toFun g.toFun) := by
  have hΦ : IsConstructible J (G : Set V)
      (fun w : Fin 1 ⊕ Fin 1 → V => f.toFun (w (Sum.inl 0)) *
        g.toFun (w (Sum.inr 0) - w (Sum.inl 0))) :=
    (f.comp_constructible' (Set.DefinableFun.proj J)).mul
      (g.comp_constructible' (hV.sub' le_rfl (Set.DefinableFun.proj J) (Set.DefinableFun.proj J)))
  exact χ.fiberIntegral_constructible (G : Set V) hΦ

instance : Mul (EulerFn χ hV) := ⟨fun f g => ⟨conv χ f.toFun g.toFun, conv_constructible f g⟩⟩

omit [LinearOrder V] in
/-- The characteristic function of a set `{x | x 0 ∈ D}` definable over the base is in
`fn(V, ℤ)`. -/
theorem isEulerFn_indicator {D : Set V} [DecidablePred (· ∈ D)]
    (hD : (G : Set V).Definable J {x : Fin 1 → V | x 0 ∈ D}) :
    IsEulerFn J G (fun x => if x ∈ D then (1 : ℤ) else 0) := by
  classical
  have h := IsConstructible.indicator (J := J) (A := (G : Set V)) (I := Fin 1) hD
  unfold IsEulerFn
  refine (congrArg (IsConstructible J (G : Set V)) (funext fun x => ?_)).mpr h
  simp only [mem_ofPred_eq]

instance : One (EulerFn χ hV) := ⟨⟨fun x => if x ∈ ({0} : Set V) then 1 else 0,
  isEulerFn_indicator (by
    have h := (Set.DefinableFun.proj J (A := (G : Set V)) (α := Fin 1) (i := 0)).ofPred_eq_const
      G.zero_mem
    simpa using h)⟩⟩

theorem mul_toFun (f g : EulerFn χ hV) (t : V) :
    (f * g).toFun t = χ.integral fun a : Fin 1 → V => f.toFun (a 0) * g.toFun (t - a 0) := rfl

theorem one_toFun (t : V) : (1 : EulerFn χ hV).toFun t = if t = 0 then 1 else 0 := by
  change (if t ∈ ({0} : Set V) then (1 : ℤ) else 0) = _
  simp

theorem mul_comm' (f g : EulerFn χ hV) : f * g = g * f := by
  ext t
  rw [mul_toFun, mul_toFun]
  have h := χ.integral_comp_equiv (EulerCharacteristic.reflection t)
    (definable_graph_of_definableMap (EulerCharacteristic.reflection_definable hV t))
    (integrand_constructible g f t)
    (by
      have := integrand_constructible f g t
      convert this using 1
      funext a
      simp [EulerCharacteristic.reflection, mul_comm])
  rw [← h]
  congr 1
  funext a
  simp [EulerCharacteristic.reflection, mul_comm]

theorem one_mul' (g : EulerFn χ hV) : 1 * g = g := by
  ext t
  rw [mul_toFun]
  have hD : (Set.univ : Set V).Definable J {a : Fin 1 → V | a 0 = 0} :=
    (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ 0)
  rw [χ.integral_const_indicator hD (g.toFun t) (fun a => by
    simp only [one_toFun, mem_ofPred_eq]
    split_ifs with h
    · rw [h, sub_zero, one_mul]
    · rw [zero_mul]), EulerCharacteristic.chi_singleton₁, mul_one]

theorem left_distrib' (f g h : EulerFn χ hV) : f * (g + h) = f * g + f * h := by
  ext t
  simp only [mul_toFun, add_toFun, mul_add]
  exact χ.integral_add (integrand_constructible f g t) (integrand_constructible f h t)

theorem zero_mul' (g : EulerFn χ hV) : 0 * g = 0 := by
  ext t
  simp only [mul_toFun, zero_toFun, zero_mul]
  exact integral_zero χ

theorem mul_assoc' (f g h : EulerFn χ hV) : f * g * h = f * (g * h) := by
  ext t
  -- the two double integrands on `V × V`, inner variable first
  let Φ₁ : (Fin 1 ⊕ Fin 1 → V) → ℤ := fun w => h.toFun (t - w (Sum.inr 0)) *
    (f.toFun (w (Sum.inl 0)) * g.toFun (w (Sum.inr 0) - w (Sum.inl 0)))
  let Φ₂ : (Fin 1 ⊕ Fin 1 → V) → ℤ := fun w => f.toFun (w (Sum.inr 0)) *
    (g.toFun (w (Sum.inl 0)) * h.toFun (t - w (Sum.inr 0) - w (Sum.inl 0)))
  have hsub := fun {φ ψ : (Fin 1 ⊕ Fin 1 → V) → V} (hφ : (Set.univ : Set V).DefinableFun J φ)
      (hψ : (Set.univ : Set V).DefinableFun J ψ) => hV.sub' (Set.subset_univ _) hφ hψ
  have hc (c : V) : (Set.univ : Set V).DefinableFun J (fun _ : Fin 1 ⊕ Fin 1 → V => c) :=
    J.definableFun_const _ (Set.mem_univ c)
  have hΦ₁ : IsConstructible J (Set.univ : Set V) Φ₁ :=
    (h.comp_constructible (hsub (hc t) (Set.DefinableFun.proj J))).mul
      ((f.comp_constructible (Set.DefinableFun.proj J)).mul
        (g.comp_constructible (hsub (Set.DefinableFun.proj J) (Set.DefinableFun.proj J))))
  have hΦ₂ : IsConstructible J (Set.univ : Set V) Φ₂ :=
    (f.comp_constructible (Set.DefinableFun.proj J)).mul
      ((g.comp_constructible (Set.DefinableFun.proj J)).mul
        (h.comp_constructible (hsub (hsub (hc t) (Set.DefinableFun.proj J))
          (Set.DefinableFun.proj J))))
  -- the change of variables `(b, a) ↦ (a - b, b)`
  let e : (Fin 1 ⊕ Fin 1 → V) ≃ (Fin 1 ⊕ Fin 1 → V) :=
    { toFun := fun w => Sum.elim (fun _ => w (Sum.inr 0) - w (Sum.inl 0)) (fun _ => w (Sum.inl 0))
      invFun := fun w => Sum.elim (fun _ => w (Sum.inr 0)) (fun _ => w (Sum.inr 0) + w (Sum.inl 0))
      left_inv := fun w => funext fun i => by
        rcases i with i | i <;> fin_cases i <;> simp
      right_inv := fun w => funext fun i => by
        rcases i with i | i <;> fin_cases i <;> simp }
  have he : (Set.univ : Set V).DefinableMap J e := by
    intro i
    rcases i with i | i
    · exact hsub (Set.DefinableFun.proj J) (Set.DefinableFun.proj J)
    · exact Set.DefinableFun.proj J
  have hcomp : Φ₂ ∘ e = Φ₁ := by
    funext w
    simp only [Function.comp_apply, Φ₁, Φ₂, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [show t - w (Sum.inl 0) - (w (Sum.inr 0) - w (Sum.inl 0)) = t - w (Sum.inr 0) by abel]
    ring
  have hchange := χ.integral_comp_equiv e (definable_graph_of_definableMap he) hΦ₂
    (hcomp ▸ hΦ₁)
  rw [hcomp] at hchange
  -- both sides are the double integrals
  have hleft : (f * g * h).toFun t = χ.integral Φ₁ := by
    rw [χ.integral_sum_elim hΦ₁, mul_toFun]
    congr 1
    funext a
    rw [mul_toFun, mul_comm, ← χ.integral_smul _ (integrand_constructible f g (a 0))]
    rfl
  have hright : (f * (g * h)).toFun t = χ.integral Φ₂ := by
    rw [χ.integral_sum_elim hΦ₂, mul_toFun]
    congr 1
    funext b
    rw [mul_toFun, ← χ.integral_smul _ (integrand_constructible g h (t - b 0))]
    rfl
  rw [hleft, hright, hchange]

/-- **`fn(V, ℤ)` with the convolution product is a commutative ring.** -/
instance instCommRing : CommRing (EulerFn χ hV) :=
  { (inferInstance : AddCommGroup (EulerFn χ hV)) with
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := fun f => (mul_comm' f 1).trans (one_mul' f)
    left_distrib := left_distrib'
    right_distrib := fun f g h => by
      rw [mul_comm' (f + g) h, left_distrib', mul_comm' h f, mul_comm' h g]
    zero_mul := zero_mul'
    mul_zero := fun f => (mul_comm' f 0).trans (zero_mul' f)
    mul_comm := mul_comm' }

/-! ### Remark 3.21 -/

/-- The characteristic function `p_s` of `{s}`, for `s` in the base. -/
@[expose]
def pt (s : V) (hs : s ∈ G) : EulerFn χ hV :=
  ⟨fun x => if x ∈ ({s} : Set V) then 1 else 0, isEulerFn_indicator (by
    have h := (Set.DefinableFun.proj J (A := (G : Set V)) (α := Fin 1) (i := 0)).ofPred_eq_const hs
    simpa using h)⟩

/-- The characteristic function `q_s` of `(s, ∞)`, for `s` in the base. -/
@[expose]
def qt (s : V) (hs : s ∈ G) : EulerFn χ hV :=
  ⟨fun x => if x ∈ Set.Ioi s then 1 else 0, isEulerFn_indicator
    (hV.lt' le_rfl (J.definableFun_const _ hs) (Set.DefinableFun.proj J) :
      (G : Set V).Definable J {x : Fin 1 → V | s < x 0})⟩

/-- The characteristic function `r` of `V`. -/
@[expose]
def rr : EulerFn χ hV := ⟨fun _ => 1, IsConstructible.const 1⟩

theorem pt_toFun {s : V} (hs : s ∈ G) (t : V) :
    (pt s hs : EulerFn χ hV).toFun t = if t = s then 1 else 0 := by
  change (if t ∈ ({s} : Set V) then (1 : ℤ) else 0) = _
  simp

theorem qt_toFun {s : V} (hs : s ∈ G) (t : V) :
    (qt s hs : EulerFn χ hV).toFun t = if s < t then 1 else 0 := by
  change (if t ∈ Set.Ioi s then (1 : ℤ) else 0) = _
  simp

theorem rr_toFun (t : V) : (rr : EulerFn χ hV).toFun t = 1 := rfl

theorem pt_mul_pt {s u : V} (hs : s ∈ G) (hu : u ∈ G) :
    (pt s hs : EulerFn χ hV) * pt u hu = pt (s + u) (G.add_mem hs hu) := by
  classical
  ext t
  rw [mul_toFun, pt_toFun]
  have hD : (Set.univ : Set V).Definable J {a : Fin 1 → V | a 0 = s} :=
    (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ s)
  rw [χ.integral_const_indicator hD (if t - s = u then 1 else 0) (fun a => by
    simp only [pt_toFun, mem_ofPred_eq]
    by_cases h : a 0 = s
    · simp [h]
    · simp [h]), EulerCharacteristic.chi_singleton₁, mul_one]
  simp only [sub_eq_iff_eq_add']

theorem rr_mul_pt {u : V} (hu : u ∈ G) : (rr : EulerFn χ hV) * pt u hu = rr := by
  classical
  ext t
  rw [mul_toFun, rr_toFun]
  have hD : (Set.univ : Set V).Definable J {a : Fin 1 → V | a 0 = t - u} :=
    (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ _)
  have key (a : V) : t - a = u ↔ a = t - u :=
    ⟨fun h => by rw [← h, sub_sub_cancel], fun h => by rw [h, sub_sub_cancel]⟩
  rw [χ.integral_const_indicator hD 1 (fun a => by
    simp only [rr_toFun, pt_toFun, mem_ofPred_eq, one_mul, key]),
    EulerCharacteristic.chi_singleton₁, mul_one]

variable [IsOrderedAddMonoid V] in
theorem rr_mul_qt {u : V} (hu : u ∈ G) :
    (rr : EulerFn χ hV) * qt u hu = χ.rayValue • (rr : EulerFn χ hV) := by
  classical
  ext t
  rw [mul_toFun, zsmul_toFun, rr_toFun, mul_one]
  have hD : (Set.univ : Set V).Definable J {a : Fin 1 → V | a 0 < t - u} :=
    EulerCharacteristic.definable_lowerRay hV (t - u)
  rw [χ.integral_const_indicator hD 1 (fun a => by
    simp only [rr_toFun, qt_toFun, mem_ofPred_eq, one_mul, lt_sub_comm (a := u)]),
    one_mul, χ.chi_lowerRay hV]

variable [IsOrderedAddMonoid V] in
theorem rr_mul_rr :
    (rr : EulerFn χ hV) * rr = (2 * χ.rayValue + 1) • (rr : EulerFn χ hV) := by
  classical
  ext t
  rw [mul_toFun, zsmul_toFun, rr_toFun, mul_one]
  rw [χ.integral_const_indicator Set.definable_univ 1 (fun a => by
    simp only [rr_toFun, mul_one, mem_univ, ite_true]), one_mul, χ.chi_line hV]

variable [IsOrderedAddMonoid V] in
/-- With the geometric Euler characteristic (`χ(0, ∞) = -1`): `r r = -r` and `r q_t = -r`. -/
theorem geometric_rr (hg : χ.rayValue = -1) :
    (rr : EulerFn χ hV) * rr = -rr ∧ ∀ {u : V} (hu : u ∈ G), (rr : EulerFn χ hV) * qt u hu = -rr := by
  refine ⟨?_, fun hu => ?_⟩
  · rw [rr_mul_rr, hg]
    norm_num
  · rw [rr_mul_qt, hg, neg_one_zsmul]

variable [IsOrderedAddMonoid V] in
/-- With the bounded Euler characteristic (`χ(0, ∞) = 0`): `r r = r` and `r q_t = 0`. -/
theorem bounded_rr (hb : χ.rayValue = 0) :
    (rr : EulerFn χ hV) * rr = rr ∧ ∀ {u : V} (hu : u ∈ G), (rr : EulerFn χ hV) * qt u hu = 0 := by
  refine ⟨?_, fun hu => ?_⟩
  · rw [rr_mul_rr, hb]
    norm_num
  · rw [rr_mul_qt, hb, zero_zsmul]

end EulerFn

end IntegrationTCVF.Section3
