module

public import TCVFSection3.FnDoublyBounded
public import Section4.ValueAffineBounds
import all Section4.LinearSignTransfer

/-!
# Notation 3.29 · The two Euler characteristics agree on doubly bounded sets

Let `χ`, `χ'` be two Euler characteristics of an ordered vector space `V` (Notation 3.20; in the
application `χ_{Γ,g}` and `χ_{Γ,b}` on `|Γ|`), whose sets definable over the base are semilinear (the
first paper's `SemilinearOver`). They agree on every bounded set that is the fibre of a family
definable over the base (`EulerCharacteristic.chi_fiber_eq`), in particular on every bounded set
definable over the base (`EulerCharacteristic.chi_eq_of_bounded`).

The proof is by induction on the dimension with the projection formula. In one variable, a bounded
set defined by affine tests is a combination of points and bounded open intervals
(`EulerFn.mem_genClosure_of_locConst` over all parameters), on which every Euler characteristic
takes the values `1` and `-1` (`chi_eq_of_tests`). The fibre in the first coordinate of a family
definable over the base is such a set, with the other coordinates as parameters
(`chi_fiber_one_eq`). In the induction step both Euler characteristics are computed with the
projection formula over the last coordinates: their fibres agree by the case of one variable, so
their level sets are the same, and these are bounded fibres of families definable over the base.

Consequently the convolution of two functions of `fn^db` does not depend on the Euler
characteristic (`EulerFn.mul_toFun_eq_of_isDB`), and `fn^db` is the same ring for `χ` and `χ'`
(`EulerFn.fnDBEquiv`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open FirstOrder FirstOrder.Language Set GeneralizedEuler.Section4 GeneralizedEuler.Section4.Polyhedral

section Independence

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup V]
  [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V] [Nontrivial V]
  {J : Language} [J.Structure V] {Gm : Submodule F V}

omit [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V] [Nontrivial V] [LinearOrder F] in
/-- The ordered data over all parameters. -/
theorem OrderedValueData.top (hV : OrderedValueData J Gm.toAddSubgroup) :
    OrderedValueData J (⊤ : Submodule F V).toAddSubgroup :=
  ⟨hV.add.mono fun x _ => (Submodule.mem_top : x ∈ (⊤ : Submodule F V)),
    hV.neg.mono fun x _ => (Submodule.mem_top : x ∈ (⊤ : Submodule F V)),
    hV.lt.mono fun x _ => (Submodule.mem_top : x ∈ (⊤ : Submodule F V))⟩

variable (hV : OrderedValueData J Gm.toAddSubgroup) (χ χ' : EulerCharacteristic V J)

omit [Nontrivial V] [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F V] in
/-- Two Euler characteristics have the same integral on the combinations of points and open
intervals. -/
theorem EulerFn.integral_eq_of_mem_genClosure {H : Submodule F V}
    {hH : OrderedValueData J H.toAddSubgroup} {f : EulerFn χ hH} (hf : f ∈ EulerFn.genClosure) :
    χ.integral (fun x : Fin 1 → V => f.toFun (x 0)) =
      χ'.integral (fun x : Fin 1 → V => f.toFun (x 0)) := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    rcases hf with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
    · change EulerFn.totalIntegral χ hH (EulerFn.pt γ.1 γ.2) =
        EulerFn.totalIntegral χ' hH (EulerFn.pt γ.1 γ.2)
      rw [EulerFn.totalIntegral_pt, EulerFn.totalIntegral_pt]
    · have e : (EulerFn.oInt γ.1 γ.2 : EulerFn χ hH).toFun =
          (EulerFn.oInt γ.1 γ.2 : EulerFn χ' hH).toFun := by
        rw [EulerFn.oInt_eq_lowRay, EulerFn.oInt_eq_lowRay]
        rfl
      calc χ.integral (fun x : Fin 1 → V => (EulerFn.oInt γ.1 γ.2 : EulerFn χ hH).toFun (x 0))
          = EulerFn.totalIntegral χ hH (EulerFn.oInt γ.1 γ.2) := rfl
        _ = -1 := EulerFn.totalIntegral_oInt _
        _ = EulerFn.totalIntegral χ' hH (EulerFn.oInt γ.1 γ.2) :=
          (EulerFn.totalIntegral_oInt _).symm
        _ = χ'.integral (fun x : Fin 1 → V => (EulerFn.oInt γ.1 γ.2 : EulerFn χ hH).toFun (x 0)) := by
          rw [EulerFn.totalIntegral_apply, ← e]
  | zero => exact (integral_zero χ).trans (integral_zero χ').symm
  | add f g _ _ hf hg =>
    exact (χ.integral_add f.integrable g.integrable).trans
      ((congrArg₂ (· + ·) hf hg).trans (χ'.integral_add f.integrable g.integrable).symm)
  | neg f _ hf =>
    exact (χ.integral_neg f.integrable).trans
      ((congrArg Neg.neg hf).trans (χ'.integral_neg f.integrable).symm)

include hV in
/-- **In one variable**: a bounded set defined by affine tests has the same Euler characteristic
for `χ` and `χ'`: it is a combination of points and bounded open intervals. -/
theorem EulerCharacteristic.chi_eq_of_tests {n : ℕ} (a : Fin n → F) (c : Fin n → V)
    (accept : (Fin n → Bool) → Prop) {D : Set (Fin 1 → V)}
    (hD : (Set.univ : Set V).Definable J D)
    (law : ∀ x : Fin 1 → V, x ∈ D ↔ accept (fun i => decide (0 ≤ a i • x 0 + c i)))
    (hb : ValueTupleBounded D) : χ.chi D = χ'.chi D := by
  classical
  have hV' := hV.top
  let D₁ : Set V := {x | (fun _ : Fin 1 => x) ∈ D}
  have hpt (x : Fin 1 → V) : (fun _ : Fin 1 => x 0) = x := funext fun i => by
    rw [Fin.fin_one_eq_zero i]
  have hD₁ : (((⊤ : Submodule F V).toAddSubgroup : AddSubgroup V) : Set V).Definable J
      {x : Fin 1 → V | x 0 ∈ D₁} := by
    have e : {x : Fin 1 → V | x 0 ∈ D₁} = D := by
      ext x
      change (fun _ : Fin 1 => x 0) ∈ D ↔ x ∈ D
      rw [hpt]
    rw [e]
    exact hD.mono fun _ _ => Set.mem_univ _
  let f : EulerFn χ hV' := ⟨fun x => if x ∈ D₁ then 1 else 0, EulerFn.isEulerFn_indicator hD₁⟩
  have hloc : EulerFn.LocConst (testRoots a c) f := fun x y hx hy hxy => by
    have h := tests_congr a c accept hx hy hxy
    have hx' : x ∈ D₁ ↔ accept (fun i => decide (0 ≤ a i • x + c i)) := law (fun _ => x)
    have hy' : y ∈ D₁ ↔ accept (fun i => decide (0 ≤ a i • y + c i)) := law (fun _ => y)
    change (if x ∈ D₁ then (1 : ℤ) else 0) = if y ∈ D₁ then 1 else 0
    by_cases hxD : x ∈ D₁
    · rw [ite_pos_eq hxD, ite_pos_eq (hy'.mpr (h.mp (hx'.mp hxD)))]
    · rw [ite_neg_eq hxD, ite_neg_eq fun hyD => hxD (hx'.mpr (h.mpr (hy'.mp hyD)))]
  have hdb : EulerFn.IsDB f := by
    obtain ⟨b, -, hbD⟩ := hb
    refine ⟨b, fun x hx => ?_⟩
    have hxD : x ∈ D₁ := by
      by_contra h'
      exact hx (ite_neg_eq h')
    exact hbD _ hxD 0
  have hmem := EulerFn.mem_genClosure_of_locConst (testRoots a c)
    (fun _ _ => Submodule.mem_top) f hloc hdb
  have hint (ψ : EulerCharacteristic V J) :
      ψ.integral (fun x : Fin 1 → V => f.toFun (x 0)) = ψ.chi D := by
    rw [← ψ.integral_indicator hD]
    congr 1
    funext x
    change (if x 0 ∈ D₁ then (1 : ℤ) else 0) = if x ∈ D then 1 else 0
    change (if (fun _ : Fin 1 => x 0) ∈ D then (1 : ℤ) else 0) = if x ∈ D then 1 else 0
    rw [hpt]
  rw [← hint χ, ← hint χ']
  exact EulerFn.integral_eq_of_mem_genClosure χ χ' hmem

include hV in
/-- **The fibre in the first coordinate of a family definable over the base**: bounded, it has the
same Euler characteristic for `χ` and `χ'`. -/
theorem EulerCharacteristic.chi_fiber_one_eq
    (semi : ∀ {k} (D : Set (Fin k → V)), (Gm : Set V).Definable J D → SemilinearOver Gm D)
    {P : Type} [Fintype P] (E : Set (Fin 1 ⊕ P → V)) (hE : (Gm : Set V).Definable J E)
    (p : P → V) (hb : ValueTupleBounded (eulerFiber E p)) :
    χ.chi (eulerFiber E p) = χ'.chi (eulerFiber E p) := by
  classical
  let e := Fintype.equivFin (Fin 1 ⊕ P)
  have hE' : (Gm : Set V).Definable J
      ((fun g : Fin (Fintype.card (Fin 1 ⊕ P)) → V => g ∘ e) ⁻¹' E) := hE.preimage_comp e
  obtain ⟨n, a, b, accept, law⟩ := (semi _ hE').affine_tests
  refine χ.chi_eq_of_tests hV χ' (fun i => a i (e (Sum.inl 0)))
    (fun i => (∑ q, a i (e (Sum.inr q)) • p q) + (b i : V)) accept
    (definable_eulerFiber (hE.mono fun _ _ => Set.mem_univ _) p) (fun x => ?_) hb
  have h1 : x ∈ eulerFiber E p ↔
      (Sum.elim x p ∘ e.symm) ∈ (fun g : Fin (Fintype.card (Fin 1 ⊕ P)) → V => g ∘ e) ⁻¹' E := by
    change Sum.elim x p ∈ E ↔ (Sum.elim x p ∘ e.symm) ∘ e ∈ E
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  have hlin (i : Fin n) : linearTest (a i) (Sum.elim x p ∘ e.symm) =
      a i (e (Sum.inl 0)) • x 0 + ∑ q, a i (e (Sum.inr q)) • p q := by
    unfold linearTest
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [h1, law]
  simp only [hlin, add_assoc]

include hV in
/-- **Notation 3.29: two Euler characteristics agree on the bounded fibres of a family definable
over the base**, by induction on the dimension with the projection formula. -/
theorem EulerCharacteristic.chi_fiber_eq
    (semi : ∀ {k} (D : Set (Fin k → V)), (Gm : Set V).Definable J D → SemilinearOver Gm D) :
    ∀ (n : ℕ) {P : Type} [Fintype P] (E : Set (Fin n ⊕ P → V)), (Gm : Set V).Definable J E →
      ∀ p : P → V, ValueTupleBounded (eulerFiber E p) →
        χ.chi (eulerFiber E p) = χ'.chi (eulerFiber E p)
  | 0, P, _, E, _, p, _ => by
    by_cases h : (Fin.elim0 : Fin 0 → V) ∈ eulerFiber E p
    · have e : eulerFiber E p = Set.univ :=
        Set.eq_univ_of_forall fun x => (Subsingleton.elim x Fin.elim0) ▸ h
      rw [e, χ.chi_point, χ'.chi_point]
    · have e : eulerFiber E p = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => h ((Subsingleton.elim x Fin.elim0) ▸ hx)
      rw [e, χ.chi_empty, χ'.chi_empty]
  | n + 1, P, _, E, hE, p, hb => by
    classical
    let σ : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := (Equiv.sumComm _ _).trans finSumFinEquiv
    have hDu : (Set.univ : Set V).Definable J (eulerFiber E p) :=
      definable_eulerFiber (hE.mono fun _ _ => Set.mem_univ _) p
    rw [← χ.chi_reindex σ hDu, ← χ'.chi_reindex σ hDu]
    let D' : Set (Fin 1 ⊕ Fin n → V) := {y | y ∘ σ.symm ∈ eulerFiber E p}
    have hD'u : (Set.univ : Set V).Definable J D' := Set.Definable.preimage_comp σ.symm hDu
    let τ : Fin (n + 1) ⊕ P → Fin 1 ⊕ (Fin n ⊕ P) :=
      Sum.elim (fun i => (σ.symm i).elim Sum.inl fun j => Sum.inr (Sum.inl j))
        fun q => Sum.inr (Sum.inr q)
    let E₁ : Set (Fin 1 ⊕ (Fin n ⊕ P) → V) := (fun w => w ∘ τ) ⁻¹' E
    have hE₁ : (Gm : Set V).Definable J E₁ := hE.preimage_comp τ
    have hcomp (x : Fin 1 → V) (z : Fin n → V) :
        Sum.elim (Sum.elim x z ∘ σ.symm) p = Sum.elim x (Sum.elim z p) ∘ τ := by
      funext i
      rcases i with i | q
      · simp only [Sum.elim_inl, Function.comp_apply, τ]
        rcases σ.symm i with j | j <;> rfl
      · rfl
    have hfib (z : Fin n → V) : eulerFiber D' z = eulerFiber E₁ (Sum.elim z p) := by
      ext x
      change Sum.elim (Sum.elim x z ∘ σ.symm) p ∈ E ↔ Sum.elim x (Sum.elim z p) ∘ τ ∈ E
      rw [hcomp]
    obtain ⟨b, hb0, hbD⟩ := hb
    have hcoord (x : Fin 1 → V) (z : Fin n → V) (hx : x ∈ eulerFiber D' z) :
        (∀ i, |x i| ≤ b) ∧ ∀ j, |z j| ≤ b := by
      have hx' : Sum.elim x z ∘ σ.symm ∈ eulerFiber E p := hx
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have := hbD _ hx' (σ (Sum.inl i))
        simpa using this
      · have := hbD _ hx' (σ (Sum.inr j))
        simpa using this
    have heq (z : Fin n → V) : χ.chi (eulerFiber D' z) = χ'.chi (eulerFiber D' z) := by
      rw [hfib]
      refine χ.chi_fiber_one_eq hV χ' semi E₁ hE₁ (Sum.elim z p) ⟨b, hb0, fun x hx i => ?_⟩
      exact (hcoord x z ((hfib z).symm ▸ hx)).1 i
    have hfin := χ.fiber_finite D' hD'u
    let s := hfin.toFinset
    have hs (z : Fin n → V) : χ.chi (eulerFiber D' z) ∈ s := hfin.mem_toFinset.mpr ⟨z, rfl⟩
    have hs' (z : Fin n → V) : χ'.chi (eulerFiber D' z) ∈ s := by
      rw [← heq]
      exact hs z
    rw [χ.fubini D' hD'u s hs, χ'.fubini D' hD'u s hs']
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c = 0
    · rw [hc, zero_mul, zero_mul]
    congr 1
    let L : Set (Fin n ⊕ P → V) := {w | χ.chi (eulerFiber E₁ w) = c}
    have hL : {z : Fin n → V | χ.chi (eulerFiber D' z) = c} = eulerFiber L p := by
      ext z
      change χ.chi (eulerFiber D' z) = c ↔ χ.chi (eulerFiber E₁ (Sum.elim z p)) = c
      rw [hfib]
    have hL' : {z : Fin n → V | χ'.chi (eulerFiber D' z) = c} = eulerFiber L p := by
      rw [← hL]
      ext z
      exact ⟨fun h => (heq z).trans h, fun h => (heq z).symm.trans h⟩
    rw [hL, hL']
    have hLdef : (Gm : Set V).Definable J L := χ.fiber_definable Gm E₁ hE₁ c
    refine EulerCharacteristic.chi_fiber_eq semi n L hLdef p ⟨b, hb0, fun z hz j => ?_⟩
    have hz' : χ.chi (eulerFiber D' z) = c := by
      rw [hfib]
      exact hz
    have hne : (eulerFiber D' z).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty.mp hne, χ.chi_empty] at hz'
      exact hc hz'.symm
    obtain ⟨x, hx⟩ := hne
    exact (hcoord x z hx).2 j

include hV in
/-- **`χ` and `χ'` agree on the bounded sets definable over the base.** -/
theorem EulerCharacteristic.chi_eq_of_bounded
    (semi : ∀ {k} (D : Set (Fin k → V)), (Gm : Set V).Definable J D → SemilinearOver Gm D)
    {n : ℕ} {D : Set (Fin n → V)} (hD : (Gm : Set V).Definable J D) (hb : ValueTupleBounded D) :
    χ.chi D = χ'.chi D := by
  let E : Set (Fin n ⊕ Fin 0 → V) := (fun w => w ∘ Sum.inl) ⁻¹' D
  have hED : eulerFiber E Fin.elim0 = D := by
    ext x
    rfl
  rw [← hED]
  exact χ.chi_fiber_eq hV χ' semi n E (hD.preimage_comp Sum.inl) Fin.elim0 (hED ▸ hb)

include hV in
/-- **The convolution of two functions with doubly bounded support does not depend on the Euler
characteristic**: its level sets are bounded fibres of families definable over the base. -/
theorem EulerFn.mul_toFun_eq_of_isDB
    (semi : ∀ {k} (D : Set (Fin k → V)), (Gm : Set V).Definable J D → SemilinearOver Gm D)
    {f g : EulerFn χ hV} (hf : IsDB f) (t : V) :
    (f * g).toFun t =
      ((⟨f.toFun, f.constructible⟩ : EulerFn χ' hV) * ⟨g.toFun, g.constructible⟩).toFun t := by
  classical
  rw [mul_toFun, mul_toFun]
  have hΦ : IsConstructible J (Set.univ : Set V)
      (fun a : Fin 1 → V => f.toFun (a 0) * g.toFun (t - a 0)) := integrand_constructible f g t
  let s := hΦ.1.toFinset
  have hs (a : Fin 1 → V) : f.toFun (a 0) * g.toFun (t - a 0) ∈ s := hΦ.1.mem_toFinset.mpr ⟨a, rfl⟩
  rw [χ.integral_eq_sum hΦ s hs, χ'.integral_eq_sum hΦ s hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c = 0
  · rw [hc, zero_mul, zero_mul]
  congr 1
  have hE : IsConstructible J (Gm : Set V)
      (fun w : Fin 1 ⊕ Fin 1 → V => f.toFun (w (Sum.inl 0)) * g.toFun (w (Sum.inr 0) - w (Sum.inl 0))) :=
    (f.comp_constructible' (Set.DefinableFun.proj J)).mul
      (g.comp_constructible' (hV.sub' le_rfl (Set.DefinableFun.proj J) (Set.DefinableFun.proj J)))
  let E : Set (Fin 1 ⊕ Fin 1 → V) :=
    {w | f.toFun (w (Sum.inl 0)) * g.toFun (w (Sum.inr 0) - w (Sum.inl 0)) = c}
  have hfib : {a : Fin 1 → V | f.toFun (a 0) * g.toFun (t - a 0) = c} =
      eulerFiber E (fun _ => t) := rfl
  rw [hfib]
  obtain ⟨b, hb⟩ := hf
  refine χ.chi_fiber_eq hV χ' semi 1 E (hE.2 c) (fun _ => t) ⟨|b|, abs_nonneg b, fun a ha i => ?_⟩
  have ha' : f.toFun (a 0) * g.toFun (t - a 0) = c := ha
  have hfa : f.toFun (a 0) ≠ 0 := fun h => hc (by rw [← ha', h, zero_mul])
  rw [Fin.fin_one_eq_zero i]
  exact (hb _ hfa).trans (le_abs_self b)

include hV in
/-- **`fn^db` is the same ring for `χ` and `χ'`**: the identity on functions. -/
@[expose]
def EulerFn.fnDBEquiv
    (semi : ∀ {k} (D : Set (Fin k → V)), (Gm : Set V).Definable J D → SemilinearOver Gm D) :
    (EulerFn.fnDB : Subring (EulerFn χ hV)) ≃+* (EulerFn.fnDB : Subring (EulerFn χ' hV)) where
  toFun f := ⟨⟨f.1.toFun, f.1.constructible⟩, f.2⟩
  invFun f := ⟨⟨f.1.toFun, f.1.constructible⟩, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f _ := Subtype.ext (EulerFn.ext fun t =>
    EulerFn.mul_toFun_eq_of_isDB hV χ χ' semi f.2 t)
  map_add' _ _ := rfl

omit [Nontrivial V] in
theorem midpoint_mem {y r : V} (h : y < r) : y < (2⁻¹ : F) • (y + r) ∧ (2⁻¹ : F) • (y + r) < r := by
  have hpos : (0 : F) < 2⁻¹ := inv_pos.mpr two_pos
  have e1 : (2⁻¹ : F) • (y + r) - y = (2⁻¹ : F) • (r - y) := by module
  have e2 : r - (2⁻¹ : F) • (y + r) = (2⁻¹ : F) • (r - y) := by module
  have hd : 0 < (2⁻¹ : F) • (r - y) := smul_pos hpos (sub_pos.mpr h)
  exact ⟨sub_pos.mp (e1 ▸ hd), sub_pos.mp (e2 ▸ hd)⟩

/-- If a set defined by affine tests in one variable contains a single point of a fibre, that
point is a root of the tests. -/
theorem mem_testRoots_of_unique {n : ℕ} (a : Fin n → F) (c : Fin n → V)
    (accept : (Fin n → Bool) → Prop) {y : V}
    (hy : accept (fun i => decide (0 ≤ a i • y + c i)))
    (huniq : ∀ y', accept (fun i => decide (0 ≤ a i • y' + c i)) → y' = y) :
    y ∈ testRoots a c := by
  classical
  by_contra hyR
  set R := testRoots a c
  have hcong (y' : V) (hy' : y' ∉ R) (h : ∀ e ∈ R, e < y ↔ e < y') : y' = y :=
    huniq y' ((tests_congr a c accept hyR hy' h).mp hy)
  by_cases hU : (R.filter fun e => y < e).Nonempty
  · set r := (R.filter fun e => y < e).min' hU
    have hr : r ∈ R.filter fun e => y < e := Finset.min'_mem _ hU
    have hyr : y < r := (Finset.mem_filter.mp hr).2
    obtain ⟨h1, h2⟩ := midpoint_mem (F := F) hyr
    have hmin (e : V) (he : e ∈ R) (hye : y < e) : r ≤ e :=
      Finset.min'_le _ e (Finset.mem_filter.mpr ⟨he, hye⟩)
    have hne := hcong ((2⁻¹ : F) • (y + r))
      (fun h => absurd (hmin _ h h1) (not_le.mpr h2))
      (fun e he => ⟨fun h => h.trans h1, fun h => by
        rcases lt_trichotomy e y with h' | rfl | h'
        · exact h'
        · exact absurd he hyR
        · exact absurd (hmin e he h') (not_le.mpr (h.trans h2))⟩)
    exact absurd hne (ne_of_gt h1)
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hδ : 0 < |v| := abs_pos.mpr hv
    have hy1 : y < y + |v| := lt_add_of_pos_right y hδ
    have hne := hcong (y + |v|)
      (fun h => hU ⟨_, Finset.mem_filter.mpr ⟨h, hy1⟩⟩)
      (fun e he => ⟨fun h => h.trans hy1, fun h => by
        rcases lt_trichotomy e y with h' | rfl | h'
        · exact h'
        · exact absurd he hyR
        · exact absurd ⟨e, Finset.mem_filter.mpr ⟨he, h'⟩⟩ hU⟩)
    exact absurd hne (ne_of_gt hy1)

/-- **The values of a function definable over the base on a bounded set are bounded** (the
`Γ`-case of the paper's lemma that definable images of doubly bounded sets are doubly bounded): the
value at a point is a root of the affine tests describing the graph. -/
theorem bounded_of_graph
    (semi : ∀ {k} (D : Set (Fin k → V)), (Gm : Set V).Definable J D → SemilinearOver Gm D)
    {k : ℕ} {E : Set (Fin (k + 1) → V)} (hE : (Gm : Set V).Definable J E)
    (hfun : ∀ x a a', Fin.snoc x a ∈ E → Fin.snoc x a' ∈ E → a = a')
    (hdom : ValueTupleBounded {x : Fin k → V | ∃ a, Fin.snoc (α := fun _ => V) x a ∈ E}) :
    ∃ b : V, ∀ x a, Fin.snoc (α := fun _ => V) x a ∈ E → |a| ≤ b := by
  classical
  obtain ⟨n, a, c, accept, law⟩ := (semi E hE).affine_tests
  have hlin (x : Fin k → V) (y : V) (i : Fin n) :
      linearTest (a i) (Fin.snoc (α := fun _ => V) x y) =
        a i (Fin.last k) • y + ((∑ j, a i (Fin.castSucc j) • x j) + (c i : V) - (c i : V)) := by
    unfold linearTest
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel_right]
    abel
  have hB (i : Fin n) := affine_row_bounds (fun j => a i (Fin.castSucc j)) (c i : V) _ hdom
  choose B hB0 hBb using hB
  refine ⟨∑ i, |a i (Fin.last k)|⁻¹ • B i, fun x y hxy => ?_⟩
  let cx : Fin n → V := fun i => (∑ j, a i (Fin.castSucc j) • x j) + (c i : V)
  have hmem (y' : V) : Fin.snoc (α := fun _ => V) x y' ∈ E ↔
      accept (fun i => decide (0 ≤ a i (Fin.last k) • y' + cx i)) := by
    rw [law]
    simp only [hlin, cx, add_sub_cancel_right, add_assoc]
  have hroot : y ∈ testRoots (fun i => a i (Fin.last k)) cx :=
    mem_testRoots_of_unique _ _ accept ((hmem y).mp hxy) fun y' hy' =>
      hfun x y' y ((hmem y').mpr hy') hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hroot
  have hai : a i (Fin.last k) ≠ 0 := (Finset.mem_filter.mp hi).2
  have hx : x ∈ {x : Fin k → V | ∃ a, Fin.snoc (α := fun _ => V) x a ∈ E} := ⟨_, hxy⟩
  calc |testRoot (a i (Fin.last k)) (cx i)| = |a i (Fin.last k)|⁻¹ • |cx i| := by
        rw [testRoot, abs_smul, abs_neg, abs_inv]
    _ ≤ |a i (Fin.last k)|⁻¹ • B i :=
        smul_le_smul_of_nonneg_left (hBb i x hx) (inv_nonneg.mpr (abs_nonneg _))
    _ ≤ ∑ i, |a i (Fin.last k)|⁻¹ • B i :=
        Finset.single_le_sum (f := fun j => |a j (Fin.last k)|⁻¹ • B j)
          (fun j _ => smul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (hB0 j)) (Finset.mem_univ i)

end Independence

end IntegrationTCVF.Section3
