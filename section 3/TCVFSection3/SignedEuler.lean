module

public import TCVFSection3.ConvolutionRing
public import TCVFSection3.GammaSlices
public import TCVFSection3.ExchangeGamma

/-!
# Notation 3.20 · The Euler characteristic of sets in `Γ`

`Γ` is a double cover of `|Γ|`: a signed tuple is a sign pattern together with a tuple of `|Γ|`.
The Euler characteristic of a set `D ⊆ Γ^I` is the sum, over the sign patterns `b`, of the Euler
characteristic of the stratum `{y ∈ |Γ|^I : (b, y) ∈ D}` (`signedChi`). It is additive and
invariant under bijections whose graphs have definable strata (`signedChi_iso`): a bijection is
cut by the sign patterns of its source and target into bijections between strata.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section4.ValueObject
open FirstOrder FirstOrder.Language Set

/-! ### Bijective relations -/

section Relations

variable {V : Type*} {J : Language} [J.Structure V] (χ : EulerCharacteristic V J)

/-- The two projections of a definable relation which is the graph of a bijection have the same
Euler characteristic. -/
theorem EulerCharacteristic.chi_eq_of_bijective_relation {I I' : Type} [Finite I] [Finite I']
    {R : Set (I ⊕ I' → V)} (hR : (Set.univ : Set V).Definable J R)
    (hfun : ∀ y z z', Sum.elim y z ∈ R → Sum.elim y z' ∈ R → z = z')
    (hinj : ∀ y y' z, Sum.elim y z ∈ R → Sum.elim y' z ∈ R → y = y') :
    χ.chi {y : I → V | ∃ z, Sum.elim y z ∈ R} = χ.chi {z : I' → V | ∃ y, Sum.elim y z ∈ R} := by
  classical
  let P := {y : I → V | ∃ z, Sum.elim y z ∈ R}
  let Q := {z : I' → V | ∃ y, Sum.elim y z ∈ R}
  let e : P ≃ Q :=
    { toFun := fun y => ⟨y.property.choose, y.val, y.property.choose_spec⟩
      invFun := fun z => ⟨z.property.choose, z.val, z.property.choose_spec⟩
      left_inv := fun y => Subtype.ext (hinj _ _ _ (Exists.choose_spec (p := fun y' =>
          Sum.elim y' (y.property.choose) ∈ R) ⟨y.val, y.property.choose_spec⟩)
        y.property.choose_spec)
      right_inv := fun z => Subtype.ext (hfun _ _ _ (Exists.choose_spec (p := fun z' =>
          Sum.elim (z.property.choose) z' ∈ R) ⟨z.val, z.property.choose_spec⟩)
        z.property.choose_spec) }
  have hP : (Set.univ : Set V).Definable J P := hR.exists_of_finite
  have hQ : (Set.univ : Set V).Definable J Q := by
    have h := (Set.Definable.preimage_comp (Sum.swap : I ⊕ I' → I' ⊕ I) hR).exists_of_finite
    convert h using 1
    ext z
    simp only [mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      convert hy using 1
      funext i
      cases i <;> rfl
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      convert hy using 1
      funext i
      cases i <;> rfl
  refine χ.chi_iso P Q e hP hQ ?_
  convert hR using 1
  ext w
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hz⟩
    have h := (e y).property.choose_spec
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    rw [hw, ← hy, ← hz]
    exact y.property.choose_spec
  · intro hw
    refine ⟨⟨w ∘ Sum.inl, w ∘ Sum.inr, by
      convert hw using 1
      funext i
      cases i <;> rfl⟩, rfl, ?_⟩
    exact hfun _ _ _ (Exists.choose_spec (p := fun z' => Sum.elim (w ∘ Sum.inl) z' ∈ R)
      ⟨w ∘ Sum.inr, by convert hw using 1; funext i; cases i <;> rfl⟩)
      (by convert hw using 1; funext i; cases i <;> rfl)

/-- The Euler characteristic of a product. -/
theorem EulerCharacteristic.chi_prodSet {I I' : Type} [Finite I] [Finite I'] {X : Set (I → V)}
    {Y : Set (I' → V)} (hX : (Set.univ : Set V).Definable J X)
    (hY : (Set.univ : Set V).Definable J Y) :
    χ.chi {y : I ⊕ I' → V | y ∘ Sum.inl ∈ X ∧ y ∘ Sum.inr ∈ Y} = χ.chi X * χ.chi Y := by
  classical
  let D := {y : I ⊕ I' → V | y ∘ Sum.inl ∈ X ∧ y ∘ Sum.inr ∈ Y}
  have hD : (Set.univ : Set V).Definable J D :=
    (Set.Definable.preimage_comp Sum.inl hX).inter (Set.Definable.preimage_comp Sum.inr hY)
  rw [← χ.integral_indicator hD, χ.integral_sum_elim (IsConstructible.indicator hD)]
  have hinner : (fun y' : I' → V => χ.integral fun x : I → V =>
      if Sum.elim x y' ∈ D then (1 : ℤ) else 0) = fun y' => if y' ∈ Y then χ.chi X else 0 := by
    funext y'
    by_cases hy : y' ∈ Y
    · rw [ite_pos_eq hy]
      have hfun : (fun x : I → V => if Sum.elim x y' ∈ D then (1 : ℤ) else 0) =
          fun x => if x ∈ X then 1 else 0 := by
        funext x
        simp only [D, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, hy, and_true]
      rw [hfun, χ.integral_indicator hX]
    · rw [ite_neg_eq hy]
      have hfun : (fun x : I → V => if Sum.elim x y' ∈ D then (1 : ℤ) else 0) =
          fun _ => 0 * (1 : ℤ) := by
        funext x
        simp only [D, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, hy, and_false,
          ite_false, zero_mul]
      rw [hfun, χ.integral_smul 0 (IsConstructible.const 1), zero_mul]
  rw [hinner, χ.integral_const_indicator hY (χ.chi X) (fun y => rfl)]

/-- The Euler characteristic is invariant under a change of the index set. -/
theorem EulerCharacteristic.chi_reindex {I I' : Type} [Finite I] [Finite I'] (e : I ≃ I')
    {D : Set (I' → V)} (hD : (Set.univ : Set V).Definable J D) :
    χ.chi {y : I → V | y ∘ e.symm ∈ D} = χ.chi D := by
  have hD' : (Set.univ : Set V).Definable J {y : I → V | y ∘ e.symm ∈ D} :=
    Set.Definable.preimage_comp e.symm hD
  refine χ.chi_iso _ D
    { toFun := fun y => ⟨y.val ∘ e.symm, y.property⟩
      invFun := fun z => ⟨z.val ∘ e, by
        change (z.val ∘ e) ∘ e.symm ∈ D
        rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id]
        exact z.property⟩
      left_inv := fun y => Subtype.ext (by
        change (y.val ∘ e.symm) ∘ e = y.val
        rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id])
      right_inv := fun z => Subtype.ext (by
        change (z.val ∘ e) ∘ e.symm = z.val
        rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id]) } hD' hD ?_
  have h2 : (Set.univ : Set V).Definable J
      {w : I ⊕ I' → V | ∀ i, w (Sum.inr (e i)) = w (Sum.inl i)} := by
    rw [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite fun i =>
      (Set.DefinableFun.proj J).ofPred_eq (Set.DefinableFun.proj J)
  have h : (Set.univ : Set V).Definable J
      {w : I ⊕ I' → V | w ∘ Sum.inl ∘ e.symm ∈ D ∧ ∀ i, w (Sum.inr (e i)) = w (Sum.inl i)} :=
    (Set.Definable.preimage_comp (Sum.inl ∘ e.symm) hD).inter h2
  convert h using 1
  ext w
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hey⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [← Function.comp_assoc, ← hy]
      exact y.property
    · have h1 := congrFun hey (e i)
      have h2 := congrFun hy i
      simp only [Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply] at h1
      rw [← h1, h2]
      rfl
  · rintro ⟨h1, h2⟩
    refine ⟨⟨w ∘ Sum.inl, h1⟩, rfl, funext fun i => ?_⟩
    change w (Sum.inl (e.symm i)) = w (Sum.inr i)
    rw [← h2 (e.symm i), e.apply_symm_apply]

end Relations

/-! ### The signed Euler characteristic -/

section Signed

variable {K : Type*} [Field K] {O : ValuationSubring K} {JG : Language}
  [JG.Structure (Additive O.ValueGroupˣ)] (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)

/-- The stratum of a set of signed tuples at a sign pattern. -/
@[expose]
def stratum {I : Type} (b : I → SignTypeˣ) (D : Set (I → SignedValueGroup O)) :
    Set (I → Additive O.ValueGroupˣ) :=
  {y | (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) ∈ D}

/-- The strata of a set of signed tuples are definable (with parameters). -/
@[expose]
def StrataDefinable {I : Type} (D : Set (I → SignedValueGroup O)) : Prop :=
  ∀ b : I → SignTypeˣ, (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG (stratum b D)

/-- Notation 3.20: the Euler characteristic of a set of signed tuples, the sum over the sign
patterns of the Euler characteristics of the strata. -/
@[expose]
def signedChi {I : Type} [Fintype I] [DecidableEq I] (D : Set (I → SignedValueGroup O)) : ℤ :=
  ∑ b : I → SignTypeˣ, χ.chi (stratum b D)

/-- The sign pattern of a signed tuple. -/
@[expose]
def signPattern {I : Type} (x : I → SignedValueGroup O) : I → SignTypeˣ := fun i => (x i).1

/-- The tuple of absolute values of a signed tuple. -/
@[expose]
def absTuple {I : Type} (x : I → SignedValueGroup O) : I → Additive O.ValueGroupˣ :=
  fun i => Additive.ofMul (x i).2

theorem signedChi_union {I : Type} [Fintype I] [DecidableEq I]
    {D E : Set (I → SignedValueGroup O)} (hD : StrataDefinable (JG := JG) D)
    (hE : StrataDefinable (JG := JG) E) (hDE : Disjoint D E) :
    signedChi χ (D ∪ E) = signedChi χ D + signedChi χ E := by
  unfold signedChi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show stratum b (D ∪ E) = stratum b D ∪ stratum b E from rfl]
  exact χ.chi_union _ _ (hD b) (hE b) (Set.disjoint_left.mpr fun y h1 h2 =>
    Set.disjoint_left.mp hDE h1 h2)

theorem signedChi_empty {I : Type} [Fintype I] [DecidableEq I] :
    signedChi χ (∅ : Set (I → SignedValueGroup O)) = 0 := by
  unfold signedChi
  exact Finset.sum_eq_zero fun b _ => χ.chi_empty

theorem signedChi_biUnion {I : Type} [Fintype I] [DecidableEq I] {ι : Type*} (s : Finset ι)
    (D : ι → Set (I → SignedValueGroup O)) (hD : ∀ i ∈ s, StrataDefinable (JG := JG) (D i))
    (hdisj : (s : Set ι).PairwiseDisjoint D) :
    signedChi χ (⋃ i ∈ s, D i) = ∑ i ∈ s, signedChi χ (D i) := by
  unfold signedChi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : stratum b (⋃ i ∈ s, D i) = ⋃ i ∈ s, stratum b (D i) := by
    ext y
    simp [stratum]
  rw [h]
  exact χ.chi_biUnion s _ (fun i hi => hD i hi b) (fun i hi j hj hij => by
    rw [Function.onFun, Set.disjoint_left]
    intro y h1 h2
    exact Set.disjoint_left.mp (hdisj hi hj hij) h1 h2)

/-- The strata of a set of pairs at a pair of sign patterns. -/
theorem stratum_sum {I I' : Type} (b : I → SignTypeˣ) (c : I' → SignTypeˣ)
    (R : Set (I ⊕ I' → SignedValueGroup O)) (y : I → Additive O.ValueGroupˣ)
    (z : I' → Additive O.ValueGroupˣ) :
    Sum.elim y z ∈ stratum (Sum.elim b c) R ↔
      Sum.elim (fun i => ((b i, (y i).toMul) : SignedValueGroup O))
        (fun i => ((c i, (z i).toMul) : SignedValueGroup O)) ∈ R := by
  change (fun i => (((Sum.elim b c) i, ((Sum.elim y z) i).toMul) : SignedValueGroup O)) ∈ R ↔ _
  have h : (fun i => (((Sum.elim b c) i, ((Sum.elim y z) i).toMul) : SignedValueGroup O)) =
      Sum.elim (fun i => ((b i, (y i).toMul) : SignedValueGroup O))
        (fun i => ((c i, (z i).toMul) : SignedValueGroup O)) := by
    funext i
    cases i <;> rfl
  rw [h]

/-- **Invariance of the signed Euler characteristic** under a bijection whose graph has
definable strata. -/
theorem signedChi_iso {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {D : Set (I → SignedValueGroup O)} {E : Set (I' → SignedValueGroup O)} (e : D ≃ E)
    (hgraph : StrataDefinable (JG := JG)
      {w : I ⊕ I' → SignedValueGroup O | ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}) :
    signedChi χ D = signedChi χ E := by
  classical
  let R := {w : I ⊕ I' → SignedValueGroup O | ∃ x : D, x.val = w ∘ Sum.inl ∧
    (e x).val = w ∘ Sum.inr}
  -- the strata of the graph at a pair of sign patterns
  let Rbc (b : I → SignTypeˣ) (c : I' → SignTypeˣ) := stratum (Sum.elim b c) R
  have hmem (b : I → SignTypeˣ) (c : I' → SignTypeˣ) (y : I → Additive O.ValueGroupˣ)
      (z : I' → Additive O.ValueGroupˣ) :
      Sum.elim y z ∈ Rbc b c ↔ ∃ h : (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) ∈ D,
        (e ⟨_, h⟩).val = fun i => ((c i, (z i).toMul) : SignedValueGroup O) := by
    rw [stratum_sum]
    constructor
    · rintro ⟨x, hx, hex⟩
      have hx' : x.val = fun i => ((b i, (y i).toMul) : SignedValueGroup O) := hx
      have hxe : x = ⟨_, hx' ▸ x.property⟩ := Subtype.ext hx'
      refine ⟨hx' ▸ x.property, ?_⟩
      rw [← hxe]
      exact hex
    · rintro ⟨h, he⟩
      exact ⟨⟨_, h⟩, rfl, he⟩
  have hfun (b c) : ∀ y z z', Sum.elim y z ∈ Rbc b c → Sum.elim y z' ∈ Rbc b c → z = z' := by
    intro y z z' h1 h2
    obtain ⟨h, he⟩ := (hmem b c y z).mp h1
    obtain ⟨h', he'⟩ := (hmem b c y z').mp h2
    funext i
    have := congrFun (he.symm.trans he') i
    exact Additive.toMul.injective (congrArg Prod.snd this)
  have hinj (b c) : ∀ y y' z, Sum.elim y z ∈ Rbc b c → Sum.elim y' z ∈ Rbc b c → y = y' := by
    intro y y' z h1 h2
    obtain ⟨h, he⟩ := (hmem b c y z).mp h1
    obtain ⟨h', he'⟩ := (hmem b c y' z).mp h2
    have hxx := e.injective (Subtype.ext (he.trans he'.symm))
    funext i
    have := congrFun (congrArg Subtype.val hxx) i
    exact Additive.toMul.injective (congrArg Prod.snd this)
  -- the strata of `D` and `E` are cut by the sign patterns of the other side
  have hD (b : I → SignTypeˣ) : stratum b D = ⋃ c ∈ (Finset.univ : Finset (I' → SignTypeˣ)),
      {y | ∃ z, Sum.elim y z ∈ Rbc b c} := by
    ext y
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨signPattern (e ⟨_, hy⟩).val, absTuple (e ⟨_, hy⟩).val, (hmem _ _ _ _).mpr ⟨hy, ?_⟩⟩
      rfl
    · rintro ⟨c, z, h⟩
      exact ((hmem b c y z).mp h).1
  have hE (c : I' → SignTypeˣ) : stratum c E = ⋃ b ∈ (Finset.univ : Finset (I → SignTypeˣ)),
      {z | ∃ y, Sum.elim y z ∈ Rbc b c} := by
    ext z
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hz
      let x := e.symm ⟨_, hz⟩
      refine ⟨signPattern x.val, absTuple x.val, (hmem _ _ _ _).mpr ⟨x.property, ?_⟩⟩
      have hx : (⟨fun i => ((signPattern x.val i, (absTuple x.val i).toMul) : SignedValueGroup O),
          x.property⟩ : D) = x := Subtype.ext rfl
      rw [hx, Equiv.apply_symm_apply]
    · rintro ⟨b, y, h⟩
      obtain ⟨h', he⟩ := (hmem b c y z).mp h
      change (fun i => ((c i, (z i).toMul) : SignedValueGroup O)) ∈ E
      rw [← he]
      exact (e ⟨_, h'⟩).property
  have hP (b c) : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG
      {y | ∃ z, Sum.elim y z ∈ Rbc b c} := (hgraph (Sum.elim b c)).exists_of_finite
  have hQ (b c) : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG
      {z | ∃ y, Sum.elim y z ∈ Rbc b c} := by
    have h := (Set.Definable.preimage_comp (Sum.swap : I ⊕ I' → I' ⊕ I)
      (hgraph (Sum.elim b c))).exists_of_finite
    convert h using 1
    ext z
    simp only [mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      convert hy using 1
      funext i
      cases i <;> rfl
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      convert hy using 1
      funext i
      cases i <;> rfl
  unfold signedChi
  have hDsum (b : I → SignTypeˣ) : χ.chi (stratum b D) =
      ∑ c : I' → SignTypeˣ, χ.chi {y | ∃ z, Sum.elim y z ∈ Rbc b c} := by
    rw [hD b, χ.chi_biUnion _ _ (fun c _ => hP b c)]
    intro c _ c' _ hcc'
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨z, hz⟩ ⟨z', hz'⟩
    obtain ⟨h, he⟩ := (hmem b c y z).mp hz
    obtain ⟨h', he'⟩ := (hmem b c' y z').mp hz'
    apply hcc'
    funext i
    have := congrFun (he.symm.trans he') i
    exact congrArg Prod.fst this
  have hEsum (c : I' → SignTypeˣ) : χ.chi (stratum c E) =
      ∑ b : I → SignTypeˣ, χ.chi {z | ∃ y, Sum.elim y z ∈ Rbc b c} := by
    rw [hE c, χ.chi_biUnion _ _ (fun b _ => hQ b c)]
    intro b _ b' _ hbb'
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨y, hy⟩ ⟨y', hy'⟩
    obtain ⟨h, he⟩ := (hmem b c y z).mp hy
    obtain ⟨h', he'⟩ := (hmem b' c y' z).mp hy'
    have hxx := e.injective (Subtype.ext (he.trans he'.symm))
    apply hbb'
    funext i
    have := congrFun (congrArg Subtype.val hxx) i
    exact congrArg Prod.fst this
  simp_rw [hDsum, hEsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  exact χ.chi_eq_of_bijective_relation (hgraph (Sum.elim b c)) (hfun b c) (hinj b c)

end Signed

end IntegrationTCVF.Section3
