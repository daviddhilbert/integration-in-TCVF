module

public import TCVFSection4.PaperCovariance
import all TCVFSection4.DiamondHomCovariance

/-!
# Uniform radii for proper covariance

Terminology 4.2 allows different radius tuples on different field fibers. A definable family of
admissible common refinements and Lemma 2.31 give a radius represented in the base. The target
radius tuple uses the largest invariant radius in each coordinate of a bounded field fiber.
These radii give the comparison with the scalar predicates for proper invariant sets and
continuous proper covariant maps.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L} {n n' m m' : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- A value definable over a base remains definable over any larger base. -/
theorem ValueDefinableOver.mono {S T : SortedSubstructure M₀} {γ : O.ValueGroup}
    (h : ValueDefinableOver S γ) (hST : ∀ s, S.carrier s ⊆ T.carrier s) :
    ValueDefinableOver T γ :=
  SortedDefinableOver.mono h hST

/-- Naming an RV tuple in a base preserves all elements of the base. -/
theorem carrier_subset_rvTupleBase {S : SortedSubstructure M₀} {k : ℕ}
    (w : Fin k → RV0 O) (s : TCsort) : S.carrier s ⊆ (rvTupleBase S w).carrier s :=
  fun x hx => ((M₀).termGeneratedAssignment (namedTuple S (rvTermAssignment w))
    s (.inl ⟨x, hx⟩)).property

private theorem rv_mem_of_field_mem {S : SortedSubstructure M₀} {a : K}
    (ha : a ∈ S.carrier .vf) : rv O a ∈ S.carrier .rv := by
  rw [← canonicalStructure_rvMap (L := L) O hO.out P]
  exact S.rvMap_mem ha

/-- The value of a field element of the base is definable over that base. -/
theorem valueDefinableOver_valuation {S : SortedSubstructure M₀} {c : K}
    (hc : c ∈ S.carrier .vf) : ValueDefinableOver S (O.valuation c) := by
  have h : MixedPred (J := L) S (I := Empty ⊕ Empty) (R := Fin 1 ⊕ Unit) (fun _ t =>
      unsignedValue O (t (.inl 0)) = unsignedValue O (t (.inr ())) ∧ t (.inr ()) = rv O c) :=
    (IntegrationTCVF.Section4.mixedPred_unsignedValue_eq (R := Fin 1 ⊕ Unit)
      (.inl 0) (.inr ())).and
      (IntegrationTCVF.Section4.mixedPred_rv_eq_param (R := Fin 1 ⊕ Unit)
        (.inr ()) _ (rv_mem_of_field_mem hc))
  have he : MixedPred (J := L) S (I := Empty) (R := Fin 1)
      (fun _ t => unsignedValue O (t 0) = O.valuation c) := by
    refine (h.exists_mixed (Y := Empty) (Z := Unit)).congr fun _ t => ?_
    constructor
    · rintro ⟨_, r, hv, hr⟩
      simpa [hr, unsignedValue_rv] using hv
    · intro ht
      exact ⟨Empty.elim, fun _ => rv O c, by simpa [unsignedValue_rv] using ht, rfl⟩
  let e : ∀ s, VRVars Empty (Fin 1) s → RVVariables (Fin 1) s
    | .vf => Empty.elim
    | .rv => id
  exact SortedDefinableOver.pullback_relabel he e

private theorem mixedPred_value_le_named {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {R : Type} (i : R) {c : RV0 O}
    (hc : c ∈ S.carrier .rv) :
    MixedPred (J := L) S (I := Empty) (R := R)
      (fun _ t => unsignedValue O (t i) ≤ unsignedValue O c) := by
  have hle := (uniform_mixedPred_value_le (S := S) hF (R := R ⊕ Unit) (.inl i) (.inr ())).comap
    (I' := Empty ⊕ Empty) Empty.elim id
  have hr := IntegrationTCVF.Section4.mixedPred_rv_eq_param
    (I := Empty ⊕ Empty) (R := R ⊕ Unit) (.inr ()) c hc
  refine ((hr.and hle).exists_mixed (Y := Empty) (Z := Unit)).congr fun _ t => ?_
  constructor
  · rintro ⟨_, r, hr, h⟩
    simpa [hr] using h
  · intro h
    exact ⟨Empty.elim, fun _ => c, rfl, h⟩

private theorem mixedPred_named_le_value {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {R : Type} (i : R) {c : RV0 O}
    (hc : c ∈ S.carrier .rv) :
    MixedPred (J := L) S (I := Empty) (R := R)
      (fun _ t => unsignedValue O c ≤ unsignedValue O (t i)) := by
  have hle := (uniform_mixedPred_value_le (S := S) hF (R := R ⊕ Unit) (.inr ()) (.inl i)).comap
    (I' := Empty ⊕ Empty) Empty.elim id
  have hr := IntegrationTCVF.Section4.mixedPred_rv_eq_param
    (I := Empty ⊕ Empty) (R := R ⊕ Unit) (.inr ()) c hc
  refine ((hr.and hle).exists_mixed (Y := Empty) (Z := Unit)).congr fun _ t => ?_
  constructor
  · rintro ⟨_, r, hr, h⟩
    simpa [hr] using h
  · intro h
    exact ⟨Empty.elim, fun _ => c, rfl, h⟩

private theorem mixedPred_at_rv {S : SortedSubstructure M₀} {R : Type}
    {Q : (R ⊕ Unit → RV0 O) → Prop}
    (h : MixedPred (J := L) S (I := Empty) (R := R ⊕ Unit) (fun _ t => Q t)) :
    MixedPred (J := L) S (I := Fin 1) (R := R)
      (fun v t => Q (Sum.elim t fun _ => rv O (v 0))) := by
  have h' := (IntegrationTCVF.Section4.mixedPred_rv_eq (.inl (0 : Fin 1)) (.inr ())).and
    (h.comap (I' := Fin 1 ⊕ Empty) Empty.elim id)
  refine (h'.exists_mixed (Y := Empty) (Z := Unit)).congr fun v t => ?_
  constructor
  · rintro ⟨_, r, hr, hQ⟩
    have hrv : r = fun _ => rv O (v 0) := funext fun j => by cases j; exact hr
    simpa only [hrv, Function.comp_id] using hQ
  · intro hQ
    exact ⟨Empty.elim, fun _ => rv O (v 0), rfl, hQ⟩

private theorem exists_small_base_value {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S) :
    ∃ c ∈ S.carrier .vf, c ≠ 0 ∧ O.valuation c < 1 := by
  have h1 : (1 : RV0 O) ∈ S.carrier .rv :=
    S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)
  have hlt : MixedPred (J := L) S (I := Empty) (R := Empty ⊕ Unit)
      (fun _ t => unsignedValue O (t (.inr ())) < 1) :=
    (mixedPred_named_le_value I.section2.terms (R := Empty ⊕ Unit) (.inr ()) h1).not.congr
      fun _ _ => by rw [map_one, not_le]
  exact IntegrationTCVF.Section4.exists_base_point_ne_zero pts I.section2.terms
    ((mixedPred_at_rv hlt).congr fun _ _ => by simp [unsignedValue_rv]) I.section2.nontrivial

private theorem mixedPred_value_mul_named {S : SortedSubstructure M₀} {R : Type} (i j : R)
    {c : RV0 O} (hc : c ∈ S.carrier .rv) :
    MixedPred (J := L) S (I := Empty) (R := R)
      (fun _ t => unsignedValue O (t i) = unsignedValue O (t j) * unsignedValue O c) := by
  let q : Fin 3 → R ⊕ Fin 2 := ![.inl j, .inr 0, .inr 1]
  have hmul := IntegrationTCVF.Section4.mixedPred_of_isRVSet (I := Empty ⊕ Empty)
    (isRVSet_mul (S := S) (I := Fin 3) 0 1 2) q
  have hn := IntegrationTCVF.Section4.mixedPred_rv_eq_param
    (I := Empty ⊕ Empty) (R := R ⊕ Fin 2) (.inr 0) c hc
  have he := IntegrationTCVF.Section4.mixedPred_unsignedValue_eq
    (S := S) (I := Empty ⊕ Empty) (R := R ⊕ Fin 2) (.inl i) (.inr 1)
  refine ((hn.and (hmul.and he)).exists_mixed (Y := Empty) (Z := Fin 2)).congr fun _ t => ?_
  constructor
  · rintro ⟨_, z, hc', hm, he⟩
    change z 0 = c at hc'
    change z 1 = t j * z 0 at hm
    change unsignedValue O (t i) = unsignedValue O (z 1) at he
    rw [he, hm, hc', map_mul]
  · intro h
    refine ⟨Empty.elim, ![c, t j * c], rfl, rfl, ?_⟩
    change unsignedValue O (t i) = unsignedValue O (t j * c)
    rwa [map_mul]


private theorem mixedPred_sameClass_rv {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {I R : Type} (i j : I) (r : R) :
    MixedPred (J := L) S (fun (v : I → K) (t : R → RV0 O) =>
      SameClass O (unsignedValue O (t r)) (v i) (v j)) := by
  have hlt := IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (S := S) (R := R)
    (Sum.inl i) (Sum.inl j) (Sum.inr () : I ⊕ Unit)
  have hr := IntegrationTCVF.Section4.mixedPred_rv_eq (S := S) (Sum.inr () : I ⊕ Unit) r
  refine ((hr.and hlt).exists_vf.or (MixedPred.eq_vf i j)).congr fun v t => ?_
  change (∃ c : Unit → K,
      t r = rv O (c ()) ∧ O.valuation (v i - v j) < O.valuation (c ())) ∨ v i = v j ↔ _
  apply or_congr_left
  constructor
  · rintro ⟨c, hc, h⟩
    simpa [hc] using h
  · intro h
    obtain ⟨c, hc⟩ := rv_surjective O (t r)
    exact ⟨fun _ => c, hc.symm, by simpa [← unsignedValue_rv, hc] using h⟩

private theorem mixedPred_fiberDom_over {S : SortedSubstructure M₀}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred (J := L) S (GraphOn A f)) :
    MixedPred (J := L) S (I := Fin n) (R := Fin (m + m'))
      (fun v u => v ∈ fiberDom A f (leftPart u) (rightPart u)) := by
  have hg := hf.comap id (Sum.elim (Fin.castAdd m') (Fin.natAdd m))
  refine (hg.exists_vf (I := Fin n) (Y := Fin n')).congr fun v u => ?_
  constructor
  · rintro ⟨b, hA, h⟩
    exact ⟨hA, congrArg Prod.snd h⟩
  · rintro ⟨hA, h⟩
    exact ⟨(f (v, leftPart u)).1, hA, Prod.ext rfl h⟩

private theorem mixedPred_fiberRan_over {S : SortedSubstructure M₀}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred (J := L) S (GraphOn A f)) :
    MixedPred (J := L) S (I := Fin n') (R := Fin (m + m'))
      (fun v u => v ∈ fiberRan A f (leftPart u) (rightPart u)) := by
  have hg := hf.comap Sum.swap (Sum.elim (Fin.castAdd m') (Fin.natAdd m))
  refine (hg.exists_vf (I := Fin n') (Y := Fin n)).congr fun v u => ?_
  constructor
  · rintro ⟨a, hA, h⟩
    exact ⟨a, ⟨hA, congrArg Prod.snd h⟩, congrArg Prod.fst h⟩
  · rintro ⟨a, ⟨hA, h⟩, rfl⟩
    exact ⟨a, hA, Prod.ext rfl h⟩

private theorem mixedPred_fiberIndex_over {S : SortedSubstructure M₀}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred (J := L) S (GraphOn A f)) :
    MixedPred (J := L) S (I := Empty) (fun _ u => u ∈ fiberIndex A f) := by
  refine (((mixedPred_fiberDom_over hf).comap Sum.inr id).exists_vf (Y := Fin n)).congr ?_
  exact fun _ _ => Iff.rfl

private theorem mixedPred_invariant_fiber_radius {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {V W R : Type} [Finite V]
    {D : (W → RV0 O) → Set (V → K)}
    (hD : MixedPred (J := L) S (fun v w => v ∈ D w)) (e : W → R) (r : V → R) :
    MixedPred (J := L) S (I := Empty) (fun _ t =>
      IsInvariant O (unsignedValue O ∘ t ∘ r) (D (t ∘ e))) := by
  have hx := hD.comap (fun i : V => (Sum.inl (Sum.inr i) : (Empty ⊕ V) ⊕ V)) e
  have hy := hD.comap (Sum.inr : V → (Empty ⊕ V) ⊕ V) e
  have hcls := MixedPred.iInter fun i => mixedPred_sameClass_rv (S := S) hF
    (Sum.inl (Sum.inr i) : (Empty ⊕ V) ⊕ V) (Sum.inr i) (r i)
  have hiff := (hx.imp hy).and (hy.imp hx)
  refine ((hcls.imp hiff).forall_vf (Y := V) |>.forall_vf (Y := V)).congr fun _ _ => ?_
  rw [IntegrationTCVF.Section4.isInvariant_iff]
  exact forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => iff_def.symm

private theorem mixedPred_covariant_fiber_radius {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {R : Type}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred (J := L) S (GraphOn A f)) (e : Fin (m + m') → R)
    (r : Fin n → R) (q : Fin n' → R) :
    MixedPred (J := L) S (I := Empty) (fun _ t =>
      IsCovariant O (unsignedValue O ∘ t ∘ r) (unsignedValue O ∘ t ∘ q)
        (fiberDom A f (leftPart (t ∘ e)) (rightPart (t ∘ e)))
        (fiberMap f (leftPart (t ∘ e)))) := by
  let V := Fin n ⊕ Fin n'
  let l : V → (Empty ⊕ V) ⊕ V := Sum.inl ∘ Sum.inr
  let rvIndices : Fin m ⊕ Fin m' → R := e ∘ Sum.elim (Fin.castAdd m') (Fin.natAdd m)
  have hgx := hf.comap l rvIndices
  have hgy := hf.comap (Sum.inr : V → (Empty ⊕ V) ⊕ V) rvIndices
  have hs := MixedPred.iInter fun i =>
    mixedPred_sameClass_rv (S := S) hF (l (Sum.inl i)) (Sum.inr (Sum.inl i)) (r i)
  have ht := MixedPred.iInter fun j =>
    mixedPred_sameClass_rv (S := S) hF (l (Sum.inr j)) (Sum.inr (Sum.inr j)) (q j)
  refine ((hgx.imp (hgy.imp (hs.imp ht))).forall_vf (Y := V) |>.forall_vf (Y := V)).congr
    fun v t => ?_
  let s := leftPart (t ∘ e)
  let s' := rightPart (t ∘ e)
  change (∀ a b : V → K,
    ((a ∘ Sum.inl, s) ∈ A ∧ f (a ∘ Sum.inl, s) = (a ∘ Sum.inr, s')) →
    ((b ∘ Sum.inl, s) ∈ A ∧ f (b ∘ Sum.inl, s) = (b ∘ Sum.inr, s')) →
    (∀ i, SameClass O (unsignedValue O (t (r i))) (a (.inl i)) (b (.inl i))) →
    ∀ j, SameClass O (unsignedValue O (t (q j))) (a (.inr j)) (b (.inr j))) ↔ _
  constructor
  · intro h a ha b hb hab
    exact h (Sum.elim a (fiberMap f s a)) (Sum.elim b (fiberMap f s b))
      ⟨ha.1, Prod.ext rfl ha.2⟩ ⟨hb.1, Prod.ext rfl hb.2⟩ hab
  · rintro h a b ⟨ha, hfa⟩ ⟨hb, hfb⟩ hab
    have ha' : a ∘ Sum.inl ∈ fiberDom A f s s' := ⟨ha, congrArg Prod.snd hfa⟩
    have hb' : b ∘ Sum.inl ∈ fiberDom A f s s' := ⟨hb, congrArg Prod.snd hfb⟩
    have h₁ : fiberMap f s (a ∘ Sum.inl) = a ∘ Sum.inr := congrArg Prod.fst hfa
    have h₂ : fiberMap f s (b ∘ Sum.inl) = b ∘ Sum.inr := congrArg Prod.fst hfb
    have hcls : ∀ j, SameClass O (unsignedValue O (t (q j)))
        (fiberMap f s (a ∘ Sum.inl) j) (fiberMap f s (b ∘ Sum.inl) j) :=
      h _ ha' _ hb' hab
    rw [h₁, h₂] at hcls
    exact hcls

private theorem mixedPred_unsignedValue_ne_zero {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {R : Type} (r : R) :
    MixedPred (J := L) S (I := Empty) (fun _ t => unsignedValue O (t r) ≠ 0) := by
  have hr := IntegrationTCVF.Section4.mixedPred_rv_eq (S := S) (Sum.inr () : Empty ⊕ Unit) r
  have hz := MixedPred.eq_zero (S := S) (R := R) hF (Sum.inr () : Empty ⊕ Unit)
  refine ((hr.and hz).exists_vf.not).congr fun _ t => not_congr ?_
  change (∃ c : Unit → K, t r = rv O (c ()) ∧ c () = 0) ↔ _
  constructor
  · rintro ⟨c, hc, hz⟩
    simp [hc, hz]
  · intro h
    obtain ⟨c, hc⟩ := rv_surjective O (t r)
    rw [← hc, unsignedValue_rv, map_eq_zero] at h
    exact ⟨fun _ => c, hc.symm, h⟩

private theorem mixedPred_fiberRadii {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {R : Type}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred (J := L) S (GraphOn A f)) (e : Fin (m + m') → R)
    (r : Fin n → R) (q : Fin n' → R) :
    MixedPred (J := L) S (I := Empty) (fun _ t =>
      FiberRadii A f (t ∘ e) (unsignedValue O ∘ t ∘ r) (unsignedValue O ∘ t ∘ q)) := by
  exact (MixedPred.iInter fun i => mixedPred_unsignedValue_ne_zero hF (r i)).and
    ((MixedPred.iInter fun j => mixedPred_unsignedValue_ne_zero hF (q j)).and
      ((mixedPred_covariant_fiber_radius hF hf e r q).and
        ((mixedPred_invariant_fiber_radius hF (mixedPred_fiberDom_over hf) e r).and
          (mixedPred_invariant_fiber_radius hF (mixedPred_fiberRan_over hf) e q))))

private theorem mixedPred_validCommonRadius {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred (J := L) S (GraphOn A f)) :
    MixedPred (J := L) S (I := Empty) (R := Fin (m + m') ⊕ Unit) (fun _ w =>
      ∃ (α : Fin n → O.ValueGroup) (β : Fin n' → O.ValueGroup),
        FiberRadii A f (w ∘ Sum.inl) α β ∧
          (∀ i, unsignedValue O (w (.inr ())) ≤ α i) ∧
          (∀ j, unsignedValue O (w (.inr ())) ≤ β j)) := by
  let T := (Fin (m + m') ⊕ Unit) ⊕ (Fin n ⊕ Fin n')
  let e : Fin (m + m') → T := Sum.inl ∘ Sum.inl
  let r : Fin n → T := Sum.inr ∘ Sum.inl
  let q : Fin n' → T := Sum.inr ∘ Sum.inr
  let z : T := .inl (.inr ())
  have hr := MixedPred.iInter (S := S) fun i => uniform_mixedPred_value_le hF z (r i)
  have hq := MixedPred.iInter (S := S) fun j => uniform_mixedPred_value_le hF z (q j)
  have h := (mixedPred_fiberRadii hF hf e r q).and (hr.and hq)
  refine ((h.comap (Empty.elim : Empty → Empty ⊕ Empty) id).exists_mixed
    (Y := Empty) (Z := Fin n ⊕ Fin n')).congr fun _ w => ?_
  constructor
  · rintro ⟨_, c, hc⟩
    exact ⟨unsignedValue O ∘ c ∘ Sum.inl, unsignedValue O ∘ c ∘ Sum.inr, hc⟩
  · rintro ⟨α, β, hαβ, hα, hβ⟩
    classical
    let c : Fin n ⊕ Fin n' → RV0 O := fun i =>
      (unsignedValue_surjective O (Sum.elim α β i)).choose
    have hc : ∀ i, unsignedValue O (c i) = Sum.elim α β i := fun i =>
      (unsignedValue_surjective O (Sum.elim α β i)).choose_spec
    have ha : unsignedValue O ∘ c ∘ Sum.inl = α := funext fun i => hc (.inl i)
    have hb : unsignedValue O ∘ c ∘ Sum.inr = β := funext fun j => hc (.inr j)
    refine ⟨Empty.elim, c, ?_⟩
    change FiberRadii A f (w ∘ Sum.inl) (unsignedValue O ∘ c ∘ Sum.inl)
      (unsignedValue O ∘ c ∘ Sum.inr) ∧
        (∀ i, unsignedValue O (w (.inr ())) ≤ (unsignedValue O ∘ c ∘ Sum.inl) i) ∧
        (∀ j, unsignedValue O (w (.inr ())) ≤ (unsignedValue O ∘ c ∘ Sum.inr) j)
    rw [ha, hb]
    exact ⟨hαβ, hα, hβ⟩

private theorem uniform_mixedPred_forall_rv {S : SortedSubstructure M₀} {I R Z : Type}
    [Finite Z] {Q : (I → K) → (R ⊕ Z → RV0 O) → Prop}
    (h : MixedPred (J := L) S Q) :
    MixedPred (J := L) S (fun v t => ∀ z : Z → RV0 O, Q v (Sum.elim t z)) := by
  refine ((h.not.comap (I' := I ⊕ Empty) Sum.inl id).exists_mixed
    (Y := Empty) (Z := Z)).not.congr fun v t => ?_
  simp only [Function.comp_def, Sum.elim_inl, id_eq, not_exists, not_not]
  exact ⟨fun h z => h Empty.elim z, fun h _ z => h z⟩

private theorem uniform_mixedPred_value_isLUB {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {R : Type}
    (B : (R → RV0 O) → Set O.ValueGroup)
    (hB : MixedPred (J := L) S (I := Empty) (R := R ⊕ Unit) (fun _ t =>
      unsignedValue O (t (.inr ())) ∈ B (t ∘ Sum.inl))) :
    MixedPred (J := L) S (I := Empty) (R := R ⊕ Unit) (fun _ t =>
      IsLUB (B (t ∘ Sum.inl)) (unsignedValue O (t (.inr ())))) := by
  have hUpper : MixedPred (J := L) S (I := Empty) (R := R ⊕ Unit) (fun _ t =>
      unsignedValue O (t (.inr ())) ∈ upperBounds (B (t ∘ Sum.inl))) := by
    refine (uniform_mixedPred_forall_rv ((hB.comap id
        (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).imp
      (uniform_mixedPred_value_le hF (Sum.inr ()) (Sum.inl (Sum.inr ()))))).congr fun _ t => ?_
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h a ha => by
        obtain ⟨r, hr⟩ := unsignedValue_surjective O a
        exact hr ▸ h (fun _ => r) (hr.symm ▸ ha),
      fun h r hr => h hr⟩
  have hLeast := uniform_mixedPred_forall_rv ((hUpper.comap id
    (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).imp
    (uniform_mixedPred_value_le hF (Sum.inl (Sum.inr ())) (Sum.inr ())))
  refine (hUpper.and hLeast).congr fun _ t => ?_
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun _ =>
    ⟨fun h a ha => by
        obtain ⟨r, hr⟩ := unsignedValue_surjective O a
        exact hr ▸ h (fun _ => r) (hr.symm ▸ ha),
      fun h r hr => h hr⟩

private theorem uniform_value_cells {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {R : Type} (B : (R → RV0 O) → Set O.ValueGroup)
    (hB : MixedPred (J := L) S (I := Empty) (R := R ⊕ Unit) (fun _ t =>
      unsignedValue O (t (.inr ())) ∈ B (t ∘ Sum.inl))) (u : R → RV0 O) :
    ∃ C : Finset (Set O.ValueGroup), (∀ T ∈ C, IsUnaryCell T) ∧ B u = ⋃ T ∈ C, T := by
  have hv : MixedPred (J := L) S (I := Fin 1) (R := R) (fun v t =>
      O.valuation (v 0) ∈ B t) := by
    refine (((IntegrationTCVF.Section4.mixedPred_rv_eq (Sum.inl (0 : Fin 1))
      (Sum.inr ())).and (hB.comap Empty.elim id)).exists_mixed
        (Y := Empty) (Z := Unit)).congr fun v t => ?_
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨_, r, hr, hb⟩ => by simpa [hr] using hb,
      fun h => ⟨Empty.elim, fun _ => rv O (v 0), rfl, by simpa using h⟩⟩
  let ρ : ∀ s, VRVars (Fin 1) R s → (MixedVariables 1 Empty s ⊕ RVVariables R s)
    | .vf => Sum.inl
    | .rv => Sum.inr
  have hd := (SortedDefinableOver.pullback_relabel hv ρ).fix_right
    (rvTermAssignment (Z := CanonicalSort O) u)
  exact value_cells_of_holly O hO.out _ (I.holly _
    (SortedDefinableOver.mono hd fun _ => subset_univ _))

private theorem uniform_value_definable_at_index {S : SortedSubstructure M₀} {k : ℕ}
    {B : (Fin k → RV0 O) → O.ValueGroup → Prop}
    (hB : MixedPred (J := L) S (I := Empty) (R := Fin k ⊕ Unit) (fun _ t =>
      B (t ∘ Sum.inl) (unsignedValue O (t (.inr ()))))) (u : Fin k → RV0 O) {γ : O.ValueGroup}
    (h : ∀ d, B u d ↔ d = γ) : ValueDefinableOver (rvTupleBase S u) γ := by
  let ρ : ∀ s, VRVars Empty (Fin k ⊕ Unit) s → SumVariables (RVVariables (Fin k))
      (RVVariables (Fin 1)) s
    | .vf => Empty.elim
    | .rv => Sum.map id (fun _ => 0)
  have hd := definable_scheme_at_fiber (rvTermAssignment (Z := CanonicalSort O) u) _
    (SortedDefinableOver.pullback_relabel hB ρ)
  unfold ValueDefinableOver
  convert hd using 1
  exact Set.ext fun x => (h _).symm

private def uniform_coordinateRadii {_S : SortedSubstructure M₀} {p : ℕ}
    (D : Set (Fin p → K)) (j : Fin p) : Set O.ValueGroup :=
  {γ | ∀ x y : Fin p → K, (∀ i, i ≠ j → x i = y i) →
    O.valuation (x j - y j) < γ → x ∈ D → y ∈ D}

private theorem uniform_mixedPred_coordinateRadii {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {p : ℕ} {R : Type}
    (D : (R → RV0 O) → Set (Fin p → K))
    (hD : MixedPred (J := L) S (fun v t => v ∈ D t)) (j : Fin p) :
    MixedPred (J := L) S (I := Empty) (R := R ⊕ Unit) (fun _ t =>
      unsignedValue O (t (.inr ())) ∈
        uniform_coordinateRadii (_S := S) (D (t ∘ Sum.inl)) j) := by
  let X := ((Empty ⊕ Unit) ⊕ Fin p) ⊕ Fin p
  have heq : MixedPred (J := L) S (I := X) (R := R ⊕ Unit) (fun v _ =>
      ∀ i : Fin p, i ≠ j → v (.inl (.inr i)) = v (.inr i)) := by
    refine MixedPred.iInter fun i => ?_
    by_cases h : i = j
    · exact (MixedPred.eq_vf (I := X) (.inr i) (.inr i)).congr fun _ _ => by simp [h]
    · exact (MixedPred.eq_vf (I := X) (.inl (.inr i)) (.inr i)).congr fun _ _ => by simp [h]
  have hlt := IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF
    (S := S) (I := X) (R := R ⊕ Unit) (.inl (.inr j)) (.inr j) (.inl (.inl (.inr ())))
  have hbody := (heq.and (hlt.and (hD.comap (Sum.inl ∘ Sum.inr) Sum.inl))).imp
    (hD.comap Sum.inr Sum.inl)
  have hgood : MixedPred (J := L) S (I := Empty ⊕ Unit) (R := R ⊕ Unit) (fun v t =>
      O.valuation (v (.inr ())) ∈ uniform_coordinateRadii (_S := S) (D (t ∘ Sum.inl)) j) := by
    refine (hbody.forall_vf.forall_vf).congr fun v t => ?_
    simp only [uniform_coordinateRadii, mem_ofPred_eq, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr]
    exact forall_congr' fun x => forall_congr' fun y => by tauto
  refine (((IntegrationTCVF.Section4.mixedPred_rv_eq (.inr ()) (.inr ())).and
    hgood).exists_vf).congr fun _ t => ?_
  simp only [Sum.elim_inr]
  constructor
  · rintro ⟨c, hc, h⟩
    simpa [hc] using h
  · intro h
    obtain ⟨c, hc⟩ := rv_surjective O (t (.inr ()))
    exact ⟨fun _ => c, hc.symm, by simpa [← unsignedValue_rv, hc] using h⟩

private theorem uniform_mem_coordinateRadii {S : SortedSubstructure M₀} {p : ℕ}
    {D : Set (Fin p → K)} {β : Fin p → O.ValueGroup} (h : IsInvariant O β D) (j : Fin p) :
    β j ∈ uniform_coordinateRadii (_S := S) D j := by
  intro x y hxy hh hx
  apply (IntegrationTCVF.Section4.isInvariant_iff.mp h x y (fun i => ?_)).mp hx
  by_cases hi : i = j
  · subst i
    exact Or.inl hh
  · exact Or.inr (hxy i hi)

-- Replacing the coordinates one at a time gives invariance for the whole radius tuple.
private theorem uniform_isInvariant_of_coordinateRadii {S : SortedSubstructure M₀} {p : ℕ}
    {D : Set (Fin p → K)} {β : Fin p → O.ValueGroup} (hβ : ∀ j, β j ≠ 0)
    (h : ∀ j, β j ∈ uniform_coordinateRadii (_S := S) D j) :
    IsInvariant O β D := by
  classical
  apply IntegrationTCVF.Section4.isInvariant_iff.mpr
  have hmove (x y : Fin p → K) (hxy : ∀ j, SameClass O (β j) (x j) (y j)) (hx : x ∈ D) :
      y ∈ D := by
    have hs : ∀ W : Finset (Fin p), (fun i => if i ∈ W then y i else x i) ∈ D := by
      intro W
      induction W using Finset.induction_on with
      | empty => simpa using hx
      | insert j W hj ih =>
        refine h j _ _ (fun i hi => ?_) ?_ ih
        · simp [Finset.mem_insert, hi]
        · simpa [hj] using (IntegrationTCVF.Section4.sameClass_iff (hβ j)).mp (hxy j)
    simpa using hs Finset.univ
  intro x y hxy
  exact ⟨hmove x y hxy, hmove y x fun j => IntegrationTCVF.Section4.SameClass.symm (hxy j)⟩

private theorem uniform_bddAbove_coordinateRadii {S : SortedSubstructure M₀} {p : ℕ}
    [DenselyOrdered O.ValueGroup] {D : Set (Fin p → K)} (hne : D.Nonempty)
    (hbdd : IsBoundedVF O D) (j : Fin p) :
    BddAbove (uniform_coordinateRadii (_S := S) D j) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, -, hb⟩ := (isBoundedVF_iff D).mp hbdd
  refine ⟨b, fun γ hγ => le_of_not_gt fun hbγ => ?_⟩
  obtain ⟨r, hbr, hrγ⟩ := exists_between hbγ
  obtain ⟨c, hc⟩ := O.valuation_surjective r
  let y := Function.update a j (a j + c)
  have hv : O.valuation (a j - y j) = r := by
    simp [y, show a j - (a j + c) = -c by ring, hc]
  have hy : y ∈ D :=
    hγ a y (fun i hi => by simp [y, Function.update_of_ne hi]) (hv.symm ▸ hrγ) ha
  exact hbr.not_ge (hv ▸ (O.valuation.map_sub (a j) (y j)).trans (max_le (hb _ ha j) (hb _ hy j)))

-- A strict valuation inequality at the supremum already holds at an admissible radius.
private theorem uniform_mem_coordinateRadii_of_isLUB {S : SortedSubstructure M₀} {p : ℕ}
    {D : Set (Fin p → K)} {j : Fin p} {γ : O.ValueGroup}
    (hγ : IsLUB (uniform_coordinateRadii (_S := S) D j) γ) :
    γ ∈ uniform_coordinateRadii (_S := S) D j := by
  intro x y hxy hlt hx
  have hnot : ¬ O.valuation (x j - y j) ∈ upperBounds (uniform_coordinateRadii (_S := S) D j) :=
    fun h => (hγ.2 h).not_gt hlt
  simp only [mem_upperBounds, not_forall, not_le, exists_prop] at hnot
  obtain ⟨r, hr, hlt⟩ := hnot
  exact hr x y hxy hlt hx

private theorem uniform_target_radii {S : SortedSubstructure M₀}
    [DenselyOrdered O.ValueGroup] (I : CovarianceInputs (L := L) O P F) {p k : ℕ}
    (D : (Fin k → RV0 O) → Set (Fin p → K)) (hD : MixedPred (J := L) S (fun v t => v ∈ D t))
    (u : Fin k → RV0 O) (hne : (D u).Nonempty) (hbdd : IsBoundedVF O (D u))
    {β₀ : Fin p → O.ValueGroup} (hβ₀ : ∀ j, β₀ j ≠ 0)
    (hinv : IsInvariant O β₀ (D u)) :
    ∃ β : Fin p → O.ValueGroup,
      (∀ j, ValueDefinableOver (rvTupleBase S u) (β j)) ∧ (∀ j, β j ≠ 0) ∧
      IsInvariant O β (D u) ∧ ∀ η, IsInvariant O η (D u) → ∀ j, η j ≤ β j := by
  classical
  let hF := I.section2.terms
  let B (j : Fin p) (w : Fin k → RV0 O) := uniform_coordinateRadii (_S := S) (D w) j
  have hpred := uniform_mixedPred_coordinateRadii hF D hD
  have hex (j : Fin p) : ∃ ρ, IsLUB (uniform_coordinateRadii (_S := S) (D u) j) ρ := by
    exact IntegrationTCVF.Section4.exists_isLUB_of_cells
      (uniform_value_cells I (B j) (hpred j) u)
      ⟨β₀ j, uniform_mem_coordinateRadii (S := S) hinv j⟩
      (uniform_bddAbove_coordinateRadii (S := S) hne hbdd j)
  choose β hβ using hex
  have hdom (η : Fin p → O.ValueGroup) (hη : IsInvariant O η (D u))
      (j : Fin p) : η j ≤ β j :=
    (hβ j).1 (uniform_mem_coordinateRadii (S := S) hη j)
  have hnz (j : Fin p) : β j ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hβ₀ j)) (hdom β₀ hinv j)).ne'
  refine ⟨β, fun j => ?_, hnz, uniform_isInvariant_of_coordinateRadii (S := S) hnz
    (fun j => uniform_mem_coordinateRadii_of_isLUB (S := S) (hβ j)), hdom⟩
  exact uniform_value_definable_at_index (B := fun w d => IsLUB (B j w) d)
    (uniform_mixedPred_value_isLUB hF (B j) (hpred j)) u
    (fun d => ⟨fun hd => hd.unique (hβ j), fun hd => hd.symm ▸ hβ j⟩)

private theorem exists_commonRadius_graph_over {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MixedPred (J := L) S (GraphOn A f))
    (hr : ∀ w ∈ fiberIndex A f, ∃ α β, FiberRadii A f w α β) :
    ∃ g : (Fin (m + m') → RV0 O) → O.ValueGroup,
      isRVSet M₀ S {t : Fin (m + m' + 1) → RV0 O | Fin.init t ∈ fiberIndex A f ∧
        unsignedValue O (t (Fin.last _)) = g (Fin.init t)} ∧
      ∀ w ∈ fiberIndex A f, g w ≠ 0 ∧ ∃ α β, FiberRadii A f w α β ∧
        (∀ i, g w ≤ α i) ∧ (∀ j, g w ≤ β j) := by
  classical
  let R := Fin (m + m')
  let B (w : R → RV0 O) : Set O.ValueGroup := {δ | δ ≠ 0 ∧ δ ≤ 1 ∧
    ∃ α β, FiberRadii A f w α β ∧ (∀ i, δ ≤ α i) ∧ (∀ j, δ ≤ β j)}
  have hF := I.section2.terms
  have h1 : (1 : RV0 O) ∈ S.carrier .rv :=
    S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)
  have hB : MixedPred (J := L) S (I := Empty) (R := R ⊕ Unit)
      (fun _ t => unsignedValue O (t (.inr ())) ∈ B (t ∘ Sum.inl)) :=
    ((mixedPred_unsignedValue_ne_zero hF (R := R ⊕ Unit) (.inr ())).and
      ((mixedPred_value_le_named hF (R := R ⊕ Unit) (.inr ()) h1).and
        (mixedPred_validCommonRadius hF hf))).congr fun _ _ => by
          simp only [B, mem_ofPred_eq, map_one]
  have hn (w) (hw : w ∈ fiberIndex A f) : (B w).Nonempty := by
    obtain ⟨α, β, hv⟩ := hr w hw
    let values : Fin n ⊕ Fin n' → O.ValueGroup := Sum.elim α β
    let δ := Finset.univ.inf' (Finset.univ_nonempty (α := Option (Fin n ⊕ Fin n')))
      (Option.elim · 1 values)
    have hd : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ => by
      cases i with
      | none => exact zero_lt_one
      | some i =>
        cases i with
        | inl i => exact (zero_lt_iff.mpr (hv.1 i))
        | inr i => exact (zero_lt_iff.mpr (hv.2.1 i))
    have hle (i : Option (Fin n ⊕ Fin n')) : δ ≤ Option.elim i 1 values :=
      Finset.inf'_le _ (Finset.mem_univ i)
    exact ⟨δ, hd.ne', hle none, α, β, hv, fun i => hle (some (.inl i)),
      fun j => hle (some (.inr j))⟩
  obtain ⟨d, hd₀, hd⟩ := I.section2.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F hF I.section2.omin hx) hd₀ hd
  have hs (w) (hw : w ∈ fiberIndex A f) : ∃ d, IsLUB (B w) d :=
    IntegrationTCVF.Section4.exists_isLUB_of_cells (uniform_value_cells I B hB w) (hn w hw)
      ⟨1, fun _ h => h.2.1⟩
  obtain ⟨c, hcS, hc₀, hc₁⟩ := exists_small_base_value I pts
  let sup (w : R → RV0 O) : O.ValueGroup :=
    if hw : w ∈ fiberIndex A f then (hs w hw).choose else 1
  have hsup (w) (hw : w ∈ fiberIndex A f) : IsLUB (B w) (sup w) := by
    simpa only [sup, dite_eq_left hw] using (hs w hw).choose_spec
  -- Scaling by the fixed base value makes the radius strictly smaller than the supremum.
  let g (w : R → RV0 O) : O.ValueGroup := sup w * O.valuation c
  have hvalid (w) (hw : w ∈ fiberIndex A f) : g w ∈ B w := by
    obtain ⟨a, ha⟩ := hn w hw
    have hsup₀ : 0 < sup w := (zero_lt_iff.mpr ha.1).trans_le ((hsup w hw).1 ha)
    have hg₀ : g w ≠ 0 := mul_ne_zero hsup₀.ne' ((map_ne_zero _).mpr hc₀)
    have hlt : g w < sup w := mul_lt_of_lt_one_right hsup₀ hc₁
    obtain ⟨b, hb, hgb⟩ : ∃ b ∈ B w, g w < b := by
      by_contra! h
      exact hlt.not_ge ((hsup w hw).2 h)
    obtain ⟨_, hb₁, α, β, hαβ, hα, hβ⟩ := hb
    exact ⟨hg₀, hgb.le.trans hb₁, α, β, hαβ,
      fun i => hgb.le.trans (hα i), fun j => hgb.le.trans (hβ j)⟩
  refine ⟨g, ?_, fun w hw => ⟨(hvalid w hw).1, (hvalid w hw).2.2⟩⟩
  have hL := uniform_mixedPred_value_isLUB hF B hB
  have hx : MixedPred (J := L) S (I := Empty ⊕ Empty) (R := (R ⊕ Unit) ⊕ Unit)
      (fun _ t => IsLUB (B (t ∘ Sum.inl ∘ Sum.inl)) (unsignedValue O (t (.inr ())))) :=
    hL.comap Empty.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
  have hy := mixedPred_value_mul_named (S := S) (R := (R ⊕ Unit) ⊕ Unit)
    (.inl (.inr ())) (.inr ()) (rv_mem_of_field_mem hcS)
  have hg : MixedPred (J := L) S (I := Empty) (R := R ⊕ Unit) (fun _ t =>
      t ∘ Sum.inl ∈ fiberIndex A f ∧ unsignedValue O (t (.inr ())) = g (t ∘ Sum.inl)) := by
    refine (((mixedPred_fiberIndex_over hf).comap id Sum.inl).and
      ((hx.and (hy.comap Empty.elim id)).exists_mixed (Y := Empty) (Z := Unit))).congr
      fun _ t => and_congr_right fun hw => ?_
    constructor
    · rintro ⟨_, d, hd, he⟩
      change IsLUB (B (t ∘ Sum.inl)) (unsignedValue O (d ())) at hd
      change unsignedValue O (t (.inr ())) = unsignedValue O (d ()) *
        unsignedValue O (rv O c) at he
      rw [he, hd.unique (hsup _ hw), unsignedValue_rv]
    · intro he
      obtain ⟨r, hr⟩ := unsignedValue_surjective O (sup (t ∘ Sum.inl))
      refine ⟨Empty.elim, fun _ => r, ?_, ?_⟩
      · change IsLUB (B (t ∘ Sum.inl)) (unsignedValue O r)
        rw [hr]
        exact hsup _ hw
      · change unsignedValue O (t (.inr ())) = unsignedValue O r *
          unsignedValue O (rv O c)
        simpa only [hr, unsignedValue_rv] using he
  refine IntegrationTCVF.Section4.isRVSet_of_mixedPred
    ((hg.comap id (Sum.elim Fin.castSucc (fun _ => Fin.last _))).congr fun _ _ => Iff.rfl)

/-- **Terminology 4.2.** The value of a nonzero field element of the base is a common source
radius and a common invariance radius for all field fibers. Each fiber has a valid target
radius tuple whose coordinates are definable over the base with its RV index named. -/
theorem IsProperCovariantOver.exists_uniform_valuation {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (h : IsProperCovariantOver S A f) :
    ∃ c ∈ S.carrier .vf, c ≠ 0 ∧
      ∀ w ∈ fiberIndex A f, ∃ (α : Fin n → O.ValueGroup) (β : Fin n' → O.ValueGroup),
        (∀ i, ValueDefinableOver (rvTupleBase S w) (α i)) ∧
        (∀ j, ValueDefinableOver (rvTupleBase S w) (β j)) ∧ FiberRadii A f w α β ∧
        IsCovariant O (fun _ => O.valuation c) β
          (fiberDom A f (leftPart w) (rightPart w)) (fiberMap f (leftPart w)) ∧
        IsInvariant O (fun _ => O.valuation c) (fiberDom A f (leftPart w) (rightPart w)) ∧
        IsInvariant O (fun _ => O.valuation c) (fiberRan A f (leftPart w) (rightPart w)) := by
  have hF := I.section2.terms
  obtain ⟨d, hd₀, hd⟩ := I.section2.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F hF I.section2.omin hx) hd₀ hd
  obtain ⟨g, hg, hv⟩ := exists_commonRadius_graph_over I pts h.definable (fun w hw => by
    obtain ⟨α, β, _, _, hαβ⟩ := h.radii w hw
    exact ⟨α, β, hαβ⟩)
  obtain ⟨δ, hδ, hb⟩ := I.value_bound _ g
    (IntegrationTCVF.Section4.isDoublyBoundedRV_fiberIndex
      h.doublyBounded_dom h.doublyBounded_ran) (fun w hw => (hv w hw).1)
    (SortedDefinableOver.mono hg fun _ => subset_univ _)
  have hfield : MixedPred (J := L) S (I := Fin 1) (R := Empty)
      (fun v _ => ∀ w ∈ fiberIndex A f, O.valuation (v 0) ≤ g w) := by
    have hb' := uniform_mixedPred_lowerBounds hF hg
    exact (mixedPred_at_rv (hb'.comap id Sum.inr)).congr fun _ _ => by
      simp only [Sum.elim_inr, Function.comp_apply, unsignedValue_rv]
  obtain ⟨c₀, hc₀⟩ := O.valuation_surjective δ
  obtain ⟨c, hcS, hc, hcg⟩ := IntegrationTCVF.Section4.exists_base_point_ne_zero pts hF
    (Φ := fun c => ∀ w ∈ fiberIndex A f, O.valuation c ≤ g w) hfield
    ⟨c₀, (map_ne_zero _).mp (hc₀.symm ▸ hδ),
      fun w hw => hc₀.trans_le (hb _ ⟨w, hw, rfl⟩ ()).1⟩
  have hcval := IntegrationTCVF.Section4.valueDefinableOver_valuation hcS
  have hcval₀ : O.valuation c ≠ 0 := (map_ne_zero _).mpr hc
  refine ⟨c, hcS, hc, fun w hw => ?_⟩
  obtain ⟨_, α₀, β₀, ⟨_, hβ₀, hcov, hD, hR⟩, ha, hb⟩ := hv w hw
  let D (w : Fin (m + m') → RV0 O) := fiberRan A f (leftPart w) (rightPart w)
  have hne : (D w).Nonempty := by
    obtain ⟨x, hx⟩ := hw
    exact ⟨_, x, hx, rfl⟩
  have hbd : IsBoundedVF O (D w) := by
    obtain ⟨d, hd₀, hb⟩ := (isBoundedVF_iff _).mp h.bounded_ran
    refine (isBoundedVF_iff _).mpr ⟨d, hd₀, ?_⟩
    rintro b ⟨a, ha, rfl⟩ j
    exact hb _ ⟨_, ⟨_, ha.1, rfl⟩, rfl⟩ j
  obtain ⟨β, hβdef, hβ, hβinv, hmax⟩ := uniform_target_radii I D
    (mixedPred_fiberRan_over h.definable) w hne hbd hβ₀ hR
  have hcov' := IntegrationTCVF.Section4.IsCovariant.mono hcov
    (fun i => (hcg w hw).trans (ha i)) (hmax β₀ hR)
  have hD' := IntegrationTCVF.Section4.IsInvariant.mono hD (fun i => (hcg w hw).trans (ha i))
  have hR' := IntegrationTCVF.Section4.IsInvariant.mono hR (fun j => (hcg w hw).trans (hb j))
  exact ⟨fun _ => O.valuation c, β,
    fun _ => IntegrationTCVF.Section4.ValueDefinableOver.mono hcval
      (IntegrationTCVF.Section4.carrier_subset_rvTupleBase w),
    hβdef, ⟨fun _ => hcval₀, hβ, hcov', hD', hβinv⟩, hcov', hD', hR'⟩

/-- **Terminology 4.2.** A proper covariant map has a single nonzero, base-definable source
radius. The radius gives invariance of both sides of every field fiber and covariance into
a valid target radius tuple definable over the base with the RV index named. -/
theorem IsProperCovariantOver.exists_uniform {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (h : IsProperCovariantOver S A f) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ValueDefinableOver S γ ∧
      ∀ w ∈ fiberIndex A f, ∃ (α : Fin n → O.ValueGroup) (β : Fin n' → O.ValueGroup),
        (∀ i, ValueDefinableOver (rvTupleBase S w) (α i)) ∧
        (∀ j, ValueDefinableOver (rvTupleBase S w) (β j)) ∧ FiberRadii A f w α β ∧
        IsCovariant O (fun _ => γ) β
          (fiberDom A f (leftPart w) (rightPart w)) (fiberMap f (leftPart w)) ∧
        IsInvariant O (fun _ => γ) (fiberDom A f (leftPart w) (rightPart w)) ∧
        IsInvariant O (fun _ => γ) (fiberRan A f (leftPart w) (rightPart w)) := by
  obtain ⟨c, hcS, hc, hγ⟩ :=
    IntegrationTCVF.Section4.IsProperCovariantOver.exists_uniform_valuation I pts h
  exact ⟨O.valuation c, (map_ne_zero _).mpr hc,
    IntegrationTCVF.Section4.valueDefinableOver_valuation hcS, hγ⟩


private theorem IsProperInvariantOver.exists_invariance_radius {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} (h : IsProperInvariantOver S A) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧
      ∀ t, IsInvariant O (fun _ : Fin n => δ) (vfFiber A t) := by
  obtain ⟨δ, hδ, _, hδall⟩ :=
    IntegrationTCVF.Section4.IsProperCovariantOver.exists_uniform I pts h
  refine ⟨δ, hδ, fun t => IntegrationTCVF.Section4.isInvariant_iff.mpr fun a b hab => ?_⟩
  have he : fiberDom A (rvProjection (O := O)) t t = vfFiber A t := by
    ext x
    simp [fiberDom, rvProjection, vfFiber]
  by_cases hn : (vfFiber A t).Nonempty
  · have ht : Fin.append t t ∈ fiberIndex A (rvProjection (O := O)) := by
      simpa only [fiberIndex, mem_ofPred_eq, leftPart_append, rightPart_append, he] using hn
    obtain ⟨_, _, _, _, _, _, hd, _⟩ := hδall _ ht
    simp only [leftPart_append, rightPart_append, he] at hd
    exact IntegrationTCVF.Section4.isInvariant_iff.mp hd a b hab
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

/-- **Terminology 4.2.** Every field fiber of a proper invariant set is invariant at every
positive radius no larger than a common nonzero threshold. -/
theorem IsProperInvariantOver.invariant_of_le {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} (h : IsProperInvariantOver S A) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ γ, 0 < γ → γ ≤ δ →
      ∀ t, IsInvariant O (fun _ : Fin n => γ) (vfFiber A t) := by
  obtain ⟨δ, hδ, hr⟩ :=
    IntegrationTCVF.Section4.IsProperInvariantOver.exists_invariance_radius I pts h
  exact ⟨δ, hδ, fun _ _ hle t =>
    IntegrationTCVF.Section4.IsInvariant.mono (hr t) (fun _ => hle)⟩

/-- **Terminology 4.2.** Proper invariance over the base is equivalent to base definability
together with proper invariance at a single scalar radius. -/
theorem isProperInvariantOver_iff {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} :
    IsProperInvariantOver S A ↔
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) ∧ IsProperInvariant O A := by
  constructor
  · intro h
    exact ⟨IntegrationTCVF.Section4.mixedPred_graph_domain h.definable,
      ⟨h.bounded_dom, h.doublyBounded_dom,
        IntegrationTCVF.Section4.IsProperInvariantOver.exists_invariance_radius I pts h⟩⟩
  · rintro ⟨hA, h⟩
    let f := rvProjection (n := n) (m := m) (O := O)
    have hf : MixedPred (J := L) S (GraphOn A f) := by
      refine ((hA.comap Sum.inl Sum.inl).and
        (MixedPred.iInter fun j : Fin m => MixedPred.eq_rv (.inl j) (.inr j))).congr fun v t => ?_
      exact and_congr_right fun _ => ⟨fun e => Prod.ext (Subsingleton.elim _ _) (funext e),
        fun e j => congrFun (congrArg Prod.snd e) j⟩
    have hr : Prod.snd '' (f '' A) = Prod.snd '' A := by rw [Set.image_image]; rfl
    refine ⟨hf, h.bounded, (isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩,
      h.doublyBounded, hr.symm ▸ h.doublyBounded, ?_⟩
    obtain ⟨δ, hδ, hI⟩ := h.radius
    obtain ⟨b, hb⟩ := O.valuation_surjective δ
    obtain ⟨c, hcS, hc, hcI⟩ := IntegrationTCVF.Section4.exists_base_point_ne_zero pts
      I.section2.terms
      (Φ := fun c => ∀ t, IsInvariant O (fun _ => O.valuation c) (vfFiber A t))
      (IntegrationTCVF.Section4.mixedPred_isInvariant_radius I.section2.terms hA)
      ⟨b, (map_ne_zero _).mp (hb.symm ▸ hδ), hb.symm ▸ hI⟩
    intro w hw
    have he : leftPart w = rightPart w := by obtain ⟨_, _, h⟩ := hw; exact h
    have hdom : fiberDom A f (leftPart w) (rightPart w) = vfFiber A (leftPart w) := by
      ext x
      simp [fiberDom, f, rvProjection, vfFiber, he]
    refine ⟨fun _ => O.valuation c, Fin.elim0, fun _ => ?_, fun j => j.elim0,
      fun _ => (map_ne_zero _).mpr hc, fun j => j.elim0, fun _ _ _ _ _ j => j.elim0, ?_, ?_⟩
    · exact IntegrationTCVF.Section4.ValueDefinableOver.mono
        (IntegrationTCVF.Section4.valueDefinableOver_valuation hcS)
        (IntegrationTCVF.Section4.carrier_subset_rvTupleBase w)
    · rw [hdom]
      exact hcI _
    · exact IntegrationTCVF.Section4.isInvariant_iff.mpr fun a b _ =>
        (Subsingleton.elim a b) ▸ Iff.rfl

local notation "Pts[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

private theorem totalize_covariance_graph {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']}
    (hf : MixedPred (J := L) S (GraphOn A f)) :
    ∃ g : Pts[n, m] → Pts[n', m'], EqOn g f A ∧
      MixedPred (J := L) S (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m')
        (fun v t => g (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  classical
  let g := fun x => if x ∈ A then f x else (0, 0)
  have hA := IntegrationTCVF.Section4.mixedPred_graph_domain hf
  have hzv := MixedPred.iInter fun i : Fin n' => MixedPred.eq_zero hF (S := S)
    (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (.inr i)
  have hzr := MixedPred.iInter fun j : Fin m' =>
    IntegrationTCVF.Section4.mixedPred_rv_eq_param (S := S)
      (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (.inr j) 0 zero_mem_base
  refine ⟨g, fun _ hx => ite_eq_left hx,
    (hf.or ((hA.comap Sum.inl Sum.inl).not.and (hzv.and hzr))).congr fun v t => ?_⟩
  by_cases hx : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A
  · simp [GraphOn, g, hx]
  · simp [GraphOn, g, hx, Prod.ext_iff, funext_iff, eq_comm]

/-- Terminology 4.2. Closed field fibers and nonzero output `RV`-coordinates imply double
boundedness of the output `RV`-projection when the other proper covariance conditions hold. -/
theorem doublyBounded_ran_of_isClosed_over {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']}
    (hf : MixedPred (J := L) S (GraphOn A f))
    (hbA : IsBoundedVF O (Prod.fst '' A)) (_hbB : IsBoundedVF O (Prod.fst '' (f '' A)))
    (hdbA : IsDoublyBoundedRV O (Prod.snd '' A))
    (hr : ∀ u ∈ fiberIndex A f, ∃ α β,
      (∀ i, ValueDefinableOver (rvTupleBase S u) (α i)) ∧
      (∀ j, ValueDefinableOver (rvTupleBase S u) (β j)) ∧ FiberRadii A f u α β)
    (hclosed : ∀ t, IsClosed (vfFiber A t)) (hnz : ∀ x ∈ A, ∀ j, (f x).2 j ≠ 0) :
    IsDoublyBoundedRV O (Prod.snd '' (f '' A)) := by
  obtain ⟨g, he, hg⟩ := totalize_covariance_graph I.section2.terms hf
  have hd s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).1
  have hidx : fiberIndex A g = fiberIndex A f := by
    ext u
    simp only [fiberIndex, hd]
  obtain ⟨α, hαOver, hαr⟩ := exists_commonRadius_graph_over I pts hf (fun u hu => by
    obtain ⟨a, b, _, _, hab⟩ := hr u hu
    exact ⟨a, b, hab⟩)
  have hα : ValueGraphDefinable (L := L) O P (fiberIndex A f) α :=
    SortedDefinableOver.mono hαOver fun _ => subset_univ _
  rw [← he.image_eq]
  refine IntegrationTCVF.Section4.doublyBounded_ran_of_isClosed I
    (IntegrationTCVF.Section4.MixedPred.toTop (IntegrationTCVF.Section4.mixedPred_graph_domain hf))
    (IntegrationTCVF.Section4.MixedPred.toTop hg) hbA hdbA hclosed
    (fun x hx j => by rw [he hx]; exact hnz x hx j) (hidx.symm ▸ hα) (fun u hu => ?_)
  obtain ⟨h0, a, _, ha, hle, _⟩ := hαr u (hidx ▸ hu)
  exact ⟨h0, (hd _ _).symm ▸ IntegrationTCVF.Section4.IsInvariant.mono ha.2.2.2.1 hle⟩

private theorem ambient_covariance_radii {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F)
    {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']}
    (hf : MixedPred (J := L) S (GraphOn A f))
    (hcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t))
    (hbA : IsBoundedVF O (Prod.fst '' A))
    (hdbA : IsDoublyBoundedRV O (Prod.snd '' A))
    (hdbB : IsDoublyBoundedRV O (Prod.snd '' (f '' A)))
    {β : O.ValueGroup} (hβ : β ≠ 0)
    (hβF : ∀ s t, (fiberDom A f s t).Nonempty →
      IsInvariant O (fun _ => β) (fiberDom A f s t) ∧
      IsInvariant O (fun _ => β) (fiberRan A f s t)) :
    ∃ α : O.ValueGroup, α ≠ 0 ∧ ∀ u ∈ fiberIndex A f,
      FiberRadii A f u (fun _ => α) (fun _ => β) := by
  let : OrderTopology K := ⟨rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨β, hβ, fun u hu => ⟨fun _ => hβ, fun _ => hβ, ?_,
      (hβF _ _ hu).1, (hβF _ _ hu).2⟩⟩
    intro x _ y _ _ j
    rw [Subsingleton.elim x y]
    exact IntegrationTCVF.Section4.sameClass_refl _ _
  let : NeZero n := ⟨hn.ne'⟩
  let C : Set Pts[n, m + m'] :=
    {x | x.1 ∈ fiberDom A f (leftPart x.2) (rightPart x.2)}
  obtain ⟨g, he, hg⟩ := totalize_covariance_graph I.section2.terms hf
  have hgt := IntegrationTCVF.Section4.MixedPred.toTop hg
  have hEq s t := IntegrationTCVF.Section4.diamond_fiber_eqOn he s t
  have hC : MixedPred ⊤ₛ (fun v u => (v, u) ∈ C) :=
    IntegrationTCVF.Section4.MixedPred.toTop (mixedPred_fiberDom_over hf)
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hCcl u : IsClopen (vfFiber C u) := by
    change IsClopen (fiberDom A f (leftPart u) (rightPart u))
    rcases (fiberDom A f (leftPart u) (rightPart u)).eq_empty_or_nonempty with h | h
    · rw [h]
      exact isClopen_empty
    · exact ⟨IntegrationTCVF.Section4.IsInvariant.isClosed hO.out hc0 hc hβ (hβF _ _ h).1,
        IntegrationTCVF.Section4.IsInvariant.isOpen hO.out hc0 hc hβ (hβF _ _ h).1⟩
  have hCbd : IsBoundedVF O (Prod.fst '' C) := by
    obtain ⟨d, hd, hb⟩ := (isBoundedVF_iff _).mp hbA
    refine (isBoundedVF_iff _).mpr ⟨d, hd, ?_⟩
    rintro a ⟨⟨v, u⟩, ⟨hv, _⟩, rfl⟩ j
    exact hb _ ⟨_, hv, rfl⟩ j
  have hCdb : IsDoublyBoundedRV O (Prod.snd '' C) := by
    have hi := IntegrationTCVF.Section4.isDoublyBoundedRV_fiberIndex hdbA hdbB
    obtain ⟨d, hd, hb⟩ := (isDoublyBoundedRV_iff _).mp hi
    refine (isDoublyBoundedRV_iff _).mpr ⟨d, hd, ?_⟩
    rintro u ⟨⟨v, w⟩, hv, rfl⟩ j
    exact hb w ⟨v, hv⟩ j
  have hcoord (j : Fin n') : ∃ δ : O.ValueGroup, δ ≠ 0 ∧
      ∀ u ∈ fiberIndex A f,
        IsCovariant O (fun _ => δ) (fun _ : Unit => β)
          (fiberDom A f (leftPart u) (rightPart u))
          (fun x _ => fiberMap f (leftPart u) x j) := by
    let q (x : Pts[n, m + m']) : K := (g (x.1, leftPart x.2)).1 j
    let ι : Fin m ⊕ Fin m' → Fin (m + m') ⊕ Fin m' :=
      Sum.elim (Sum.inl ∘ Fin.castAdd m') Sum.inr
    let ρ : Fin n ⊕ Fin n' → (Fin n ⊕ Unit) ⊕ Fin n' :=
      Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    have hs : MixedPred ⊤ₛ (I := Fin n ⊕ Unit) (R := Fin (m + m'))
        (fun v u => v (Sum.inr ()) = q (v ∘ Sum.inl, u)) := by
      refine ((hgt.comap ρ ι).and
        (MixedPred.eq_vf (Sum.inl (Sum.inr ())) (Sum.inr j))).exists_mixed.congr
          fun v u => ?_
      change (∃ b : Fin n' → K, ∃ w : Fin m' → RV0 O,
        g (v ∘ Sum.inl, leftPart u) = (b, w) ∧ v (Sum.inr ()) = b j) ↔ _
      exact ⟨fun ⟨b, w, e, h⟩ => h.trans (congrArg (fun z => z.1 j) e).symm,
        fun h => ⟨_, _, rfl, h⟩⟩
    have hqc u : ContinuousOn (fun a => q (a, u)) (vfFiber C u) := by
      exact (continuous_apply j).comp_continuousOn'
        ((hcont (leftPart u) (rightPart u)).congr (hEq _ _).2.1)
    obtain ⟨δ, hδ, hq⟩ := IntegrationTCVF.Section4.exists_covariance_radius_of_continuousOn
      I hC (fun u => (hCcl u).1) (fun u => (hCcl u).2) hCbd hCdb hs hqc hβ
    refine ⟨δ, hδ, fun u _ x hx y hy hxy _ => ?_⟩
    have h := (hq u x hx y ((IntegrationTCVF.Section4.forall_sameClass_iff hδ).mp hxy)).2
    change SameClass O β ((g (x, leftPart u)).1 j) ((g (y, leftPart u)).1 j) at h
    simpa only [fiberMap, he hx.1, he hy.1] using h
  choose δ hδ hcov using hcoord
  let d : Option (Fin n') → O.ValueGroup := fun i => i.elim β δ
  have hd : (Finset.univ : Finset (Option (Fin n'))).Nonempty := ⟨none, Finset.mem_univ _⟩
  let α := Finset.univ.inf' hd d
  have hα : α ≠ 0 := by
    apply ne_of_gt
    apply Finset.inf'_induction hd d (p := fun x : O.ValueGroup => 0 < x)
    · exact fun a ha b hb => lt_min ha hb
    · rintro (_ | j) _
      · exact zero_lt_iff.mpr hβ
      · exact zero_lt_iff.mpr (hδ j)
  have hαd (i : Option (Fin n')) : α ≤ d i := Finset.inf'_le d (Finset.mem_univ i)
  refine ⟨α, hα, fun u hu => ⟨fun _ => hα, fun _ => hβ, ?_,
    IntegrationTCVF.Section4.IsInvariant.mono (hβF _ _ hu).1 (fun _ => hαd none),
      (hβF _ _ hu).2⟩⟩
  intro x hx y hy hxy j
  exact (IntegrationTCVF.Section4.IsCovariant.mono (hcov j u hu)
    (fun _ => hαd (some j)) (fun _ => le_rfl)) x hx y hy hxy ()

private theorem base_covariance_radii {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']}
    (hf : MixedPred (J := L) S (GraphOn A f))
    (hcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t))
    (hbA : IsBoundedVF O (Prod.fst '' A))
    (hdbA : IsDoublyBoundedRV O (Prod.snd '' A))
    (hdbB : IsDoublyBoundedRV O (Prod.snd '' (f '' A)))
    {β : O.ValueGroup} (hβ : β ≠ 0)
    (hβF : ∀ s t, (fiberDom A f s t).Nonempty →
      IsInvariant O (fun _ => β) (fiberDom A f s t) ∧
      IsInvariant O (fun _ => β) (fiberRan A f s t)) :
    ∃ a ∈ S.carrier .vf, ∃ b ∈ S.carrier .vf, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ u ∈ fiberIndex A f,
        FiberRadii A f u (fun _ => O.valuation a) (fun _ => O.valuation b) := by
  let hF := I.section2.terms
  obtain ⟨α, hα, hr⟩ := ambient_covariance_radii I hf hcont hbA hdbA hdbB hβ hβF
  let Q (v : Fin 2 → K) (u : Fin (m + m') → RV0 O) : Prop :=
    FiberRadii A f u (fun _ => O.valuation (v 0)) (fun _ => O.valuation (v 1))
  have hQ : MixedPred S Q := by
    have hR := (mixedPred_fiberRadii hF hf
      (R := Fin (m + m') ⊕ Fin 2) Sum.inl (fun _ => Sum.inr 0) (fun _ => Sum.inr 1)).comap
        (Empty.elim : Empty → Fin 2 ⊕ Empty) id
    have hRV : MixedPred S (I := Fin 2 ⊕ Empty) (R := Fin (m + m') ⊕ Fin 2)
        (fun v t => ∀ j : Fin 2, t (Sum.inr j) = rv O (v (Sum.inl j))) :=
      MixedPred.iInter fun j => IntegrationTCVF.Section4.mixedPred_rv_eq (Sum.inl j) (Sum.inr j)
    refine (hRV.and hR).exists_mixed.congr fun v u => ?_
    constructor
    · rintro ⟨_, r, hr, hv⟩
      simpa [Q, Function.comp_def, hr, unsignedValue_rv] using hv
    · intro hv
      exact ⟨Empty.elim, fun j => rv O (v j), fun _ => rfl, by
        simpa [Q, Function.comp_def, unsignedValue_rv] using hv⟩
  have hI := mixedPred_fiberIndex_over hf
  have hbad : MixedPred S (I := Fin 2 ⊕ Empty) (R := Empty ⊕ Fin (m + m'))
      (fun v t => t ∘ Sum.inr ∈ fiberIndex A f ∧ ¬ Q (v ∘ Sum.inl) (t ∘ Sum.inr)) :=
    (hI.comap Empty.elim Sum.inr).and (hQ.comap Sum.inl Sum.inr).not
  have hAll : MixedPred S (I := Fin 2) (R := Empty)
      (fun v _ => ∀ u ∈ fiberIndex A f, Q v u) := by
    refine (hbad.exists_mixed (I := Fin 2) (Y := Empty) (Z := Fin (m + m'))).not.congr
      fun v _ => ?_
    constructor
    · intro h u hu
      by_contra hQ
      exact h ⟨Empty.elim, u, hu, hQ⟩
    · rintro h ⟨_, u, hu, hQ⟩
      exact hQ (h u hu)
  have h01 : MixedPred S (I := Fin 2) (R := Empty) (fun v _ => v 0 ≠ 0 ∧ v 1 ≠ 0) :=
    (MixedPred.eq_zero hF 0).not.and (MixedPred.eq_zero hF 1).not
  obtain ⟨a, ha⟩ := O.valuation_surjective α
  obtain ⟨b, hb⟩ := O.valuation_surjective β
  obtain ⟨e, he, ⟨he0, he1⟩, heR⟩ := IntegrationTCVF.Section4.exists_base_point pts
      (Φ := fun v => (v 0 ≠ 0 ∧ v 1 ≠ 0) ∧ ∀ u ∈ fiberIndex A f, Q v u)
      (h01.and hAll) (by
    refine ⟨![a, b], ⟨?_, ?_⟩, ?_⟩
    · exact (map_ne_zero O.valuation).mp (ha ▸ hα)
    · exact (map_ne_zero O.valuation).mp (hb ▸ hβ)
    · simpa [Q, ha, hb] using hr)
  exact ⟨e 0, he 0, e 1, he 1, he0, he1, heR⟩

/-- Terminology 4.2. For a map with definable graph and continuous field fibers, proper
covariance over the base is equivalent to proper covariance with scalar radii. The radii may be
chosen as the values of two field elements of the base. -/
theorem isProperCovariantOver_iff_isProperCovariant {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set Pts[n, m]} {f : Pts[n, m] → Pts[n', m']}
    (hf : MixedPred (J := L) S (GraphOn A f))
    (hcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom A f s t)) :
    IsProperCovariantOver S A f ↔ IsProperCovariant (L := L) O P A f := by
  constructor
  · intro h
    obtain ⟨γ, hγ, _, hr⟩ :=
      IntegrationTCVF.Section4.IsProperCovariantOver.exists_uniform I pts h
    have hγF s t (hne : (fiberDom A f s t).Nonempty) :
        IsInvariant O (fun _ => γ) (fiberDom A f s t) ∧
        IsInvariant O (fun _ => γ) (fiberRan A f s t) := by
      have hu : Fin.append s t ∈ fiberIndex A f := by simpa [fiberIndex] using hne
      obtain ⟨_, _, _, _, _, _, hd, hR⟩ := hr _ hu
      simpa only [leftPart_append, rightPart_append] using And.intro hd hR
    obtain ⟨a, _, b, _, ha, hb, hab⟩ := base_covariance_radii I pts hf hcont h.bounded_dom
      h.doublyBounded_dom h.doublyBounded_ran hγ hγF
    obtain ⟨g, he, hg⟩ := totalize_covariance_graph I.section2.terms hf
    have hi : fiberIndex A g = fiberIndex A f := by
      ext u
      simp only [fiberIndex, (IntegrationTCVF.Section4.diamond_fiber_eqOn he _ _).1]
    have hA := IntegrationTCVF.Section4.MixedPred.toTop
      (IntegrationTCVF.Section4.mixedPred_graph_domain hf)
    have hgraph (d : O.ValueGroup) :
        ValueGraphDefinable (L := L) O P (fiberIndex A f) (fun _ => d) :=
      hi ▸ IntegrationTCVF.Section4.valueGraphDefinable_const hA
        (IntegrationTCVF.Section4.MixedPred.toTop hg) d
    refine ⟨h.bounded_dom, h.bounded_ran, h.doublyBounded_dom, h.doublyBounded_ran,
      fun _ => O.valuation a, fun _ => O.valuation b, hgraph _, hgraph _, fun u hu => ?_⟩
    exact ⟨(map_ne_zero _).mpr ha, (map_ne_zero _).mpr hb, (hab u hu).2.2⟩
  · intro h
    obtain ⟨γ, hγ, hr⟩ := IntegrationTCVF.Section4.IsProperCovariant.exists_uniform I h
    have hγF s t (hne : (fiberDom A f s t).Nonempty) :
        IsInvariant O (fun _ => γ) (fiberDom A f s t) ∧
        IsInvariant O (fun _ => γ) (fiberRan A f s t) := by
      obtain ⟨_, _, _, hd, hR⟩ := hr s t hne
      exact ⟨hd, hR⟩
    obtain ⟨a, haS, b, hbS, _, _, hab⟩ := base_covariance_radii I pts hf hcont h.bounded_dom
      h.doublyBounded_dom h.doublyBounded_ran hγ hγF
    refine ⟨hf, h.bounded_dom, h.bounded_ran, h.doublyBounded_dom, h.doublyBounded_ran,
      fun u hu => ⟨fun _ => O.valuation a, fun _ => O.valuation b, ?_, ?_, hab u hu⟩⟩
    · intro _
      exact IntegrationTCVF.Section4.ValueDefinableOver.mono
        (IntegrationTCVF.Section4.valueDefinableOver_valuation haS)
        (IntegrationTCVF.Section4.carrier_subset_rvTupleBase (S := S) u)
    · intro _
      exact IntegrationTCVF.Section4.ValueDefinableOver.mono
        (IntegrationTCVF.Section4.valueDefinableOver_valuation hbS)
        (IntegrationTCVF.Section4.carrier_subset_rvTupleBase (S := S) u)

end IntegrationTCVF.Section4
