module

public import TCVFSection4.Lifting
public import TCVFSection4.PreparationUnimodular
public import Section5.SpecialBlowupLength

/-!
# Lemmas 4.11 and 4.18 · Special bijections onto lifts

* `IsFormedPullback.object` turns an `RV`-pullback `B` with nonzero field coordinates, finite
  fibers over field points, and a definable nonzero form constant on its `RV`-polydiscs into
  the `μRV[k]` object on `{(rv(a), t) : (a, t) ∈ B}`. `IsFormedPullback.fromSorted_lift`
  identifies its lifted carrier with the regularization of `B`.
* `lemma_4_11` and `remark_4_12` give preparation chains of some length whose maps have
  Jacobian `1` generically. Both use `PreparationInputs`, `VFDimensionInputs S` and
  `VFRegularity S`.
* `MuVFObject.exists_lift_pieces` gives one preparation inducing morphisms from a finite family
  of definable subsets to measured lifts.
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
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

local notation "Pairs[" k ", " r "]" => Set ((Fin k → K) × (Fin r → RV0 O))

/-! ### `RV`-pullbacks as lifts -/

section Pullback

variable {k r : ℕ}

/-- The `RV`-polydisc data of a point: `(rv(a), t)` as one tuple. -/
@[expose]
def polydiscTuple (y : (Fin k → K) × (Fin r → RV0 O)) : Fin (k + r) → RV0 O :=
  Fin.append (rv O ∘ y.1) y.2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem polydiscTuple_castAdd (y : (Fin k → K) × (Fin r → RV0 O)) (j : Fin k) :
    polydiscTuple y (Fin.castAdd r j) = rv O (y.1 j) := by
  simp [polydiscTuple]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem polydiscTuple_natAdd (y : (Fin k → K) × (Fin r → RV0 O)) (j : Fin r) :
    polydiscTuple y (Fin.natAdd k j) = y.2 j := by
  simp [polydiscTuple]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem polydiscTuple_eq_iff (y y' : (Fin k → K) × (Fin r → RV0 O)) :
    polydiscTuple y' = polydiscTuple y ↔ rv O ∘ y'.1 = rv O ∘ y.1 ∧ y'.2 = y.2 := by
  constructor
  · intro h
    exact ⟨funext fun j => by simpa [polydiscTuple_castAdd] using congrFun h (Fin.castAdd r j),
      funext fun j => by simpa [polydiscTuple_natAdd] using congrFun h (Fin.natAdd k j)⟩
  · rintro ⟨h1, h2⟩
    simp [polydiscTuple, h1, h2]

/-- The hypotheses on an `RV`-pullback `B` with a volume form `σ` constant on its
`RV`-polydiscs. -/
structure IsFormedPullback (S : SortedSubstructure M₀) (B : Pairs[k, r])
    (σ : (Fin k → K) × (Fin r → RV0 O) → RV0 O) : Prop where
  definable : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B)
  pullback : ∀ y ∈ B, ∀ y', rv O ∘ y'.1 = rv O ∘ y.1 → y'.2 = y.2 → y' ∈ B
  nonzero : ∀ y ∈ B, ∀ j, y.1 j ≠ 0
  finite : ∀ a, {t | (a, t) ∈ B}.Finite
  form_graph : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin r ⊕ Fin 1)
    (fun v t => (v, t ∘ Sum.inl) ∈ B ∧ t (Sum.inr 0) = σ (v, t ∘ Sum.inl))
  form_ne_zero : ∀ y ∈ B, σ y ≠ 0
  form_const : ∀ y ∈ B, ∀ y' ∈ B, rv O ∘ y'.1 = rv O ∘ y.1 → y'.2 = y.2 → σ y' = σ y

/-- The set `{(rv(a), t) : (a, t) ∈ B}` is definable. -/
theorem IsFormedPullback.isRVSet {S : SortedSubstructure M₀} {B : Pairs[k, r]}
    {σ : (Fin k → K) × (Fin r → RV0 O) → RV0 O} (h : IsFormedPullback (L := L) (P := P) S B σ) :
    isRVSet M₀ S (polydiscTuple '' B) := by
  have hQ : MixedPred (O := O) (J := L) (P := P) S (I := Empty ⊕ Fin k) (R := Fin (k + r) ⊕ Fin r)
      (fun v t => (v ∘ Sum.inr, t ∘ Sum.inr) ∈ B ∧
        (∀ j, t (Sum.inl (Fin.castAdd r j)) = rv O (v (Sum.inr j))) ∧
        ∀ j, t (Sum.inl (Fin.natAdd k j)) = t (Sum.inr j)) :=
    (h.definable.comap Sum.inr Sum.inr).and ((MixedPred.iInter fun j => mixedPred_rv_eq _ _).and
      (MixedPred.iInter fun j => MixedPred.eq_rv _ _))
  refine isRVSet_of_mixedPred ((hQ.exists_mixed (Y := Fin k) (Z := Fin r)).congr fun _ u => ?_)
  simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_def]
  constructor
  · rintro ⟨a, t, hB, h1, h2⟩
    refine ⟨(a, t), hB, funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i⟩
    · rw [polydiscTuple_castAdd, h1 j]
    · rw [polydiscTuple_natAdd, h2 j]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, y.2, hy, fun j => polydiscTuple_castAdd y j, fun j => polydiscTuple_natAdd y j⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A form constant on the fibers of `polydiscTuple` agrees with its value at a chosen preimage. -/
theorem descendedForm_eq {k r : ℕ} {B : Pairs[k, r]} {W : Type*}
    {σ : (Fin k → K) × (Fin r → RV0 O) → W}
    (hconst : ∀ y ∈ B, ∀ z ∈ B, Section4.polydiscTuple z = Section4.polydiscTuple y → σ z = σ y)
    (x : Section4.polydiscTuple '' B) {y} (hy : y ∈ B) (he : Section4.polydiscTuple y = x.val) :
    σ (Classical.choose x.property) = σ y := by
  obtain ⟨hz, hzx⟩ := Classical.choose_spec x.property
  exact hconst y hy _ hz (hzx.trans he.symm)

/-- The graph of the descended form is definable in the chosen RV representation. -/
theorem isRVSet_descendedForm {S : SortedSubstructure M₀} {k r : ℕ} {B : Pairs[k, r]}
    {W : Type*} {ρ : RV0 O → W} {σ : (Fin k → K) × (Fin r → RV0 O) → W}
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin r ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ B ∧ ρ (t (Sum.inr 0)) = σ (v, t ∘ Sum.inl)))
    (hconst : ∀ y ∈ B, ∀ z ∈ B, Section4.polydiscTuple z = Section4.polydiscTuple y → σ z = σ y) :
    isRVSet M₀ S {w : Fin (k + r) ⊕ Fin 1 → RV0 O | ∃ x : Section4.polydiscTuple '' B,
      x.val = w ∘ Sum.inl ∧ ρ (w (Sum.inr 0)) = σ (Classical.choose x.property)} := by
  have hreg : MixedPred (O := O) (J := L) (P := P) S (I := Empty ⊕ Fin k)
      (R := (Fin (k + r) ⊕ Fin 1) ⊕ Fin r)
      (fun v t => Section4.polydiscTuple (v ∘ Sum.inr, t ∘ Sum.inr) = t ∘ Sum.inl ∘ Sum.inl) :=
    (mixedPred_regularize_graph.comap (Sum.elim Sum.inr Sum.inr)
      (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))).congr fun v t => by
        change regularize O (v ∘ Sum.inr, t ∘ Sum.inr) =
          (v ∘ Sum.inr, t ∘ Sum.inl ∘ Sum.inl) ↔ _
        exact ⟨congrArg Prod.snd, fun he => Prod.ext rfl he⟩
  refine Section4.isRVSet_of_mixedPred (((hgraph.comap Sum.inr
    (Sum.elim Sum.inr fun _ => Sum.inl (Sum.inr 0))).and hreg).exists_mixed.congr fun _ w => ?_)
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨a, t, ⟨hy, hs⟩, he⟩
    exact ⟨⟨_, (a, t), hy, he⟩, rfl, hs.trans (Section4.descendedForm_eq hconst _ hy he).symm⟩
  · rintro ⟨x, hx, hs⟩
    obtain ⟨hy, he⟩ := Classical.choose_spec x.property
    exact ⟨_, _, ⟨hy, hs⟩, he.trans hx⟩

/-- **The object of `μRV[k]` of a formed `RV`-pullback**: `{(rv(a), t) : (a, t) ∈ B}` with the
label `(s, t) ↦ s` and the volume form `(rv(a), t) ↦ σ(a, t)`. -/
@[expose]
def IsFormedPullback.object {S : SortedSubstructure M₀} {B : Pairs[k, r]}
    {σ : (Fin k → K) × (Fin r → RV0 O) → RV0 O}
    (h : IsFormedPullback (L := L) (P := P) S B σ) : MuRVObject M₀ S k where
  arity := k + r
  carrier := polydiscTuple '' B
  definable := h.isRVSet
  label u j := u.val (Fin.castAdd r j)
  graph := by
    refine isRVSet_of_mixedPred (D := {w : Fin (k + r) ⊕ Fin k → RV0 O |
        ∃ x : polydiscTuple '' B, x.val = w ∘ Sum.inl ∧
          (fun j => x.val (Fin.castAdd r j)) = w ∘ Sum.inr})
      (((mixedPred_of_isRVSet (I := Empty) h.isRVSet Sum.inl).and
        (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inr j)
          (Sum.inl (Fin.castAdd r j)))).congr fun _ w => ?_)
    constructor
    · rintro ⟨hw, hl⟩
      exact ⟨⟨_, hw⟩, rfl, funext fun j => (hl j).symm⟩
    · rintro ⟨x, hx, hl⟩
      refine ⟨hx ▸ x.2, fun j => ?_⟩
      calc w (Sum.inr j) = x.val (Fin.castAdd r j) := (congrFun hl j).symm
        _ = w (Sum.inl (Fin.castAdd r j)) := by rw [hx]; rfl
  nonzero u j := by
    obtain ⟨y, hy, he⟩ := u.2
    change u.val (Fin.castAdd r j) ≠ 0
    rw [← he, polydiscTuple_castAdd]
    exact (rv_eq_zero_iff O).not.mpr (h.nonzero y hy j)
  finiteFibers s := by
    classical
    by_cases hs : ∃ y ∈ B, rv O ∘ y.1 = s
    · obtain ⟨y₀, hy₀, hs⟩ := hs
      refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
      refine ((h.finite y₀.1).image (fun t => polydiscTuple (y₀.1, t))).subset ?_
      rintro _ ⟨⟨_, y, hy, rfl⟩, hu, rfl⟩
      have hl : rv O ∘ y.1 = s := funext fun j => by
        simpa [polydiscTuple_castAdd] using congrFun hu j
      refine ⟨y.2, h.pullback y hy (y₀.1, y.2) (hs.trans hl.symm) rfl, ?_⟩
      exact (polydiscTuple_eq_iff _ _).mpr ⟨hs.trans hl.symm, rfl⟩
    · convert Set.finite_empty
      refine eq_empty_iff_forall_notMem.mpr fun ⟨_, y, hy, he⟩ hu => hs ⟨y, hy, ?_⟩
      subst he
      exact funext fun j => by simpa [polydiscTuple_castAdd] using congrFun hu j
  form u := σ (Classical.choose u.2)
  form_ne_zero u := h.form_ne_zero _ (Classical.choose_spec u.2).1
  form_graph := by
    have h := Section4.isRVSet_descendedForm (ρ := id) h.form_graph (fun y hy z hz he =>
      let hparts := (Section4.polydiscTuple_eq_iff y z).mp he
      h.form_const y hy z hz hparts.1 hparts.2)
    have he : rvGraph (X := CanonicalSort O) (J := Fin 1)
        (fun (x : polydiscTuple '' B) _ => σ (Classical.choose x.property)) =
        {a | ∃ x : polydiscTuple '' B, x.val = a .rv ∘ Sum.inl ∧
          a .rv (Sum.inr 0) = σ (Classical.choose x.property)} := by
      ext a
      exact exists_congr fun _ => and_congr_right fun _ =>
        ⟨fun he => (congrFun he 0).symm,
          fun he => funext fun i => Fin.fin_one_eq_zero i ▸ he.symm⟩
    rw [he]
    exact h

/-- **The lift of the object of a formed `RV`-pullback is its regularization.** -/
theorem IsFormedPullback.fromSorted_lift {S : SortedSubstructure M₀} {B : Pairs[k, r]}
    {σ : (Fin k → K) × (Fin r → RV0 O) → RV0 O} (h : IsFormedPullback (L := L) (P := P) S B σ) :
    fromSorted (MuRVObject.lift h.object).carrier = regularize O '' B := by
  ext ⟨a, u⟩
  refine (MuRVObject.mem_lift_iff h.object (mixedPoint a u)).trans ?_
  constructor
  · rintro ⟨⟨y, hy, hyu⟩, hl⟩
    have hyu' : (polydiscTuple y : Fin (k + r) → RV0 O) = u := hyu
    have hl' : rv O ∘ a = rv O ∘ y.1 := funext fun j => by
      have h1 : u (Fin.castAdd r j) = rv O (a j) := congrFun hl j
      have h2 : polydiscTuple y (Fin.castAdd r j) = rv O (y.1 j) := polydiscTuple_castAdd y j
      rw [hyu'] at h2
      exact h1.symm.trans h2
    refine ⟨(a, y.2), h.pullback y hy (a, y.2) hl' rfl, ?_⟩
    have e : polydiscTuple (a, y.2) = polydiscTuple y :=
      (polydiscTuple_eq_iff _ _).mpr ⟨hl', rfl⟩
    exact Prod.ext rfl (e.trans hyu')
  · rintro ⟨y, hy, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨⟨y, hy, rfl⟩, funext fun j => polydiscTuple_castAdd y j⟩

/-- The volume form of the lift of the object of a formed `RV`-pullback, at the regularization of
a point `y`, is `σ(y)`. -/
theorem IsFormedPullback.lift_form {S : SortedSubstructure M₀} {B : Pairs[k, r]}
    {σ : (Fin k → K) × (Fin r → RV0 O) → RV0 O} (h : IsFormedPullback (L := L) (P := P) S B σ)
    {y : (Fin k → K) × (Fin r → RV0 O)} (hy : y ∈ B)
    (hmem : mixedPoint (regularize O y).1 (regularize O y).2 ∈ (MuRVObject.lift h.object).carrier) :
    (MuRVObject.lift h.object).form ⟨_, hmem⟩ = σ y := by
  exact Section4.descendedForm_eq
    (fun y hy z hz he =>
      let hparts := (Section4.polydiscTuple_eq_iff y z).mp he
      h.form_const y hy z hz hparts.1 hparts.2)
    (ObjectLift.tag h.object.toRVObject ⟨_, hmem⟩) hy
    (ObjectLift.tag_val h.object.toRVObject ⟨_, hmem⟩).symm

end Pullback

/-! ### Definability through the graph of a map -/

/-- A definable property of the image point of a map with a definable graph is a definable
property of the point. -/
theorem mixedPred_comp_graph {S : SortedSubstructure M₀} {k r r' : ℕ}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn univ g))
    {Φ : (Fin k → K) → (Fin r' → RV0 O) → Prop}
    (hΦ : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin r') Φ) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin r)
      (fun v t => Φ (g (v, t)).1 (g (v, t)).2) := by
  refine ((hg.and (hΦ.comap Sum.inr Sum.inr)).exists_mixed (Y := Fin k) (Z := Fin r')).congr
    fun v t => ?_
  constructor
  · rintro ⟨y, z, ⟨-, he⟩, hΦ⟩
    have he' : g (v, t) = (y, z) := he
    rw [he']
    exact hΦ
  · intro h
    exact ⟨(g (v, t)).1, (g (v, t)).2, ⟨trivial, rfl⟩, h⟩

/-! ### Lemma 4.11 and Remark 4.12 -/

/-- The hypotheses of the first paper's preparation theorem (`preparedMap_of_definable`) beyond
the base: a term for `-1`, the field terms of the one-sorted valued field, its saturation
hypothesis `sat`, and its hypothesis `immediate` on unary types over generated bases. -/
structure PreparationInputs (S : SortedSubstructure M₀) : Prop where
  minusOne : ∃ t : L.Term Empty, t.realize (Empty.elim : Empty → K) = -1
  fieldTerms : ∃ F : FieldTerms (convexLanguage L),
    letI := convexStructure O L; InterpretsFieldTerms (K := K) F
  sat : ∀ n (I : Type), Finite I →
    RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (VerticalPairVariables n I))
      (BaseAssignments S.carrier (VerticalPairVariables n I))
  immediate : ∀ n (b : Fin n → K) (x y : K),
    let B := SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S b)
    (∀ c : B.carrier .vf, rv O (x - c.val) = rv O (y - c.val)) →
    SameUnaryType M₀ (B.carrier .vf) x y

theorem PreparationInputs.prepare {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (Idim : VFDimensionInputs S)
    (reg : VFRegularity S) {n : ℕ} {I J : Type} [Finite I] [Finite J]
    (G : PointTests O n I J) (hG : PointTestsDefinable M₀ S G) :
    ∃ Q : PreparedMap M₀ S G, SpecialChain O (Fin n) Set.univ Q.map ∧
      PrepUnimodularOn (L := L) (P := P) S univ Q.map ∧
      ∃ len, DefinableSpecialChainOfLength O hO.out P S n len univ Q.map := by
  obtain ⟨t, ht⟩ := Pin.minusOne
  obtain ⟨F, hF⟩ := Pin.fieldTerms
  exact preparedMap_of_definable_unimodular Idim reg t ht F hF Pin.sat Pin.immediate G hG

/-- **Lemma 4.11** (the first paper's Corollary 5.6). For a definable map `f : A → RV^J`,
there is a special bijection `T` on `A` with a definable graph, a definable chain of some length,
and Jacobian `1` generically (`PrepUnimodularOn`). For each `p ∈ A`, every ambient output
`y` with `preparationLabel y = preparationLabel (T p)` has the form `T q` for some `q ∈ A`.
If `p, q ∈ A` have the same preparation label after applying `T`, then `f p = f q`. -/
theorem lemma_4_11 {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    (Idim : VFDimensionInputs S) (reg : VFRegularity S) {n : ℕ} {I J : Type} [Finite I]
    [Finite J] (A : Set ((Fin n → K) × (I → RV0 O)))
    (f : (Fin n → K) × (I → RV0 O) → J → RV0 O)
    (hG : PointTestsDefinable M₀ S {q | q.1 ∈ A ∧ q.2 = f q.1}) :
    ∃ (τ : Type) (_ : Finite τ) (T : (Fin n → K) × (I → RV0 O) → (Fin n → K) × (τ → RV0 O)),
      SpecialChain O (Fin n) A T ∧
      (∃ len, DefinableSpecialChainOfLength O hO.out P S n len A T) ∧
      PrepUnimodularOn (L := L) (P := P) S univ T ∧
      PointMapDefinable M₀ S T ∧ Function.Injective T ∧
      (∀ p ∈ A, ∀ y, preparationLabel y = preparationLabel (T p) → ∃ q ∈ A, T q = y) ∧
      ∀ p ∈ A, ∀ q ∈ A, preparationLabel (T p) = preparationLabel (T q) → f p = f q := by
  obtain ⟨Q, hchain, huni, len, hsteps⟩ := Pin.prepare Idim reg _ hG
  have hA : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ A} := by
    simpa [testDomain] using testDomain_definable hG
  have hstepsA := (definableSpecialChain_restrict hsteps (subset_univ A) hA).1
  refine ⟨Q.tags, Q.finiteTags, Q.map, hchain.restrict (subset_univ _), ⟨len, hstepsA⟩,
    huni, Q.definable, Q.injective, fun p hp y hy => ?_, fun p hp q _ hl => ?_⟩
  · obtain ⟨q, rfl⟩ := (Q.whole (Q.map p) y hy.symm).mp ⟨p, rfl⟩
    exact ⟨q, ((Q.tests p q hy.symm (f p)).mp ⟨hp, rfl⟩).1, rfl⟩
  · exact ((Q.tests p q hl (f p)).mp ⟨hp, rfl⟩).2

/-- **Remark 4.12.** For a definable set `A`, the theorem gives a special bijection `T` on its
`RV`-hull with a definable chain of some length and Jacobian `1` generically
(`PrepUnimodularOn`). For each `p ∈ A`, every ambient output `y` with
`preparationLabel y = preparationLabel (T p)` has the form `T q` for some `q ∈ A`. -/
theorem remark_4_12 {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    (Idim : VFDimensionInputs S) (reg : VFRegularity S) {n : ℕ} {I : Type} [Finite I]
    (A : Set ((Fin n → K) × (I → RV0 O)))
    (hG : PointTestsDefinable M₀ S {q : _ × (Empty → RV0 O) | q.1 ∈ A}) :
    ∃ (τ : Type) (_ : Finite τ) (T : (Fin n → K) × (I → RV0 O) → (Fin n → K) × (τ → RV0 O)),
      SpecialChain O (Fin n) (preparationHull O A) T ∧
      (∃ len, DefinableSpecialChainOfLength O hO.out P S n len (preparationHull O A) T) ∧
      PrepUnimodularOn (L := L) (P := P) S univ T ∧
      ∀ p ∈ A, ∀ y, preparationLabel y = preparationLabel (T p) → ∃ q ∈ A, T q = y := by
  obtain ⟨Q, hQ, hQu, len, hsteps⟩ := Pin.prepare Idim reg _ hG
  have hA : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ A} := by
    simpa [testDomain] using testDomain_definable hG
  have hstepsHull := (definableSpecialChain_restrict hsteps (subset_univ _)
    (preparationHull_definable hA)).1
  refine ⟨Q.tags, Q.finiteTags, Q.map, hQ.restrict (subset_univ _), ⟨len, hstepsHull⟩,
    hQu, fun p hp y hy => ?_⟩
  obtain ⟨q, rfl⟩ := (Q.whole (Q.map p) y hy.symm).mp ⟨p, rfl⟩
  exact ⟨q, (Q.tests p q hy.symm Empty.elim).mp hp, rfl⟩

/-! ### Lemma 4.18 -/

omit [IsStrictOrderedRing K] hO in
/-- The points of `VF^k × RV^m` with a zero field coordinate form a set of `VF`-dimension less
than `k`. -/
theorem vfDimLT_zero_locus [IsStrictOrderedRing K] {k m : ℕ} :
    VFDimLT {x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin m)) |
      ∃ j, x .vf j = 0} k := by
  have : OrderTopology K := ⟨rfl⟩
  refine vfDimLT_of_interior_fiber fun y => ?_
  have e : sortedFiber (mixedTuple '' {x : SortedAssignment (CanonicalSort O)
      (MixedVariables k (Fin m)) | ∃ j, x .vf j = 0}) y = {a : Fin k → K | ∃ j, a j = 0} := by
    ext a
    change (a, y) ∈ mixedTuple '' _ ↔ _
    rw [mem_mixedTuple_image_iff]
    rfl
  rw [e]
  simpa using GeneralizedEuler.Section3.empty_interior_with_zero_coordinates (R := K) (n := k)
    (dense_compl_singleton (0 : K)) (A := ∅) interior_empty

/-- A prepared piece has a small complement to its nonzero-coordinate cut. The image of the
cut is a pullback with finite tag fibers. The chosen form descends along its polydiscs, and
regularization gives a unimodular map from the cut to the lift. -/
theorem PreparedMap.formedPullback {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (I : MuVFInputs S)
    {k r : ℕ} {J : Type} {G : PointTests O k (Fin r) J} (Q : PreparedMap M₀ S G)
    (huni : PrepUnimodularOn (L := L) (P := P) S univ Q.map) {m : ℕ} (e : Q.tags ≃ Fin m)
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (hD : SortedDefinableOver M₀ S.carrier D)
    (hfinite : ∀ a, {t | (a, t) ∈ Section4.fromSorted D}.Finite)
    {W : Type*} (ρ : RV0 O → W) (ω : (Fin k → K) × (Fin r → RV0 O) → W)
    (hω : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin r ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ Section4.fromSorted D ∧
        ρ (t (Sum.inr 0)) = ω (v, t ∘ Sum.inl)))
    (hstable : ∀ p ∈ Section4.fromSorted D, ∀ q,
      preparationLabel (Q.map q) = preparationLabel (Q.map p) →
      q ∈ Section4.fromSorted D ∧ ω q = ω p) :
    let T := Section4.finConj (Equiv.refl (Fin r)) e Q.map
    let D' := {x ∈ D | ∀ j, (T (x .vf, x .rv)).1 j ≠ 0}
    let B := T '' Section4.fromSorted D'
    let σ := ω ∘ Function.invFunOn T univ
    SortedDefinableOver M₀ S.carrier D' ∧
      VFDimLT (D \ D') k ∧
      IsFormedPullback (L := L) (P := P) S B (fun _ => 1) ∧
      MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin m ⊕ Fin 1)
        (fun v t => (v, t ∘ Sum.inl) ∈ B ∧ ρ (t (Sum.inr 0)) = σ (v, t ∘ Sum.inl)) ∧
      (∀ y ∈ B, ∀ z ∈ B, Section4.polydiscTuple z = Section4.polydiscTuple y → σ z = σ y) ∧
      (∀ p, σ (T p) = ω p) ∧
      IsUnimodularOn (L := L) (P := P) S (Section4.fromSorted D') (regularize O ∘ T) := by
  dsimp only
  let T := Section4.finConj (Equiv.refl (Fin r)) e Q.map
  let D' := {x ∈ D | ∀ j, (T (x .vf, x .rv)).1 j ≠ 0}
  let B := T '' Section4.fromSorted D'
  let σ := ω ∘ Function.invFunOn T univ
  have hTu : IsUnimodularOn (L := L) (P := P) S univ T := by
    have h := huni _ _ (Equiv.refl (Fin r)) e
    rwa [Section4.recode_image_univ] at h
  have hTg : MixedPred (O := O) (J := L) (P := P) S (GraphOn univ T) :=
    Section4.mixedPred_graph_finConj _ e Q.definable
  have hD' : SortedDefinableOver M₀ S.carrier D' :=
    hD.inter (Section4.mixedPred_comp_graph hTg (Φ := fun v _ => ∀ j, v j ≠ 0)
      (MixedPred.iInter fun j => (MixedPred.eq_zero hF j).not)).to_set
  have hsmall : VFDimLT (D \ D') k := by
    let Fe := Section4.EssentialBijection.ofInjOn (A := univ) (B := T '' univ)
      (D := Section4.toSorted univ) (D' := Section4.toSorted (T '' univ))
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) mixedPred_true.to_set
      (mixedPred_image hTg).to_set hTu.injOn rfl hTg
    have hN : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin m)
        (fun v _ => ∃ j, v j = 0) :=
      (MixedPred.iInter fun j => (MixedPred.eq_zero hF j).not).not.congr fun _ _ => by
        simp only [not_forall, not_not]
    refine (Fe.vfDimLT_preimage I.toVFDimensionInputs hN.to_set Section4.vfDimLT_zero_locus).2.mono
      fun x ⟨hx, hxD⟩ => ⟨trivial, ?_⟩
    exact not_forall_not.mp fun h => hxD ⟨hx, h⟩
  have hcut (p : (Fin k → K) × (Fin r → RV0 O)) :
      p ∈ Section4.fromSorted D' ↔ p ∈ Section4.fromSorted D ∧ ∀ j, (T p).1 j ≠ 0 := Iff.rfl
  have hgD' : MixedPred (O := O) (J := L) (P := P) S (GraphOn (Section4.fromSorted D') T) :=
    (((MixedPred.of_set hD').comap Sum.inl Sum.inl).and hTg).congr fun _ _ =>
      ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, trivial, h2⟩⟩
  have hlabel (p) (y : (Fin k → K) × (Fin m → RV0 O))
      (h1 : rv O ∘ y.1 = rv O ∘ (T p).1) (h2 : y.2 = (T p).2) :
      preparationLabel (y.1, y.2 ∘ e) = preparationLabel (Q.map p) := by
    refine Prod.ext h1 (funext fun j => ?_)
    show y.2 (e j) = (Q.map p).2 j
    simpa [T, Section4.finConj, Section4.recode] using congrFun h2 (e j)
  have hBdef := mixedPred_image hgD'
  have hB : IsFormedPullback (L := L) (P := P) S B (fun _ => 1) := by
    refine ⟨hBdef, ?_, ?_, ?_, (hBdef.comap id Sum.inl).and
      (mixedPred_rv_eq_param (Sum.inr 0) 1 one_mem_base), fun _ _ => rv_one_ne_zero,
      fun _ _ _ _ _ _ => rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ y h1 h2
      obtain ⟨hpD, hpnz⟩ := (hcut p).mp hp
      have hl := hlabel p y h1 h2
      obtain ⟨q, hq⟩ := (Q.whole _ _ hl.symm).mp ⟨p, rfl⟩
      have he : T q = y := by
        change ((Q.map q).1, (Q.map q).2 ∘ e.symm) = y
        rw [hq]
        exact Prod.ext rfl (funext fun j => by simp)
      have hqD := (hstable p hpD q ((congrArg preparationLabel hq).trans hl)).1
      refine ⟨q, (hcut q).mpr ⟨hqD, fun j hj => hpnz j ((rv_eq_zero_iff O).mp ?_)⟩, he⟩
      rw [he] at hj
      exact (congrFun h1 j).symm.trans ((rv_eq_zero_iff O).mpr hj)
    · rintro _ ⟨p, hp, rfl⟩ j
      exact ((hcut p).mp hp).2 j
    · intro a
      refine (((Q.finiteFieldPreimages a).biUnion fun x _ =>
        (Set.finite_singleton x).prod (hfinite x)).image fun p => (T p).2).subset ?_
      rintro t ⟨p, hp, he⟩
      exact ⟨p, mem_biUnion (x := p.1) ⟨p.2, congrArg Prod.fst he⟩
        ⟨rfl, ((hcut p).mp hp).1⟩, congrArg Prod.snd he⟩
  have hσ (p) : σ (T p) = ω p :=
    congrArg ω (hTu.injOn.leftInvOn_invFunOn (mem_univ p))
  have hσg : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin m ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ B ∧ ρ (t (Sum.inr 0)) = σ (v, t ∘ Sum.inl)) := by
    refine (((hgD'.comap Sum.swap (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))).and
      (hω.comap Sum.inr (Sum.elim Sum.inr fun _ => Sum.inl (Sum.inr 0)))).exists_mixed
        (Y := Fin k) (Z := Fin r)).congr fun v t => ?_
    constructor
    · rintro ⟨a, s, ⟨hp, he⟩, -, hs⟩
      have he' : T (a, s) = (v, t ∘ Sum.inl) := he
      exact ⟨⟨(a, s), hp, he'⟩, by rw [← he', hσ]; exact hs⟩
    · rintro ⟨⟨p, hp, he⟩, hs⟩
      exact ⟨p.1, p.2, ⟨hp, he⟩, ((hcut p).mp hp).1,
        hs.trans ((congrArg σ he).symm.trans (hσ p))⟩
  have hconst : ∀ y ∈ B, ∀ z ∈ B, Section4.polydiscTuple z = Section4.polydiscTuple y →
      σ z = σ y := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, -, rfl⟩ he
    obtain ⟨h1, h2⟩ := (Section4.polydiscTuple_eq_iff _ _).mp he
    rw [hσ, hσ]
    exact (hstable p ((hcut p).mp hp).1 q
      ((hlabel q (T q) rfl rfl).symm.trans (hlabel p (T q) h1 h2))).2
  refine ⟨hD', hsmall, hB, hσg, hconst, hσ, ?_⟩
  exact (hTu.mono I.toVFDimensionInputs I.reg (MixedPred.of_set hD') (subset_univ _)).comp
    I.toVFDimensionInputs I.reg
    (Section4.isUnimodularOn_of_fst I.toVFDimensionInputs I.reg regularize_injective.injOn
      ((hBdef.comap Sum.inl Sum.inl).and mixedPred_regularize_graph) fun _ _ => rfl)

/-- **Lemma 4.18** (without the proper part): for an object `(A, ω)` of `μVF[k]` and definable
subsets `A_i ⊆ A`, there is one special bijection `T` with Jacobian `1` that induces morphisms
of `μVF[k]` from every `(A_i, ω)` onto the lift `μL(U_i, π_i)` of an object of `μRV[k]`: the
`VF`-part of each morphism is that of `T`. (The `A_i` need not cover `A`, and `A` need not be an
`RV`-pullback.) -/
theorem MuVFObject.exists_lift_pieces {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier) :
    ∃ (τ : Type) (_ : Finite τ)
      (T : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (τ → RV0 O)),
      SpecialChain O (Fin k) univ T ∧
      (∃ len, DefinableSpecialChainOfLength O hO.out P S k len univ T) ∧
      PrepUnimodularOn (L := L) (P := P) S univ T ∧
      ∀ i, ∃ (U : MuRVObject M₀ S k)
        (Φ : (MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom (MuRVObject.lift U))
        (g : (Fin k → RV0 O) × (τ → RV0 O) → (Fin U.arity → RV0 O)),
        ∀ x (hx : x ∈ Φ.toEssential.domain),
          (Φ.toEssential.equiv ⟨x, hx⟩).val .vf = (T (x .vf, x .rv)).1 ∧
          (Φ.toEssential.equiv ⟨x, hx⟩).val .rv = g (preparationLabel (T (x .vf, x .rv))) := by
  classical
  let C := 𝒜.carrier
  let ω' : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → RV0 O := fun p =>
    if h : mixedPoint p.1 p.2 ∈ C then 𝒜.form ⟨_, h⟩ else 0
  have hω'v : ∀ v t (h : mixedPoint v t ∈ C), ω' (v, t) = 𝒜.form ⟨mixedPoint v t, h⟩ :=
    fun _ _ h => dite_eq_left h
  have hω'x : ∀ x (hx : x ∈ C), ω' (x .vf, x .rv) = 𝒜.form ⟨x, hx⟩ := fun x hx => by
    have h : mixedPoint (x .vf) (x .rv) ∈ C := by rwa [mixedPoint_eta]
    rw [hω'v _ _ h]
    exact congrArg 𝒜.form (Subtype.ext (mixedPoint_eta x))
  -- the tests: membership in `A`, the volume form and membership in each `A_i`
  let G : PointTests O k (Fin 𝒜.rvArity) (Fin 1 ⊕ ι) := {q | mixedPoint q.1.1 q.1.2 ∈ C ∧
    q.2 (Sum.inl 0) = ω' q.1 ∧
      ∀ i, (q.2 (Sum.inr i) = q.2 (Sum.inl 0) ↔ mixedPoint q.1.1 q.1.2 ∈ D i)}
  have hωp : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin 𝒜.rvArity ⊕ Fin 1)
      (fun v t => mixedPoint v (t ∘ Sum.inl) ∈ C ∧ t (Sum.inr 0) = ω' (v, t ∘ Sum.inl)) :=
    (mixedPred_of_definableRelation_rv 𝒜.form_graph).congr fun v t =>
      ⟨fun ⟨h, he⟩ => ⟨h, by rw [hω'v _ _ h]; exact he⟩,
        fun ⟨h, he⟩ => ⟨h, by rw [hω'v _ _ h] at he; exact he⟩⟩
  have hG : PointTestsDefinable M₀ S G := by
    have h1 := hωp.comap id (Sum.elim Sum.inl fun _ => Sum.inr (Sum.inl 0) :
      Fin 𝒜.rvArity ⊕ Fin 1 → Fin 𝒜.rvArity ⊕ (Fin 1 ⊕ ι))
    have h2 : ∀ i, MixedPred (O := O) (J := L) (P := P) S (I := Fin k)
        (R := Fin 𝒜.rvArity ⊕ (Fin 1 ⊕ ι)) (fun v t =>
          (t (Sum.inr (Sum.inr i)) = t (Sum.inr (Sum.inl 0)) ↔
            mixedPoint v (t ∘ Sum.inl) ∈ D i)) := fun i =>
      let hDi := (MixedPred.of_set (hD i)).comap id Sum.inl
      (((MixedPred.eq_rv _ _).imp hDi).and (hDi.imp (MixedPred.eq_rv _ _))).congr
        fun _ _ => iff_iff_implies_and_implies.symm
    exact definableRelation_rv_of_mixedPred
      (Q := fun v t s => mixedPoint v t ∈ C ∧ s (Sum.inl 0) = ω' (v, t) ∧
        ∀ i, (s (Sum.inr i) = s (Sum.inl 0) ↔ mixedPoint v t ∈ D i))
      ((h1.and (MixedPred.iInter h2)).congr fun v t =>
        ⟨fun ⟨⟨hc, he⟩, hi⟩ => ⟨hc, he, hi⟩, fun ⟨hc, he, hi⟩ => ⟨⟨hc, he⟩, hi⟩⟩)
  obtain ⟨Q, hchain, huni, hsteps⟩ := Pin.prepare Idim.toVFDimensionInputs Idim.reg G hG
  have := Q.finiteTags
  refine ⟨Q.tags, Q.finiteTags, Q.map, hchain, hsteps, huni, fun i => ?_⟩
  -- points with the same label as a point of `A` lie in the same pieces and have the same form
  have key : ∀ p q, mixedPoint p.1 p.2 ∈ C →
      preparationLabel (Q.map q) = preparationLabel (Q.map p) →
      mixedPoint q.1 q.2 ∈ C ∧ ω' q = ω' p ∧
        ∀ i, (mixedPoint q.1 q.2 ∈ D i ↔ mixedPoint p.1 p.2 ∈ D i) := by
    intro p q hp hl
    have hω0 : ω' p ≠ 0 := by
      rw [hω'v _ _ hp]
      exact 𝒜.form_ne_zero _
    let s : Fin 1 ⊕ ι → RV0 O := Sum.elim (fun _ => ω' p)
      (fun i => if mixedPoint p.1 p.2 ∈ D i then ω' p else 0)
    have hps : (p, s) ∈ G := ⟨hp, rfl, fun i => by
      by_cases h : mixedPoint p.1 p.2 ∈ D i <;> simp [s, h, Ne.symm hω0]⟩
    obtain ⟨hq, hqω, hqD⟩ := (Q.tests p q hl.symm s).mp hps
    refine ⟨hq, hqω.symm, fun i => (hqD i).symm.trans ?_⟩
    by_cases h : mixedPoint p.1 p.2 ∈ D i <;> simp [s, h, Ne.symm hω0]
  have hωi : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin 𝒜.rvArity ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ Section4.fromSorted (D i) ∧
        id (t (Sum.inr 0)) = ω' (v, t ∘ Sum.inl)) :=
    (((MixedPred.of_set (hD i)).comap id Sum.inl).and hωp).congr fun _ _ =>
      ⟨fun ⟨h, _, he⟩ => ⟨h, he⟩, fun ⟨h, he⟩ => ⟨h, hDA i h, he⟩⟩
  have hfinite a : {t | (a, t) ∈ Section4.fromSorted (D i)}.Finite :=
    (𝒜.finiteFibers a).subset fun _ h => ⟨_, hDA i h, rfl⟩
  have hstable p (hp : p ∈ Section4.fromSorted (D i)) q
      (hl : preparationLabel (Q.map q) = preparationLabel (Q.map p)) :
      q ∈ Section4.fromSorted (D i) ∧ ω' q = ω' p :=
    let h := key p q (hDA i hp) hl
    ⟨(h.2.2 i).mpr hp, h.2.1⟩
  let eT := Finite.equivFin Q.tags
  let T' := Section4.finConj (Equiv.refl (Fin 𝒜.rvArity)) eT Q.map
  let D' := {x ∈ D i | ∀ j, (T' (x .vf, x .rv)).1 j ≠ 0}
  let B := T' '' Section4.fromSorted D'
  let σ := ω' ∘ Function.invFunOn T' univ
  obtain ⟨hD'def, hsmall, hB₁, hgraph, hconst, hσT', hΨ⟩ :=
    Section4.PreparedMap.formedPullback hF Idim Q huni eT (hD i) hfinite id ω' hωi hstable
  have hσT (p) : σ (T' p) = ω' p := hσT' p
  have hD'i : D' ⊆ D i := fun _ hx => hx.1
  have hB : IsFormedPullback (L := L) (P := P) S B σ := by
    refine ⟨hB₁.definable, hB₁.pullback, hB₁.nonzero, hB₁.finite, hgraph, ?_, ?_⟩
    · rintro _ ⟨⟨pv, pt⟩, hp, rfl⟩
      rw [hσT, hω'v pv pt (hDA i hp.1)]
      exact 𝒜.form_ne_zero _
    · exact fun y hy z hz h1 h2 =>
        hconst y hy z hz ((Section4.polydiscTuple_eq_iff y z).mpr ⟨h1, h2⟩)
  let 𝒜i := Section4.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)
  let 𝒜' := Section4.MuVFObject.restrict 𝒜i D' hD'def hD'i
  have himg : (regularize O ∘ T') '' fromSorted 𝒜'.carrier =
      fromSorted (MuRVObject.lift hB.object).carrier := by
    rw [hB.fromSorted_lift, image_comp]
    rfl
  refine ⟨hB.object, MuVFObject.Hom.comp Idim
    (MuVFObject.restrictHom Idim.reg 𝒜i D' hD'def hD'i hsmall)
    (hΨ.toHom himg fun x hx y hy hxy => ?_),
    fun label => Fin.append label.1 (label.2 ∘ eT.symm), fun x hx => ⟨rfl, rfl⟩⟩
  subst hxy
  have hx' : (x .vf, x .rv) ∈ fromSorted D' := by
    show mixedPoint (x .vf) (x .rv) ∈ D'
    rw [mixedPoint_eta]
    exact hx
  have h1 := hB.lift_form (y := T' (x .vf, x .rv)) ⟨_, hx', rfl⟩ hy
  rw [hσT, hω'x x (hDA i (hD'i hx))] at h1
  exact h1.symm

end IntegrationTCVF.Section4

