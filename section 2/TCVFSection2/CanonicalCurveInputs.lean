module

public import TCVFSection2.ClosedBoundedImage
public import TCVFSection2.CurveLimits
public import TCVFSection2.Unfoldings
public import Section5.CanonicalHollyMonotonicity
public import Section5.CanonicalVFRank
public import Section5.ElementaryFieldChoice
public import Section5.SaturatedFixedBase

/-!
# The curve inputs in a canonical model

This module derives `CurveInputs` (the inputs of Lemmas 2.35–2.37) for the field sort of a
canonical model of the first paper, from the hypotheses under which the first paper proves its
main theorems, the saturation of the model, and a small `VF`-generated base with a nontrivial
value: definable choice from the first paper's `definable_field_choice_of_elementary` with the
elementarity of generated bases (`canonical_elementary_field_bases`, Corollary 2.17 there), and
limits of bounded definable curves from its monotonicity theorem
(`holly_monotonicity_of_uniform_finiteness`, Corollary 3.4 there) and the o-minimality of `T`
(`IsOMinimalFieldTheory`).

The first part gives two bridges between definability in the one-sorted valued field (with field
parameters) and the two-sorted definability over a base of the first paper.
-/

public section

noncomputable section

set_option linter.style.haveILetI false

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5

section Bridges

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language.{u, u}}
  [L.Structure K] {E : Type u} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- The variables of a pair of field tuples, as one field tuple. -/
@[expose]
def pairVars (a b : ℕ) :
    ∀ s, MixedVariables (a + b) Empty s → SumVariables (MixedVariables a Empty)
      (MixedVariables b Empty) s
  | .vf => fun i => finSumFinEquiv.symm i
  | .rv => fun i => i.elim

/-- The variables of one field tuple, as a pair of field tuples. -/
@[expose]
def unpairVars (a b : ℕ) :
    ∀ s, SumVariables (MixedVariables a Empty) (MixedVariables b Empty) s →
      MixedVariables (a + b) Empty s
  | .vf => fun i => finSumFinEquiv i
  | .rv => fun i => i.elim (fun e => e.elim) (fun e => e.elim)

/-- A relation between field tuples given by a one-sorted definable set over field parameters
in the base is a definable relation over the base. -/
theorem definableRelation_of_convexDefinable (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1) {Q : Set K} {a b : ℕ}
    {D : Set (Fin a ⊕ Fin b → K)}
    (hD : letI := convexStructure O L; Q.Definable (convexLanguage L) D)
    (B : ∀ s, Set (Z s)) (hQ : Q ⊆ B .vf) :
    DefinableRelation N B
      (fun (x : fieldAssignment a Z) (y : fieldAssignment b Z) => Sum.elim (x .vf) (y .vf) ∈ D) := by
  letI := convexStructure O L
  have hD' : Q.Definable (convexLanguage L) {w : Fin (a + b) → K | w ∘ finSumFinEquiv ∈ D} :=
    hD.preimage_comp finSumFinEquiv
  have h := (sortedDefinable_of_convexDefinable (hO := hO) (power := power) minusOne hm hD' B
    hQ).pullback_relabel (pairVars a b)
  unfold DefinableRelation
  convert h using 1
  ext x
  change Sum.elim (x .vf ∘ Sum.inl) (x .vf ∘ Sum.inr) ∈ D ↔
    (x .vf ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∈ D
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Sum.elim_comp_inl_inr]

/-- A definable relation between field tuples over any base is definable in the one-sorted
valued field with parameters. -/
theorem convexDefinable_of_definableRelation {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L; RealizesQuotientInterpretation I (A := K) N)
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    {B : ∀ s, Set (Z s)} {a b : ℕ} {Rel : fieldAssignment a Z → fieldAssignment b Z → Prop}
    (h : DefinableRelation N B Rel) :
    letI := convexStructure O L
    (univ : Set K).Definable (convexLanguage L)
      {w : Fin a ⊕ Fin b → K |
        Rel (fieldTupleAssignment (w ∘ Sum.inl)) (fieldTupleAssignment (w ∘ Sum.inr))} := by
  letI := convexStructure O L
  unfold DefinableRelation at h
  have h1 : (univ : Set K).Definable (convexLanguage L)
      {w : Fin (a + b) → K | fieldTupleAssignment (X := Z) w ∈
        {x | (fun s => x s ∘ unpairVars a b s) ∈
          {c : SortedAssignment Z (SumVariables (MixedVariables a Empty) (MixedVariables b Empty)) |
            Rel (fun s => c s ∘ Sum.inl) (fun s => c s ∘ Sum.inr)}}} :=
    convexDefinable_of_sortedDefinable R repVF (h.pullback_relabel (unpairVars a b))
  have h2 := Set.Definable.preimage_comp (L := convexLanguage L) (A := (univ : Set K))
    (finSumFinEquiv.symm : Fin (a + b) → Fin a ⊕ Fin b) h1
  convert h2 using 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage]
  apply Eq.to_iff
  congr 1
  · funext s i
    cases s with
    | vf => simp [unpairVars, fieldTupleAssignment, Function.comp_def]
    | rv => exact i.elim
  · funext s i
    cases s with
    | vf => simp [unpairVars, fieldTupleAssignment, Function.comp_def]
    | rv => exact i.elim

end Bridges

section Order

variable {K : Type*} [Field K] [LinearOrder K] {L : Language} [L.Structure K]

/-- The order relation `≤` is definable with parameters in the language of `T` (`Def`).
The proof uses a parameter-free formula. -/
theorem def_le_of_terms (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F) :
    Def L {x : Fin 2 → K | x 0 ≤ x 1} := by
  refine Definable.mono (Set.empty_definable_iff.mpr
    ⟨Relations.formula₂ F.le (Term.var 0) (Term.var 1), ?_⟩) (empty_subset _)
  ext x
  simp only [mem_ofPred_eq, Formula.realize_rel₂, Term.realize_var]
  rw [hF.le]
  rfl

theorem def_lt_of_terms (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F) :
    Def L {x : Fin 2 → K | x 0 < x 1} := by
  have h := ((def_le_of_terms F hF).preimage_comp (![1, 0] : Fin 2 → Fin 2)).compl
  convert h using 1
  ext x
  simp [not_le]

/-- The graph of subtraction is definable with parameters in the language of `T` (`Def`).
The proof uses a parameter-free term. -/
theorem def_sub_of_terms (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F) :
    Def L {x : Fin 3 → K | x 2 = x 0 - x 1} := by
  have h := ((F.sub.definableFun_realize (L := L) (M := K)).mono (empty_subset univ)).preimage_comp
    (fun o : Option (Fin 2) => o.elim (2 : Fin 3) Fin.castSucc)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, Function.tupleGraph]
  rw [hF.sub]
  simp only [Function.comp_apply, Option.elim]
  constructor
  · intro hx
    rw [hx]
    rfl
  · intro hx
    rw [← hx]
    rfl

omit [LinearOrder K] in
/-- Definability in the language of `T` passes to the valued-field language. -/
theorem Def.toConvex {O : ValuationSubring K} {α : Type*} {s : Set (α → K)} (h : Def L s) :
    letI := convexStructure O L
    Def (convexLanguage L) s := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  exact h.map_expansion LHom.sumInl

end Order

section Choice

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language.{u, u}}
  [L.Structure K] {E : Type u} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- The input tuple of a curve family: the parameters, then the curve variable. -/
private def inputTuple {n : ℕ} (q : Fin n → K) (x : K) : Fin (n + 1) → K := Fin.snoc q x

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem snoc_comp_sigma {n m : ℕ} (v : Unit ⊕ Fin m → K) (c : Fin n → K) :
    Sum.elim v c ∘ (Sum.elim (Fin.lastCases (Sum.inl (Sum.inl ())) (fun i => Sum.inr i))
      (fun j => Sum.inl (Sum.inr j)) : Fin (n + 1) ⊕ Fin m → (Unit ⊕ Fin m) ⊕ Fin n) =
      Sum.elim (Fin.snoc c (v (Sum.inl ()))) (v ∘ Sum.inr) := by
  funext i
  rcases i with i | j
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · simp
  · rfl

/-- Definable choice along a field parameter in a canonical model (the "by compactness" steps
of the proofs of Lemmas 2.35 and 2.36): a family of nonempty sets indexed by a definable set of
field elements, definable with field parameters, has a choice function whose graph is definable
with field parameters. The parameters become extra input variables of the first paper's
`definable_field_choice_of_elementary` over a fixed base `S`. -/
theorem curve_choice (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L; RealizesQuotientInterpretation I (A := K) N)
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    (S : SortedSubstructure N)
    (satS : ∀ n, RealizesFinitelySatisfiableTypes N (WithBase S.carrier (MixedVariables n Empty))
      (BaseAssignments S.carrier (MixedVariables n Empty)))
    (elem : ∀ n (x : fieldAssignment n Z),
      let B := (canonicalStructure (L := L) O hO power).termGenerated (namedFieldAssignment S x)
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
        φ.realize B.structureOn v ↔ φ.realize N (fun s i => (v s i).val))
    (Iset : Set K) {m : ℕ} (X : Set (Unit ⊕ Fin m → K))
    (hI : letI := convexStructure O L; Def (convexLanguage L) {v : Unit → K | v () ∈ Iset})
    (hX : letI := convexStructure O L; Def (convexLanguage L) X)
    (hne : ∀ x ∈ Iset, ∃ a : Fin m → K, Sum.elim (fun _ => x) a ∈ X) :
    ∃ g : K → Fin m → K, (letI := convexStructure O L; Def (convexLanguage L) (curveGraph Iset g)) ∧
      ∀ x ∈ Iset, Sum.elim (fun _ => x) (g x) ∈ X := by
  letI := convexStructure O L
  classical
  -- finitely many parameters
  obtain ⟨Q₁, -, hI₁⟩ := Set.definable_iff_finitely_definable.mp hI
  obtain ⟨Q₂, -, hX₂⟩ := Set.definable_iff_finitely_definable.mp hX
  let Q : Finset K := Q₁ ∪ Q₂
  have hIQ : (Q : Set K).Definable (convexLanguage L) {v : Unit → K | v () ∈ Iset} :=
    hI₁.mono (by simp [Q])
  have hXQ : (Q : Set K).Definable (convexLanguage L) X := hX₂.mono (by simp [Q])
  obtain ⟨φI, hφI⟩ := Set.definable_iff_exists_formula_sum.mp hIQ
  obtain ⟨φX, hφX⟩ := Set.definable_iff_exists_formula_sum.mp hXQ
  let P := ((Q : Set K) : Type u)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  let par : Fin n → K := fun i => (e.symm i).val
  -- the parameters as input variables
  let ρI : P ⊕ Unit → Fin (n + 1) := Sum.elim (fun p => Fin.castSucc (e p)) (fun _ => Fin.last n)
  let ρX : P ⊕ (Unit ⊕ Fin m) → Fin (n + 1) ⊕ Fin m :=
    Sum.elim (fun p => Sum.inl (Fin.castSucc (e p))) (Sum.elim (fun _ => Sum.inl (Fin.last n)) Sum.inr)
  let I₂ : Set (Fin (n + 1) → K) := {u | φI.Realize (u ∘ ρI)}
  let X₂ : Set (Fin (n + 1) ⊕ Fin m → K) := {w | φX.Realize (w ∘ ρX)}
  have hI₂ : (∅ : Set K).Definable (convexLanguage L) I₂ :=
    (Set.empty_definable_iff.mpr ⟨φI, rfl⟩).preimage_comp ρI
  have hX₂' : (∅ : Set K).Definable (convexLanguage L) X₂ :=
    (Set.empty_definable_iff.mpr ⟨φX, rfl⟩).preimage_comp ρX
  have hρI (x : K) : inputTuple par x ∘ ρI = Sum.elim (Subtype.val : P → K) (fun _ => x) := by
    funext i
    rcases i with p | -
    · simp [ρI, inputTuple, par]
    · simp [ρI, inputTuple]
  have hρX (x : K) (y : Fin m → K) :
      Sum.elim (inputTuple par x) y ∘ ρX =
        Sum.elim (Subtype.val : P → K) (Sum.elim (fun _ : Unit => x) y) := by
    funext i
    rcases i with p | (- | j)
    · simp [ρX, inputTuple, par]
    · simp [ρX, inputTuple]
    · rfl
  have memI (x : K) : x ∈ Iset ↔ inputTuple par x ∈ I₂ := by
    have h := Set.ext_iff.mp hφI (fun _ => x)
    simp only [mem_ofPred_eq] at h
    change x ∈ Iset ↔ φI.Realize (inputTuple par x ∘ ρI)
    rw [hρI]
    exact h
  have memX (x : K) (y : Fin m → K) :
      Sum.elim (fun _ : Unit => x) y ∈ X ↔ Sum.elim (inputTuple par x) y ∈ X₂ := by
    have h := Set.ext_iff.mp hφX (Sum.elim (fun _ : Unit => x) y)
    simp only [mem_ofPred_eq] at h
    change _ ↔ φX.Realize (Sum.elim (inputTuple par x) y ∘ ρX)
    rw [hρX]
    exact h
  -- the domain and the relation in the sorted language
  let A₁ : Set (Fin (n + 1) → K) := {u | u ∈ I₂ ∧ ∃ y : Fin m → K, Sum.elim u y ∈ X₂}
  have hA₁ : (∅ : Set K).Definable (convexLanguage L) A₁ := hI₂.inter hX₂'.exists_of_finite
  let A : Set (fieldAssignment (n + 1) Z) := {x | x .vf ∈ A₁}
  have hA : SortedDefinableOver N S.carrier A :=
    sortedDefinable_of_convexDefinable (hO := hO) (power := power) minusOne hm hA₁ S.carrier
      (empty_subset _)
  have hRel := definableRelation_of_convexDefinable (hO := hO) (power := power) minusOne hm
    (D := X₂) hX₂' S.carrier (empty_subset _)
  obtain ⟨f, hfR, hfdef⟩ := definable_field_choice_of_elementary (satS (n + 1)) A hA hRel
    (fun x _ => elem (n + 1) x) (by
      rintro x ⟨-, y, hy⟩
      exact ⟨fieldTupleAssignment y, hy⟩)
  let g : K → Fin m → K := fun x =>
    if h : fieldTupleAssignment (X := Z) (inputTuple par x) ∈ A then (f ⟨_, h⟩) .vf else 0
  have hdom (x : K) (hx : x ∈ Iset) : fieldTupleAssignment (X := Z) (inputTuple par x) ∈ A := by
    obtain ⟨y, hy⟩ := hne x hx
    exact ⟨(memI x).mp hx, y, (memX x y).mp hy⟩
  have hg (x : K) (hx : x ∈ Iset) : g x = (f ⟨_, hdom x hx⟩) .vf := dite_eq_left (hdom x hx)
  refine ⟨g, ?_, fun x hx => (memX x (g x)).mpr ?_⟩
  · -- the graph of the chosen curve
    have hG := convexDefinable_of_definableRelation (hO := hO) (power := power) R repVF hfdef
    let σ : Fin (n + 1) ⊕ Fin m → (Unit ⊕ Fin m) ⊕ Fin n :=
      Sum.elim (Fin.lastCases (Sum.inl (Sum.inl ())) (fun i => Sum.inr i)) (fun j => Sum.inl (Sum.inr j))
    have hEq : Def (convexLanguage L) {x : Fin 2 → K | x 0 = x 1} := by
      have h : Def (convexLanguage L) {x : Fin 2 → K | (x 0, x 1) ∈ diagonal K} :=
        Definable.diagonal (L := convexLanguage L) (univ : Set K)
      convert h using 2
      ext x
      simp
    have hpin : Def (convexLanguage L)
        {w : (Unit ⊕ Fin m) ⊕ Fin n → K | ∀ i, w (Sum.inr i) = par i} :=
      def_iInter fun i => def_rel₂ (R := (· = ·)) hEq (isDefTerm_coord _) (isDefTerm_const _)
    have hS : Def (convexLanguage L)
        {w : (Unit ⊕ Fin m) ⊕ Fin n → K | (∀ i, w (Sum.inr i) = par i) ∧ w ∘ σ ∈
          {w' : Fin (n + 1) ⊕ Fin m → K | ∃ h : fieldTupleAssignment (X := Z) (w' ∘ Sum.inl) ∈ A,
            f ⟨_, h⟩ = fieldTupleAssignment (w' ∘ Sum.inr)}} :=
      hpin.inter (Set.Definable.preimage_comp σ hG)
    have hIv : Def (convexLanguage L) {v : Unit ⊕ Fin m → K | v (Sum.inl ()) ∈ Iset} :=
      hI.preimage (fun _ : Unit => (Sum.inl () : Unit ⊕ Fin m))
    convert hIv.inter hS.exists_coords using 1
    ext v
    simp only [curveGraph, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hv, hgv⟩
      refine ⟨hv, par, fun i => rfl, ?_⟩
      change ∃ h : fieldTupleAssignment (X := Z) ((Sum.elim v par ∘ σ) ∘ Sum.inl) ∈ A,
        f ⟨_, h⟩ = fieldTupleAssignment ((Sum.elim v par ∘ σ) ∘ Sum.inr)
      rw [snoc_comp_sigma, Sum.elim_comp_inl, Sum.elim_comp_inr]
      refine ⟨hdom _ hv, ?_⟩
      rw [← hgv, hg _ hv]
      funext s i
      cases s with
      | vf => rfl
      | rv => exact i.elim
    · rintro ⟨hv, c, hc, h, hfc⟩
      refine ⟨hv, ?_⟩
      have hcpar : c = par := funext hc
      subst hcpar
      change fieldTupleAssignment (X := Z) ((Sum.elim v par ∘ σ) ∘ Sum.inl) ∈ A at h
      have hfc' : f ⟨_, h⟩ = fieldTupleAssignment ((Sum.elim v par ∘ σ) ∘ Sum.inr) := hfc
      have hin : (Sum.elim v par ∘ σ) ∘ Sum.inl = inputTuple par (v (Sum.inl ())) := by
        rw [snoc_comp_sigma, Sum.elim_comp_inl]
        rfl
      have hout : (Sum.elim v par ∘ σ) ∘ Sum.inr = v ∘ Sum.inr := by
        rw [snoc_comp_sigma, Sum.elim_comp_inr]
      have key : f ⟨_, hdom _ hv⟩ = fieldTupleAssignment (v ∘ Sum.inr) := by
        have hsub : (⟨_, h⟩ : A) = ⟨_, hdom _ hv⟩ :=
          Subtype.ext (congrArg (fieldTupleAssignment (X := Z)) hin)
        rw [← hsub, hfc', hout]
      rw [hg _ hv, key]
      rfl
  · rw [hg x hx]
    exact hfR ⟨_, hdom x hx⟩

end Choice

section Limits

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language.{u, u}}
  [L.Structure K] {E : Type u} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- The substructure of all elements; definability over it is definability with all
parameters. -/
@[expose]
def topSubstructure : SortedSubstructure N where
  carrier _ := univ
  closed _ _ _ := mem_univ _

/-- The part of the first paper's monotonicity theorem (Corollary 3.4 there) used for limits:
a definable unary function on `A` is, on each piece of a finite partition of `A` into
`val`-intervals, monotone and equal to a function definable in the language of `T`. -/
@[expose]
def HasMonotonePieces (S : SortedSubstructure N) : Prop :=
  ∀ (A : Set K) (f : K → K),
    DefinableRelation N S.carrier
      (fun a b : fieldAssignment 1 Z => a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) →
    ∃ (m : ℕ) (D : Fin m → Set K), (∀ x ∈ A, ∃! i, x ∈ D i) ∧ ∀ i,
      D i ⊆ A ∧ IsValuativeInterval O (D i) ∧
      (∃ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) ∧
        EqOn g f (D i)) ∧ MonotonePiece f (D i)

omit [IsStrictOrderedRing K] in
private theorem ordConnected_of_isValuativeInterval {D : Set K} (h : IsValuativeInterval O D) :
    D.OrdConnected := by
  obtain ⟨-, lo, hi, -, -, rfl⟩ := h
  exact valuativeInterval_ordConnected lo hi

omit [IsStrictOrderedRing K] in
/-- The image of a final segment under a function definable in the language of `T` is
definable there. -/
private theorem def_image_Ioi (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {g : K → K} (hg : (univ : Set K).DefinableFun L (fun v : Unit → K => g (v ()))) (p : K) :
    (univ : Set K).Definable₁ L (g '' Ioi p) := by
  have hgraph : Def L {w : Fin 1 ⊕ Unit → K | g (w (Sum.inr ())) = w (Sum.inl 0)} := by
    have h := Set.Definable.preimage_comp
      (fun o : Option Unit => o.elim (Sum.inl 0 : Fin 1 ⊕ Unit) (fun _ => Sum.inr ())) hg
    convert h using 1
    ext w
    exact Iff.rfl
  have hlt : Def L {w : Fin 1 ⊕ Unit → K | p < w (Sum.inr ())} :=
    def_rel₂ (R := (· < ·)) (def_lt_of_terms F hF) (isDefTerm_const p) (isDefTerm_coord _)
  have h := (hlt.inter hgraph).exists_of_finite (β := Unit)
  unfold Set.Definable₁
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_Ioi, mem_inter_iff]
  constructor
  · rintro ⟨y, hy, hgy⟩
    refine ⟨fun _ => y, hy, ?_⟩
    simpa using hgy
  · rintro ⟨u, hu, hgu⟩
    exact ⟨u (), hu, by simpa using hgu⟩

omit [IsStrictOrderedRing K] in
/-- The image of `(0, ε)` under a function definable in the language of `T` is definable
there. -/
private theorem def_image_Ioo (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {g : K → K} (hg : (univ : Set K).DefinableFun L (fun v : Unit → K => g (v ()))) (ε : K) :
    (univ : Set K).Definable₁ L (g '' Ioo 0 ε) := by
  have hgraph : Def L {w : Fin 1 ⊕ Unit → K | g (w (Sum.inr ())) = w (Sum.inl 0)} := by
    have h := Set.Definable.preimage_comp
      (fun o : Option Unit => o.elim (Sum.inl 0 : Fin 1 ⊕ Unit) (fun _ => Sum.inr ())) hg
    convert h using 1
    ext w
    exact Iff.rfl
  have hlt₁ : Def L {w : Fin 1 ⊕ Unit → K | 0 < w (Sum.inr ())} :=
    def_rel₂ (R := (· < ·)) (def_lt_of_terms F hF) (isDefTerm_const 0) (isDefTerm_coord _)
  have hlt₂ : Def L {w : Fin 1 ⊕ Unit → K | w (Sum.inr ()) < ε} :=
    def_rel₂ (R := (· < ·)) (def_lt_of_terms F hF) (isDefTerm_coord _) (isDefTerm_const ε)
  have h := ((hlt₁.inter hlt₂).inter hgraph).exists_of_finite (β := Unit)
  unfold Set.Definable₁
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_Ioo, mem_inter_iff]
  constructor
  · rintro ⟨y, ⟨hy₁, hy₂⟩, hgy⟩
    refine ⟨fun _ => y, ⟨hy₁, hy₂⟩, ?_⟩
    simpa using hgy
  · rintro ⟨u, ⟨hu₁, hu₂⟩, hgu⟩
    exact ⟨u (), ⟨hu₁, hu₂⟩, by simpa using hgu⟩

variable [TopologicalSpace K] [OrderTopology K]

/-- A bounded definable unary function on a final segment converges at `+∞`: monotone pieces,
a piece containing a final segment, and suprema by o-minimality. -/
theorem tendsto_atTop_of_monotonePieces (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) (hom : IsOMinimal (K := K) L)
    {S : SortedSubstructure N} (hS : S.carrier .vf = Set.univ) (mono : HasMonotonePieces S)
    {f : K → K}
    (hf : DefinableRelation N S.carrier
      (fun a b : fieldAssignment 1 Z => a .vf 0 ∈ Ioi 0 ∧ f (a .vf 0) = b .vf 0))
    (hb : BddAbove (f '' Ioi 0)) (hb' : BddBelow (f '' Ioi 0)) :
    ∃ l, Tendsto f atTop (𝓝 l) := by
  obtain ⟨m, D, hcov, hD⟩ := mono (Ioi 0) f hf
  obtain ⟨i, p, hp⟩ := exists_Ioi_subset_of_cover (c := 0)
    (fun i => ordConnected_of_isValuativeInterval (hD i).2.1)
    (fun x hx => mem_iUnion.mpr (hcov x hx).exists)
  obtain ⟨hsub, -, ⟨g, hg, hgf⟩, hmono⟩ := hD i
  rw [hS] at hg
  have himg : f '' Ioi p = g '' Ioi p := (image_congr fun x hx => (hgf (hp hx)).symm)
  have hne : (f '' Ioi p).Nonempty := ⟨f (p + 1), mem_image_of_mem f (lt_add_one p)⟩
  have hsubimg : f '' Ioi p ⊆ f '' Ioi 0 := image_mono (hp.trans hsub)
  have hdef := def_image_Ioi F hF hg p
  rw [← himg] at hdef
  obtain ⟨a, ha⟩ := exists_isLUB_of_isOMinimal hom hdef hne (hb.mono hsubimg)
  obtain ⟨b, hb₂⟩ := exists_isGLB_of_isOMinimal hom hdef hne (hb'.mono hsubimg)
  exact tendsto_atTop_of_monotonePiece hmono hp ha hb₂

/-- A bounded definable unary function on `(0, t)` converges at `0⁺`. -/
theorem tendsto_zero_of_monotonePieces (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) (hom : IsOMinimal (K := K) L)
    {S : SortedSubstructure N} (hS : S.carrier .vf = Set.univ) (mono : HasMonotonePieces S)
    {t : K} (ht : 0 < t) {f : K → K}
    (hf : DefinableRelation N S.carrier
      (fun a b : fieldAssignment 1 Z => a .vf 0 ∈ Ioo 0 t ∧ f (a .vf 0) = b .vf 0))
    (hb : BddAbove (f '' Ioo 0 t)) (hb' : BddBelow (f '' Ioo 0 t)) :
    ∃ l, Tendsto f (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨m, D, hcov, hD⟩ := mono (Ioo 0 t) f hf
  obtain ⟨i, ε, hε, hp⟩ := exists_Ioo_subset_of_cover
    (fun i => ordConnected_of_isValuativeInterval (hD i).2.1) ht
    (fun x hx => mem_iUnion.mpr (hcov x hx).exists)
  obtain ⟨hsub, -, ⟨g, hg, hgf⟩, hmono⟩ := hD i
  rw [hS] at hg
  have himg : f '' Ioo 0 ε = g '' Ioo 0 ε := (image_congr fun x hx => (hgf (hp hx)).symm)
  have hne : (f '' Ioo 0 ε).Nonempty :=
    ⟨f (ε / 2), mem_image_of_mem f ⟨half_pos hε, half_lt_self hε⟩⟩
  have hsubimg : f '' Ioo 0 ε ⊆ f '' Ioo 0 t := image_mono (hp.trans hsub)
  have hdef := def_image_Ioo F hF hg ε
  rw [← himg] at hdef
  obtain ⟨a, ha⟩ := exists_isLUB_of_isOMinimal hom hdef hne (hb.mono hsubimg)
  obtain ⟨b, hb₂⟩ := exists_isGLB_of_isOMinimal hom hdef hne (hb'.mono hsubimg)
  exact tendsto_zero_of_monotonePiece hmono hε hp ha hb₂

end Limits

section CoordinateGraphs

variable {K : Type*} {L' : Language} [L'.Structure K]

/-- The graph of one coordinate of a curve with a definable graph is definable. -/
theorem def_coordinate_graph (hEq : Def L' {x : Fin 2 → K | x 0 = x 1}) {I : Set K} {m : ℕ}
    {g : K → Fin m → K} (hg : Def L' (curveGraph I g)) (j : Fin m) :
    Def L' {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ I ∧ g (w (Sum.inl 0)) j = w (Sum.inr 0)} := by
  let τ : Unit ⊕ Fin m → (Fin 1 ⊕ Fin 1) ⊕ Fin m := Sum.elim (fun _ => Sum.inl (Sum.inl 0)) Sum.inr
  have h1 := Set.Definable.preimage_comp τ hg
  have h2 : Def L' {u : (Fin 1 ⊕ Fin 1) ⊕ Fin m → K | u (Sum.inr j) = u (Sum.inl (Sum.inr 0))} :=
    def_rel₂ (R := (· = ·)) hEq (isDefTerm_coord _) (isDefTerm_coord _)
  have h := (h1.inter h2).exists_of_finite (β := Fin m)
  convert h using 1
  ext w
  simp only [curveGraph, mem_ofPred_eq, mem_preimage, mem_inter_iff]
  constructor
  · rintro ⟨hw, hgw⟩
    exact ⟨g (w (Sum.inl 0)), ⟨hw, rfl⟩, hgw⟩
  · rintro ⟨y, ⟨hw, hgy⟩, hy⟩
    refine ⟨hw, ?_⟩
    change g (w (Sum.inl 0)) = y at hgy
    rw [hgy]
    exact hy

theorem def_eq_diagonal : Def L' {x : Fin 2 → K | x 0 = x 1} := by
  have h : Def L' {x : Fin 2 → K | (x 0, x 1) ∈ diagonal K} :=
    Definable.diagonal (L := L') (univ : Set K)
  convert h using 2
  ext x
  simp

end CoordinateGraphs

section Bundle

universe w

variable (K : Type w) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  (L : Language.{w, w}) [L.Structure K] {E : Type w} (O : ValuationSubring K)
  [L.Structure (Residue O)] (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (F : OrderedFieldTerms L)

/-- What Section 2 uses from the first paper about the field sort of a canonical model, all
derived by `CanonicalQEModel.section2Inputs` from the first paper's hypotheses: the curve inputs
of Lemmas 2.35–2.37, its monotonicity theorem with definable pure branches (Corollary 3.4 there),
its o-minimal calculus input for functions definable in the language of `T` (Remark 3.29 there),
o-minimality of the field in the language of `T`, the named ordered-field terms, and a nonzero
element of the maximal ideal. -/
structure Section2Inputs : Prop where
  curve : letI := convexStructure O L; CurveInputs K (convexLanguage L)
  mono : HasMonotonePieces (topSubstructure (L := L) (O := O) (hO := hO) (power := power))
  calculus : ∀ g : K → K, (Set.univ : Set K).DefinableFun L (fun v : Unit → K => g (v ())) →
    PureSmoothPartition (topSubstructure (L := L) (O := O) (hO := hO) (power := power)) g
  omin : IsOMinimal (K := K) L
  terms : InterpretsOrderedFieldTerms (A := K) F
  nontrivial : ∃ c : K, c ≠ 0 ∧ O.valuation c < 1

end Bundle

section Canonical

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] {K : Type u}
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

/-- Uniform finiteness of definable families of finite sets in the field sort, from saturation
over a small base. This is the first paper's private lemma `canonical_uniform_finiteness`
(`Section5.CanonicalPreparation`), copied with its proof. -/
private theorem uniform_finiteness_of_saturation (d : CanonicalQEModel T Tv F powerGraph K)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := convexStructure d.ring L
    let M := d.structureOn
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    RealizesQuotientInterpretation I (A := K) M →
    ∀ S : SortedSubstructure M, #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    ∀ {P : Type u} (U : (P → K) → Finset K),
      (∅ : Set K).Definable L {w : Option P → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  letI : incl.IsExpansionOn K := convexStructure_expansion d.ring
  classical
  intro M sat R S hS P U defU
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp defU
  let Q := {p : P // some p ∈ φ.freeVarFinset}
  let : Finite Q := Finite.of_injective (fun p : Q => (⟨some p.val, p.property⟩ : φ.freeVarFinset))
    (fun _ _ eq => Subtype.ext (Option.some.inj (congrArg Subtype.val eq)))
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin Q
  let Z := CanonicalSort d.ring
  let A := MixedVariables n Empty
  let B := MixedVariables 1 Empty
  let W := SumVariables A B
  let restore (p : Fin n → K) (j : P) : K :=
    if h : some j ∈ φ.freeVarFinset then p (num ⟨j,h⟩) else 0
  let D : Set (SortedAssignment Z W) :=
    {w | w .vf (.inr 0) ∈ U (restore (w .vf ∘ Sum.inl))}
  let code (i : φ.freeVarFinset) : WithBase S.carrier W .vf :=
    match i with
    | ⟨none, _⟩ => .inr (.inr 0)
    | ⟨some p, hp⟩ => .inr (.inl (num ⟨p,hp⟩))
  have membership (p : P → K) (x : K) :
      x ∈ U p ↔ φ.Realize (fun i => i.elim x p) := by
    have h := Set.ext_iff.mp hφ (fun i => i.elim x p)
    change (x ∈ U ((fun i => i.elim x p) ∘ some)) ↔ φ.Realize (fun i => i.elim x p) at h
    exact h
  have defD : SortedDefinableOver M S.carrier D := by
    let τ := incl.onFormula (φ.restrictFreeVar code)
    refine ⟨liftValuedFormula F.minusOne τ (Sum.elim SortedTerm.var Fin.elim0), fun w => ?_⟩
    rw [realize_liftValuedFormula,
      show valuedStructureOfSorted M (recoveredRing M F.minusOne) = convexStructure d.ring L from
        recoveredValuedStructure_canonical_eq d.ring d.convex d.rvPowers.pow F.minusOne
          d.orderedTerms.realize_minusOne, Formula.boundedFormula_realize_eq_realize, LHom.realize_onFormula]
    change _ ↔ Formula.Realize (φ.restrictFreeVar code) (Sum.elim Subtype.val (w .vf))
    rw [Formula.Realize, BoundedFormula.realize_restrictFreeVar
      (fun i => i.elim (w .vf (.inr 0)) (restore (w .vf ∘ Sum.inl))) (by
        rintro ⟨(_ | j), h⟩
        · rfl
        · simp [code, restore, h])]
    exact membership _ _
  have inj : Function.Injective (fun w : SortedAssignment Z B => w .vf 0) := by
    intro x y eq
    funext s i
    cases s with
    | vf => rw [Subsingleton.elim i (0 : Fin 1)]; exact eq
    | rv => exact i.elim
  obtain ⟨N, bound⟩ := uniform_finite_fiber_bound
    (realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS A)
    Set.univ (⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => Set.mem_univ _⟩⟩)
    D defD (fun p _ => by
      change ((fun w : SortedAssignment Z B => w .vf 0) ⁻¹' (U (restore (p .vf)) : Set K)).Finite
      exact (U (restore (p .vf))).finite_toSet.preimage inj.injOn)
  refine ⟨N, fun a => ?_⟩
  by_contra! big
  let p : SortedAssignment Z A
    | .vf => fun i => a (num.symm i).val
    | .rv => Empty.elim
  obtain ⟨embed⟩ : Nonempty (Fin (N + 1) ↪ ↥(U a)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.succ_le_of_lt big)
  let w (i : Fin (N+1)) : SortedAssignment Z B
    | .vf => fun _ => (embed i).val
    | .rv => Empty.elim
  apply bound p (Set.mem_univ _) w
  · intro i
    change (embed i).val ∈ U (restore (p .vf))
    apply (membership _ _).mpr
    have old := (membership a (embed i).val).mp (embed i).property
    let ev (o : Option P) := o.elim (embed i).val (restore (p .vf))
    have he : φ.Realize ev ↔ φ.Realize (fun o => o.elim (embed i).val a) := by
      have eq : ∀ j : φ.freeVarFinset,
          ev j.val = j.val.elim (embed i).val a := by
        rintro ⟨(_ | j), hj⟩
        · rfl
        · simp [ev, restore, hj, p]
      unfold Formula.Realize
      exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) (v := ev ∘ Subtype.val)
        ev (fun _ => rfl)).symm.trans
        (BoundedFormula.realize_restrictFreeVar _ eq)
    exact he.mpr old
  · intro i j eq
    apply embed.injective
    exact Subtype.ext (congrFun (congrFun eq .vf) 0)

/-- **The curve inputs in a canonical model.** Under the hypotheses with which the first paper
proves its main theorems (literature inputs for `T` and `T_convex`, the o-minimal calculus input
`calculus`), saturation of the model, and a small `VF`-generated base with a nontrivial value, the
field sort satisfies `CurveInputs`. These supply definable choice and curve limits for
Lemmas 2.35–2.37. The mixed-sort form of Lemma 2.35, `CanonicalQEModel.lemma_2_35`, also takes
`ValueGroupLiterature`. -/
theorem CanonicalQEModel.curveInputs [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (A : Type u) [(convexLanguage L).Structure A],
      A ⊨ Tv ↔ A ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F powerGraph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    let M := d.structureOn
    (∀ (B : SortedSubstructure M) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    ∀ {μ : Cardinal.{u}}, ℵ₀ ≤ μ →
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    ∀ (S : SortedSubstructure M), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      S.structureOn.IsVFGenerated → (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      CurveInputs K (convexLanguage L) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := convexStructure d.ring L
  letI := d.models
  haveI : OrderTopology K := ⟨rfl⟩
  intro M calculus μ hμ sat S hS gen val
  classical
  obtain ⟨R, repVF, -, models⟩ := d.realizes_interpretedTheory hd presentation
  let I := presentation.interpretation powerGraph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  have hQEs {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  have proper := models_interpretedValuedTheory_of_universal_and_proper d.ring d.convex
    d.rvPowers.pow F d.orderedTerms F.minusOne d.orderedTerms.realize_minusOne I Tv U hQEv axioms
    models
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  obtain ⟨-, elem⟩ := canonical_elementary_field_bases d hQE Tc hQEs models nd residue proper S gen val
  have satS (n : ℕ) := realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS
    (MixedVariables n Empty)
  have mono0 := holly_monotonicity_of_uniform_finiteness d hd hQE hQEv hOM presentation pair
    residueModel powers pullback wilkie exchange tyne vanDenDries only calculus
    (fun U hU => uniform_finiteness_of_saturation d hμ sat R S hS U hU)
  let top : SortedSubstructure M := topSubstructure
  have mono : HasMonotonePieces (L := L) top := by
    intro A f hf
    obtain ⟨m, D, hcov, hD⟩ := mono0 top A f hf
    exact ⟨m, D, hcov, fun i => ⟨(hD i).1, (hD i).2.2.1, (hD i).2.2.2.1, (hD i).2.2.2.2.2.1⟩⟩
  have hom : IsOMinimal (K := K) L := IsOMinimalFieldTheory.isOMinimal hOM K F d.orderedTerms
  have hm := d.orderedTerms.realize_minusOne
  have hEq : Def (convexLanguage L) {x : Fin 2 → K | x 0 = x 1} := def_eq_diagonal
  -- one coordinate of a bounded definable curve
  have coord {I' : Set K} {m : ℕ} {g : K → Fin m → K} (hg : Def (convexLanguage L) (curveGraph I' g))
      (j : Fin m) :
      DefinableRelation M top.carrier
        (fun a b : fieldAssignment 1 (CanonicalSort d.ring) =>
          a .vf 0 ∈ I' ∧ (fun x => g x j) (a .vf 0) = b .vf 0) := by
    have h := definableRelation_of_convexDefinable (hO := d.convex) (power := d.rvPowers.pow)
      F.minusOne hm (Q := Set.univ) (def_coordinate_graph hEq hg j) top.carrier (subset_univ _)
    exact h.congr fun x y => Iff.rfl
  have bounds {I' : Set K} {m : ℕ} {g : K → Fin m → K} (hb : IsOrderBounded (g '' I')) (j : Fin m) :
      BddAbove ((fun x => g x j) '' I') ∧ BddBelow ((fun x => g x j) '' I') := by
    obtain ⟨c, hc⟩ := hb
    refine ⟨⟨c, ?_⟩, ⟨-c, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (le_abs_self _).trans (hc _ (mem_image_of_mem g hx) j)
    · rintro _ ⟨x, hx, rfl⟩
      exact neg_le.mp ((neg_abs_le _).trans (hc _ (mem_image_of_mem g hx) j)) |> fun h => by
        linarith [neg_abs_le (g x j), hc _ (mem_image_of_mem g hx) j]
  refine
    { lt := (def_lt_of_terms F d.orderedTerms).toConvex
      sub := (def_sub_of_terms F d.orderedTerms).toConvex
      choice := fun I' {m} X hI hX hne =>
        curve_choice F.minusOne hm R repVF S satS (fun n x => elem n x) I' X hI hX hne
      limit_atTop := ?_
      limit_zero := ?_ }
  · intro m g hg hb
    have hl (j : Fin m) : ∃ l, Tendsto (fun x => g x j) atTop (𝓝 l) :=
      tendsto_atTop_of_monotonePieces F d.orderedTerms hom (S := top) rfl mono (coord hg j)
        (bounds hb j).1 (bounds hb j).2
    choose l hl using hl
    exact ⟨l, tendsto_pi_nhds.mpr hl⟩
  · intro m t ht g hg hb
    have hl (j : Fin m) : ∃ l, Tendsto (fun x => g x j) (𝓝[>] 0) (𝓝 l) :=
      tendsto_zero_of_monotonePieces F d.orderedTerms hom (S := top) rfl mono ht (coord hg j)
        (bounds hb j).1 (bounds hb j).2
    choose l hl using hl
    exact ⟨l, tendsto_pi_nhds.mpr hl⟩

/-- **What Section 2 uses from the first paper, in a canonical model**: the same hypotheses as
`CanonicalQEModel.curveInputs`. -/
theorem CanonicalQEModel.section2Inputs [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (A : Type u) [(convexLanguage L).Structure A],
      A ⊨ Tv ↔ A ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F powerGraph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    let M := d.structureOn
    (∀ (B : SortedSubstructure M) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    ∀ {μ : Cardinal.{u}}, ℵ₀ ≤ μ →
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    ∀ (S : SortedSubstructure M), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      S.structureOn.IsVFGenerated → (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      Section2Inputs K L d.ring d.convex d.rvPowers.pow F := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := convexStructure d.ring L
  letI := d.models
  haveI : OrderTopology K := ⟨rfl⟩
  intro M calculus μ hμ sat S hS gen val
  classical
  obtain ⟨R, repVF, -, models⟩ := d.realizes_interpretedTheory hd presentation
  let I := presentation.interpretation powerGraph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  have hQEs {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  have proper := models_interpretedValuedTheory_of_universal_and_proper d.ring d.convex
    d.rvPowers.pow F d.orderedTerms F.minusOne d.orderedTerms.realize_minusOne I Tv U hQEv axioms
    models
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  obtain ⟨-, elem⟩ := canonical_elementary_field_bases d hQE Tc hQEs models nd residue proper S gen val
  have satS (n : ℕ) := realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS
    (MixedVariables n Empty)
  have mono0 := holly_monotonicity_of_uniform_finiteness d hd hQE hQEv hOM presentation pair
    residueModel powers pullback wilkie exchange tyne vanDenDries only calculus
    (fun U hU => uniform_finiteness_of_saturation d hμ sat R S hS U hU)
  let top : SortedSubstructure M := topSubstructure
  have mono : HasMonotonePieces (L := L) top := by
    intro A f hf
    obtain ⟨m, D, hcov, hD⟩ := mono0 top A f hf
    exact ⟨m, D, hcov, fun i => ⟨(hD i).1, (hD i).2.2.1, (hD i).2.2.2.1, (hD i).2.2.2.2.2.1⟩⟩
  have hom : IsOMinimal (K := K) L := IsOMinimalFieldTheory.isOMinimal hOM K F d.orderedTerms
  have hm := d.orderedTerms.realize_minusOne
  have hEq : Def (convexLanguage L) {x : Fin 2 → K | x 0 = x 1} := def_eq_diagonal
  -- one coordinate of a bounded definable curve
  have coord {I' : Set K} {m : ℕ} {g : K → Fin m → K} (hg : Def (convexLanguage L) (curveGraph I' g))
      (j : Fin m) :
      DefinableRelation M top.carrier
        (fun a b : fieldAssignment 1 (CanonicalSort d.ring) =>
          a .vf 0 ∈ I' ∧ (fun x => g x j) (a .vf 0) = b .vf 0) := by
    have h := definableRelation_of_convexDefinable (hO := d.convex) (power := d.rvPowers.pow)
      F.minusOne hm (Q := Set.univ) (def_coordinate_graph hEq hg j) top.carrier (subset_univ _)
    exact h.congr fun x y => Iff.rfl
  have bounds {I' : Set K} {m : ℕ} {g : K → Fin m → K} (hb : IsOrderBounded (g '' I')) (j : Fin m) :
      BddAbove ((fun x => g x j) '' I') ∧ BddBelow ((fun x => g x j) '' I') := by
    obtain ⟨c, hc⟩ := hb
    refine ⟨⟨c, ?_⟩, ⟨-c, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (le_abs_self _).trans (hc _ (mem_image_of_mem g hx) j)
    · rintro _ ⟨x, hx, rfl⟩
      exact neg_le.mp ((neg_abs_le _).trans (hc _ (mem_image_of_mem g hx) j)) |> fun h => by
        linarith [neg_abs_le (g x j), hc _ (mem_image_of_mem g hx) j]
  have curve : CurveInputs K (convexLanguage L) := by
    refine
      { lt := (def_lt_of_terms F d.orderedTerms).toConvex
        sub := (def_sub_of_terms F d.orderedTerms).toConvex
        choice := fun I' {m} X hI hX hne =>
          curve_choice F.minusOne hm R repVF S satS (fun n x => elem n x) I' X hI hX hne
        limit_atTop := ?_
        limit_zero := ?_ }
    · intro m g hg hb
      have hl (j : Fin m) : ∃ l, Tendsto (fun x => g x j) atTop (𝓝 l) :=
        tendsto_atTop_of_monotonePieces F d.orderedTerms hom (S := top) rfl mono (coord hg j)
          (bounds hb j).1 (bounds hb j).2
      choose l hl using hl
      exact ⟨l, tendsto_pi_nhds.mpr hl⟩
    · intro m t ht g hg hb
      have hl (j : Fin m) : ∃ l, Tendsto (fun x => g x j) (𝓝[>] 0) (𝓝 l) :=
        tendsto_zero_of_monotonePieces F d.orderedTerms hom (S := top) rfl mono ht (coord hg j)
          (bounds hb j).1 (bounds hb j).2
      choose l hl using hl
      exact ⟨l, tendsto_pi_nhds.mpr hl⟩


  refine ⟨curve, mono, fun g hg => calculus top g hg, hom, d.orderedTerms, ?_⟩
  obtain ⟨x, hx, hs⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp nd
  exact ⟨x, hx, hs⟩

end Canonical

section ValueOrder

variable {K : Type*} [Field K] [LinearOrder K] {L : Language} [L.Structure K]

/-- The field terms of `T`, read in the valued-field language. -/
@[expose]
def fieldTermsToConvex (F : FieldTerms L) : FieldTerms (convexLanguage L) where
  zero := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.zero
  sub := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.sub
  mul := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.mul
  inv := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.inv

omit [LinearOrder K] in
theorem interpretsFieldTerms_toConvex {F : FieldTerms L} (hF : InterpretsFieldTerms (K := K) F)
    (O : ValuationSubring K) :
    letI := convexStructure O L
    InterpretsFieldTerms (K := K) (fieldTermsToConvex F) := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  refine ⟨?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [fieldTermsToConvex, LHom.realize_onTerm]
    exact hF.zero
  · simp only [fieldTermsToConvex, LHom.realize_onTerm]
    exact hF.sub x
  · simp only [fieldTermsToConvex, LHom.realize_onTerm]
    exact hF.mul x
  · simp only [fieldTermsToConvex, LHom.realize_onTerm]
    exact hF.inv x

omit [LinearOrder K] in
/-- Strict comparison of valuations is definable with parameters in the valued-field language
(`Def`), as used in Lemma 2.35. The proof uses a parameter-free formula. -/
theorem def_valuation_lt (F : FieldTerms L) (hF : InterpretsFieldTerms (K := K) F)
    (O : ValuationSubring K) :
    letI := convexStructure O L
    Def (convexLanguage L) {x : Fin 2 → K | O.valuation (x 0) < O.valuation (x 1)} := by
  letI := convexStructure O L
  have hle : Def (convexLanguage L) {x : Fin 2 → K | O.valuation (x 1) ≤ O.valuation (x 0)} := by
    refine Definable.mono (Set.empty_definable_iff.mpr
      ⟨valuationLEFormula (fieldTermsToConvex F) (Term.var 1) (Term.var 0), ?_⟩) (empty_subset _)
    ext x
    simp only [mem_ofPred_eq]
    rw [realize_valuationLEFormula O (interpretsFieldTerms_toConvex hF O)]
    rfl
  convert hle.compl using 1
  ext x
  simp [not_le]

end ValueOrder

end IntegrationTCVF.Section2
