module

public import TCVFSection4.LiftRegularLocus
public import TCVFSection4.LiftSurjective
public import Section5.UnaryFactorizationInduction
import all Section5.RelativeUnaryShears

/-! Finite relatively unary factorizations of definable pure field bijections.

The induction in `unary_piecewise_factorization` chooses its intermediate RV blocks from the
source and target at each recovered coordinate. The public `UnaryPiecewise` predicate can also
describe chains with other intermediate blocks. For pure field tuples we retain the purity of the
constructed intermediates by running the same induction with empty RV blocks and assembling the
partitions as it runs. -/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter

open scoped Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {n : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "VF" => fieldAssignment n (CanonicalSort O)

/-- A fixed-base definable graph of a bijection between its domain and image. -/
structure PureFieldGraph (S : SortedSubstructure M₀) (R : VF → VF → Prop) : Prop where
  definable : DefinableRelation M₀ S.carrier R
  functional : ∀ {a b c}, R a b → R a c → b = c
  injective : ∀ {a b c}, R a c → R b c → a = b

namespace PureFieldGraph

/-- The inverse graph of a pure field bijection is definable and bijective on its domain. -/
theorem swap {S : SortedSubstructure M₀} {R : VF → VF → Prop} (hR : PureFieldGraph S R) :
    PureFieldGraph S (fun b a => R a b) :=
  ⟨hR.definable.transpose, hR.injective, hR.functional⟩

/-- Composition preserves pure field bijection graphs. -/
theorem comp {S : SortedSubstructure M₀} {R T : VF → VF → Prop}
    (hR : PureFieldGraph S R) (hT : PureFieldGraph S T) :
    PureFieldGraph S (fun a c => ∃ b, R a b ∧ T b c) := by
  refine ⟨hR.definable.comp hT.definable, ?_, ?_⟩
  · rintro a b c ⟨x, hx, hxb⟩ ⟨y, hy, hyc⟩
    cases hR.functional hx hy
    exact hT.functional hxb hyc
  · rintro a b c ⟨x, hax, hxc⟩ ⟨y, hby, hyc⟩
    cases hT.injective hxc hyc
    exact hR.injective hax hby

/-- Cutting a pure field graph by a definable subset of the source preserves bijectivity. -/
theorem restrict {S : SortedSubstructure M₀} {R : VF → VF → Prop} (hR : PureFieldGraph S R)
    {D : Set VF} (hD : SortedDefinableOver M₀ S.carrier D) :
    PureFieldGraph S (fun a b => R a b ∧ a ∈ D) :=
  ⟨hR.definable.inter_left hD, fun h h' => hR.functional h.1 h'.1,
    fun h h' => hR.injective h.1 h'.1⟩

/-- A pure tuple relation gives a definable relation on pure field assignments. -/
theorem of_mixedPred {S : SortedSubstructure M₀}
    {R : (Fin n → K) → (Fin n → K) → Prop}
    (hR : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
      (fun v _ => R (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    DefinableRelation M₀ S.carrier (fun (a b : VF) => R (a .vf) (b .vf)) := by
  let ρ : ∀ s, VRVars (Fin n ⊕ Fin n) Empty s →
      SumVariables (MixedVariables n Empty) (MixedVariables n Empty) s
    | .vf => id
    | .rv => Empty.elim
  exact SortedDefinableOver.pullback_relabel hR ρ

/-- Definability of the tuple set corresponding to a set of pure field assignments. -/
theorem set_mixedPred {S : SortedSubstructure M₀} {D : Set VF}
    (hD : SortedDefinableOver M₀ S.carrier D) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
      (fun v _ => fieldTupleAssignment v ∈ D) := by
  unfold MixedPred
  convert hD using 1
  ext x
  exact Iff.of_eq (congrArg (fun a => a ∈ D) (fieldAssignment_ext fun _ => rfl))

end PureFieldGraph

/-- A pure field graph is factored into field-fixed and relatively unary bijections. -/
inductive PureUnaryChain (S : SortedSubstructure M₀) : (VF → VF → Prop) → Prop
  | fixed {R : VF → VF → Prop} (graph : PureFieldGraph S R)
      (fixes : ∀ a b, R a b → b = a) : PureUnaryChain S R
  | unary {R : VF → VF → Prop} (graph : PureFieldGraph S R) (i : Fin n)
      (fixes : ∀ a b, R a b → ∀ j ≠ i, b .vf j = a .vf j) : PureUnaryChain S R
  | trans {R T : VF → VF → Prop} (hR : PureUnaryChain S R) (hT : PureUnaryChain S T) :
      PureUnaryChain S (fun a c => ∃ b, R a b ∧ T b c)

namespace PureUnaryChain

/-- A pure unary chain composes to a definable bijection on its domain. -/
theorem graph {S : SortedSubstructure M₀} {R : VF → VF → Prop} (h : PureUnaryChain S R) :
    PureFieldGraph S R := by
  induction h with
  | fixed hR _ => exact hR
  | unary hR _ _ => exact hR
  | trans _ _ ihR ihT => exact ihR.comp ihT

/-- Reversing every factor and the order of composition inverts the graph. -/
theorem swap {S : SortedSubstructure M₀} {R : VF → VF → Prop} (h : PureUnaryChain S R) :
    PureUnaryChain S (fun b a => R a b) := by
  induction h with
  | fixed hR hf => exact .fixed hR.swap fun a b hr => (hf b a hr).symm
  | unary hR i hf => exact .unary hR.swap i fun a b hr j hj => (hf b a hr j hj).symm
  | trans _ _ ihR ihT =>
    convert ihT.trans ihR using 1
    ext b a
    exact exists_congr fun _ => and_comm

/-- A definable source cut restricts each consecutive factor of a pure unary chain. -/
theorem restrict {S : SortedSubstructure M₀} {R : VF → VF → Prop} (h : PureUnaryChain S R)
    {D : Set VF} (hD : SortedDefinableOver M₀ S.carrier D) :
    PureUnaryChain S (fun a b => R a b ∧ a ∈ D) := by
  induction h generalizing D with
  | fixed hR hf => exact .fixed (hR.restrict hD) fun a b hr => hf a b hr.1
  | unary hR i hf => exact .unary (hR.restrict hD) i fun a b hr => hf a b hr.1
  | @trans R T hR hT ihR ihT =>
    have hc := (ihR hD).trans (ihT (hR.graph.definable.image hD))
    convert hc using 1
    ext a c
    exact ⟨fun ⟨⟨b, hab, hbc⟩, ha⟩ => ⟨b, ⟨hab, ha⟩, hbc, a, ha, hab⟩,
      fun ⟨b, ⟨hab, ha⟩, hbc, _⟩ => ⟨⟨b, hab, hbc⟩, ha⟩⟩

end PureUnaryChain

/-- The relation on pure field assignments underlying a mixed graph isomorphism. -/
@[expose] def pureGraph {S : SortedSubstructure M₀} {A B : Set VF}
    (f : MixedGraphIso M₀ S A B) (a b : VF) : Prop :=
  ∃ ha : a ∈ A, (f.equiv ⟨a, ha⟩).val = b

/-- The pure relation of a mixed graph isomorphism is definable and bijective. -/
theorem pureGraph_isGraph {S : SortedSubstructure M₀} {A B : Set VF}
    (f : MixedGraphIso M₀ S A B) : PureFieldGraph S (pureGraph f) := by
  refine ⟨f.definable, ?_, ?_⟩
  · rintro a b c ⟨ha, rfl⟩ ⟨_, hc⟩
    exact hc
  · rintro a b c ⟨ha, rfl⟩ ⟨hb, hc⟩
    exact congrArg Subtype.val (f.equiv.injective (Subtype.ext hc)).symm

/-- Restricting a mixed graph isomorphism cuts its pure graph by the same source set. -/
theorem pureGraph_restrict {S : SortedSubstructure M₀} {A B D : Set VF}
    (f : MixedGraphIso M₀ S A B) (hDA : D ⊆ A) (hD : SortedDefinableOver M₀ S.carrier D) :
    pureGraph (f.restrict hDA hD) = fun a b => pureGraph f a b ∧ a ∈ D := by
  ext a b
  exact ⟨fun ⟨ha, hb⟩ => ⟨⟨hDA ha, hb⟩, ha⟩, fun ⟨⟨_, hb⟩, ha⟩ => ⟨ha, hb⟩⟩

/-- The pure graph of a composite is the composition of the pure graphs. -/
theorem pureGraph_trans {S : SortedSubstructure M₀} {A B C : Set VF}
    (f : MixedGraphIso M₀ S A B) (g : MixedGraphIso M₀ S B C) :
    pureGraph (f.trans g) = fun a c => ∃ b, pureGraph f a b ∧ pureGraph g b c := by
  ext a c
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨_, ⟨ha, rfl⟩, (f.equiv ⟨a, ha⟩).property, hc⟩
  · rintro ⟨b, ⟨ha, rfl⟩, hb, hc⟩
    exact ⟨ha, hc⟩

/-- The pure graph of the inverse is obtained by swapping the arguments. -/
theorem pureGraph_swap {S : SortedSubstructure M₀} {A B : Set VF}
    (f : MixedGraphIso M₀ S A B) :
    pureGraph f.symm = fun b a => pureGraph f a b := by
  ext b a
  constructor
  · rintro ⟨hb, rfl⟩
    exact ⟨_, congrArg Subtype.val (f.equiv.apply_symm_apply _)⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨_, congrArg Subtype.val (f.equiv.symm_apply_apply _)⟩

/-- A field-fixed pure isomorphism gives a chain with a single field-fixed factor. -/
theorem PureUnaryChain.of_fixed {S : SortedSubstructure M₀} {A B : Set VF}
    (f : MixedGraphIso M₀ S A B) (hf : FixesOutside f ∅) :
    PureUnaryChain S (pureGraph f) := by
  refine .fixed (pureGraph_isGraph f) ?_
  rintro a b ⟨ha, rfl⟩
  exact fieldAssignment_ext fun j => hf ⟨a, ha⟩ j (Finset.notMem_empty j)

/-- A relatively unary pure isomorphism gives a chain with a single unary factor. -/
theorem PureUnaryChain.of_unary {S : SortedSubstructure M₀} {A B : Set VF}
    (f : MixedGraphIso M₀ S A B) (i : Fin n) (hf : FixesOutside f {i}) :
    PureUnaryChain S (pureGraph f) := by
  refine .unary (pureGraph_isGraph f) i ?_
  rintro a b ⟨ha, rfl⟩ j hj
  exact hf ⟨a, ha⟩ j (fun h => hj (Finset.mem_singleton.1 h))

/-- The three relatively unary field shears form a pure chain for a transposition. -/
theorem pureUnaryChain_swap {S : SortedSubstructure M₀}
    (F : FieldTerms (convexLanguage L))
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (A : Set VF) (hA : SortedDefinableOver M₀ S.carrier A) (i j : Fin n) :
    ∃ (B : Set VF) (f : MixedGraphIso M₀ S A B),
      PureUnaryChain S (pureGraph f) ∧
      ∀ a : A, (f.equiv a).val .vf = a.val .vf ∘ Equiv.swap i j := by
  by_cases eq : i = j
  · have g := (DefinableRelation.diagonal (M := M₀) (A := S.carrier)
      (U := MixedVariables n Empty)).inter_left hA
    let f : MixedGraphIso M₀ S A A :=
      ⟨Equiv.refl A, g.congr fun _ _ =>
        ⟨fun ⟨e, h⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨e, h⟩⟩⟩
    exact ⟨A, f, PureUnaryChain.of_fixed f (fun _ _ _ => rfl), fun a => by simp [f, eq]⟩
  let plus := addCoordinate (K := K) i j (Ne.symm eq)
  let reflect := reflectCoordinate (K := K) j i eq
  let minus := plus.symm
  have g₁ := fieldAddUpdate_definable O hO.out P S (I := Empty) i j (Ne.symm eq)
    F minusOne hm hF
  have g₂ : DefinableRelation M₀ S.carrier (fun (x y : VF) =>
      reflect (x .vf) = y .vf ∧ x .rv = y .rv) :=
    fieldSubtractionUpdates_definable O hO.out P S j i F minusOne hm hF true
  have g₃ : DefinableRelation M₀ S.carrier (fun (x y : VF) =>
      minus (x .vf) = y .vf ∧ x .rv = y .rv) :=
    fieldSubtractionUpdates_definable O hO.out P S i j F minusOne hm hF false
  let f₁ := fieldEquivOnSet A hA plus g₁
  let f₂ := fieldEquivOnSet _ (f₁.target_definable hA) reflect g₂
  let f₃ := fieldEquivOnSet _ (f₂.target_definable (f₁.target_definable hA)) minus g₃
  have h₁ := PureUnaryChain.of_unary f₁ i (by
    intro a l nl
    exact Function.update_of_ne (fun h => nl (Finset.mem_singleton.2 h)) _ _)
  have h₂ := PureUnaryChain.of_unary f₂ j (by
    intro a l nl
    exact Function.update_of_ne (fun h => nl (Finset.mem_singleton.2 h)) _ _)
  have h₃ := PureUnaryChain.of_unary f₃ i (by
    intro a l nl
    exact Function.update_of_ne (fun h => nl (Finset.mem_singleton.2 h)) _ _)
  refine ⟨_, (f₁.trans f₂).trans f₃, ?_, ?_⟩
  · rw [pureGraph_trans, pureGraph_trans]
    exact (h₁.trans h₂).trans h₃
  · intro a
    exact (transposition_by_relatively_unary (A := Empty → RV0 O) i j eq).2.2.2 (a.val .vf)

/-- A finite definable source partition on which a pure field isomorphism has unary chains. -/
@[expose] def PureUnaryPartition {S : SortedSubstructure M₀} {A B : Set VF}
    (f : MixedGraphIso M₀ S A B) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (D : ι → Set VF),
    (∀ i, SortedDefinableOver M₀ S.carrier (D i)) ∧ (∀ i, D i ⊆ A) ∧
    Pairwise (fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = A ∧
    ∀ i, PureUnaryChain S (fun a b => pureGraph f a b ∧ a ∈ D i)

namespace PureUnaryPartition

/-- One factorization of the entire source gives a partition with one piece. -/
theorem of_chain {S : SortedSubstructure M₀} {A B : Set VF} {f : MixedGraphIso M₀ S A B}
    (hA : SortedDefinableOver M₀ S.carrier A) (hf : PureUnaryChain S (pureGraph f)) :
    PureUnaryPartition f := by
  refine ⟨Unit, inferInstance, fun _ => A, fun _ => hA, fun _ => Subset.rfl,
    fun _ _ ne => (ne (Subsingleton.elim _ _)).elim, ?_, fun _ => hf.restrict hA⟩
  exact Set.iUnion_const (ι := Unit) A

/-- Combining the source partitions of each outer piece gives a single source partition. -/
theorem of_partition {S : SortedSubstructure M₀} {A B : Set VF} {f : MixedGraphIso M₀ S A B}
    {ι : Type} [Finite ι] (C : ι → Set VF)
    (hC : ∀ i, SortedDefinableOver M₀ S.carrier (C i))
    (hCA : ∀ i, C i ⊆ A) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : (⋃ i, C i) = A)
    (hpart : ∀ i, PureUnaryPartition (f.restrict (hCA i) (hC i))) :
    PureUnaryPartition f := by
  choose σ hσ D hD hDC hdd hcov hchain using hpart
  let (i : ι) : Finite (σ i) := hσ i
  refine ⟨Σ i, σ i, inferInstance, fun q => D q.1 q.2, fun q => hD q.1 q.2,
    fun q => (hDC q.1 q.2).trans (hCA q.1), ?_, ?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ hne
    by_cases hij : i = j
    · subst j
      exact hdd i (fun e => hne (Sigma.ext rfl (heq_of_eq e)))
    · exact (hdisj hij).mono (hDC i x) (hDC j y)
  · ext a
    simp only [mem_iUnion, Sigma.exists]
    rw [← hcover, mem_iUnion]
    exact exists_congr fun i => by rw [← hcov i, mem_iUnion]
  · rintro ⟨i, x⟩
    have h := hchain i x
    rw [pureGraph_restrict] at h
    convert h using 1
    ext a b
    exact ⟨fun ⟨hf, hx⟩ => ⟨⟨hf, hDC i x hx⟩, hx⟩, fun ⟨⟨hf, _⟩, hx⟩ => ⟨hf, hx⟩⟩

/-- Pull a middle partition back through a preceding chain and append a following chain. -/
theorem sandwich {S : SortedSubstructure M₀} {A B C D : Set VF}
    {f : MixedGraphIso M₀ S A B} {g : MixedGraphIso M₀ S B C} {h : MixedGraphIso M₀ S C D}
    (hf : PureUnaryChain S (pureGraph f)) (hg : PureUnaryPartition g)
    (hh : PureUnaryChain S (pureGraph h)) : PureUnaryPartition ((f.trans g).trans h) := by
  obtain ⟨ι, hι, Q, hQ, _, hdisj, hcover, hchain⟩ := hg
  let T (i : ι) : Set VF := {a | ∃ b ∈ Q i, pureGraph f a b}
  have hT (i : ι) : SortedDefinableOver M₀ S.carrier (T i) := f.definable.preimage (hQ i)
  refine ⟨ι, hι, T, hT, fun i a ⟨b, _, ha, _⟩ => ha, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro a ⟨b, hb, hab⟩ ⟨c, hc, hac⟩
    cases (pureGraph_isGraph f).functional hab hac
    exact Set.disjoint_left.mp (hdisj hij) hb hc
  · ext a
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, _, _, ha, _⟩
      exact ha
    · intro ha
      let b := f.equiv ⟨a, ha⟩
      have hb : b.val ∈ ⋃ i, Q i := hcover.symm ▸ b.property
      obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact ⟨i, b.val, hi, ha, rfl⟩
  · intro i
    have htotal := (hf.trans (hchain i)).trans hh
    rw [pureGraph_trans, pureGraph_trans]
    convert htotal using 1
    ext a d
    constructor
    · rintro ⟨⟨c, ⟨b, hab, hbc⟩, hcd⟩, b', hb', hab'⟩
      cases (pureGraph_isGraph f).functional hab hab'
      exact ⟨c, ⟨b, hab, hbc, hb'⟩, hcd⟩
    · rintro ⟨c, ⟨b, hab, hbc, hb⟩, hcd⟩
      exact ⟨⟨c, ⟨b, hab, hbc⟩, hcd⟩, b, hb, hab⟩

end PureUnaryPartition

/-- Recording a recovered coordinate reduces pure factorization to fewer moving coordinates. -/
private theorem pureUnaryPartition_of_recovery {S : SortedSubstructure M₀}
    (F : FieldTerms (convexLanguage L))
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {A B : Set VF} (f : MixedGraphIso M₀ S A B) (hA : SortedDefinableOver M₀ S.carrier A)
    (moving : Finset (Fin n)) (i j : Fin n) (hj : j ∈ moving)
    (fixes : FixesOutside f moving)
    (determines : ∀ x y : A, (∀ k, k ≠ i → x.val .vf k = y.val .vf k) →
      (f.equiv x).val .vf j = (f.equiv y).val .vf j → (f.equiv x).val .vf = (f.equiv y).val .vf)
    (smaller : ∀ {C D : Set VF} (g : MixedGraphIso M₀ S C D),
      SortedDefinableOver M₀ S.carrier C → FixesOutside g (moving.erase i) →
      PureUnaryPartition g) :
    PureUnaryPartition f := by
  obtain ⟨C, first, firstFix, firstValue⟩ := definable_record_output_coordinate f i j determines
  obtain ⟨D, swap, swaps, swapValue⟩ :=
    pureUnaryChain_swap F minusOne hm hF B (f.target_definable hA) i j
  let tail := first.symm.trans (f.trans swap)
  have tailFix : FixesOutside tail (moving.erase i) := by
    intro a l hl
    obtain ⟨x, rfl⟩ := first.equiv.surjective a
    change (swap.equiv (f.equiv (first.equiv.symm (first.equiv x)))).val .vf l =
      (first.equiv x).val .vf l
    rw [first.equiv.symm_apply_apply, swapValue (f.equiv x)]
    by_cases eq : l = i
    · subst l
      rw [Function.comp_apply, Equiv.swap_apply_left, firstValue]
    · have outside : l ∉ moving := fun h => hl (Finset.mem_erase.2 ⟨eq, h⟩)
      have nj : l ≠ j := fun e => outside (e ▸ hj)
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne eq nj, fixes x l outside]
      exact (firstFix x l (fun mem => eq (Finset.mem_singleton.1 mem))).symm
  have e : (first.trans tail).trans swap.symm = f := MixedGraphIso.ext (fun a => by
    simp only [tail, MixedGraphIso.trans_apply, MixedGraphIso.symm_apply, Equiv.symm_apply_apply])
  rw [← e]
  exact PureUnaryPartition.sandwich (PureUnaryChain.of_unary first i firstFix)
    (smaller tail (first.target_definable hA) tailFix)
    (pureGraph_swap swap ▸ swaps.swap)

/-- Fixed-base recovery and exchange give a finite pure relatively unary factorization. -/
theorem pureUnaryPartition_of_mixedGraphIso {S : SortedSubstructure M₀}
    (recovery : UnaryRecoveryHypotheses S) (Pin : PreparationInputs S)
    {A B : Set VF} (f : MixedGraphIso M₀ S A B) (hA : SortedDefinableOver M₀ S.carrier A) :
    PureUnaryPartition f := by
  classical
  obtain ⟨F, hF⟩ := Pin.fieldTerms
  obtain ⟨minusOne, hm⟩ := Pin.minusOne
  suffices ∀ (moving : Finset (Fin n)) {A B : Set VF} (f : MixedGraphIso M₀ S A B),
      SortedDefinableOver M₀ S.carrier A → FixesOutside f moving → PureUnaryPartition f by
    exact this Finset.univ f hA fun _ i h => (h (Finset.mem_univ i)).elim
  intro moving
  induction moving using Finset.strongInductionOn with
  | _ moving ih =>
    intro A B f defA fixes
    by_cases h0 : moving = ∅
    · subst moving
      exact PureUnaryPartition.of_chain defA (PureUnaryChain.of_fixed f fixes)
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 h0
    let C₀ := {j // j ∈ moving}
    let pos (j : C₀) : Fin n := j.val
    have out := output_field_closure_of_unary_types A B f.equiv f.definable
      (fun a y => recovery.move n (a.val .vf) y)
    have recovers (a : A) :
        ∃ (j : C₀) (T : FieldTermTuple M₀ S (MixedVariables n Empty) n),
          (realizeFieldTuple T (recoveryInput i (pos j) a.val (f.equiv a).val)) .vf =
            (f.equiv a).val .vf := by
      obtain ⟨j, T, hj, h⟩ := output_recovery_terms_among_moving_coordinates moving i hi
        a.val (f.equiv a).val recovery.exchange (out a) (fixes a)
      exact ⟨⟨j, hj⟩, T, h⟩
    obtain ⟨C, D, defD, sub, disj, cover, determines⟩ := finite_recovered_output_partition_among
      pos i A B f.equiv (recovery.saturated n Empty inferInstance) defA f.definable recovers
    let e := (Fintype.equivFin {q // q ∈ C}).symm
    refine PureUnaryPartition.of_partition (fun s => D (e s)) (fun s => defD (e s))
      (fun s => sub (e s)) (fun _ _ ne => disj (fun z => ne (e.injective z))) ?_ ?_
    · simpa only [e.surjective.iUnion_comp] using cover
    · intro s
      let q := e s
      let fD := f.restrict (sub q) (defD q)
      have fixesD : FixesOutside fD moving := fun x => fixes ⟨x.val, sub q x.property⟩
      have detD (x y : D q) :
          (∀ k, k ≠ i → x.val .vf k = y.val .vf k) →
          (fD.equiv x).val .vf (pos q.val.1) = (fD.equiv y).val .vf (pos q.val.1) →
          (fD.equiv x).val .vf = (fD.equiv y).val .vf :=
        determines q ⟨x.val, sub q x.property⟩ ⟨y.val, sub q y.property⟩ x.property y.property
      apply pureUnaryPartition_of_recovery F minusOne hm hF fD (defD q)
        moving i (pos q.val.1) q.val.1.property fixesD detD
      intro C₁ D₁ g d h
      exact ih (moving.erase i) (Finset.erase_ssubset hi) g d h

namespace PureFieldGraph

/-- Field tuples occurring in the source of a pure field graph. -/
@[expose] def domain (R : VF → VF → Prop) : Set (Fin n → K) :=
  {a | ∃ b, R (fieldTupleAssignment a) b}

/-- Field tuples occurring in the target of a pure field graph. -/
@[expose] def range (R : VF → VF → Prop) : Set (Fin n → K) :=
  domain (fun b a => R a b)

/-- The forward map of a pure field graph, extended by zero. -/
@[expose] def toFun (R : VF → VF → Prop) (a : Fin n → K) : Fin n → K := by
  classical
  exact if h : a ∈ domain R then h.choose .vf else 0

/-- The tuple map agrees with the graph at each related pair. -/
theorem toFun_eq {S : SortedSubstructure M₀} {R : VF → VF → Prop}
    (hR : PureFieldGraph S R) {a b : VF} (h : R a b) : toFun R (a .vf) = b .vf := by
  have ea : fieldTupleAssignment (a .vf) = a := fieldAssignment_ext fun _ => rfl
  have hm : a .vf ∈ domain R := ⟨b, ea.symm ▸ h⟩
  rw [toFun, dite_eq_left hm]
  exact congrFun (hR.functional hm.choose_spec (ea.symm ▸ h)) .vf

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A source tuple and its image always represent a pair in the graph. -/
theorem mem_toFun {R : VF → VF → Prop} {a : Fin n → K} (ha : a ∈ domain R) :
    R (fieldTupleAssignment a) (fieldTupleAssignment (toFun R a)) := by
  have e : fieldTupleAssignment (ha.choose .vf) = ha.choose := fieldAssignment_ext fun _ => rfl
  rw [toFun, dite_eq_left ha, e]
  exact ha.choose_spec

/-- The map of a pure field graph is a bijection between the source and target tuples. -/
theorem bijOn_toFun {S : SortedSubstructure M₀} {R : VF → VF → Prop}
    (hR : PureFieldGraph S R) : BijOn (toFun R) (domain R) (range R) := by
  refine ⟨fun a ha => ⟨fieldTupleAssignment a, mem_toFun ha⟩, ?_, ?_⟩
  · intro a ha b hb e
    exact congrFun
      (hR.injective (mem_toFun ha) (e ▸ mem_toFun hb)) .vf
  · rintro b ⟨a, hab⟩
    have ea : fieldTupleAssignment (a .vf) = a := fieldAssignment_ext fun _ => rfl
    have ha : a .vf ∈ domain R := ⟨fieldTupleAssignment b, ea.symm ▸ hab⟩
    exact ⟨a .vf, ha, hR.toFun_eq hab⟩

/-- In the domain of a composite graph, the tuple map composes the individual maps. -/
theorem toFun_comp {S : SortedSubstructure M₀} {Q T : VF → VF → Prop}
    (hQ : PureFieldGraph S Q) (hT : PureFieldGraph S T) {a : Fin n → K}
    (ha : a ∈ domain (fun a c => ∃ b, Q a b ∧ T b c)) :
    toFun (fun a c => ∃ b, Q a b ∧ T b c) a = toFun T (toFun Q a) := by
  obtain ⟨c, b, hab, hbc⟩ := ha
  have e : toFun Q a = b .vf := hQ.toFun_eq hab
  rw [e, hT.toFun_eq hbc]
  exact (hQ.comp hT).toFun_eq ⟨b, hab, hbc⟩

/-- The tuple map of the inverse graph is a left inverse on the source. -/
theorem leftInvOn_toFun {S : SortedSubstructure M₀} {R : VF → VF → Prop}
    (hR : PureFieldGraph S R) : LeftInvOn (toFun (fun b a => R a b)) (toFun R) (domain R) :=
  fun _ ha => hR.swap.toFun_eq (mem_toFun ha)

/-- The tuple domain of a pure field graph is definable. -/
theorem domain_definable {S : SortedSubstructure M₀} {R : VF → VF → Prop}
    (hR : PureFieldGraph S R) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
      (fun a _ => a ∈ domain R) := by
  have hU : SortedDefinableOver M₀ S.carrier (univ : Set VF) :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => mem_univ _⟩⟩
  refine (set_mixedPred (hR.definable.preimage hU)).congr fun _ _ => ?_
  exact ⟨fun ⟨b, _, hb⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨b, trivial, hb⟩⟩

/-- The tuple range of a pure field graph is definable. -/
theorem range_definable {S : SortedSubstructure M₀} {R : VF → VF → Prop}
    (hR : PureFieldGraph S R) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
      (fun a _ => a ∈ range R) :=
  hR.swap.domain_definable

/-- The graph of the tuple map restricted to its domain is definable. -/
theorem toFun_partial_definable {S : SortedSubstructure M₀} {R : VF → VF → Prop}
    (hR : PureFieldGraph S R) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
      (fun v _ => v ∘ Sum.inl ∈ domain R ∧ v ∘ Sum.inr = toFun R (v ∘ Sum.inl)) := by
  refine (Section4.mixedPred_of_fieldRelation hR.definable).congr fun v t => ?_
  exact ⟨fun h => ⟨⟨_, h⟩, (hR.toFun_eq h).symm⟩,
    fun ⟨hv, h⟩ => h.symm ▸ mem_toFun hv⟩

/-- The total map of the pure field graph has a definable graph. -/
theorem toFun_definable {S : SortedSubstructure M₀} {R : VF → VF → Prop}
    (hR : PureFieldGraph S R) {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
      (fun v _ => v ∘ Sum.inr = toFun R (v ∘ Sum.inl)) := by
  have hd := hR.domain_definable.comap (I' := Fin n ⊕ Fin n) Sum.inl (id : Empty → Empty)
  have hz : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
      (fun v _ => v ∘ Sum.inr = 0) :=
    (MixedPred.iInter fun i : Fin n => MixedPred.eq_zero hF (.inr i)).congr
      fun _ _ => funext_iff.symm
  refine (hR.toFun_partial_definable.or (hd.not.and hz)).congr fun v t => ?_
  by_cases h : v ∘ Sum.inl ∈ domain R
  · simp only [h, true_and, not_true_eq_false, false_and, or_false]
  · have he : toFun R (v ∘ Sum.inl) = 0 := dite_eq_right h
    simp only [h, false_and, not_false_eq_true, true_and, false_or, he]

end PureFieldGraph

/-- A definable tuple bijection defines an isomorphism of pure field assignments. -/
theorem exists_pureGraphIso {S : SortedSubstructure M₀} {A B : Set (Fin n → K)}
    {f : (Fin n → K) → Fin n → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
      (fun v _ => v ∘ Sum.inl ∈ A ∧ v ∘ Sum.inr = f (v ∘ Sum.inl)))
    (hb : BijOn f A B) :
    ∃ F : MixedGraphIso M₀ S {a : VF | a .vf ∈ A} {b : VF | b .vf ∈ B},
      ∀ a b, pureGraph F a b ↔ a .vf ∈ A ∧ b .vf = f (a .vf) := by
  let e (D : Set (Fin n → K)) : {a : VF | a .vf ∈ D} ≃ D :=
    ⟨fun a => ⟨a.val .vf, a.property⟩, fun a => ⟨fieldTupleAssignment a.val, a.property⟩,
      fun a => Subtype.ext (fieldAssignment_ext fun _ => rfl), fun _ => rfl⟩
  let iso := (e A).trans ((hb.equiv f).trans (e B).symm)
  have eq a b : (∃ ha : a ∈ {a : VF | a .vf ∈ A}, (iso ⟨a, ha⟩).val = b) ↔
      a .vf ∈ A ∧ b .vf = f (a .vf) := by
    exact ⟨fun ⟨ha, he⟩ => ⟨ha, (congrFun he .vf).symm⟩,
      fun ⟨ha, he⟩ => ⟨ha, fieldAssignment_ext fun i => (congrFun he i).symm⟩⟩
  have hgraph := PureFieldGraph.of_mixedPred (R := fun a b => a ∈ A ∧ b = f a) hf
  exact ⟨⟨iso, hgraph.congr fun a b => (eq a b).symm⟩, eq⟩


attribute [local instance] Preorder.topology

/-- A graph is regular where its forward and inverse tuple maps have strict partials on
interior points and the forward Jacobian is nonzero. -/
@[expose] def PureFieldGraph.RegularAt (R : VF → VF → Prop) (a : Fin n → K) : Prop :=
  a ∈ interior (PureFieldGraph.domain R) ∧
  PureFieldGraph.toFun R a ∈ interior (PureFieldGraph.range R) ∧
    ∃ Df Dg, HasStrictPartialsAt (PureFieldGraph.toFun R) a Df ∧
      HasStrictPartialsAt (PureFieldGraph.toFun (fun b a => R a b))
          (PureFieldGraph.toFun R a) Dg ∧ Df.det ≠ 0

/-- A definable pure field graph is regular outside a definable set of empty interior. -/
theorem PureFieldGraph.exists_regularLocus {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {R : VF → VF → Prop} (hR : PureFieldGraph S R) :
    ∃ N : Set (Fin n → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun a _ => a ∈ N) ∧
      interior N = ∅ ∧
      ∀ a ∈ PureFieldGraph.domain R, a ∉ N → PureFieldGraph.RegularAt R a :=
  exists_pureField_regularLocus Idim hR.domain_definable hR.range_definable
    hR.toFun_partial_definable hR.bijOn_toFun hR.leftInvOn_toFun

/-- A sequence of relatively unary graph factors with regular steps and prefix maps on
the indicated source. Each successive constructor appends one factor. -/
inductive RegularPureUnaryPath (S : SortedSubstructure M₀) (D : Set (Fin n → K)) :
    (VF → VF → Prop) → Prop
  | base {Q : VF → VF → Prop} (graph : PureFieldGraph S Q)
      (fixes : ∀ a ∈ D, PureFieldGraph.toFun Q a = a)
      (reg : ∀ a ∈ D, PureFieldGraph.RegularAt Q a) : RegularPureUnaryPath S D Q
  | snoc {Q T : VF → VF → Prop} (path : RegularPureUnaryPath S D Q)
      (graph : PureFieldGraph S T) (i : Option (Fin n))
      (fixes : ∀ a b, T a b → ∀ j, some j ≠ i → b .vf j = a .vf j)
      (stepReg : ∀ a ∈ D, PureFieldGraph.RegularAt T (PureFieldGraph.toFun Q a))
      (reg : ∀ a ∈ D, PureFieldGraph.RegularAt (fun a c => ∃ b, Q a b ∧ T b c) a) :
      RegularPureUnaryPath S D (fun a c => ∃ b, Q a b ∧ T b c)

namespace RegularPureUnaryPath

/-- The final prefix is a definable pure field bijection. -/
theorem graph {S : SortedSubstructure M₀} {D : Set (Fin n → K)} {Q : VF → VF → Prop}
    (h : RegularPureUnaryPath S D Q) : PureFieldGraph S Q := by
  induction h with
  | base hQ _ _ => exact hQ
  | snoc _ hT _ _ _ _ ih => exact ih.comp hT

/-- The final prefix is regular on the whole indicated source. -/
theorem regular {S : SortedSubstructure M₀} {D : Set (Fin n → K)} {Q : VF → VF → Prop}
    (h : RegularPureUnaryPath S D Q) : ∀ a ∈ D, PureFieldGraph.RegularAt Q a := by
  cases h with
  | base _ _ hreg => exact hreg
  | snoc _ _ _ _ _ hreg => exact hreg

/-- A regular unary path remains regular on any smaller source. -/
theorem mono {S : SortedSubstructure M₀} {D D' : Set (Fin n → K)} {Q : VF → VF → Prop}
    (h : RegularPureUnaryPath S D Q) (hsub : D' ⊆ D) : RegularPureUnaryPath S D' Q := by
  induction h with
  | base hQ hfix hreg =>
    exact .base hQ (fun a ha => hfix a (hsub ha)) (fun a ha => hreg a (hsub ha))
  | snoc _ hT i hfix hstep hreg ih =>
    exact .snoc ih hT i hfix (fun a ha => hstep a (hsub ha)) fun a ha => hreg a (hsub ha)

end RegularPureUnaryPath

/-- A point in the domain of a composite can be evaluated at each factor. -/
theorem PureFieldGraph.mem_domain_comp {S : SortedSubstructure M₀} {Q T : VF → VF → Prop}
    (hQ : PureFieldGraph S Q) {a : Fin n → K}
    (ha : a ∈ PureFieldGraph.domain (fun a c => ∃ b, Q a b ∧ T b c)) :
    a ∈ PureFieldGraph.domain Q ∧ PureFieldGraph.toFun Q a ∈ PureFieldGraph.domain T := by
  obtain ⟨c, b, hab, hbc⟩ := ha
  have he : fieldTupleAssignment (PureFieldGraph.toFun Q a) = b :=
    fieldAssignment_ext fun i => congrFun (hQ.toFun_eq hab) i
  exact ⟨⟨b, hab⟩, c, he.symm ▸ hbc⟩

/-- A single appended step and its new prefix are regular off a definable exceptional set. -/
private theorem exists_regularPureUnaryPath_snoc {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {Q T : VF → VF → Prop} (hQ : PureFieldGraph S Q)
    (hT : PureFieldGraph S T) (i : Option (Fin n))
    (hfix : ∀ a b, T a b → ∀ j, some j ≠ i → b .vf j = a .vf j) :
    ∃ N : Set (Fin n → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun a _ => a ∈ N) ∧
      interior N = ∅ ∧ ∀ D ⊆ PureFieldGraph.domain (fun a c => ∃ b, Q a b ∧ T b c) \ N,
        RegularPureUnaryPath S D Q →
        RegularPureUnaryPath S D (fun a c => ∃ b, Q a b ∧ T b c) := by
  obtain ⟨N₁, hN₁, hi₁, hreg₁⟩ := (hQ.comp hT).exists_regularLocus Idim
  obtain ⟨N₂, hN₂, hi₂, hreg₂⟩ := hT.exists_regularLocus Idim
  obtain ⟨hN₂', hi₂'⟩ := pureField_preimage_of_interior_eq_empty Idim.toVFDimensionInputs
    hQ.domain_definable hQ.range_definable hQ.toFun_partial_definable hQ.bijOn_toFun hN₂ hi₂
  refine ⟨N₁ ∪ {a | a ∈ PureFieldGraph.domain Q ∧ PureFieldGraph.toFun Q a ∈ N₂},
    hN₁.or hN₂', pureField_union_interior_eq_empty Idim.toVFDimensionInputs hN₁ hN₂' hi₁ hi₂',
    ?_⟩
  intro D hD h
  refine .snoc h hT i hfix (fun a ha => ?_) (fun a ha => ?_)
  · obtain ⟨hQa, hTa⟩ := hQ.mem_domain_comp (hD ha).1
    exact hreg₂ _ hTa (fun hb => (hD ha).2 (Or.inr ⟨hQa, hb⟩))
  · exact hreg₁ a (hD ha).1 (fun hb => (hD ha).2 (Or.inl hb))

/-- After a definable exceptional set is removed, a pure unary chain may be appended to
a regular path sharing a prefix starting on the same source. -/
theorem PureUnaryChain.exists_regularPath_append {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {T Q : VF → VF → Prop} (h : PureUnaryChain S T)
    (hQ : PureFieldGraph S Q) :
    ∃ N : Set (Fin n → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun a _ => a ∈ N) ∧
      interior N = ∅ ∧ ∀ D ⊆ PureFieldGraph.domain (fun a c => ∃ b, Q a b ∧ T b c) \ N,
        RegularPureUnaryPath S D Q →
        RegularPureUnaryPath S D (fun a c => ∃ b, Q a b ∧ T b c) := by
  induction h generalizing Q with
  | fixed hT hfix =>
    exact exists_regularPureUnaryPath_snoc Idim hQ hT none
      (fun a b hab j _ => congrFun (congrFun (hfix a b hab) .vf) j)
  | unary hT i hfix =>
    exact exists_regularPureUnaryPath_snoc Idim hQ hT (some i)
      (fun a b hab j hj => hfix a b hab j (fun e => hj (congrArg some e)))
  | @trans R T hR hT ihR ihT =>
    obtain ⟨N₁, hN₁, hi₁, happ₁⟩ := ihR hQ
    obtain ⟨N₂, hN₂, hi₂, happ₂⟩ := ihT (hQ.comp hR.graph)
    refine ⟨N₁ ∪ N₂, hN₁.or hN₂,
      pureField_union_interior_eq_empty Idim.toVFDimensionInputs hN₁ hN₂ hi₁ hi₂, ?_⟩
    intro D hD hpath
    have hrel : (fun a c => ∃ b, Q a b ∧ ∃ d, R b d ∧ T d c) =
        (fun a c => ∃ d, (∃ b, Q a b ∧ R b d) ∧ T d c) := by
      ext a c
      exact ⟨fun ⟨b, hab, d, hbd, hdc⟩ => ⟨d, ⟨b, hab, hbd⟩, hdc⟩,
        fun ⟨d, ⟨b, hab, hbd⟩, hdc⟩ => ⟨b, hab, d, hbd, hdc⟩⟩
    rw [hrel] at hD ⊢
    apply happ₂ D (fun a ha => ⟨(hD ha).1, fun h' => (hD ha).2 (Or.inr h')⟩)
    apply happ₁ D ?_ hpath
    intro a ha
    obtain ⟨⟨c, b, hQa, hRc⟩, hn⟩ := hD ha
    exact ⟨⟨b, hQa⟩, fun hn' => hn (Or.inl hn')⟩

/-- A pure unary chain is regular on its domain off a definable set of empty interior. -/
theorem PureUnaryChain.exists_regularPath {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {R : VF → VF → Prop} (h : PureUnaryChain S R) :
    ∃ N : Set (Fin n → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun a _ => a ∈ N) ∧
      interior N = ∅ ∧ ∀ D ⊆ PureFieldGraph.domain R \ N, RegularPureUnaryPath S D R := by
  have hId : PureFieldGraph S (fun a b : VF => a = b) :=
    ⟨DefinableRelation.diagonal, fun h h' => h.symm.trans h', fun h h' => h.trans h'.symm⟩
  obtain ⟨N₁, hN₁, hi₁, hpath⟩ := h.exists_regularPath_append Idim hId
  obtain ⟨N₂, hN₂, hi₂, hreg⟩ := hId.exists_regularLocus Idim
  refine ⟨N₁ ∪ N₂, hN₁.or hN₂,
    pureField_union_interior_eq_empty Idim.toVFDimensionInputs hN₁ hN₂ hi₁ hi₂, ?_⟩
  have he : (fun a c => ∃ b : VF, a = b ∧ R b c) = R := by
    ext a c
    exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨a, rfl, h⟩⟩
  rw [he] at hpath
  intro D hD
  apply hpath D (fun a ha => ⟨(hD ha).1, fun hn => (hD ha).2 (Or.inl hn)⟩)
  refine .base hId (fun a _ => hId.toFun_eq (a := fieldTupleAssignment a) rfl) ?_
  exact fun a ha => hreg a ⟨fieldTupleAssignment a, rfl⟩ (fun hn => (hD ha).2 (Or.inr hn))

/-- The pure field tuples over a fixed-base definable RV set are definable. -/
theorem mixedPred_pureField_lift {S : SortedSubstructure M₀} {W : Set (Fin n → RV0 O)}
    (hW : isRVSet M₀ S W) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
      (fun a _ => rv O ∘ a ∈ W) := by
  have h₁ := mixedPred_of_isRVSet (I := Fin n) hW (id : Fin n → Fin n)
  have h₂ := MixedPred.iInter
    (fun i : Fin n => mixedPred_rv_eq (S := S) i i)
  have h := (h₁.and h₂).comap (Sum.inl : Fin n → Fin n ⊕ Empty)
    (Sum.inr : Fin n → Empty ⊕ Fin n)
  refine (MixedPred.exists_mixed (I := Fin n) (R := Empty) (Y := Empty) (Z := Fin n) h).congr ?_
  intro a t
  change (∃ _ : Empty → K, ∃ r : Fin n → RV0 O,
    r ∈ W ∧ ∀ i : Fin n, r i = rv O (a i)) ↔ rv O ∘ a ∈ W
  exact ⟨fun ⟨_, r, hr, he⟩ => (funext he : r = rv O ∘ a) ▸ hr,
    fun h => ⟨Empty.elim, rv O ∘ a, h, fun _ => rfl⟩⟩

/-- Outside an RV-small exception, a definable field lift factors on each member of a
finite definable label partition through a regular pure unary path. -/
theorem exists_regularPureUnary_lift_partition {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀) {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {W Z : Set (Fin n → RV0 O)} (hW : isRVSet M₀ S W) (hWnz : ∀ u ∈ W, ∀ i, u i ≠ 0)
    {g : (Fin n → K) → Fin n → K}
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
      (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl)))
    (hbij : BijOn g {a | rv O ∘ a ∈ W} {a | rv O ∘ a ∈ Z}) :
    ∃ X : Set (Fin n → RV0 O), isRVSet M₀ S X ∧ X ⊆ W ∧ RVDimLT O X n ∧
      ∃ (q : ℕ) (Q : Fin q → Set (Fin n → RV0 O)),
        (∀ i, isRVSet M₀ S (Q i)) ∧ (∀ i, Q i ⊆ W \ X) ∧
        Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧ (⋃ i, Q i) = W \ X ∧
        ∀ i, ∃ R : VF → VF → Prop,
          RegularPureUnaryPath S {a | rv O ∘ a ∈ Q i} R ∧
          EqOn (PureFieldGraph.toFun R) g {a | rv O ∘ a ∈ Q i} := by
  let A : Set VF := {a | rv O ∘ a .vf ∈ W}
  have hA : SortedDefinableOver M₀ S.carrier A := mixedPred_pureField_lift hW
  obtain ⟨f, hf⟩ := exists_pureGraphIso
    (((mixedPred_pureField_lift hW).comap Sum.inl (id : Empty → Empty)).and hg) hbij
  obtain ⟨ι, hι, D, hD, hDA, hdisj, hcov, hchain⟩ :=
    pureUnaryPartition_of_mixedGraphIso Idim.recovery Pin f hA
  let := Fintype.ofFinite ι
  let q := Fintype.card ι
  let e := (Fintype.equivFin ι).symm
  let R (i : Fin q) (a b : VF) := pureGraph f a b ∧ a ∈ D (e i)
  let T (i : Fin q) : Set (Fin n → K) := {a | fieldTupleAssignment a ∈ D (e i)}
  have hT i : MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
      (fun a _ => a ∈ T i) := PureFieldGraph.set_mixedPred (hD (e i))
  have hparts i := (hchain (e i)).exists_regularPath Idim
  choose N hN hi hpath using hparts
  have hbound i := exists_rv_boundary_exception Lin (hT i)
  choose B hB hBk htrans using hbound
  let rvT (a : Fin n → K) := rv O ∘ a
  let Y (i : Fin q) := W ∩ (rvT '' N i)
  have hY i : isRVSet M₀ S (Y i) := isRVSet_inter hW (isRVSet_rv_image_of_mixedPred (hN i))
  have hYk i : RVDimLT O (Y i) n :=
    rvDimLT_rv_image_of_interior_eq_empty Lin hc0 hc (hN i) (hi i) hWnz
  let Bad (i : Fin q) := B i ∪ Y i
  have hBad i : isRVSet M₀ S (Bad i) := SortedDefinableOver.union (hB i) (hY i)
  have hBadk i : RVDimLT O (Bad i) n := rvDimLT_union laws (hB i) (hY i) (hBk i) (hYk i)
  let X := W ∩ ⋃ i, Bad i
  have hX : isRVSet M₀ S X := isRVSet_inter hW (isRVSet_iUnion hBad)
  let Q (i : Fin q) := rvT '' T i \ X
  have hQ i : isRVSet M₀ S (Q i) :=
    isRVSet_inter (isRVSet_rv_image_of_mixedPred (hT i)) (isRVSet_compl hX)
  have hQW i : Q i ⊆ W \ X := by
    rintro u ⟨⟨a, ha, rfl⟩, hu⟩
    exact ⟨hDA (e i) ha, hu⟩
  have hBnot {i : Fin q} {u : Fin n → RV0 O} (hu : u ∈ W \ X) : u ∉ B i :=
    fun huB => hu.2 ⟨hu.1, mem_iUnion.mpr ⟨i, Or.inl huB⟩⟩
  have hQall {i : Fin q} {a : Fin n → K} (ha : rvT a ∈ Q i) : a ∈ T i := by
    obtain ⟨b, hb, he⟩ := ha.1
    have hn : rvT b ∉ B i := by
      rw [he]
      exact hBnot (hQW i ha)
    exact htrans i b a he hn hb
  refine ⟨X, hX, inter_subset_left, RVDimLT.mono O (rvDimLT_iUnion laws Bad hBad hBadk)
    inter_subset_right, q, Q, hQ, hQW, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro u ⟨⟨a, ha, rfl⟩, hx⟩ huj
    exact Set.disjoint_left.mp (hdisj (fun e' => hij (e.injective e'))) ha (hQall huj)
  · ext u
    rw [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => hQW i hi, fun hu => ?_⟩
    choose a ha using fun i => rv_surjective O (u i)
    have e₀ : rvT a = u := funext ha
    have ha' : fieldTupleAssignment a ∈ A := by
      change rvT a ∈ W
      rw [e₀]
      exact hu.1
    have hm : fieldTupleAssignment a ∈ ⋃ i, D i := hcov.symm ▸ ha'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact ⟨e.symm i, ⟨a, show fieldTupleAssignment a ∈ D (e (e.symm i)) by
      rw [e.apply_symm_apply]; exact hi, e₀⟩, hu.2⟩
  · intro i
    refine ⟨R i, hpath i _ (fun a ha => ?_), ?_⟩
    · have hgR : pureGraph f (fieldTupleAssignment a) (fieldTupleAssignment (g a)) :=
        (hf _ _).2 ⟨(hQW i ha).1, rfl⟩
      exact ⟨⟨_, hgR, hQall ha⟩, fun hNa =>
        (hQW i ha).2 ⟨(hQW i ha).1, mem_iUnion.mpr ⟨i,
          Or.inr ⟨(hQW i ha).1, a, hNa, rfl⟩⟩⟩⟩
    · intro a ha
      have hgR : pureGraph f (fieldTupleAssignment a) (fieldTupleAssignment (g a)) :=
        (hf _ _).2 ⟨(hQW i ha).1, rfl⟩
      exact ((hchain (e i)).graph).toFun_eq ⟨hgR, hQall ha⟩

section PassiveCoordinates

variable {d m k : ℕ}

local notation "VF[" l "]" => fieldAssignment l (CanonicalSort O)

/-- Apply a map to the left block of a field tuple while fixing the right block. -/
@[expose] def passiveMap (e : Fin d ⊕ Fin m ≃ Fin k) (f : (Fin d → K) → Fin d → K)
    (a : Fin k → K) : Fin k → K :=
  Sum.elim (f (a ∘ e ∘ Sum.inl)) (a ∘ e ∘ Sum.inr) ∘ e.symm

/-- The graph extension fixes every coordinate outside the active block. -/
@[expose] def PureFieldGraph.passive (e : Fin d ⊕ Fin m ≃ Fin k) (R : VF[d] → VF[d] → Prop)
    (a b : VF[k]) : Prop :=
  R (fieldTupleAssignment (a .vf ∘ e ∘ Sum.inl)) (fieldTupleAssignment (b .vf ∘ e ∘ Sum.inl)) ∧
    b .vf ∘ e ∘ Sum.inr = a .vf ∘ e ∘ Sum.inr

/-- The graph extended by passive coordinates is again a pure field bijection. -/
theorem PureFieldGraph.graph_passive {S : SortedSubstructure M₀}
    (e : Fin d ⊕ Fin m ≃ Fin k) {R : VF[d] → VF[d] → Prop} (hR : PureFieldGraph S R) :
    PureFieldGraph S (PureFieldGraph.passive e R) := by
  have hl := (Section4.mixedPred_of_fieldRelation hR.definable).comap
    (Sum.elim (Sum.inl ∘ e ∘ Sum.inl) (Sum.inr ∘ e ∘ Sum.inl) :
      Fin d ⊕ Fin d → Fin k ⊕ Fin k) (id : Empty → Empty)
  have hr : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun a _ => (a ∘ Sum.inr) ∘ e ∘ Sum.inr = (a ∘ Sum.inl) ∘ e ∘ Sum.inr) :=
    (MixedPred.iInter fun j : Fin m =>
      MixedPred.eq_vf (Sum.inr (e (.inr j))) (Sum.inl (e (.inr j)))).congr
      fun _ _ => funext_iff.symm
  refine ⟨PureFieldGraph.of_mixedPred (R := fun a b =>
    R (fieldTupleAssignment (a ∘ e ∘ Sum.inl)) (fieldTupleAssignment (b ∘ e ∘ Sum.inl)) ∧
      b ∘ e ∘ Sum.inr = a ∘ e ∘ Sum.inr) ((hl.and hr).congr fun _ _ => Iff.rfl), ?_, ?_⟩
  · intro a b c hb hc
    apply fieldAssignment_ext
    intro i
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · exact congrFun (congrFun (hR.functional hb.1 hc.1) .vf) i
    · exact congrFun (hb.2.trans hc.2.symm) i
  · intro a b c ha hb
    apply fieldAssignment_ext
    intro i
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · exact congrFun (congrFun (hR.injective ha.1 hb.1) .vf) i
    · exact congrFun (ha.2.symm.trans hb.2) i

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A graph with passive coordinates has the cylinder over the original domain as its domain. -/
theorem PureFieldGraph.domain_passive (e : Fin d ⊕ Fin m ≃ Fin k)
    (R : VF[d] → VF[d] → Prop) :
    PureFieldGraph.domain (PureFieldGraph.passive e R) =
      (fun a : Fin k → K => a ∘ e ∘ Sum.inl) ⁻¹' PureFieldGraph.domain R := by
  ext a
  constructor
  · rintro ⟨b, hb, _⟩
    exact ⟨fieldTupleAssignment (b .vf ∘ e ∘ Sum.inl), hb⟩
  · rintro ⟨b, hb⟩
    let b' := fieldTupleAssignment (Sum.elim (b .vf) (a ∘ e ∘ Sum.inr) ∘ e.symm)
    have hleft : fieldTupleAssignment (b' .vf ∘ e ∘ Sum.inl) = b :=
      fieldAssignment_ext fun i => by simp [b', fieldTupleAssignment, Function.comp_def]
    refine ⟨b', ?_, ?_⟩
    · change R (fieldTupleAssignment (a ∘ e ∘ Sum.inl))
        (fieldTupleAssignment (b' .vf ∘ e ∘ Sum.inl))
      rw [hleft]
      exact hb
    · funext j
      simp [b', fieldTupleAssignment, Function.comp_def]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Extending by passive coordinates commutes with interchanging the arguments of the graph. -/
theorem PureFieldGraph.passive_swap (e : Fin d ⊕ Fin m ≃ Fin k) (R : VF[d] → VF[d] → Prop) :
    PureFieldGraph.passive e (fun b a => R a b) = fun b a => PureFieldGraph.passive e R a b := by
  ext b a
  exact and_congr_right fun _ => eq_comm

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The target of a graph with passive coordinates is the cylinder over its original range. -/
theorem PureFieldGraph.range_passive (e : Fin d ⊕ Fin m ≃ Fin k)
    (R : VF[d] → VF[d] → Prop) :
    PureFieldGraph.range (PureFieldGraph.passive e R) =
      (fun a : Fin k → K => a ∘ e ∘ Sum.inl) ⁻¹' PureFieldGraph.range R := by
  rw [PureFieldGraph.range, ← PureFieldGraph.passive_swap, PureFieldGraph.domain_passive]
  rfl

/-- The tuple map of a graph with passive coordinates acts by the original map on the left block. -/
theorem PureFieldGraph.toFun_passive {S : SortedSubstructure M₀}
    (e : Fin d ⊕ Fin m ≃ Fin k) {R : VF[d] → VF[d] → Prop} (hR : PureFieldGraph S R)
    {a : Fin k → K} (ha : a ∘ e ∘ Sum.inl ∈ PureFieldGraph.domain R) :
    PureFieldGraph.toFun (PureFieldGraph.passive e R) a =
      passiveMap e (PureFieldGraph.toFun R) a := by
  let b : VF[k] := fieldTupleAssignment (passiveMap e (PureFieldGraph.toFun R) a)
  have hleft : b .vf ∘ e ∘ Sum.inl = PureFieldGraph.toFun R (a ∘ e ∘ Sum.inl) := by
    funext i
    simp [b, fieldTupleAssignment, passiveMap, Function.comp_def]
  have hright : b .vf ∘ e ∘ Sum.inr = a ∘ e ∘ Sum.inr := by
    funext i
    simp [b, fieldTupleAssignment, passiveMap, Function.comp_def]
  apply (hR.graph_passive e).toFun_eq (a := fieldTupleAssignment a) (b := b)
  exact ⟨by rw [hleft]; exact PureFieldGraph.mem_toFun ha, hright⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Extending a composition by passive coordinates preserves its factorization. -/
theorem PureFieldGraph.passive_comp (e : Fin d ⊕ Fin m ≃ Fin k)
    (Q T : VF[d] → VF[d] → Prop) :
    PureFieldGraph.passive e (fun a c => ∃ b, Q a b ∧ T b c) =
      fun a c => ∃ b, PureFieldGraph.passive e Q a b ∧ PureFieldGraph.passive e T b c := by
  ext a c
  constructor
  · rintro ⟨⟨b, hab, hbc⟩, hright⟩
    let b' := fieldTupleAssignment (Sum.elim (b .vf) (a .vf ∘ e ∘ Sum.inr) ∘ e.symm)
    have h₁ : fieldTupleAssignment (b' .vf ∘ e ∘ Sum.inl) = b :=
      fieldAssignment_ext fun i => by simp [b', fieldTupleAssignment, Function.comp_def]
    have h₂ : b' .vf ∘ e ∘ Sum.inr = a .vf ∘ e ∘ Sum.inr := by
      funext i
      simp [b', fieldTupleAssignment, Function.comp_def]
    exact ⟨b', ⟨h₁.symm ▸ hab, h₂⟩, ⟨h₁.symm ▸ hbc, hright.trans h₂.symm⟩⟩
  · rintro ⟨b, ⟨hab, h₁⟩, hbc, h₂⟩
    exact ⟨⟨_, hab, hbc⟩, h₂.trans h₁⟩

/-- The strict partials of a map with passive coordinates have the original matrix and an
identity matrix on the diagonal. -/
theorem hasStrictPartialsAt_passiveMap (e : Fin d ⊕ Fin m ≃ Fin k)
    {f : (Fin d → K) → Fin d → K} {a : Fin k → K} {A : Matrix (Fin d) (Fin d) K}
    (h : HasStrictPartialsAt f (a ∘ e ∘ Sum.inl) A) :
    HasStrictPartialsAt (passiveMap e f) a
      ((Matrix.fromBlocks A 0 0 (1 : Matrix (Fin m) (Fin m) K)).submatrix e.symm e.symm) := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, hest⟩ := h ε hε
  refine ⟨δ, hδ, fun p hp idx u hu out => ?_⟩
  let q := p ∘ e ∘ Sum.inl
  obtain ⟨i | i, rfl⟩ := e.surjective idx <;> obtain ⟨j | j, rfl⟩ := e.surjective out
  · have he : Function.update p (e (.inl i)) u ∘ e ∘ Sum.inl = Function.update q i u := by
      funext r
      simp [Function.comp_def, Function.update_apply, q]
    simp only [passiveMap, Function.comp_apply, e.symm_apply_apply, Sum.elim_inl,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
    rw [he]
    exact hest q (fun r => hp (e (.inl r))) i u hu j
  · simpa [passiveMap, Function.comp_def, Function.update_apply] using
      mul_nonneg hε.le (abs_nonneg (u - p (e (.inl i))))
  · have he : Function.update p (e (.inr i)) u ∘ e ∘ Sum.inl = q := by
      funext r
      simp [Function.comp_def, q]
    simp only [passiveMap, Function.comp_apply, e.symm_apply_apply, Sum.elim_inl,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [he]
    simpa [q] using mul_nonneg hε.le (abs_nonneg (u - p (e (.inr i))))
  · by_cases eij : j = i
    · subst j
      simpa [passiveMap, Function.comp_def, Matrix.one_apply] using
        mul_nonneg hε.le (abs_nonneg (u - p (e (.inr i))))
    · simpa [passiveMap, Function.comp_def, Function.update_apply, Matrix.one_apply, eij] using
        mul_nonneg hε.le (abs_nonneg (u - p (e (.inr i))))

/-- Regularity of a pure field graph is preserved by adding passive coordinates. -/
theorem PureFieldGraph.regularAt_passive {S : SortedSubstructure M₀}
    (e : Fin d ⊕ Fin m ≃ Fin k) {R : VF[d] → VF[d] → Prop} (hR : PureFieldGraph S R)
    {a : Fin k → K} (h : PureFieldGraph.RegularAt R (a ∘ e ∘ Sum.inl)) :
    PureFieldGraph.RegularAt (PureFieldGraph.passive e R) a := by
  have : OrderTopology K := ⟨rfl⟩
  let proj (a : Fin k → K) := a ∘ e ∘ Sum.inl
  have hcont : Continuous proj := continuous_pi fun i => continuous_apply (e (.inl i))
  obtain ⟨hD, hA, A, B, hA', hB', hAnz⟩ := h
  have hU : IsOpen (proj ⁻¹' interior (PureFieldGraph.domain R)) := isOpen_interior.preimage hcont
  have hV : IsOpen (proj ⁻¹' interior (PureFieldGraph.range R)) := isOpen_interior.preimage hcont
  have hf := hR.toFun_passive e (interior_subset hD)
  have hfa : proj (PureFieldGraph.toFun (PureFieldGraph.passive e R) a) =
      PureFieldGraph.toFun R (proj a) := by
    rw [hf]
    funext i
    simp [proj, passiveMap, Function.comp_def]
  have hb : PureFieldGraph.toFun (PureFieldGraph.passive e R) a ∈
      proj ⁻¹' interior (PureFieldGraph.range R) := by
    change proj _ ∈ interior (PureFieldGraph.range R)
    rw [hfa]
    exact hA
  obtain ⟨δ, hδ, hbox⟩ := IntegrationTCVF.Section3.exists_box_subset (hU.mem_nhds hD)
  obtain ⟨η, hη, hbox'⟩ := IntegrationTCVF.Section3.exists_box_subset (hV.mem_nhds hb)
  have h₁ : proj ⁻¹' interior (PureFieldGraph.domain R) ⊆
      PureFieldGraph.domain (PureFieldGraph.passive e R) := by
    rw [PureFieldGraph.domain_passive]
    exact preimage_mono interior_subset
  have h₂ : proj ⁻¹' interior (PureFieldGraph.range R) ⊆
      PureFieldGraph.range (PureFieldGraph.passive e R) := by
    rw [PureFieldGraph.range_passive]
    exact preimage_mono interior_subset
  let block (D : Matrix (Fin d) (Fin d) K) :=
    (Matrix.fromBlocks D 0 0 (1 : Matrix (Fin m) (Fin m) K)).submatrix e.symm e.symm
  refine ⟨interior_maximal h₁ hU hD, interior_maximal h₂ hV hb, block A, block B, ?_, ?_, ?_⟩
  · apply (hasStrictPartialsAt_passiveMap e hA').congr_nhds hδ
    intro y hy
    exact (hR.toFun_passive e (interior_subset (hbox y hy))).symm
  · have hB'' := hasStrictPartialsAt_passiveMap e (hfa ▸ hB')
    apply hB''.congr_nhds hη
    intro y hy
    rw [← PureFieldGraph.passive_swap]
    exact (hR.swap.toFun_passive e (interior_subset (hbox' y hy))).symm
  · change ((Matrix.fromBlocks A 0 0 (1 : Matrix (Fin m) (Fin m) K)).submatrix
      e.symm e.symm).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hAnz

/-- Keeping new coordinates passive takes a regular pure unary path to a regular path on
any source whose active projection lies in the original source. -/
theorem RegularPureUnaryPath.passive {S : SortedSubstructure M₀} (e : Fin d ⊕ Fin m ≃ Fin k)
    {D : Set (Fin d → K)} {D' : Set (Fin k → K)} {R : VF[d] → VF[d] → Prop}
    (h : RegularPureUnaryPath S D R) (hD : ∀ a ∈ D', a ∘ e ∘ Sum.inl ∈ D) :
    RegularPureUnaryPath S D' (PureFieldGraph.passive e R) := by
  induction h with
  | @base R hR hfix hreg =>
    refine .base (hR.graph_passive e) ?_ fun a ha => hR.regularAt_passive e (hreg _ (hD a ha))
    intro a ha
    rw [hR.toFun_passive e (interior_subset (hreg _ (hD a ha)).1)]
    funext j
    obtain ⟨j | j, rfl⟩ := e.surjective j
    · have he := hfix (a ∘ e ∘ Sum.inl) (hD a ha)
      simpa only [passiveMap, Function.comp_apply, e.symm_apply_apply, Sum.elim_inl] using
        congrFun he j
    · simp [passiveMap, Function.comp_def]
  | @snoc Q T hpath hT i hfix hstep hreg ih =>
    rw [PureFieldGraph.passive_comp]
    refine .snoc ih (hT.graph_passive e) (i.map (e ∘ Sum.inl)) ?_ ?_ ?_
    · intro a b hab j hj
      obtain ⟨j | j, rfl⟩ := e.surjective j
      · apply hfix _ _ hab.1 j
        rintro ⟨⟩
        exact hj rfl
      · exact congrFun hab.2 j
    · intro a ha
      have hQdom := interior_subset (hpath.regular _ (hD a ha)).1
      apply hT.regularAt_passive e
      rw [hpath.graph.toFun_passive e hQdom]
      have he : passiveMap e (PureFieldGraph.toFun Q) a ∘ e ∘ Sum.inl =
          PureFieldGraph.toFun Q (a ∘ e ∘ Sum.inl) := by
        funext j
        simp [passiveMap, Function.comp_def]
      rw [he]
      exact hstep _ (hD a ha)
    · intro a ha
      rw [← PureFieldGraph.passive_comp]
      exact (hpath.graph.comp hT).regularAt_passive e (hreg _ (hD a ha))

end PassiveCoordinates

/-- The domain of a composite consists of the points at which both factors are defined. -/
theorem PureFieldGraph.domain_comp {S : SortedSubstructure M₀} {Q T : VF → VF → Prop}
    (hQ : PureFieldGraph S Q) :
    PureFieldGraph.domain (fun a c => ∃ b, Q a b ∧ T b c) =
      {a | a ∈ PureFieldGraph.domain Q ∧ PureFieldGraph.toFun Q a ∈ PureFieldGraph.domain T} := by
  ext a
  exact ⟨hQ.mem_domain_comp, fun ⟨hQa, c, hTc⟩ => ⟨c, _, PureFieldGraph.mem_toFun hQa, hTc⟩⟩

/-- The composite of two pure graph maps regular at successive points is regular. -/
theorem PureFieldGraph.regularAt_comp {S : SortedSubstructure M₀} {Q T : VF → VF → Prop}
    (hQ : PureFieldGraph S Q) (hT : PureFieldGraph S T) {a : Fin n → K}
    (hrQ : PureFieldGraph.RegularAt Q a)
    (hrT : PureFieldGraph.RegularAt T (PureFieldGraph.toFun Q a)) :
    PureFieldGraph.RegularAt (fun a c => ∃ b, Q a b ∧ T b c) a := by
  have : OrderTopology K := ⟨rfl⟩
  let R : VF → VF → Prop := fun a c => ∃ b, Q a b ∧ T b c
  let f := PureFieldGraph.toFun Q
  let g := PureFieldGraph.toFun T
  let f' := PureFieldGraph.toFun (fun b a => Q a b)
  let g' := PureFieldGraph.toFun (fun b a => T a b)
  obtain ⟨ha, hb, A, A', hf, hf', hA⟩ := hrQ
  obtain ⟨hb', hc, B, B', hg, hg', hB⟩ := hrT
  have e : g' (g (f a)) = f a := hT.leftInvOn_toFun (interior_subset hb')
  let U := interior (PureFieldGraph.domain Q) ∩ f ⁻¹' interior (PureFieldGraph.domain T)
  let V := interior (PureFieldGraph.range T) ∩ g' ⁻¹' interior (PureFieldGraph.range Q)
  have hU : U ∈ 𝓝 a := inter_mem (isOpen_interior.mem_nhds ha)
    (hf.continuousAt (isOpen_interior.mem_nhds hb'))
  have hb'' : g' (g (f a)) ∈ interior (PureFieldGraph.range Q) := by
    rw [e]
    exact hb
  have hV : V ∈ 𝓝 (g (f a)) := inter_mem (isOpen_interior.mem_nhds hc)
    (hg'.continuousAt (isOpen_interior.mem_nhds hb''))
  have hU' : U ⊆ PureFieldGraph.domain R := by
    change U ⊆ PureFieldGraph.domain (fun a c => ∃ b, Q a b ∧ T b c)
    rw [hQ.domain_comp]
    exact fun _ hz => ⟨interior_subset hz.1, interior_subset hz.2⟩
  have he : (fun c a => R a c) = fun c a => ∃ b, T b c ∧ Q a b := by
    ext c a
    exact exists_congr fun _ => and_comm
  have hV' : V ⊆ PureFieldGraph.range R := by
    rw [PureFieldGraph.range, he, hT.swap.domain_comp]
    exact fun _ hz => ⟨interior_subset hz.1, interior_subset hz.2⟩
  have haR : a ∈ interior (PureFieldGraph.domain R) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset hU hU')
  have ea : PureFieldGraph.toFun R a = g (f a) := hQ.toFun_comp hT (interior_subset haR)
  have haR' : PureFieldGraph.toFun R a ∈ interior (PureFieldGraph.range R) := by
    rw [ea]
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hV hV')
  obtain ⟨δ, hδ, hbox⟩ := IntegrationTCVF.Section3.exists_box_subset hU
  obtain ⟨η, hη, hbox'⟩ := IntegrationTCVF.Section3.exists_box_subset hV
  refine ⟨haR, haR', B * A, A' * B', ?_, ?_, by rw [Matrix.det_mul]; exact mul_ne_zero hB hA⟩
  · apply (hasStrictPartialsAt_comp hf hg).congr_nhds hδ
    intro y hy
    exact (hQ.toFun_comp hT (hU' (hbox y hy))).symm
  · rw [ea, he]
    have hf'' : HasStrictPartialsAt f' (g' (g (f a))) A' := e.symm ▸ hf'
    apply (hasStrictPartialsAt_comp hg' hf'').congr_nhds hη
    intro y hy
    have hy' := hV' (hbox' y hy)
    rw [PureFieldGraph.range, he] at hy'
    exact (hT.swap.toFun_comp hQ.swap hy').symm

/-- Append one regular relatively unary or field-fixed graph to an existing path. -/
theorem RegularPureUnaryPath.snocRegular {S : SortedSubstructure M₀}
    {D : Set (Fin n → K)} {Q T : VF → VF → Prop} (h : RegularPureUnaryPath S D Q)
    (hT : PureFieldGraph S T) (i : Option (Fin n))
    (hfix : ∀ a b, T a b → ∀ j, some j ≠ i → b .vf j = a .vf j)
    (hreg : ∀ a ∈ D, PureFieldGraph.RegularAt T (PureFieldGraph.toFun Q a)) :
    RegularPureUnaryPath S D (fun a c => ∃ b, Q a b ∧ T b c) :=
  .snoc h hT i hfix hreg fun a ha => h.graph.regularAt_comp hT (h.regular a ha) (hreg a ha)

/-- The graph of an equivalence of pure field tuples. -/
@[expose] def PureFieldGraph.equivGraph (f : (Fin n → K) ≃ (Fin n → K)) (a b : VF) : Prop :=
  f (a .vf) = b .vf

/-- A definable tuple equivalence gives a pure field graph. -/
theorem PureFieldGraph.of_equiv {S : SortedSubstructure M₀}
    (f : (Fin n → K) ≃ (Fin n → K))
    (hf : DefinableRelation M₀ S.carrier (PureFieldGraph.equivGraph (O := O) f)) :
    PureFieldGraph S (PureFieldGraph.equivGraph f) := by
  refine ⟨hf, fun h h' => fieldAssignment_ext fun j => congrFun (h.symm.trans h') j,
    fun h h' => fieldAssignment_ext fun j => congrFun (f.injective (h.trans h'.symm)) j⟩

/-- The tuple map of the graph of an equivalence is the equivalence itself. -/
theorem PureFieldGraph.toFun_equiv {S : SortedSubstructure M₀}
    {f : (Fin n → K) ≃ (Fin n → K)} (h : PureFieldGraph S (PureFieldGraph.equivGraph f)) :
    PureFieldGraph.toFun (PureFieldGraph.equivGraph (O := O) f) = f := by
  funext a
  exact h.toFun_eq (a := fieldTupleAssignment a) (b := fieldTupleAssignment (f a)) rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Swapping the graph of an equivalence gives the graph of its inverse. -/
theorem PureFieldGraph.equivGraph_swap (f : (Fin n → K) ≃ (Fin n → K)) :
    (fun b a : VF => PureFieldGraph.equivGraph f a b) = PureFieldGraph.equivGraph f.symm := by
  ext a b
  change f (b .vf) = a .vf ↔ f.symm (a .vf) = b .vf
  constructor
  · intro h
    rw [← h, f.symm_apply_apply]
  · intro h
    rw [← h, f.apply_symm_apply]

/-- A definable equivalence with strict partials for itself and its inverse is regular. -/
theorem PureFieldGraph.regularAt_equiv {S : SortedSubstructure M₀}
    {f : (Fin n → K) ≃ (Fin n → K)} (h : PureFieldGraph S (PureFieldGraph.equivGraph f))
    {a : Fin n → K} {A B : Matrix (Fin n) (Fin n) K}
    (hA : HasStrictPartialsAt f a A) (hB : HasStrictPartialsAt f.symm (f a) B) :
    PureFieldGraph.RegularAt (PureFieldGraph.equivGraph (O := O) f) a := by
  classical
  have hSym : PureFieldGraph S (PureFieldGraph.equivGraph (O := O) f.symm) := by
    rw [← PureFieldGraph.equivGraph_swap (O := O) f]
    exact h.swap
  have hD : PureFieldGraph.domain (PureFieldGraph.equivGraph (O := O) f) = univ :=
    eq_univ_of_forall fun x => ⟨fieldTupleAssignment (f x), rfl⟩
  have hA' : PureFieldGraph.range (PureFieldGraph.equivGraph (O := O) f) = univ :=
    eq_univ_of_forall fun x => ⟨fieldTupleAssignment (f.symm x), f.apply_symm_apply x⟩
  have hId : HasStrictPartialsAt (id : (Fin n → K) → Fin n → K) a 1 :=
    hasStrictPartialsAt_of_components fun j => by
      have hj : (1 : Matrix (Fin n) (Fin n) K) j = fun i => if j = i then 1 else 0 := by
        funext i
        simp only [Matrix.one_apply]
      rw [hj]
      exact hasStrictScalarPartialsAt_coordinate a j
  have hcomp := hasStrictPartialsAt_comp hA hB
  have he : (f.symm : (Fin n → K) → Fin n → K) ∘ f = id :=
    funext f.symm_apply_apply
  rw [he] at hcomp
  have hMat : B * A = 1 := by
    ext j i
    exact (hcomp.hasOrderDerivativeAt_partial i j).unique (hId.hasOrderDerivativeAt_partial i j)
  have hDet := congrArg Matrix.det hMat
  rw [Matrix.det_mul, Matrix.det_one] at hDet
  have hAnz : A.det ≠ 0 := fun hn => by simp [hn] at hDet
  unfold PureFieldGraph.RegularAt
  rw [hD, hA', interior_univ, h.toFun_equiv, PureFieldGraph.equivGraph_swap, hSym.toFun_equiv]
  exact ⟨mem_univ _, mem_univ _, A, B, hA, hB, hAnz⟩

/-- A definable field tuple map with RV parameters composes with a pure tuple map. -/
theorem mixedPred_comp_tuple_maps_with_labels {S : SortedSubstructure M₀}
    {I J H R : Type} [Finite J]
    {f : (I → K) → (R → RV0 O) → J → K} {g : (J → K) → H → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ J) (R := R)
      (fun v t => v ∘ Sum.inr = f (v ∘ Sum.inl) t))
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := J ⊕ H) (R := Empty)
      (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ H) (R := R)
      (fun v t => v ∘ Sum.inr = g (f (v ∘ Sum.inl) t)) := by
  let left : I ⊕ J → (I ⊕ H) ⊕ J := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let right : J ⊕ H → (I ⊕ H) ⊕ J := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  refine (((hf.comap left id).and (hg.comap right Empty.elim)).exists_vf).congr fun v t => ?_
  change (∃ y : J → K, y = f (v ∘ Sum.inl) t ∧ v ∘ Sum.inr = g y) ↔ _
  exact ⟨fun ⟨_, rfl, he⟩ => he, fun he => ⟨_, rfl, he⟩⟩

/-- The definable graphs of two total pure field tuple maps compose. -/
theorem mixedPred_comp_tuple_maps {S : SortedSubstructure M₀} {I J H : Type} [Finite J]
    {f : (I → K) → J → K} {g : (J → K) → H → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ J) (R := Empty)
      (fun v _ => v ∘ Sum.inr = f (v ∘ Sum.inl)))
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := J ⊕ H) (R := Empty)
      (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ H) (R := Empty)
      (fun v _ => v ∘ Sum.inr = g (f (v ∘ Sum.inl))) :=
  Section4.mixedPred_comp_tuple_maps_with_labels (f := fun v _ => f v) hf hg

/-- Each coordinate of a definable pure tuple map has a definable scalar graph. -/
theorem mixedPred_component_of_tuple_map {S : SortedSubstructure M₀} {I J : Type} [Finite J]
    {f : (I → K) → J → K} (j : J)
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ J) (R := Empty)
      (fun v _ => v ∘ Sum.inr = f (v ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl) j) := by
  let left : I ⊕ J → (I ⊕ Unit) ⊕ J := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have he := MixedPred.eq_vf (S := S) (R := Empty) (Sum.inl (.inr ()) : (I ⊕ Unit) ⊕ J)
    (Sum.inr j)
  refine (((hf.comap left id).and he).exists_vf).congr fun v t => ?_
  change (∃ y : J → K, y = f (v ∘ Sum.inl) ∧ v (.inr ()) = y j) ↔ _
  exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩

end IntegrationTCVF.Section4
