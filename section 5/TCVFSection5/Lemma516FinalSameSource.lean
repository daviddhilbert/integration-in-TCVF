module

public import TCVFSection5.Lemma516FinalBases
public import TCVFSection5.Lemma516FinalGluing
public import TCVFSection5.Lemma516PathOutputs
public import TCVFSection5.Lemma516FieldwiseComparison
import all TCVFSection5.BlowupCongruence
import all TCVFSection5.ContractionComparison
import all TCVFSection5.Lemma516PathSchemes
import all Section5.FiniteTests

/-! Compare the terminal components of two unary heads of the same source. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "R" n => RVVariables (Fin n)
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Gen[" b "]" => SortedStructure.termGenerated M₀ (namedTuple S (rvTupleAssignment (X := Z) b))

/-- Fixed-base saturation is invariant under a change of free variable names. -/
theorem saturation_relabel516 {V W : TCsort → Type} (e : ∀ s, V s ≃ W s)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier W) (BaseAssignments S.carrier W)) :
    RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier V) (BaseAssignments S.carrier V) := by
  classical
  let ren (s : TCsort) : WithBase S.carrier V s ≃ WithBase S.carrier W s :=
    Equiv.sumCongr (Equiv.refl _) (e s)
  let rename (φ : SortedFormula L E (WithBase S.carrier V)) := φ.relabel (fun s => ren s)
  unfold RealizesFinitelySatisfiableTypes at sat ⊢
  intro Δ hΔ
  obtain ⟨w, hw, h⟩ := sat (rename '' Δ) (by
    intro U hU
    obtain ⟨C, hC, hImg⟩ := Finset.subset_set_image_iff.mp hU
    obtain ⟨v, hv, hV⟩ := hΔ C hC
    let w (s : TCsort) := v s ∘ (ren s).symm
    refine ⟨w, fun s j => hv s j, ?_⟩
    intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp (hImg.symm ▸ hφ)
    rw [SortedFormula.realize_relabel]
    have eq : (fun s => w s ∘ ren s) = v :=
      funext fun s => funext fun i => congrArg (v s) ((ren s).symm_apply_apply i)
    rw [eq]
    exact hV _ hψ)
  exact ⟨fun s => w s ∘ ren s, fun s j => hw s j,
    fun φ hφ => (SortedFormula.realize_relabel ..).mp (h _ ⟨φ, hφ, rfl⟩)⟩

/-- Saturation for finite RV tuples applies to a pair of RV blocks. -/
theorem saturation_sum_rv516 (I : ContractionComparisonInputs S) (m n : ℕ) :
    RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (SumVariables (R m) (R n)))
      (BaseAssignments S.carrier (SumVariables (R m) (R n))) := by
  apply saturation_relabel516 (W := R (m + n)) (fun s => ?_) (I.lift.satRV (m + n))
  cases s with
  | vf => exact ⟨Sum.elim PEmpty.elim PEmpty.elim, PEmpty.elim,
      by rintro (j | j) <;> exact j.elim, by intro j; exact j.elim⟩
  | rv => exact finSumFinEquiv

theorem adjoinRV_eq_generated516 {k : ℕ} (b : Fin k → RV0 O) :
    S.adjoinRV (range b) = Gen[b] :=
  sortedSubstructure_eq_of_carriers (S.adjoinRV_range b)

theorem saturation_namedRV516
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {k : ℕ} (b : Fin k → RV0 O) (n : ℕ) :
    RealizesFinitelySatisfiableTypes M₀ (WithBase (Gen[b]).carrier (R n))
      (BaseAssignments (Gen[b]).carrier (R n)) :=
  adjoinRV_eq_generated516 (S := S) b ▸ saturation_adjoinRV Ia b n

private theorem retainedRVComparison_baseChange_eq {T : SortedSubstructure M₀}
    (e : S = T) (hST : ∀ s, S.carrier s ⊆ T.carrier s)
    {kind : SpecialKind} {k : ℕ} {U V : MuRVObject M₀ S k}
    (cmp : retainedRVComparison kind U V) :
    retainedRVComparison kind (baseChangeObj hST U) (baseChangeObj hST V) := by
  subst T
  cases U
  cases V
  exact cmp

/-- Common annular blowups form an equivalence on the doubly bounded measured objects. -/
theorem ispDb_equivalence516 (I : RVAlgebraInputs S) (k : ℕ) :
    Equivalence (IspDb (S := S) (k := k)) :=
  ispDb_equivalence I k

variable {k r s t : ℕ}

namespace ContractionHead

private theorem unaryTerminalFiberScheme_eq (W : Fam 0 (k + 1))
    (e : Fin r ≃ W.tags) (j : W.tags) (nz : ∀ p ∈ W.carrier, p.2 j ≠ 0)
    (m : ℕ) (b : Fin k → RV0 O)
    (v : (unaryTerminalFiberScheme W e j m).valid (rvTupleAssignment (X := Z) b)) :
    let inc : ∀ s, (S.adjoinRV (range b)).carrier s ⊆ Gen[b].carrier s :=
      fun s => (S.adjoinRV_range b s).le
    (unaryTerminalFiberScheme W e j m).realize (rvTupleAssignment (X := Z) b) v =
      baseChangeObj inc (unaryTerminalFiber W e b j nz) := by
  intro inc
  let p := rvTupleAssignment (X := Z) b
  let G := unaryTerminalFiberScheme W e j m
  let X := G.realize p v
  let Y := baseChangeObj inc (unaryTerminalFiber W e b j nz)
  have hm (w : Fin r → RV0 O) : w ∈ X.carrier ↔ w ∈ Y.carrier := by
    change ((w ∈ W.terminalLabels e ∧ w ∘ W.terminalOldHead e = b) ∧
      w (W.terminalNewLead e) ≠ 0) ↔ _
    exact and_assoc
  refine muRVObject_eq_of_data (U := Y) (V := X) rfl (by ext x; exact hm x) ?_
  intro x
  have hl := (G.realize_labelRelation p v (rvTupleAssignment x.val)
    (rvTupleAssignment (X.label x))).2 ⟨x.property, rfl⟩
  have hf := G.realize_form_graph p v x
  exact ⟨((relativeProjectionGraph_iff ..).mp hl).2,
    congrFun ((relativeProjectionGraph_iff ..).mp hf).2 0⟩

private theorem compare_unaryTerminalFiber_fixed
    {kind : SpecialKind} {A : Fam 1 k} {U V : Fam 0 (k + 1)} {f g}
    (H : ContractionHead (n := 0) (k := k) kind A U f) (J : ContractionHead (n := 0) (k := k) kind A V g)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (a : Fin t ≃ A.tags) (e : Fin r ≃ U.tags) (e' : Fin s ≃ V.tags)
    (b : Fin k → RV0 O) (i : A.tags) (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ A.carrier, (g p).2 j' = p.2 i) :
    retainedRVComparison kind (unaryTerminalFiber U e b j nz) (unaryTerminalFiber V e' b j' nz') := by
  obtain ⟨c, _, hST, down⟩ := exists_baseAt_rv_definition_descent Ia b
  cases kind with
  | pseudo =>
    exact isp_of_rvDefinitionsDescend hST down
      (H.isp_unaryTerminalFiber_same_source_baseChange J a e e' b i j j' nz nz' keep keep' hST (Ia c))
  | proper =>
    obtain ⟨dbU, dbV, h⟩ := H.ispDb_unaryTerminalFiber_same_source_baseChange J a e e' b i j j'
      nz nz' keep keep' hST (Ia c)
    exact ⟨dbU, dbV, ispDb_of_rvDefinitionsDescend hST down h⟩


end ContractionHead

/-- Glue comparisons of the unary terminal fibers over the old head-start labels. -/
theorem compare_unaryTerminals_of_fibers {kind : SpecialKind}
    (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (U V : Fam 0 (k + 1)) (e : Fin r ≃ U.tags) (e' : Fin s ≃ V.tags)
    (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (properU : kind = .proper → IsDoublyBoundedRV O (Prod.snd '' U.carrier))
    (properV : kind = .proper → IsDoublyBoundedRV O (Prod.snd '' V.carrier))
    (localCmp : ∀ b, retainedRVComparison kind
      (unaryTerminalFiber U e b j nz) (unaryTerminalFiber V e' b j' nz')) :
    retainedRVComparison kind (retainedTerminalComponent U e j nz) (retainedTerminalComponent V e' j' nz') := by
  let D := unaryTerminalIndex U V e e'
  obtain ⟨m, hU⟩ := unaryTerminalFiberScheme_exists_bound U e j nz (saturation_sum_rv516 I k 1)
  obtain ⟨n, hV⟩ := unaryTerminalFiberScheme_exists_bound V e' j' nz' (saturation_sum_rv516 I k 1)
  let B₁ := unaryTerminalFiberScheme U e j m
  let B₂ := unaryTerminalFiberScheme V e' j' n
  let G : GluedMuRVObject D B₁ := GluedMuRVObject.ofValid (fun p _ => hU (rvTupleAssignment p))
  let G' : GluedMuRVObject D B₂ := GluedMuRVObject.ofValid (fun p _ => hV (rvTupleAssignment p))
  have isoU : (G.regrade rfl).Isomorphic (retainedTerminalComponent U e j nz) :=
    glued_unaryTerminalFiber_isomorphic I.algebra U e j nz m rfl subset_union_left G
  have isoV : (G'.regrade rfl).Isomorphic (retainedTerminalComponent V e' j' nz') :=
    glued_unaryTerminalFiber_isomorphic I.algebra V e' j' nz' n rfl subset_union_right G'
  have alg (b : Fin k → RV0 O) : RVAlgebraInputs Gen[b] :=
    adjoinRV_eq_generated516 (S := S) b ▸ rvAlgebraInputs_adjoinRV I Ia b
  have satFiber : ∀ b ∈ D.labels, RVCountableSaturation Gen[b] :=
    fun b _ => (alg b).sat
  have inj : Set.InjOn (fun t => t ∘ D.select) D.labels := fun _ _ _ _ h => h
  have cover (b : Fin k → RV0 O) :
      ∃ F : RelativeMuRVCommonPathScheme B₁ B₂ 0,
        F.valid (match kind with | .pseudo => false | .proper => true) (rvTupleAssignment b) := by
    let p := rvTupleAssignment (X := Z) b
    have cmp := localCmp b
    have cmpG := retainedRVComparison_baseChange_eq (adjoinRV_eq_generated516 (S := S) b)
      (fun s => (S.adjoinRV_range b s).le) cmp
    rw [← ContractionHead.unaryTerminalFiberScheme_eq U e j nz m b (hU p),
      ← ContractionHead.unaryTerminalFiberScheme_eq V e' j' nz' n b (hV p)] at cmpG
    cases kind with
    | pseudo =>
      exact RelativeMuRVCommonPathScheme.exists_of_isp p (alg b) (saturation_namedRV516 Ia b)
        (hU p) (hV p) rfl rfl cmpG
    | proper =>
      obtain ⟨dbU, dbV, cmpG⟩ := cmpG
      exact RelativeMuRVCommonPathScheme.exists_of_ispDb p (alg b) (saturation_namedRV516 Ia b)
        (hU p) (hV p) rfl rfl dbU dbV cmpG
  cases kind with
  | pseudo =>
    exact corollary_5_7 I.algebra ((muRV_lpcls_eq_iff I.algebra).mpr isoU)
      ((muRV_lpcls_eq_iff I.algebra).mpr isoV)
      (glued_isp_of_cover I.algebra (I.lift.satRV k) satFiber inj G G' rfl rfl (fun b _ => cover b))
  | proper =>
    have bounded (W : Fam 0 (k + 1)) {u : ℕ} (e : Fin u ≃ W.tags)
        (j : W.tags) (nz : ∀ p ∈ W.carrier, p.2 j ≠ 0)
        (hW : IsDoublyBoundedRV O (Prod.snd '' W.carrier)) :
        (retainedTerminalComponent W e j nz).IsDoublyBounded := by
      obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hW
      refine component_isDoublyBounded_of_labels (retainedTerminalLe W e) (k + 1) hδ (fun x l => ?_)
      have hx : (Fin.elim0, x.val ∘ e.symm) ∈ W.carrier := x.property
      exact hb (x.val ∘ e.symm) ⟨_, hx, rfl⟩ (W.select l)
    have dbU := bounded U e j nz (properU rfl)
    have dbV := bounded V e' j' nz' (properV rfl)
    have dbG := MuRVObject.isDoublyBounded_of_iso516 I dbU (MuRVObject.isomorphic_symm' I.algebra isoU)
    have dbG' := MuRVObject.isDoublyBounded_of_iso516 I dbV (MuRVObject.isomorphic_symm' I.algebra isoV)
    refine ⟨dbU, dbV, corollary_5_7_db I.algebra
      (U := ⟨_, dbG⟩) (V := ⟨_, dbG'⟩)
      ((muRVdb_lpcls_eq_iff I.algebra).mpr isoU)
      ((muRVdb_lpcls_eq_iff I.algebra).mpr isoV) ?_⟩
    exact glued_ispDb_of_cover I (I.lift.satRV k) satFiber inj G G' rfl rfl dbG dbG'
      (fun b _ => cover b)


namespace ContractionHead

/-- Same-source unary heads have common measured blowups of their terminal components. -/
theorem compare_unaryTerminal_same_source
    {kind : SpecialKind} {A : Fam 1 k} {U V : Fam 0 (k + 1)} {f g}
    (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (H : ContractionHead (n := 0) (k := k) kind A U f) (J : ContractionHead (n := 0) (k := k) kind A V g)
    (a : Fin t ≃ A.tags) (e : Fin r ≃ U.tags) (e' : Fin s ≃ V.tags)
    (i : A.tags) (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ A.carrier, (g p).2 j' = p.2 i) :
    retainedRVComparison kind (retainedTerminalComponent U e j nz) (retainedTerminalComponent V e' j' nz') := by
  exact compare_unaryTerminals_of_fibers I Ia U V e e' j j' nz nz'
    (fun h => by subst kind; cases H with | proper H => exact H.targetProper.doublyBounded)
    (fun h => by subst kind; cases J with | proper J => exact J.targetProper.doublyBounded)
    (fun b => H.compare_unaryTerminalFiber_fixed J Ia a e e' b i j j' nz nz' keep keep')

end ContractionHead

end IntegrationTCVF.Section5
