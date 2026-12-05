module

public import TCVFSection5.Lemma516UnaryComparison
public import Section5.FixedBaseCenters
public import Section5.FiniteBaseLabels
import all TCVFSection5.Lemma516Unary
import all Section5.FiniteTests
public import TCVFSection5.Lemma516FieldwiseComparison
import all Section5.RelativeRVTests
public import TCVFSection5.Lemma521Proper
import all TCVFSection5.Lemma516Bookends

/-!
# Bases and common histories of prepared unary families

Descends RV definitions from bases with named field representatives to named
RV tuples. Constructs common ordinary and proper histories and identifies the
proper terminal families represented by their glued rows.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### RV definitions over a base with named field representatives descend to the named RV tuple -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "ModelSort" => CanonicalSort O

/-- Every RV predicate over `T` has a definition over `S`. -/
@[expose] def RVDefinitionsDescend (S T : SortedSubstructure M₀) : Prop :=
  ∀ {I : Type} {D : Set (SortedAssignment ModelSort (RVVariables I))},
    SortedDefinableOver M₀ T.carrier D → SortedDefinableOver M₀ S.carrier D

theorem baseAt_eq_of_mem {r : ℕ} (a : Fin r → K) (h : ∀ j, a j ∈ S.carrier .vf) :
    baseAt S a = S := by
  apply sortedSubstructure_eq_of_carriers
  intro s
  refine (termGenerated_carrier_subset_of_generators S (namedTuple S (fieldTupleAssignment a))
    (fun t i => ?_) s).antisymm (le_baseAt a s)
  rcases i with c | i
  · exact c.property
  · cases t with
    | vf => exact h i
    | rv => exact i.elim

omit [IsStrictOrderedRing K] hO in
private theorem rv_sub_eq_of_fresh {x y c : K} (h : rv O x = rv O y) (hc : rv O y ≠ rv O c) :
    rv O (x - c) = rv O (y - c) := by
  by_cases hy : y = 0
  · subst y
    rw [map_zero, rv_eq_zero_iff] at h
    rw [h]
  have hle : O.valuation y ≤ O.valuation (y - c) := le_of_not_gt fun hlt =>
    hc (rv_eq_of_valuation_sub_lt ((O.valuation.map_sub_swap c y).trans_lt hlt)).symm
  apply rv_eq_of_valuation_sub_lt
  rw [sub_sub_sub_cancel_right]
  exact ((rv_eq_rv_iff_valuation O hy).mp h).trans_le hle

private theorem adjoinRV_single_eq (B : SortedSubstructure M₀) (b : RV0 O) :
    B.adjoinRV {b} = (M₀).termGenerated (namedTuple B (rvTermAssignment (Z := ModelSort) (fun _ : Unit => b))) := by
  apply sortedSubstructure_eq_of_carriers
  simpa only [range_const] using B.adjoinRV_range (fun _ : Unit => b)

private theorem rvDefinitionsDescend_adjoin_single {A B : SortedSubstructure M₀}
    (down : RVDefinitionsDescend A B) (b : RV0 O) :
    RVDefinitionsDescend (A.adjoinRV {b}) (B.adjoinRV {b}) := by
  intro I D hD
  rw [adjoinRV_single_eq B b] at hD
  let p := rvTermAssignment (Z := ModelSort) (fun _ : Unit => b)
  obtain ⟨F, hF, h⟩ := definable_fiber_as_scheme p D hD
  let ren : ∀ s, SumVariables (RVVariables Unit) (RVVariables I) s → RVVariables (Unit ⊕ I) s
    | .vf => Sum.elim PEmpty.elim PEmpty.elim
    | .rv => id
  let inv : ∀ s, RVVariables (Unit ⊕ I) s → SumVariables (RVVariables Unit) (RVVariables I) s
    | .vf => PEmpty.elim
    | .rv => id
  have hDef := (down (hF.pullback_relabel ren)).pullback_relabel inv
  have he : {v : SortedAssignment ModelSort (SumVariables (RVVariables Unit) (RVVariables I)) |
      (fun s => v s ∘ inv s ∘ ren s) ∈ F} = F := by
    ext v
    have hv : (fun s => v s ∘ inv s ∘ ren s) = v := by
      funext s i
      cases s with
      | vf => exact Sum.elim (fun j => j.elim) (fun j => j.elim) i
      | rv => rfl
    rw [mem_ofPred_eq, hv]
  change SortedDefinableOver M₀ A.carrier
    {v | (fun s => v s ∘ inv s ∘ ren s) ∈ F} at hDef
  rw [he] at hDef
  rw [adjoinRV_single_eq A b]
  convert definable_scheme_at_fiber p F hDef using 1
  ext v
  exact (h v).symm

/-- Naming any point of a definable unary locus adds only RV definitions available over the
base of the locus, when the locus has constant leading terms of differences to base centers. -/
theorem rvDefinitionsDescend_of_constant_center_locus (I : ContractionComparisonInputs S)
    {T : SortedSubstructure M₀} (hST : ∀ s, S.carrier s ⊆ T.carrier s)
    {Q : Set K} {x : K} (hx : x ∈ Q)
    (hQ : MixedPred T (fun (v : Fin 1 → K) (_ : Empty → RV0 O) => v 0 ∈ Q))
    (constant : ∀ y ∈ Q, ∀ c : S.carrier .vf, rv O (y - c.val) = rv O (x - c.val)) :
    RVDefinitionsDescend T (baseAt S (fun _ : Fin 1 => x)) := by
  intro J D hD
  let p := fieldTupleAssignment (X := ModelSort) (fun _ : Fin 1 => x)
  obtain ⟨F, hF, h⟩ := definable_fiber_as_scheme p D hD
  let R (z : Fin 1 → K) (t : J → RV0 O) : Prop :=
    appendAssignments (fieldTupleAssignment z) (rvAssignment (X := ModelSort) t) ∈ F
  let ren : ∀ s, SumVariables (MixedVariables 1 Empty) (RVVariables J) s → VRVars (Fin 1) J s
    | .vf => Sum.elim id PEmpty.elim
    | .rv => Sum.elim Empty.elim id
  have hR : MixedPred S R := by
    change SortedDefinableOver M₀ S.carrier {v : SortedAssignment ModelSort (VRVars (Fin 1) J) |
      R (v .vf) (v .rv)}
    convert hF.pullback_relabel ren using 1
    ext v
    have hv : (fun s => v s ∘ ren s) =
        appendAssignments (fieldTupleAssignment (v .vf)) (rvAssignment (X := ModelSort) (v .rv)) := by
      funext s i
      cases s with
      | vf => cases i with
        | inl i => rfl
        | inr i => exact i.elim
      | rv => cases i with
        | inl i => exact i.elim
        | inr i => rfl
    change R (v .vf) (v .rv) ↔ _
    change appendAssignments (fieldTupleAssignment (v .vf))
      (rvAssignment (X := ModelSort) (v .rv)) ∈ F ↔ _
    rw [← hv]
    rfl
  have hRT : MixedPred T R := hR.mono hST
  have hT : MixedPred T (fun (_ : Empty → K) (t : J → RV0 O) =>
      ∃ z : Fin 1 → K, z 0 ∈ Q ∧ R z t) :=
    ((hQ.comap Sum.inr Empty.elim).and (hRT.comap Sum.inr id)).exists_vf
  have hz : ∀ z : Fin 1 → K, z 0 ∈ Q → ∀ t, R z t ↔ R (fun _ => x) t := by
    intro z hz t
    have same : SameUnaryType M₀ (S.carrier .vf) (z 0) x :=
      I.charts.immediate (z 0) x (constant (z 0) hz)
    have hA : SortedDefinableOver M₀ S.carrier {a : SortedAssignment ModelSort (MixedVariables 1 J) |
        (a .vf 0, a .rv) ∈ {q : K × (J → RV0 O) | R (fun _ => q.1) q.2}} := by
      have hR' : SortedDefinableOver M₀ S.carrier {v : SortedAssignment ModelSort (MixedVariables 1 J) |
          R (v .vf) (v .rv)} := hR
      convert hR' using 1
      ext v
      have eq : (fun _ : Fin 1 => v .vf 0) = v .vf := by
        funext i
        exact congrArg (v .vf) (Fin.fin_one_eq_zero i).symm
      simp only [mem_ofPred_eq, eq]
    have ez : (fun _ : Fin 1 => z 0) = z := by
      funext i
      exact congrArg z (Fin.fin_one_eq_zero i).symm
    simpa only [mem_ofPred_eq, ez] using
      membership_of_sameUnaryType O hO.out P S _ hA t same
  let q : ∀ s, VRVars Empty J s → RVVariables J s
    | .vf => Empty.elim
    | .rv => id
  convert hT.pullback_relabel q using 1
  ext v
  have hv : rvAssignment (X := ModelSort) (v .rv) = v := by
    funext s i
    cases s with
    | vf => exact i.elim
    | rv => rfl
  change v ∈ D ↔ ∃ z : Fin 1 → K, z 0 ∈ Q ∧ R z (v .rv)
  rw [← h v]
  exact ⟨fun hv' => ⟨fun _ => x, hx, by simpa only [R, hv] using hv'⟩,
    fun ⟨z, hz', ht⟩ => by simpa only [R, hv] using (hz z hz' (v .rv)).mp ht⟩

private theorem exists_rep_with_rv_descent (I : ContractionComparisonInputs S) (b : RV0 O) :
    ∃ x : K, rv O x = b ∧ RVDefinitionsDescend (S.adjoinRV {b})
      (baseAt S (fun _ : Fin 1 => x)) := by
  by_cases old : b ∈ S.carrier .rv
  · obtain ⟨x, hx⟩ := I.lift.generated ⟨b, old⟩
    have eq := S.inclusion.map_rv x
    rw [hx, S.inclusion_apply, S.inclusion_apply, canonicalStructure_rvMap] at eq
    refine ⟨x.val, eq.symm, ?_⟩
    rw [baseAt_eq_of_mem _ fun _ => x.property]
    exact fun {_} {_} h => h.mono (S.subset_adjoinRV _)
  · obtain ⟨x, hx⟩ := rv_surjective O b
    let T := S.adjoinRV {b}
    have hQ : MixedPred T (fun (v : Fin 1 → K) (_ : Empty → RV0 O) => rv O (v 0) = b) :=
      ⟨.equal (rvOfVF (.var (.inr 0))) (.var (.inl ⟨b, S.subset_adjoinRV_rv _ (mem_singleton b)⟩)),
        fun _ => Iff.rfl⟩
    refine ⟨x, hx, rvDefinitionsDescend_of_constant_center_locus I (S.subset_adjoinRV _)
      (Q := {y | rv O y = b}) hx hQ ?_⟩
    intro y hy c
    apply rv_sub_eq_of_fresh (hy.trans hx.symm)
    intro eq
    apply old
    rw [← hx, eq, ← canonicalStructure_rvMap O hO.out P (L := L)]
    exact S.rvMap_mem c.property

/-- A finite RV tuple can be represented in a field-generated enlargement whose RV definitions
are already definable over the named RV tuple. -/
theorem exists_baseAt_rv_definition_descent
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {k : ℕ} (b : Fin k → RV0 O) :
    ∃ c : Fin k → K, (∀ i, rv O (c i) = b i) ∧
      (∀ s, (S.adjoinRV (range b)).carrier s ⊆ (baseAt S c).carrier s) ∧
      RVDefinitionsDescend (S.adjoinRV (range b)) (baseAt S c) := by
  have main : ∃ c : Fin k → K, (∀ i, rv O (c i) = b i) ∧
      RVDefinitionsDescend (S.adjoinRV (range b)) (baseAt S c) := by
    induction k with
    | zero =>
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      rw [baseAt_eq_of_mem _ (fun i => i.elim0)]
      exact fun {_} {_} h => h.mono (S.subset_adjoinRV _)
    | succ k ih =>
      obtain ⟨a, ha, down⟩ := ih (b ∘ Fin.succ)
      obtain ⟨x, hx, down'⟩ := exists_rep_with_rv_descent (Ia a) (b 0)
      refine ⟨Fin.cons x a, ?_, ?_⟩
      · intro i
        refine Fin.cases (by simpa using hx) (fun j => ?_) i
        simpa only [Fin.cons_succ, Function.comp_apply] using ha j
      · have hr : range b = insert (b 0) (range (b ∘ Fin.succ)) := by
          conv_lhs => rw [← Fin.cons_self_tail b, Fin.range_cons]
          rfl
        have he := sortedSubstructure_eq_of_carriers (S.adjoinRV_insert (range (b ∘ Fin.succ)) (b 0))
        rw [hr, he, ← baseAt_cons a (fun _ => x)]
        exact fun {_} {_} h => rvDefinitionsDescend_adjoin_single down _ (down' h)
  obtain ⟨c, hc, down⟩ := main
  refine ⟨c, hc, SortedSubstructure.adjoinRV_le (le_baseAt c) ?_, down⟩
  rintro _ ⟨i, rfl⟩
  rw [← hc i, ← canonicalStructure_rvMap O hO.out P (L := L)]
  exact (baseAt S c).rvMap_mem
    ((M₀).termGeneratedAssignment (namedTuple S (fieldTupleAssignment c)) .vf (.inr i)).property

/-- Saturation for any finite tuple over the larger base also works over a substructure. -/
theorem saturation_of_base_subset {A B : SortedSubstructure M₀} {W : TCsort → Type}
    (hAB : ∀ s, A.carrier s ⊆ B.carrier s)
    (sat : RealizesFinitelySatisfiableTypes M₀ (WithBase B.carrier W) (BaseAssignments B.carrier W)) :
    RealizesFinitelySatisfiableTypes M₀ (WithBase A.carrier W) (BaseAssignments A.carrier W) := by
  classical
  unfold RealizesFinitelySatisfiableTypes at sat ⊢
  let ren (s : TCsort) : WithBase A.carrier W s → WithBase B.carrier W s :=
    Sum.map (fun a => ⟨a.val, hAB s a.property⟩) id
  let rename (φ : SortedFormula L E (WithBase A.carrier W)) := φ.relabel ren
  intro Δ finite
  have sat' : ∀ U : Finset (SortedFormula L E (WithBase B.carrier W)),
      (U : Set _) ⊆ rename '' Δ → ∃ v ∈ BaseAssignments B.carrier W,
        ∀ φ ∈ U, φ.realize M₀ v := by
    intro U hU
    choose name hname hRen using fun φ : U => hU φ.property
    let V := Finset.univ.image name
    have hV : (V : Set _) ⊆ Δ := by
      intro φ hφ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hφ
      exact hname i
    obtain ⟨v, hv, hvV⟩ := finite V hV
    let w (s : TCsort) : WithBase B.carrier W s → ModelSort s :=
      Sum.elim Subtype.val (v s ∘ Sum.inr)
    refine ⟨w, fun _ _ => rfl, ?_⟩
    intro φ hφ
    let i : U := ⟨φ, hφ⟩
    have hEq : (name i).relabel ren = φ := hRen i
    rw [← hEq, SortedFormula.realize_relabel]
    have eq : (fun s => w s ∘ ren s) = v := by
      funext s j
      cases j with
      | inl j => exact (hv s j).symm
      | inr j => rfl
    rw [eq]
    exact hvV _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨v, hv, hvΔ⟩ := sat _ sat'
  refine ⟨fun s => v s ∘ ren s, fun s c => hv s _, fun φ hφ => ?_⟩
  rw [← SortedFormula.realize_relabel]
  exact hvΔ _ ⟨φ, hφ, rfl⟩

/-- The base formed by naming RV labels has the RV saturation required for path gluing. -/
theorem saturation_adjoinRV
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {k : ℕ} (b : Fin k → RV0 O) (n : ℕ) :
    RealizesFinitelySatisfiableTypes M₀
      (WithBase (S.adjoinRV (range b)).carrier (RVVariables (Fin n)))
      (BaseAssignments (S.adjoinRV (range b)).carrier (RVVariables (Fin n))) := by
  obtain ⟨c, _, hST, _⟩ := exists_baseAt_rv_definition_descent Ia b
  exact saturation_of_base_subset hST ((Ia c).lift.satRV n)

/-- RV algebra inputs on the base formed by naming RV labels. -/
noncomputable def rvAlgebraInputs_adjoinRV (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {k : ℕ} (b : Fin k → RV0 O) : RVAlgebraInputs (S.adjoinRV (range b)) :=
  I.algebra.adjoinRV b (fun {_} => realizes_descending_rv_family _ (saturation_adjoinRV Ia b _))

/-- A nonempty RV set over the named labels contains a point whose singleton is definable
there. Elementarity supplies the point over the field representatives and its definition
then descends. -/
theorem exists_definable_rv_point_adjoinRV
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {k n : ℕ} (b : Fin k → RV0 O) {D : Set (Fin n → RV0 O)}
    (hD : isRVSet M₀ (S.adjoinRV (range b)) D) (hne : D.Nonempty) :
    ∃ t ∈ D, isRVSet M₀ (S.adjoinRV (range b)) ({t} : Set (Fin n → RV0 O)) := by
  obtain ⟨c, _, hST, down⟩ := exists_baseAt_rv_definition_descent Ia b
  have hD' := hD.mono hST
  obtain ⟨t, ht, hbase⟩ := rv_base_witness M₀ _ _ (fun _ => Subset.rfl) Subset.rfl
    (fun φ v => (Ia c).lift.elemBase φ v) hD' hne
  refine ⟨t, ht, down ?_⟩
  have hDef := definable_base_label (baseAt S c) (rvTupleAssignment (X := ModelSort) t) hbase
  convert hDef using 1
  ext v
  change v .rv = t ↔ v = rvTupleAssignment t
  constructor
  · intro h
    funext s i
    cases s with
    | vf => exact i.elim
    | rv => exact congrFun h i
  · rintro rfl
    rfl

/-- An ordinary measured blowup comparison descends when its RV definitions descend. Its loci, maps, forms and exceptional sets keep the same realizations. -/
theorem isp_of_rvDefinitionsDescend {S T : SortedSubstructure M₀} {k : ℕ} (hST : ∀ s, S.carrier s ⊆ T.carrier s)
    (down : RVDefinitionsDescend S T)
    {U V : MuRVObject M₀ S k} (h : Isp (baseChangeObj hST U) (baseChangeObj hST V)) : Isp U V := by
  obtain ⟨U', V', m, n, hU, hV, ⟨f⟩⟩ := h
  have hU' := descendSteps (descendObj down) (descendBlowupStep down) hU
  have hV' := descendSteps (descendObj down) (descendBlowupStep down) hV
  rw [descendObj_baseChange down] at hU' hV'
  exact ⟨_, _, m, n, hU', hV', ⟨descendHom down f⟩⟩

/-- Annular measured blowup comparisons descend with their aperture functions. -/
theorem ispDb_of_rvDefinitionsDescend {S T : SortedSubstructure M₀} {k : ℕ} (hST : ∀ s, S.carrier s ⊆ T.carrier s)
    (down : RVDefinitionsDescend S T)
    {U V : {W : MuRVObject M₀ S k // W.IsDoublyBounded}}
    (h : IspDb ⟨baseChangeObj hST U.1, U.2⟩ ⟨baseChangeObj hST V.1, V.2⟩) : IspDb U V := by
  obtain ⟨U', V', m, n, hU, hV, ⟨f⟩⟩ := h
  have hU' := descendSteps (descendDbObj down) (descendDbBlowupStep down) hU
  have hV' := descendSteps (descendDbObj down) (descendDbBlowupStep down) hV
  have base (W : {W : MuRVObject M₀ S k // W.IsDoublyBounded}) :
      descendDbObj down ⟨baseChangeObj hST W.1, W.2⟩ = W :=
    Subtype.ext (descendObj_baseChange down hST W.1)
  rw [base U] at hU'
  rw [base V] at hV'
  exact ⟨_, _, m, n, hU', hV', ⟨descendHom down f⟩⟩

private theorem lemma516_baseAt_append {k l : ℕ} (a : Fin k → K) (x : Fin l → K) :
    baseAt (baseAt S a) x = baseAt S (Fin.append a x) := by
  unfold baseAt
  rw [generated_base_append]
  let U := WithBase S.carrier (SumVariables (MixedVariables k Empty) (MixedVariables l Empty))
  let V := WithBase S.carrier (MixedVariables (k + l) Empty)
  let f : ∀ s, U s → V s
    | .vf => Sum.map id (Sum.elim (Fin.castAdd l) (Fin.natAdd k))
    | .rv => Sum.elim Sum.inl (Sum.elim Empty.elim Empty.elim)
  let g : ∀ s, V s → U s
    | .vf => Sum.map id (Fin.addCases Sum.inl Sum.inr)
    | .rv => Sum.elim Sum.inl Empty.elim
  apply termGenerated_eq_of_generator_relabel _ _ f g
  · intro s i
    cases s with
    | vf =>
      rcases i with c | (j | j)
      · rfl
      · exact (Fin.append_left _ _ j).symm
      · exact (Fin.append_right _ _ j).symm
    | rv => rcases i with c | (j | j) <;> first | rfl | exact j.elim
  · intro s i
    cases s with
    | vf =>
      rcases i with c | j
      · rfl
      · refine Fin.addCases (motive := fun j => Fin.append a x j = namedTuple S
          (appendAssignments (fieldTupleAssignment a) (fieldTupleAssignment x)) .vf (g .vf (.inr j)))
          ?_ ?_ j
        · intro i
          simp [g, namedTuple, appendAssignments, fieldTupleAssignment]
        · intro i
          simp [g, namedTuple, appendAssignments, fieldTupleAssignment]
    | rv => rcases i with c | j <;> first | rfl | exact j.elim

/-- Transport the comparison inputs to the iterated named base. Its field points and head
preparation are obtained from the transported lift and preparation inputs. -/
def comparisonInputs_baseAt_append
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    {k n : ℕ} (a : Fin k → K) (x : Fin n → K) :
    ContractionComparisonInputs (baseAt (baseAt S a) x) :=
  (lemma516_baseAt_append (S := S) a x).symm ▸ Ia (Fin.append a x)

/-- A tuple defined by a singleton over an elementary base has its coordinates in the base. -/
theorem rv_tuple_mem_of_definable_singleton {T : SortedSubstructure M₀}
    (elem : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → T.carrier s),
      φ.realize T.structureOn v ↔ φ.realize M₀ (fun s => Subtype.val ∘ v s))
    {n : ℕ} (q : Fin n → RV0 O) (hq : isRVSet M₀ T ({q} : Set (Fin n → RV0 O))) :
    ∀ i, q i ∈ T.carrier .rv := by
  obtain ⟨t, ht, htT⟩ := rv_base_witness M₀ T T (fun _ => Subset.rfl) Subset.rfl
    (fun φ v => elem φ v) hq (singleton_nonempty q)
  exact (mem_singleton_iff.mp ht) ▸ htT

end

/-! ### Common unary histories and the field points represented by their labels -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Z" => CanonicalSort O
local notation "W" => MixedVariables 1 Empty

variable {k : ℕ}

/-- Prepare both full families and their measured top rows with the same list of centers. -/
theorem exists_common_measuredFieldRow_preparation (I : ContractionComparisonInputs S)
    (A B : Fam 1 k) {r s : ℕ} (eA : Fin r ≃ A.tags) (eB : Fin s ≃ B.tags)
    (jA : A.tags) (jB : B.tags) (a b : ℕ) :
    let F := RetainedFieldFamily.measuredFieldRow A eA jA a
    let G := RetainedFieldFamily.measuredFieldRow B eB jB b
    ∃ cs : List (S.carrier .vf),
      let H := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
      (∀ x y t, H.label x = H.label y →
        (((fun _ => x), t) ∈ A.carrier ↔ ((fun _ => y), t) ∈ A.carrier)) ∧
      (∀ x y t, H.label x = H.label y →
        (((fun _ => x), t) ∈ B.carrier ↔ ((fun _ => y), t) ∈ B.carrier)) ∧
      ∀ p p' : SortedAssignment Z W, H.label (p .vf 0) = H.label (p' .vf 0) →
        RelativeRVTest.Agree F.tests p p' ∧ RelativeRVTest.Agree G.tests p p' := by
  intro F G
  let D : Set (SortedAssignment Z W) := univ
  have dD : SortedDefinableOver M₀ S.carrier D :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => mem_univ _⟩⟩
  let valid (_ : PUnit.{u + 1}) (_ : SortedAssignment Z W) := True
  have dUnit (i : PUnit.{u + 1}) : SortedDefinableOver M₀ S.carrier {p | valid i p} := dD
  have cover (p : SortedAssignment Z W) (_ : p ∈ D) : ∃ i, valid i p := ⟨PUnit.unit, True.intro⟩
  obtain ⟨C, pieces, cs, _, _, _, exhaustive, agree, sameA, sameB⟩ :=
    prepare_measured_witness_cover I.unaryFieldwise A B eA eB D dD valid
      dUnit (fun _ => F.tests ++ G.tests) cover (fun _ _ _ => mem_univ _)
      (fun _ _ _ => mem_univ _)
  refine ⟨cs, sameA, sameB, fun p p' h => ?_⟩
  have hp : p ∈ ⋃ i, pieces i := by
    rw [exhaustive]
    exact mem_univ p
  obtain ⟨i, _⟩ := mem_iUnion.mp hp
  exact RelativeRVTest.agree_append.mp (agree i p p' h).2

/-- Realizing a row after replacing the field parameter by its history gives the same
measured object once both parameter bases are included in a common base. -/
theorem measuredFieldRow_descend_isomorphic (A : Fam 1 k) {r h : ℕ} (e : Fin r ≃ A.tags)
    (j : A.tags) (bound : ℕ)
    {R : SortedAssignment Z W → SortedAssignment Z (RVVariables (Fin h)) → Prop}
    (dR : DefinableRelation M₀ S.carrier R) {a : Fin 1 → K} {q : Fin h → RV0 O}
    (ha : R (fieldTupleAssignment a) (rvTupleAssignment q))
    (agree : ∀ p, R p (rvTupleAssignment q) →
      RelativeRVTest.Agree (RetainedFieldFamily.measuredFieldRow A e j bound).tests (fieldTupleAssignment a) p)
    (v : (RetainedFieldFamily.measuredFieldRow A e j bound).valid (fieldTupleAssignment a))
    (w : ((RetainedFieldFamily.measuredFieldRow A e j bound).descend dR).valid (rvTupleAssignment q))
    {T : SortedSubstructure M₀} (I : RVAlgebraInputs T)
    (incField : ∀ s, (baseAt S a).carrier s ⊆ T.carrier s)
    (incRV : ∀ s, ((M₀).termGenerated (namedTuple S (rvTupleAssignment q))).carrier s ⊆ T.carrier s) :
    (baseChangeObj incRV (((RetainedFieldFamily.measuredFieldRow A e j bound).descend dR).realize (rvTupleAssignment q) w)).Isomorphic
      (baseChangeObj incField ((RetainedFieldFamily.measuredFieldRow A e j bound).realize (fieldTupleAssignment a) v)) := by
  let F := RetainedFieldFamily.measuredFieldRow A e j bound
  let p := fieldTupleAssignment (X := Z) a
  let u := rvTupleAssignment (X := Z) q
  let U := baseChangeObj incRV ((F.descend dR).realize u w)
  let V := baseChangeObj incField (F.realize p v)
  have tags z hz := agree z hz (RelativeRVTest.ofSet F.labels.data.definable) (by
    simp [F, RelativeMuRVObjectScheme.tests])
  have labels z hz := RelativeRVTest.same_ofGraph F.labels.definable
    (agree z hz (RelativeRVTest.ofGraph F.labels.definable) (by simp [F, RelativeMuRVObjectScheme.tests]))
  have weights z hz := RelativeRVTest.same_ofGraph F.weights_definable
    (agree z hz (RelativeRVTest.ofGraph F.weights_definable) (by simp [F, RelativeMuRVObjectScheme.tests]))
  have hc (t : Fin r → RV0 O) : t ∈ U.carrier ↔ t ∈ V.carrier :=
    descendFiberScheme_at (A := F.labels.data.tags) ha tags (rvTupleAssignment t)
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat U V (Equiv.refl _) hc 1 ?_ ?_
  · intro x
    let y : V.carrier := ⟨x.val, (hc _).mp x.property⟩
    have hx := relativeTagLabel_in_graph (M := M₀) u w.1 x
    have hy := relativeTagLabel_in_graph (M := M₀) p v.1 y
    have hx' := (descendRelationScheme_at (G := F.labels.graph) ha labels
      (rvTupleAssignment x.val) (rvTupleAssignment (U.label x))).mp hx
    exact (congrFun (v.1.2.1 _ _ _ hy hx') .rv)
  · intro x
    let y : V.carrier := ⟨x.val, (hc _).mp x.property⟩
    have hx := (F.descend dR).realize_form_graph u w x
    have hy := F.realize_form_graph p v y
    have hx' := (descendRelationScheme_at (G := F.weights) ha weights
      (rvTupleAssignment x.val) (rvTupleAssignment (fun _ : Fin 1 => U.form x))).mp hx
    have eq := congrFun (congrFun (v.2.2.1 _ _ _ hx' hy) .rv) (0 : Fin 1)
    rw [residueRV_sign_one]
    exact eq.trans (mul_one (V.form y)).symm

private theorem agree_graph_of_fibers {I J : Type} [Finite I] [Finite J]
    {D : Set (SortedAssignment Z (SumVariables (SumVariables W (RVVariables I)) (RVVariables J)))}
    (defD : SortedDefinableOver M₀ S.carrier D) {p q : SortedAssignment Z W}
    (same : ∀ a b, appendAssignments (appendAssignments p a) b ∈ D ↔
      appendAssignments (appendAssignments q a) b ∈ D) :
    (RelativeRVTest.ofGraph defD).Same p q := by
  intro u
  let a := rvAssignment (X := Z) (u .rv ∘ Sum.inl)
  let b := rvAssignment (X := Z) (u .rv ∘ Sum.inr)
  have pack (v : SortedAssignment Z W) :
      (fun s => appendAssignments v u s ∘ RelativeRVTest.graphVars W I J s) =
        appendAssignments (appendAssignments v a) b := by
    funext s i
    rcases i with (i | i) | i
    · cases s <;> rfl
    · cases s
      · exact i.elim
      · rfl
    · cases s
      · exact i.elim
      · rfl
  change (fun s => appendAssignments p u s ∘ RelativeRVTest.graphVars W I J s) ∈ D ↔
    (fun s => appendAssignments q u s ∘ RelativeRVTest.graphVars W I J s) ∈ D
  simpa only [pack] using same a b

/-- The tests of a measured field row depend only on its original tag set. -/
theorem measuredFieldRow_agree_of_same_carrier (A : Fam 1 k) {r : ℕ} (e : Fin r ≃ A.tags)
    (j : A.tags) (bound : ℕ) {p q : SortedAssignment Z W}
    (same : ∀ t, (p .vf, t) ∈ A.carrier ↔ (q .vf, t) ∈ A.carrier) :
    RelativeRVTest.Agree (RetainedFieldFamily.measuredFieldRow A e j bound).tests p q := by
  let F := RetainedFieldFamily.measuredFieldRow A e j bound
  have tags (t : SortedAssignment Z (RVVariables (Fin r))) :
      appendAssignments p t ∈ F.labels.data.tags ↔ appendAssignments q t ∈ F.labels.data.tags :=
    (RetainedFieldFamily.topFieldFiberTags_mem A e p t).trans
      ((and_congr (same _) Iff.rfl).trans (RetainedFieldFamily.topFieldFiberTags_mem A e q t).symm)
  have labels (t : SortedAssignment Z (RVVariables (Fin r))) (u : SortedAssignment Z (RVVariables (Fin k))) :
      appendAssignments (appendAssignments p t) u ∈ F.labels.graph ↔
        appendAssignments (appendAssignments q t) u ∈ F.labels.graph :=
    (relativeProjectionGraph_iff ..).trans
      ((and_congr (tags t) Iff.rfl).trans (relativeProjectionGraph_iff ..).symm)
  have weights (t : SortedAssignment Z (RVVariables (Fin r))) (u : SortedAssignment Z (RVVariables (Fin 1))) :
      appendAssignments (appendAssignments p t) u ∈ F.weights ↔
        appendAssignments (appendAssignments q t) u ∈ F.weights :=
    (relativeProjectionGraph_iff ..).trans
      ((and_congr (tags t) Iff.rfl).trans (relativeProjectionGraph_iff ..).symm)
  intro test ht
  simp only [F, RelativeMuRVObjectScheme.tests, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact tags
  · exact agree_graph_of_fibers _ labels
  · exact agree_graph_of_fibers _ weights

end

/-! ### Parameter descent for the prepared history of a field point -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "W" => MixedVariables 1 Empty
local notation "R" n => RVVariables (Fin n)
local notation "B(" q ")" => SortedStructure.termGenerated M₀ (namedTuple S (rvTupleAssignment (X := Z) q))

/-- A definably labeled open disc has a representative whose field parameters add only RV
definitions already available over the labels of the disc. -/
theorem exists_field_base_of_definable_disc (I : ContractionComparisonInputs S)
    (Ia : ∀ a : Fin 1 → K, ContractionComparisonInputs (baseAt S a))
    {h : ℕ} {Q : SortedAssignment Z W → SortedAssignment Z (R h) → Prop}
    (defQ : DefinableRelation M₀ S.carrier Q)
    (unique : ∀ p q q', Q p q → Q p q' → q = q')
    (q : Fin h → RV0 O) (c : K) {γ : O.ValueGroup} (γne : γ ≠ 0)
    (disc : {x | Q (fieldTupleAssignment (fun _ : Fin 1 => x)) (rvTupleAssignment q)} = openDisc O c γ) :
    ∃ x : K, Q (fieldTupleAssignment (fun _ => x)) (rvTupleAssignment q) ∧
      (∀ s, (B(q)).carrier s ⊆ (baseAt S (fun _ : Fin 1 => x)).carrier s) ∧
      RVDefinitionsDescend (B(q)) (baseAt S (fun _ : Fin 1 => x)) := by
  classical
  let D := {x | Q (fieldTupleAssignment (fun _ : Fin 1 => x)) (rvTupleAssignment q)}
  have disc' : D = openDisc O c γ := disc
  have center : c ∈ D := disc'.symm ▸ mem_openDisc_center O γne c
  have hsub : ∀ s, S.carrier s ⊆ (B(q)).carrier s := fun s v hv =>
    ((M₀).termGeneratedAssignment (namedTuple S (rvTupleAssignment q)) s (.inl ⟨v, hv⟩)).property
  have incl (x : K) (hx : x ∈ D) : ∀ s, (B(q)).carrier s ⊆ (baseAt S (fun _ : Fin 1 => x)).carrier s := by
    let a : Fin 1 → K := fun _ => x
    let T := baseAt S a
    let p₀ := fieldTupleAssignment (X := Z) a
    have hd := definable_scheme_at_fiber p₀ _ defQ
    have singleton : isRVSet M₀ T ({q} : Set (Fin h → RV0 O)) := by
      unfold isRVSet
      convert hd using 1
      ext v
      change v .rv = q ↔ Q p₀ v
      refine ⟨fun he => ?_, fun hv => ?_⟩
      · have he' : v = rvTupleAssignment q := by
          funext s i
          cases s with
          | vf => exact i.elim
          | rv => exact congrFun he i
        exact he'.symm ▸ hx
      · exact congrFun (unique p₀ v (rvTupleAssignment q) hv hx) .rv
    have hqmem := rv_tuple_mem_of_definable_singleton (Ia a).lift.elemBase q singleton
    refine termGenerated_carrier_subset_of_generators T _ (fun s j => ?_)
    rcases j with v | j
    · exact le_baseAt a s v.property
    · cases s with
      | vf => exact j.elim
      | rv => exact hqmem j
  by_cases he : ∃ x : S.carrier .vf, x.val ∈ D
  · obtain ⟨x, hx⟩ := he
    refine ⟨x.val, hx, incl x.val hx, ?_⟩
    rw [baseAt_eq_of_mem _ (fun _ => x.property)]
    intro J V hV
    exact hV.mono hsub
  · have defD : MixedPred (B(q)) (fun (a : Fin 1 → K) (_ : Empty → RV0 O) => a 0 ∈ D) := by
      let ren : ∀ s, SumVariables W (R h) s → SumVariables (R h) W s
        | .vf => Sum.elim Sum.inr PEmpty.elim
        | .rv => Sum.elim (fun i => i.elim) Sum.inl
      have hd := definable_scheme_at_fiber (rvTupleAssignment q) _ (defQ.pullback_relabel ren)
      unfold MixedPred
      convert hd using 2
      ext a
      have ha : (fun s => appendAssignments (rvTupleAssignment (X := Z) q) a s ∘ ren s) =
          appendAssignments a (rvTupleAssignment q) := by
        funext s i
        cases s <;> cases i with
        | inl i => first | rfl | exact i.elim
        | inr i => first | rfl | exact i.elim
      change a .vf 0 ∈ D ↔ (fun s => appendAssignments (rvTupleAssignment q) a s ∘ ren s) ∈
        {v : SortedAssignment Z (SumVariables W (R h)) |
          Q (fun s => v s ∘ Sum.inl) (fun s => v s ∘ Sum.inr)}
      rw [ha]
      change a .vf 0 ∈ D ↔ Q a (rvTupleAssignment q)
      have e : fieldTupleAssignment (X := Z) (fun _ : Fin 1 => a .vf 0) = a :=
        fieldAssignment_ext fun i => congrArg (a .vf) (Fin.eq_zero i).symm
      exact e ▸ Iff.rfl
    refine ⟨c, center, incl c center, rvDefinitionsDescend_of_constant_center_locus I hsub center defD ?_⟩
    intro y hy v
    exact rv_translate_constant_off_disc O (disc' ▸ hy) (disc' ▸ center)
      (fun hv => he ⟨v, disc'.symm ▸ hv⟩)

/-- A nonzero pseudo history gives an open disc, so its field comparison
can be descended to the history labels. -/
theorem preparedHistory_exists_field_base (I : ContractionComparisonInputs S)
    (Ia : ∀ a : Fin 1 → K, ContractionComparisonInputs (baseAt S a))
    (cs : List (S.carrier .vf)) {h : ℕ} (e : Fin h ≃ HistoryIndex cs.length)
    {q : Fin h → RV0 O}
    (hq : q ∈ preparedHistoryLabels O hO.out P S cs e univ)
    (nz : q (e.symm (lastIndex cs.length)) ≠ 0) :
    ∃ x : K, preparedHistoryRelation O hO.out P S cs e univ
        (fieldTupleAssignment (fun _ => x)) (rvTupleAssignment q) ∧
      (∀ s, (B(q)).carrier s ⊆ (baseAt S (fun _ : Fin 1 => x)).carrier s) ∧
      RVDefinitionsDescend (B(q)) (baseAt S (fun _ : Fin 1 => x)) := by
  let Iu := I.unaryFieldwise
  let H := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
  let Q := preparedHistoryRelation O hO.out P S cs e univ
  have duniv : SortedDefinableOver M₀ S.carrier (univ : Set (SortedAssignment Z W)) :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => mem_univ _⟩⟩
  let defQ := preparedHistoryRelation_definable O hO.out P S cs e Iu.fieldTerms Iu.minusOne
    Iu.minusOne_realizes Iu.fieldTerms_realize duniv
  obtain ⟨p, _, hp⟩ := hq
  change H.label (p .vf 0) = decodeHistory O cs.length (q ∘ e.symm) at hp
  have nonzero : H.lead (H.label (p .vf 0)) ≠ 0 := by
    rwa [hp, lead_decode_history O Subtype.val cs]
  have unique (p : SortedAssignment Z W) (u v : SortedAssignment Z (R h)) (hu : Q p u) (hv : Q p v) :
      u = v := by
    have code := congrArg (encodeHistory O cs.length) (hu.2.symm.trans hv.2)
    rw [encode_decode_history, encode_decode_history] at code
    funext s i
    cases s with
    | vf => exact i.elim
    | rv => simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun code (e i)
  let c := p .vf 0
  have γne : O.valuation (c - H.offset (H.label c)) ≠ 0 := by
    refine (map_ne_zero O.valuation).mpr (fun hz => nonzero ?_)
    rw [← H.leading, hz, map_zero]
  refine exists_field_base_of_definable_disc I Ia defQ unique q c γne ?_
  rw [← H.label_fiber_eq_openDisc c nonzero]
  ext x
  exact ⟨fun hx => hx.2.trans hp.symm, fun hx => ⟨mem_univ _, hx.trans hp⟩⟩

end

/-! ### Common center tests for two proper unary families -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
attribute [local instance] Preorder.topology

variable {k : ℕ}

/-- A common radius and a single list of truncated leading-term tests decide membership in
both proper families at every tag. -/
theorem exists_common_proper_unary_centers (I : ContractionComparisonInputs S)
    (A B : Fam 1 k) (hA : IsProperInvariant O A.carrier) (hB : IsProperInvariant O B.carrier) :
    ∃ (d : K) (M : ℕ) (c : Fin M → K), d ∈ S.carrier .vf ∧ d ≠ 0 ∧
      (∀ j, MixedPred S (fun (v : Fin 1 → K) (_ : Empty → RV0 O) => v 0 = c j)) ∧
      (∀ t, IsInvariant O (fun _ : Fin 1 => O.valuation d) (vfFiber A.carrier t)) ∧
      (∀ t, IsInvariant O (fun _ : Fin 1 => O.valuation d) (vfFiber B.carrier t)) ∧
      ∀ x y : K, (∀ j, truncRV O d (x - c j) = truncRV O d (y - c j)) →
        (∀ t, ((fun _ => x), t) ∈ A.carrier ↔ ((fun _ => y), t) ∈ A.carrier) ∧
        (∀ t, ((fun _ => x), t) ∈ B.carrier ↔ ((fun _ => y), t) ∈ B.carrier) := by
  classical
  let _ := A.finiteTags
  let _ := B.finiteTags
  obtain ⟨r, ⟨eA⟩⟩ := Finite.exists_equiv_fin A.tags
  obtain ⟨s, ⟨eB⟩⟩ := Finite.exists_equiv_fin B.tags
  let U := numberedFamily A eA.symm
  let V := numberedFamily B eB.symm
  have hU : MixedPred S (fun v t => (v, t) ∈ U) := by
    have h : MixedPred S (fun v t => (v, t) ∈ A.carrier) := A.definable
    exact h.comap id eA
  have hV : MixedPred S (fun v t => (v, t) ∈ V) := by
    have h : MixedPred S (fun v t => (v, t) ∈ B.carrier) := B.definable
    exact h.comap id eB
  obtain ⟨dU, hdU, hU0, hUinv⟩ := exists_head_base_radius I.covariance I.points hU
    (numberedFamily_isProperInvariant A eA.symm hA)
  obtain ⟨dV, hdV, hV0, hVinv⟩ := exists_head_base_radius I.covariance I.points hV
    (numberedFamily_isProperInvariant B eB.symm hB)
  have hmin : ∃ d : K, d ∈ S.carrier .vf ∧ d ≠ 0 ∧
      O.valuation d ≤ O.valuation dU ∧ O.valuation d ≤ O.valuation dV := by
    rcases le_total (O.valuation dU) (O.valuation dV) with h | h
    · exact ⟨dU, hdU, hU0, le_rfl, h⟩
    · exact ⟨dV, hdV, hV0, h, le_rfl⟩
  obtain ⟨d, hd, hd0, hdu, hdv⟩ := hmin
  have hUi t := (hUinv t).mono (fun _ => hdu)
  have hVi t := (hVinv t).mono (fun _ => hdv)
  obtain ⟨m, f, df, _, hf⟩ := exists_head_centers I.covariance I.preparation hU hUi hd hd0
  obtain ⟨n, g, dg, _, hg⟩ := exists_head_centers I.covariance I.preparation hV hVi hd hd0
  let c := Fin.append (fun j => f j Fin.elim0) (fun j => g j Fin.elim0)
  have defx {x : K} {q : (Fin 0 → K) → K}
      (hq : MixedPred S (I := Fin 0 ⊕ Unit) (R := Empty) (fun v _ => v (.inr ()) = q (v ∘ Sum.inl)))
      (he : x = q Fin.elim0) : MixedPred S (fun (v : Fin 1 → K) (_ : Empty → RV0 O) => v 0 = x) :=
    (hq.comap (fun _ : Fin 0 ⊕ Unit => (0 : Fin 1)) id).congr fun _ _ => by
      rw [he, Subsingleton.elim (α := Fin 0 → K) (_ ∘ Sum.inl) Fin.elim0]
      rfl
  refine ⟨d, m + n, c, hd, hd0, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => defx (df i) (Fin.append_left _ _ i))
      (fun i => defx (dg i) (Fin.append_right _ _ i)) j
  · intro t
    have he : (t ∘ eA.symm) ∘ eA = t := by simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact he ▸ hUi (t ∘ eA.symm)
  · intro t
    have he : (t ∘ eB.symm) ∘ eB = t := by simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact he ▸ hVi (t ∘ eB.symm)
  · intro x y hxy
    have cons (z : K) : (Fin.cons z (Fin.elim0 : Fin 0 → K)) = fun _ => z :=
      funext fun i => Fin.eq_zero i ▸ rfl
    constructor
    · intro t
      have h := hf Fin.elim0 (t ∘ eA.symm) x y (fun j => by
        simpa only [c, Fin.append_left] using hxy (Fin.castAdd n j))
      simp only [U, numberedFamily, mem_ofPred_eq, cons, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self,
        Function.comp_id] at h
      exact h
    · intro t
      have h := hg Fin.elim0 (t ∘ eB.symm) x y (fun j => by
        simpa only [c, Fin.append_right] using hxy (Fin.natAdd m j))
      simp only [V, numberedFamily, mem_ofPred_eq, cons, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self,
        Function.comp_id] at h
      exact h

private theorem unary_add_base_graph (I : ContractionComparisonInputs S) {w : K}
    (hw : w ∈ S.carrier .vf) {R : Type} :
    MixedPred S (fun (v : Fin 1 ⊕ Fin 1 → K) (_ : R → RV0 O) =>
      v (.inl 0) + w = v (.inr 0)) := by
  let Q : Set K := {w}
  let a : Q := ⟨w, rfl⟩
  have hQ : Q ⊆ S.carrier .vf := singleton_subset_iff.mpr hw
  let F := I.algebra.terms
  let := convexStructure O L
  exact (mixedPredS_eq_term I.algebra.interpret hQ
    (cSub F.toFieldTerms (.var (.inr (1 : Fin 2))) (.var (.inr 0))) (.var (.inl a))
    ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)] (I := Fin 1 ⊕ Fin 1) (R := R)).congr fun v _ => by
      let assign : Q ⊕ Fin 2 → K := Sum.elim Subtype.val (v ∘ ![Sum.inl 0, Sum.inr 0])
      change (cSub F.toFieldTerms (.var (.inr (1 : Fin 2))) (.var (.inr 0))).realize assign = w ↔ _
      have eq := realize_cSub (O := O) (F := F.toFieldTerms)
        I.algebra.interpret.toInterpretsFieldTerms (.var (.inr (1 : Fin 2))) (.var (.inr 0)) assign
      rw [eq]
      change v (.inr 0) - v (.inl 0) = w ↔ _
      exact ⟨fun h => (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm,
        fun h => sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))⟩

private theorem choose_unary_shift (I : ContractionComparisonInputs S)
    (D : Set (Fin 1 → K)) (defD : MixedPred S (fun v (_ : Empty → RV0 O) => v ∈ D))
    (bound : IsBoundedVF O D) {d : K} (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) :
    ∃ w ∈ S.carrier .vf, O.valuation d < O.valuation w ∧ ∀ v ∈ D, O.valuation (v 0) < O.valuation w := by
  have hF := I.algebra.interpret
  have ltD : MixedPred S (fun (v : Fin 1 ⊕ Fin 1 → K) (_ : Empty → RV0 O) =>
      O.valuation (v (.inl 0)) ≤ O.valuation (v (.inr 0))) :=
    mixedPredS_val_le hF (empty_subset _ : (∅ : Set K) ⊆ S.carrier .vf)
      (.var (.inr (0 : Fin 2))) (.var (.inr 1))
      ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)] (I := Fin 1 ⊕ Fin 1) (R := Empty)
  let Q : Set K := {d}
  let dv : Q := ⟨d, rfl⟩
  have ltd : MixedPred S (fun (v : Fin 1 → K) (_ : Empty → RV0 O) =>
      O.valuation d < O.valuation (v 0)) :=
    (mixedPredS_val_le hF (singleton_subset_iff.mpr hd : Q ⊆ S.carrier .vf)
      (.var (.inr (0 : Fin 1))) (.var (.inl dv)) id).not.congr (fun _ _ => by
        rw [not_le]
        rfl)
  have defRange : MixedPred S (fun (v : Fin 1 → K) (_ : Empty → RV0 O) =>
      O.valuation d < O.valuation (v 0) ∧ ∀ x ∈ D, O.valuation (x 0) < O.valuation (v 0)) :=
    ltd.and (((defD.comap Sum.inr id).and ltD).exists_vf.not.congr fun _ _ => by
      simp only [not_exists, not_and, not_le, Sum.elim_inl, Sum.elim_inr, Function.comp_def])
  have witness : ∃ w : Fin 1 → K, O.valuation d < O.valuation (w 0) ∧
      ∀ v ∈ D, O.valuation (v 0) < O.valuation (w 0) := by
    obtain ⟨γ, _, hγ⟩ := (isBoundedVF_iff _).mp bound
    obtain ⟨ε, hε0, hε⟩ := I.covariance.section2.nontrivial
    let δ := max (O.valuation d) γ
    have hδ : 0 < δ := (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hd0)).trans_le (le_max_left _ _)
    have hεv : 0 < O.valuation ε := zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hε0)
    obtain ⟨w, hw⟩ := O.valuation_surjective (δ / O.valuation ε)
    have hlt : δ < O.valuation w := by
      rw [hw, lt_div_iff₀ hεv]
      exact mul_lt_of_lt_one_right hδ hε
    exact ⟨fun _ => w, (le_max_left _ _).trans_lt hlt,
      fun v hv => ((hγ v hv 0).trans (le_max_right _ _)).trans_lt hlt⟩
  obtain ⟨w, hw, hwd, hwb⟩ := exists_base_point I.points defRange witness
  exact ⟨w 0, hw 0, hwd, hwb⟩

/-- A bounded unary preparation depending only on the field input. The condition on its image
keeps the history and the resulting leading term in the same RV tuple. -/
structure ProperSharedUnaryHistory (S : SortedSubstructure M₀) (D : Set K) where
  arity : ℕ
  lead : Fin arity
  field : K → K
  history : K → Fin arity → RV0 O
  graph : MixedPred S (fun (v : Fin 1 ⊕ Fin 1 → K) (t : Fin arity → RV0 O) =>
    v (.inl 0) ∈ D ∧ field (v (.inl 0)) = v (.inr 0) ∧ history (v (.inl 0)) = t)
  bijective : BijOn (fun x => (field x, history x)) D
    {p : K × (Fin arity → RV0 O) | p.2 ∈ history '' D ∧ rv O p.1 = p.2 lead}
  subtract : ∀ x ∈ D, ∀ y ∈ D, history x = history y → field x - field y = x - y
  bounded : IsDoublyBoundedRV O (history '' D)
  finiteFibers : ∀ b, {t ∈ history '' D | t lead = b}.Finite
  nonzero : ∀ x ∈ D, field x ≠ 0

/-- Use a tag-free proper head on the shared VF projection. One preliminary translation gives
its field inputs a positive valuation lower bound. The proper head then records both families'
truncated center tests in the same history. -/
theorem exists_proper_shared_unary_history (I : ContractionComparisonInputs S)
    (A B : Fam 1 k) (hA : IsProperInvariant O A.carrier) (hB : IsProperInvariant O B.carrier) :
    let D := {x : K | (fun _ : Fin 1 => x) ∈ Prod.fst '' A.carrier ∪ Prod.fst '' B.carrier}
    ∃ H : ProperSharedUnaryHistory S D, ∀ x ∈ D, ∀ y ∈ D, H.history x = H.history y →
      (∀ t, ((fun _ => x), t) ∈ A.carrier ↔ ((fun _ => y), t) ∈ A.carrier) ∧
      (∀ t, ((fun _ => x), t) ∈ B.carrier ↔ ((fun _ => y), t) ∈ B.carrier) := by
  intro D
  obtain ⟨d, m, c, hd, hd0, hc, invA, invB, decide⟩ := exists_common_proper_unary_centers I A B hA hB
  let proj := Prod.fst '' A.carrier ∪ Prod.fst '' B.carrier
  have def_proj (C : Fam 1 k) :
      MixedPred S (fun (v : Fin 1 → K) (_ : Empty → RV0 O) => v ∈ Prod.fst '' C.carrier) := by
    let _ := C.finiteTags
    have dC : MixedPred S (fun (v : Fin 1 → K) (t : C.tags → RV0 O) => (v, t) ∈ C.carrier) := C.definable
    have dC' : MixedPred S (fun (v : Fin 1 ⊕ Empty → K) (t : Empty ⊕ C.tags → RV0 O) =>
        (v ∘ Sum.inl, t ∘ Sum.inr) ∈ C.carrier) := dC.comap Sum.inl Sum.inr
    refine (dC'.exists_mixed (Y := Empty) (Z := C.tags)).congr fun v _ => ?_
    change (∃ (_ : Empty → K) (t : C.tags → RV0 O), (v, t) ∈ C.carrier) ↔ v ∈ Prod.fst '' C.carrier
    exact ⟨fun ⟨_, t, ht⟩ => ⟨(v, t), ht, rfl⟩,
      fun ⟨⟨_, t⟩, ht, rfl⟩ => ⟨Empty.elim, t, ht⟩⟩
  have dD : MixedPred S (fun (v : Fin 1 → K) (_ : Empty → RV0 O) => v ∈ proj) :=
    (def_proj A).or (def_proj B)
  have bproj : IsBoundedVF O proj := by
    obtain ⟨δ, hδ, hba⟩ := (isBoundedVF_iff _).mp hA.bounded
    obtain ⟨ε, _, hbb⟩ := (isBoundedVF_iff _).mp hB.bounded
    refine (isBoundedVF_iff _).mpr ⟨max δ ε, ((zero_lt_iff.mpr hδ).trans_le (le_max_left _ _)).ne', ?_⟩
    intro v hv i
    rcases hv with ha | hb
    · exact (hba v ha i).trans (le_max_left _ _)
    · exact (hbb v hb i).trans (le_max_right _ _)
  obtain ⟨w, hw, hwd, hwb⟩ := choose_unary_shift I _ dD bproj hd hd0
  let U : Set (Fin 1 → K) := {v | (fun i => v i - w) ∈ proj}
  have hU : MixedPred S (fun (v : Fin 1 → K) (_ : Empty → RV0 O) => v ∈ U) := by
    have hg := (unary_add_base_graph I hw (R := Empty)).comap Sum.swap id
    refine (((dD.comap Sum.inr id).and hg).exists_vf).congr fun v _ => ?_
    change (∃ x : Fin 1 → K, x ∈ proj ∧ x 0 + w = v 0) ↔ _
    constructor
    · rintro ⟨x, hx, heq⟩
      have he' : x = fun i => v i - w := funext fun i => by
        rw [Fin.eq_zero i]
        exact eq_sub_of_add_eq heq
      change (fun i => v i - w) ∈ proj
      rwa [← he']
    · intro h
      exact ⟨fun i => v i - w, h, sub_add_cancel _ _⟩
  let X : Fam 1 0 :=
    { tags := Fin 0
      finiteTags := inferInstance
      select := Fin.elim0
      carrier := {p | p.1 ∈ U}
      definable := by
        have hm : MixedPred S (fun (v : Fin 1 → K) (_ : Fin 0 → RV0 O) => v ∈ U) :=
          hU.comap id Empty.elim
        exact hm
      finiteFibers := fun _ _ => Set.toFinite _ }
  have hwv : O.valuation w ≠ 0 :=
    ((zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hd0)).trans hwd).ne'
  have hval (v : Fin 1 → K) (hv : v ∈ U) : O.valuation (v 0) = O.valuation w := by
    rw [← sub_add_cancel (v 0) w]
    exact O.valuation.map_add_eq_of_lt_right (hwb (fun i => v i - w) hv)
  have invariant : ∀ t, IsInvariant O (fun _ : Fin 1 => O.valuation d) (vfFiber X.carrier t) := by
    intro t
    refine isInvariant_iff.mpr fun v z hvz => ?_
    change (fun i => v i - w) ∈ proj ↔
      (fun i => z i - w) ∈ proj
    have hz : ∀ i : Fin 1, SameClass O (O.valuation d) (v i - w) (z i - w) := by
      intro i
      have hn := (map_ne_zero O.valuation).mpr hd0
      rw [sameClass_iff hn, sub_sub_sub_cancel_right, ← sameClass_iff hn]
      exact hvz i
    have mem_change (C : Fam 1 k) (inv : ∀ t,
        IsInvariant O (fun _ : Fin 1 => O.valuation d) (vfFiber C.carrier t)) :
        (fun i => v i - w) ∈ Prod.fst '' C.carrier ↔ (fun i => z i - w) ∈ Prod.fst '' C.carrier := by
      constructor
      · rintro ⟨⟨x, t⟩, hx, rfl_eq⟩
        exact ⟨(fun i => z i - w, t), (isInvariant_iff.mp (inv t) _ _ hz).mp
          (rfl_eq ▸ hx), rfl⟩
      · rintro ⟨⟨x, t⟩, hx, rfl_eq⟩
        exact ⟨(fun i => v i - w, t), (isInvariant_iff.mp (inv t) _ _ hz).mpr
          (rfl_eq ▸ hx), rfl⟩
    exact or_congr (mem_change A invA) (mem_change B invB)
  have hX : IsProperInvariant O X.carrier := by
    refine ⟨(isBoundedVF_iff _).mpr ⟨O.valuation w, hwv, ?_⟩,
      (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩,
      _, (map_ne_zero O.valuation).mpr hd0, invariant⟩
    rintro v ⟨p, hp, rfl⟩ i
    rw [Fin.eq_zero i, hval p.1 hp]
  have lower : ∀ p ∈ X.carrier, O.valuation d ≤ O.valuation (p.1 0) := by
    intro p hp
    rw [hval p.1 hp]
    exact hwd.le
  let c' (i : Fin m) (_ : Fin 0 → K) (_ : X.tags → RV0 O) := c i + w
  have hc' (i : Fin m) : MixedPred S (I := Fin 0 ⊕ Unit) (R := X.tags)
      (fun v t => v (.inr ()) = c' i (v ∘ Sum.inl) t) := by
    let ix : Fin 1 ⊕ Fin 1 → (Fin 0 ⊕ Unit) ⊕ Fin 1 :=
      Sum.elim Sum.inr (fun _ => Sum.inl (.inr ()))
    have hg := (unary_add_base_graph I hw (R := X.tags)).comap ix id
    refine (((hc i).comap Sum.inr Empty.elim).and hg).exists_vf.congr fun v _ => ?_
    change (∃ x : Fin 1 → K, x 0 = c i ∧ x 0 + w = v (.inr ())) ↔ v (.inr ()) = c i + w
    exact ⟨fun ⟨x, hx, eq⟩ => eq.symm.trans (congrArg (· + w) hx),
      fun eq => ⟨fun _ => c i, rfl, eq.symm⟩⟩
  obtain ⟨Y, f, ⟨H⟩, reads⟩ := exists_properContractionHead_refining I.covariance I.preparation
    I.points X hX hd hd0 invariant lower c' hc' (fun _ _ => continuousOn_const)
  let G : ContractionHead .proper X Y f := .proper H
  let get (x : K) : PreparationPoint O (Fin 1) X.tags := (fun _ => x + w, Fin.elim0)
  have get_mem (x : K) : get x ∈ X.carrier ↔ x ∈ D := by
    change (fun _ : Fin 1 => x + w - w) ∈ proj ↔ _
    rw [add_sub_cancel_right]
    rfl
  have gen (p : PreparationPoint O (Fin 1) X.tags) (hp : p ∈ X.carrier) : ∃ x ∈ D, get x = p := by
    let x := p.1 0 - w
    have hx : get x = p := Prod.ext (funext fun i => (sub_add_cancel _ _).trans
      (congrArg p.1 (Fin.eq_zero i).symm)) (Subsingleton.elim _ _)
    exact ⟨x, (get_mem x).mp (hx.symm ▸ hp), hx⟩
  let field (x : K) := (f (get x)).1 0
  let history (x : K) := (f (get x)).2 ∘ H.dst
  let lead := H.dst.symm (Y.select (Fin.last 0))
  have lead_eq (x : K) : history x lead = (f (get x)).2 (Y.select (Fin.last 0)) :=
    congrArg (f (get x)).2 (H.dst.apply_symm_apply _)
  have restore (t : Fin H.dstArity → RV0 O) : (t ∘ H.dst.symm) ∘ H.dst = t := by
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have restore' (t : Y.tags → RV0 O) : (t ∘ H.dst) ∘ H.dst.symm = t := by
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have image_y (t : Fin H.dstArity → RV0 O) : t ∈ history '' D ↔
      (Fin.elim0, t ∘ H.dst.symm) ∈ Y.carrier := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (Fin.elim0, ((f (get x)).2 ∘ H.dst) ∘ H.dst.symm) ∈ Y.carrier
      rw [restore']
      have im := mem_image_of_mem f ((get_mem x).mpr hx)
      rw [H.image] at im
      exact (Subsingleton.elim (Fin.elim0 : Fin 0 → K) ((f (get x)).1 ∘ Fin.succ)).symm ▸ im.1
    · intro ht
      have := G.image_contractHead.2
      rw [← this] at ht
      obtain ⟨p, hp, hq⟩ := ht
      obtain ⟨x, hx, rfl⟩ := gen p hp
      exact ⟨x, hx, (congrArg (· ∘ H.dst) (congrArg Prod.snd hq)).trans (restore t)⟩
  have hGraph : MixedPred S (fun (v : Fin 1 ⊕ Fin 1 → K) (t : Fin H.dstArity → RV0 O) =>
      v (.inl 0) ∈ D ∧ field (v (.inl 0)) = v (.inr 0) ∧ history (v (.inl 0)) = t) := by
    let ix : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    let rt : Fin H.srcArity ⊕ Fin H.dstArity → Fin H.dstArity :=
      Sum.elim (fun i => (H.src i).elim0) id
    have hg := H.graph.comap ix rt
    let jx : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    have ha := (unary_add_base_graph I hw (R := Fin H.dstArity)).comap jx id
    refine ((ha.and hg).exists_vf).congr fun v t => ?_
    have empty : t ∘ rt ∘ Sum.inl ∘ H.src.symm = (Fin.elim0 : X.tags → RV0 O) :=
      Subsingleton.elim _ _
    change (∃ z : Fin 1 → K, v (.inl 0) + w = z 0 ∧
      (z, t ∘ rt ∘ Sum.inl ∘ H.src.symm) ∈ X.carrier ∧
      ((f (z, t ∘ rt ∘ Sum.inl ∘ H.src.symm)).1,
        (f (z, t ∘ rt ∘ Sum.inl ∘ H.src.symm)).2 ∘ H.dst) = (v ∘ Sum.inr, t)) ↔ _
    rw [empty]
    constructor
    · rintro ⟨z, hshift, hp, eq⟩
      have hz : z = (get (v (.inl 0))).1 := funext fun i => by
        rw [Fin.eq_zero i]; exact hshift.symm
      subst z
      exact ⟨(get_mem _).mp hp, congrArg (fun p => p.1 0) eq, congrArg Prod.snd eq⟩
    · rintro ⟨hx, hv, ht⟩
      refine ⟨(get (v (.inl 0))).1, rfl, (get_mem _).mpr hx, Prod.ext ?_ ht⟩
      exact funext fun i => by rw [Fin.eq_zero i]; exact hv
  refine ⟨⟨H.dstArity, lead, field, history, hGraph,
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have himg := mem_image_of_mem f ((get_mem x).mpr hx)
      rw [H.image] at himg
      exact ⟨mem_image_of_mem _ hx, himg.2.trans (lead_eq x).symm⟩
    · intro x hx y hy h
      have et : (f (get x)).2 = (f (get y)).2 := by
        have ht := congrArg Prod.snd h
        exact (restore' _).symm.trans ((congrArg (· ∘ H.dst.symm) ht).trans (restore' _))
      have ev : (f (get x)).1 = (f (get y)).1 := funext fun i => by
        rw [Fin.eq_zero i]
        exact congrArg Prod.fst h
      have g := G.image_contractHead.1 ((get_mem x).mpr hx) ((get_mem y).mpr hy) (Prod.ext ev et)
      exact add_right_cancel (congrArg (fun p : PreparationPoint O (Fin 1) X.tags => p.1 0) g)
    · rintro ⟨z, t⟩ ⟨ht, hz⟩
      have hq : ((fun _ : Fin 1 => z), t ∘ H.dst.symm) ∈ f '' X.carrier := by
        rw [H.image]
        exact ⟨(Subsingleton.elim (Fin.elim0 : Fin 0 → K) ((fun _ : Fin 1 => z) ∘ Fin.succ)) ▸
          (image_y t).mp ht, hz⟩
      obtain ⟨p, hp, eq⟩ := hq
      obtain ⟨x, hx, rfl⟩ := gen p hp
      exact ⟨x, hx, Prod.ext (congrArg (fun q : PreparationPoint O (Fin 1) Y.tags => q.1 0) eq)
        ((congrArg (· ∘ H.dst) (congrArg Prod.snd eq)).trans (restore t))⟩
  · intro x hx y hy et
    have et' : (f (get x)).2 = (f (get y)).2 :=
      (restore' _).symm.trans ((congrArg (· ∘ H.dst.symm) et).trans (restore' _))
    simpa only [get, add_sub_add_right_eq_sub] using G.head_sub_eq (get x) ((get_mem x).mpr hx)
      (get y) ((get_mem y).mpr hy) (Subsingleton.elim _ _) et'
  · obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp H.targetProper.doublyBounded
    refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩
    rintro t ht i
    have hty := (image_y t).mp ht
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      hb (t ∘ H.dst.symm) (mem_image_of_mem Prod.snd hty) (H.dst i)
  · intro b
    have inj : Function.Injective
        (fun t : Fin H.dstArity → RV0 O => t ∘ H.dst.symm) := by
      intro s t e
      exact (restore s).symm.trans ((congrArg (· ∘ H.dst) e).trans (restore t))
    apply ((Y.finiteFibers Fin.elim0 (fun _ => b)).preimage inj.injOn).subset
    intro t ht
    exact ⟨(image_y t).mp ht.1, funext fun i => Fin.eq_zero i ▸ ht.2⟩
  · intro x hx
    exact G.proper_new_lead_ne_zero (get x) ((get_mem x).mpr hx)
  · intro x hx y hy et
    have et' : (f (get x)).2 = (f (get y)).2 :=
      (restore' _).symm.trans ((congrArg (· ∘ H.dst.symm) et).trans (restore' _))
    have hmem : contractHead f (get x) = contractHead f (get y) := Prod.ext (Subsingleton.elim _ _) et'
    exact decide x y (fun j => by
      simpa only [get, c', add_sub_add_right_eq_sub] using
        (reads (get x) ((get_mem x).mpr hx) (get y) ((get_mem y).mpr hy) hmem).2 j)

end

/-! ### Reading a glued field row as a terminal retained family -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "W" => MixedVariables 1 Empty
local notation "FAM" => RetainedFieldFamily M₀ S

variable {k h r : ℕ}
  {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S 1 k}
  {e : Fin r ≃ A.tags} {j : A.tags} {bound : ℕ}
  {Q : SortedAssignment (CanonicalSort O) (MixedVariables 1 Empty) →
    SortedAssignment (CanonicalSort O) (RVVariables (Fin h)) → Prop}
  {defQ : DefinableRelation (canonicalStructure (L := L) O hO.out P) S.carrier Q}
  {J : MuRVIndex S h 1}

@[expose] def GluedMuRVObject.fieldRowSelect (_G : GluedMuRVObject J ((RetainedFieldFamily.measuredFieldRow A e j bound).descend defQ)) : Fin (k + 1) → Fin (h + r) :=
  Fin.lastCases (rvHead (J.select 0)) (rvTail ∘ e.symm ∘ A.select)

variable (G : GluedMuRVObject J ((RetainedFieldFamily.measuredFieldRow A e j bound).descend defQ))

theorem GluedMuRVObject.fieldRow_label (x : G.obj.carrier) :
    G.obj.label x ∘ preparedHeadReadingOrder k = G.flat x ∘ G.fieldRowSelect := by
  funext i
  refine Fin.lastCases ?_ (fun q => ?_) i
  · have ho : preparedHeadReadingOrder k (Fin.last k) = Fin.castAdd k (0 : Fin 1) := by
      change preparedHeadReadingOrder k (finSumFinEquiv (Sum.inr (0 : Fin 1))) = _
      simp [preparedHeadReadingOrder]
    have he := congrFun (G.label_index x) 0
    change G.obj.label x (preparedHeadReadingOrder k (Fin.last k)) =
      G.flat x (G.fieldRowSelect (Fin.last k))
    rw [ho, GluedMuRVObject.fieldRowSelect, Fin.lastCases_last]
    exact he
  · have ho : preparedHeadReadingOrder k (Fin.castSucc q) = Fin.natAdd 1 q := by
      change preparedHeadReadingOrder k (finSumFinEquiv (Sum.inl q : Fin k ⊕ Fin 1)) = _
      simp [preparedHeadReadingOrder]
    obtain ⟨p, _, hp⟩ := G.label_tail_mem x
    have he := ((relativeProjectionGraph_iff ..).mp hp).2
    change G.obj.label x (preparedHeadReadingOrder k (Fin.castSucc q)) =
      G.flat x (G.fieldRowSelect (Fin.castSucc q))
    rw [ho, GluedMuRVObject.fieldRowSelect, Fin.lastCases_castSucc]
    exact congrFun he q

theorem GluedMuRVObject.fieldRow_form (x : G.obj.carrier) : G.obj.form x = G.tail x (e.symm j) := by
  obtain ⟨p, _, hp⟩ := G.form_mem x
  exact congrFun ((relativeProjectionGraph_iff ..).mp hp).2 0

/-- The family whose tags are the flattened history and the original tags. -/
@[expose] def GluedMuRVObject.fieldRowTerminal : FAM 0 (k + 1) where
  tags := Fin (h + r)
  finiteTags := inferInstance
  select := G.fieldRowSelect
  carrier := {p | p.2 ∘ Fin.cast G.arity_eq ∈ G.obj.carrier}
  definable := by
    let ren : ∀ s, RVVariables (Fin (h + r)) s → MixedVariables 0 (Fin (h + r)) s
      | .vf => PEmpty.elim
      | .rv => id
    have hd := isRVSet_precomp (Fin.cast G.arity_eq) G.obj.definable
    exact hd.pullback_relabel ren
  finiteFibers := by
    intro a b
    let map (v : Fin (h + r) → RV0 O) : Fin G.obj.arity → RV0 O := v ∘ Fin.cast G.arity_eq
    have inj : Function.Injective map := fun x y eq => funext fun i => congrFun eq (Fin.cast G.arity_eq.symm i)
    let D := {x : G.obj.carrier | G.obj.label x = b ∘ (preparedHeadReadingOrder k).symm}
    have hD : D.Finite := G.obj.finiteFibers _
    refine ((hD.image Subtype.val).preimage inj.injOn).subset ?_
    rintro t ⟨ht, he⟩
    let x : G.obj.carrier := ⟨map t, ht⟩
    have hx : G.flat x = t := funext fun i => congrArg t (Fin.ext rfl)
    refine ⟨x, ?_, rfl⟩
    have eq := (G.fieldRow_label x).trans (hx.symm ▸ he)
    exact funext fun i => (congrArg (G.obj.label x) ((preparedHeadReadingOrder k).apply_symm_apply i).symm).trans
      (congrFun eq ((preparedHeadReadingOrder k).symm i))

theorem GluedMuRVObject.fieldRowTerminal_mem (a : Fin 0 → K) (t : Fin (h + r) → RV0 O) :
    (a, t) ∈ G.fieldRowTerminal.carrier ↔
      (t ∘ rvHead) ∈ J.labels ∧ ∃ p, Q p (rvTupleAssignment (t ∘ rvHead)) ∧
        (p .vf, (t ∘ rvTail) ∘ e.symm) ∈ A.carrier ∧
        ∀ i, (t ∘ rvTail) (e.symm (A.select i)) ≠ 0 := by
  refine (G.carrier_iff t).trans ?_
  refine and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ => ?_
  exact RetainedFieldFamily.topFieldFiberTags_mem A e p (rvTupleAssignment (t ∘ rvTail))

/-- The terminal component is the glued object in the usual order of structural labels. -/
theorem GluedMuRVObject.fieldRowTerminal_isomorphic (I : RVAlgebraInputs S) :
    ∃ nz : ∀ p ∈ G.fieldRowTerminal.carrier, p.2 (rvTail (e.symm j)) ≠ 0,
      G.obj.Isomorphic ((retainedTerminalComponent G.fieldRowTerminal (Equiv.refl _)
        (rvTail (e.symm j)) nz).relabel (preparedHeadReadingOrder k)) := by
  have nz : ∀ p ∈ G.fieldRowTerminal.carrier, p.2 (rvTail (e.symm j)) ≠ 0 := by
    intro p hp
    let x : G.obj.carrier := ⟨p.2 ∘ Fin.cast G.arity_eq, hp⟩
    have ht : G.tail x = p.2 ∘ rvTail := by
      funext i
      exact congrArg p.2 (Fin.ext rfl)
    rw [← show G.tail x (e.symm j) = p.2 (rvTail (e.symm j)) from congrFun ht _,
      ← G.fieldRow_form x]
    exact G.obj.form_ne_zero x
  refine ⟨nz, ?_⟩
  let V := retainedTerminalComponent G.fieldRowTerminal (Equiv.refl _) (rvTail (e.symm j)) nz
  let Q₀ := retainedTerminalLe G.fieldRowTerminal (Equiv.refl _)
  let ren : Fin V.arity ≃ Fin G.obj.arity := finCongr G.arity_eq.symm
  have eq (t : Fin G.obj.arity → RV0 O) (ht : t ∈ G.obj.carrier) :
      (t ∘ ren) ∘ G.fieldRowSelect = G.obj.label ⟨t, ht⟩ ∘ preparedHeadReadingOrder k :=
    (G.fieldRow_label ⟨t, ht⟩).symm
  have mem (t : Fin G.obj.arity → RV0 O) : t ∈ G.obj.carrier ↔ t ∘ ren ∈ V.carrier := by
    have he : (t ∘ ren) ∘ Fin.cast G.arity_eq = t := funext fun i => congrArg t (Fin.ext rfl)
    refine Iff.trans ?_ (mem_top_degree_iff Q₀).symm
    change t ∈ G.obj.carrier ↔ ∃ _ : (t ∘ ren) ∘ Fin.cast G.arity_eq ∈ G.obj.carrier,
      ∀ i, (t ∘ ren) (G.fieldRowSelect i) ≠ 0
    rw [he]
    exact ⟨fun ht => ⟨ht, fun i => (congrFun (eq t ht) i).symm ▸ G.obj.nonzero ⟨t, ht⟩ _⟩,
      fun ht => ht.1⟩
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat G.obj
    (V.relabel (preparedHeadReadingOrder k)) ren mem 1 ?_ ?_
  · intro x
    let y : (Q₀.component (k + 1)).carrier := ⟨x.val ∘ ren, (mem _).mp x.property⟩
    funext i
    change (Q₀.component (k + 1)).label y ((preparedHeadReadingOrder k).symm i) = G.obj.label x i
    rw [top_label_eq Q₀ y]
    exact (congrFun (eq x.val x.property) ((preparedHeadReadingOrder k).symm i)).trans
      (congrArg (G.obj.label x) ((preparedHeadReadingOrder k).apply_symm_apply i))
  · intro x
    rw [residueRV_sign_one]
    exact (G.fieldRow_form x).trans (mul_one (G.tail x (e.symm j))).symm

end

end IntegrationTCVF.Section5
