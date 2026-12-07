module

public import TCVFSection2.FixedBase
public import TCVFSection2.FiberContinuity

/-!
# Lemma 2.38 over a fixed base

The discontinuity locus of a function on a definable domain is described by a first-order
condition on its graph. Its first-coordinate projection uses the same parameters and gives
the exceptional set in Lemma 2.38.
-/

public section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section5
  Set Filter Topology

/-- A definable graph with the value in the last coordinate gives the `Option`-indexed graph
used by `lemma_2_38`. -/
theorem def_graph_option_of_fin {K : Type*} {L' : Language} [L'.Structure K]
    {m : ℕ} {A : Set (Fin m → K)} {f : (Fin m → K) → K}
    (hf : Def L' {w : Fin (m + 1) → K |
      w ∘ Fin.castSucc ∈ A ∧ f (w ∘ Fin.castSucc) = w (Fin.last m)}) :
    Def L' {w : Option (Fin m) → K | w ∘ some ∈ A ∧ f (w ∘ some) = w none} := by
  let e : Fin (m + 1) → Option (Fin m) := Fin.lastCases none some
  convert hf.preimage e using 1
  ext w
  have he : (w ∘ e) ∘ Fin.castSucc = w ∘ some := by
    funext i
    simp [Function.comp_apply, e]
  simp [he, Function.comp_apply, e]

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u, u}} [L.Structure K] {E : Type u} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {F : OrderedFieldTerms L} {B : ∀ s, Set (CanonicalSort O s)}

variable [TopologicalSpace K] [OrderTopology K]

/-- For the function in Lemma 2.38, the first projection of its discontinuity locus on
`A` is definable over the base of its graph. -/
theorem fixedDef_firstProjection_discontinuity
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} {A : Set (Fin (n + 1) → K)} {f : (Fin (n + 1) → K) → K}
    (hf : FixedDef (L := L) (hO := hO) (power := power) B
      {w : Fin (n + 2) → K | w ∘ Fin.castSucc ∈ A ∧ f (w ∘ Fin.castSucc) = w (Fin.last (n + 1))}) :
    FixedDef (L := L) (hO := hO) (power := power) B
      {w : Fin 1 → K | ∃ z : Fin n → K,
        Fin.cons (w 0) z ∈ A ∧ ¬ContinuousWithinAt f A (Fin.cons (w 0) z)} := by
  classical
  -- The tuple consists of the graph of the point, epsilon, delta, and the graph of the witness.
  let x : Fin (n + 1) → Fin (n + 3) := Fin.castAdd 1 ∘ Fin.castSucc
  let value : Fin (n + 3) := Fin.castAdd 1 (Fin.last (n + 1))
  let epsilon : Fin (n + 3) := Fin.natAdd (n + 2) (0 : Fin 1)
  let delta : Fin (n + 4) := Fin.natAdd (n + 3) (0 : Fin 1)
  let left : Fin (n + 3) → Fin ((n + 4) + (n + 2)) := Fin.castAdd (n + 2) ∘ Fin.castAdd 1
  let right : Fin (n + 2) → Fin ((n + 4) + (n + 2)) := Fin.natAdd (n + 4)
  let candidate : Set (Fin ((n + 4) + (n + 2)) → K) := {w |
    ((w ∘ right) ∘ Fin.castSucc ∈ A ∧
      f ((w ∘ right) ∘ Fin.castSucc) = w (right (Fin.last (n + 1)))) ∧
    (∀ i : Fin (n + 1), |w (right i.castSucc) - w (left (x i))| < w (Fin.castAdd (n + 2) delta)) ∧
    ¬|w (right (Fin.last (n + 1))) - w (left value)| < w (left epsilon)}
  have hclose : FixedDef (L := L) (hO := hO) (power := power) B
      {w : Fin ((n + 4) + (n + 2)) → K |
        ∀ i : Fin (n + 1), |w (right i.castSucc) - w (left (x i))| < w (Fin.castAdd (n + 2) delta)} := by
    simpa only [Set.iInter_ofPred] using
      FixedDef.iInter (fun i : Fin (n + 1) =>
        fixedDef_abs_sub_lt (hO := hO) (power := power) (B := B) hF
          (right i.castSucc) (left (x i)) (Fin.castAdd (n + 2) delta))
  have hCandidate : FixedDef (L := L) (hO := hO) (power := power) B candidate :=
    (hf.preimage right).inter (hclose.inter (fixedDef_abs_sub_lt hF _ _ _).compl)
  have hmem (u : Fin (n + 3) → K) (a : Fin 1 → K) (v : Fin (n + 2) → K) :
      Fin.append (Fin.append u a) v ∈ candidate ↔
        (v ∘ Fin.castSucc ∈ A ∧ f (v ∘ Fin.castSucc) = v (Fin.last (n + 1))) ∧
        (∀ i : Fin (n + 1), |v i.castSucc - u (x i)| < a 0) ∧
        u epsilon ≤ |v (Fin.last (n + 1)) - u value| := by
    simp only [candidate, left, right, delta, mem_ofPred_eq, Function.comp_def,
      Fin.append_left, Fin.append_right, not_lt]
  let jump : Set (Fin (n + 3) → K) := {u | ∀ δ, 0 < δ → ∃ y ∈ A,
    (∀ i, |y i - u (x i)| < δ) ∧ u epsilon ≤ |f y - u value|}
  have hJump : FixedDef (L := L) (hO := hO) (power := power) B jump := by
    have hPos := fixedDef_positive (hO := hO) (power := power) (B := B) hF delta
    have h := (hPos.compl.union (hCandidate.exists_coords (n := n + 4) (k := n + 2))).forall_coords
      (n := n + 3) (k := 1)
    convert h using 1
    ext u
    simp only [jump, mem_ofPred_eq, mem_union, mem_compl_iff, delta, Fin.append_right, hmem]
    constructor
    · intro hu a
      by_cases ha : 0 < a 0
      · obtain ⟨y, hy, hclose, hgap⟩ := hu (a 0) ha
        refine Or.inr ⟨Fin.snoc y (f y), ?_⟩
        simpa [Fin.snoc_comp_castSucc, hy] using And.intro hclose hgap
      · exact Or.inl ha
    · intro hu δ hδ
      rcases hu (fun _ => δ) with h | ⟨v, ⟨hv, hfv⟩, hclose, hgap⟩
      · exact (h hδ).elim
      · exact ⟨v ∘ Fin.castSucc, hv, hclose, by rwa [hfv]⟩
  have hGraphJump :=
    (hf.preimage (Fin.castAdd 1)).inter
      ((fixedDef_positive (hO := hO) (power := power) (B := B) hF epsilon).inter hJump)
  have hDiscontinuity : FixedDef (L := L) (hO := hO) (power := power) B
      {p : Fin (n + 1) → K | p ∈ A ∧ ¬ContinuousWithinAt f A p} := by
    have h := (hGraphJump.exists_coords (n := n + 2) (k := 1)).exists_coords (n := n + 1) (k := 1)
    convert h using 1
    ext p
    have hcast {k : ℕ} (i : Fin k) : i.castSucc = Fin.castAdd 1 i := rfl
    have hlast : Fin.last (n + 1) = Fin.natAdd (n + 1) (0 : Fin 1) := Fin.ext rfl
    simp only [mem_ofPred_eq, mem_inter_iff, jump, x, value, epsilon, Function.comp_def,
      hcast, hlast, Fin.append_left, Fin.append_right]
    rw [continuousWithinAt_iff_box]
    push Not
    constructor
    · rintro ⟨hp, ε, hε, hjump⟩
      exact ⟨fun _ => f p, fun _ => ε, ⟨hp, rfl⟩, hε, hjump⟩
    · rintro ⟨v, e, ⟨hp, hfv⟩, he, hjump⟩
      exact ⟨hp, e 0, he, by simpa [hfv] using hjump⟩
  have h := (hDiscontinuity.preimage (Fin.cast (Nat.add_comm n 1))).exists_coords (n := 1) (k := n)
  convert h using 1
  ext w
  simp [Fin.append_left_eq_cons, Function.comp_def]

set_option linter.style.haveILetI false in
/-- **Lemma 2.38.** For a function with graph definable over `B₀` that is continuous on each
first-coordinate fiber, the projection of its discontinuity locus is finite and definable over
`B₀`. Removing the fibers above this projection leaves a domain on which the function is
continuous. -/
theorem lemma_2_38_fixedBase (h : Section2Inputs K L O hO power F)
    {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L
      RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    (B₀ : ∀ s, Set (CanonicalSort O s))
    {n : ℕ} {A : Set (Fin (n + 1) → K)} {f : (Fin (n + 1) → K) → K}
    (hf : FixedDef (L := L) (hO := hO) (power := power) B₀ {w : Fin (n + 2) → K |
      w ∘ Fin.castSucc ∈ A ∧ f (w ∘ Fin.castSucc) = w (Fin.last (n + 1))})
    (hfib : ∀ a : K, ContinuousOn (fun z : Fin n → K => f (Fin.cons a z))
      {z | Fin.cons a z ∈ A}) :
    ∃ C : Set K, C.Finite ∧ FixedDef (L := L) (hO := hO) (power := power) B₀
        {w : Fin 1 → K | w 0 ∈ C} ∧
      C ⊆ {a | ∃ z : Fin n → K, Fin.cons a z ∈ A} ∧
      ContinuousOn f {x | x ∈ A ∧ x 0 ∉ C} ∧
      ∀ a ∈ C, ∃ z : Fin n → K, Fin.cons a z ∈ A ∧ ¬ ContinuousWithinAt f A (Fin.cons a z) := by
  letI := convexStructure O L
  have hgraph := def_graph_option_of_fin (hf.toDef R repVF)
  obtain ⟨N, hNfin, -, hNcont⟩ := lemma_2_38 h hgraph hfib
  let C : Set K := {a | ∃ z : Fin n → K,
    Fin.cons a z ∈ A ∧ ¬ ContinuousWithinAt f A (Fin.cons a z)}
  have hCsub : C ⊆ N := by
    rintro a ⟨z, hzA, hzdisc⟩
    by_contra haN
    let x : Fin (n + 1) → K := Fin.cons a z
    have hxN : x 0 ∉ N := haN
    have hnear : {y : Fin (n + 1) → K | y 0 ∉ N} ∈ 𝓝 x := by
      change (fun y : Fin (n + 1) → K => y 0) ⁻¹' Nᶜ ∈ 𝓝 x
      exact (hNfin.isClosed.isOpen_compl.preimage (continuous_apply 0)).mem_nhds hxN
    exact hzdisc ((continuousWithinAt_inter hnear).1 (hNcont x ⟨hzA, hxN⟩))
  refine ⟨C, hNfin.subset hCsub, fixedDef_firstProjection_discontinuity h.terms hf, ?_, ?_,
    fun _ ha => ha⟩
  · rintro a ⟨z, hzA, -⟩
    exact ⟨z, hzA⟩
  · rintro x ⟨hxA, hxC⟩
    apply ContinuousWithinAt.mono _ (fun _ hy => hy.1)
    by_contra hxdisc
    exact hxC ⟨Fin.tail x, by simpa only [Fin.cons_self_tail] using ⟨hxA, hxdisc⟩⟩

end IntegrationTCVF.Section2
