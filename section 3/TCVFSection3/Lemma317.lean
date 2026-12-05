module

public import TCVFSection3.FiberedPieces
public import Section4.RectangleGeneration
public import Section4.MeasurableCharts
public import Section4.CommonValueRefinement
import all Section4.RectangleDecomposition
import all Section4.CanonicalChartMaps
import all Section4.RectangleClasses
import all Section4.SliceComparison
import all Section4.PositiveRectangles
import all Section4.CellProducts
import all Section4.MeasurableCharts
import all Section4.ValueStratification

/-!
# Lemma 3.17

`lemma_3_17` states that a definable `A ⊆ RV^k × Γ^l` whose `RV`-coordinates are nonzero has a
fibered decomposition (`HasFiberedDecomposition`): finitely many definable injections into the
projection `U` of `A`, with images partitioning `U`, along which the pulled-back fibers of `A`
assemble into products `U_i × I_i^♯` with `U_i ⊆ (K^+)^{k_i}`, `I_i ⊆ Γ^{l_i}`, `k_i + l_i = k + l`
and `k_i ≤ k`. The variant `lemma_3_17_monomial` also records that the injections are monomial
maps (`MonomialOn`).

The proof uses the first paper's Lemma 4.20 instead of the paper's induction on `k`. The positive
part of `U` is covered by the charts of the first paper's `canonical_rectangles`; each chart is
refined so that the fibers of `A` become value sets in the chart coordinates (`fibered_refinement`,
with the separation and the shear invariance of the fibers from module
`TCVFSection3.FiberedCharts`), and each refined chart is a piece (`exists_fiberedPiece`); this
gives `hasFiberedDecomposition_of_positive`. The signs of the coordinates of `U` are then handled
by `hasFiberedDecompositionWith_of_pos`. The hypotheses are those of the first paper's Lemma 4.20
and `rv(-1)` in the base.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field F]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)) (hs : v.comp s = LinearMap.id)
  {G : Submodule F (Additive O.ValueGroupˣ)}
  {J JG : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  (P : F → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := J) O hO.out P))

local instance lemma317AdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

/-! ### The fibers as sets in `RV^{k + l}` -/

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem isRVSet_signedFibers (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ}
    {A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))}
    (hA : isRVSet _ S (mixedValuePullback O hO.out A)) (η : Fin l → Bool) :
    isRVSet _ S (signedFibers A η) := by
  have hpos : isRVSet _ S {w : Fin (k + l) → RV0 O | ∀ i, IsPositiveRV O (w i)} := by
    have h := isRVSet_iInter (S := S) fun i : Fin (k + l) =>
      isRVSet_pos (S := S) (I := Fin (k + l)) i
    convert h using 1
    ext w
    simp
  have hpre := isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (finSumFinEquiv : Fin k ⊕ Fin l → Fin (k + l))
    (isRVSet_preimage (isRVSet_mapGraph_signFlip neg (Sum.elim (fun _ => false) η)) hA)
  have e (w : Fin (k + l) → RV0 O) :
      signFlip (Sum.elim (fun _ => false) η) (w ∘ finSumFinEquiv) =
        Sum.elim (w ∘ Fin.castAdd l) (signFlip η (w ∘ Fin.natAdd k)) := by
    funext x
    cases x <;> simp [signFlip]
  convert isRVSet_inter hpos hpre using 1
  ext w
  change (_ ∧ _) ↔ (_ ∧ signFlip (Sum.elim (fun _ => false) η) (w ∘ finSumFinEquiv) ∈
    mixedValuePullback O hO.out A)
  rw [e, mem_mixedValuePullback_iff]
  constructor
  · rintro ⟨hp, hA'⟩
    exact ⟨hp, signFlip_ne_zero η (fun j => (hp _).ne_zero O), hA'⟩
  · rintro ⟨hp, -, hA'⟩
    exact ⟨hp, hA'⟩

include hv in
theorem mem_signedFibers_congr {k l : ℕ}
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))) (η : Fin l → Bool)
    (x : Fin k → Additive (PositiveRV O)) {y y' : Fin l → Additive (PositiveRV O)}
    (h : v ∘ y = v ∘ y') :
    combine (codeTuple O x) (codeTuple O y) ∈ signedFibers A η ↔
      combine (codeTuple O x) (codeTuple O y') ∈ signedFibers A η := by
  rw [mem_signedFibers_iff, mem_signedFibers_iff]
  have hl : signedLabel O hO.out ∘ codeTuple O y = signedLabel O hO.out ∘ codeTuple O y' := by
    funext j
    simp only [Function.comp_apply]
    rw [signedLabel_codeTuple v hv, signedLabel_codeTuple v hv]
    exact congrArg _ (congrFun h j)
  rw [signedLabel_signFlip_congr η (t := codeTuple O y) (t' := codeTuple O y')
    (fun j => (positiveRVToRV0_pos O _).ne_zero O) (fun j => (positiveRVToRV0_pos O _).ne_zero O) hl]

include hv hs in
/-- On a value cell, membership in the fibers is a residue test on the first factor. -/
theorem signedFibers_test {k l : ℕ}
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))) (η : Fin l → Bool)
    (V : Set (Fin (k + l) → Additive O.ValueGroupˣ)) (R : Set (Fin (k + l) → v.ker))
    (htest : ∀ a b, a ∈ V →
      (codeTuple O (fun j => s (a j) + (b j).val) ∈ signedFibers A η ↔ b ∈ R))
    (t : Fin k → Additive (PositiveRV O)) (y : Fin l → Additive (PositiveRV O))
    (hty : combine (v ∘ t) (v ∘ y) ∈ V) :
    combine (codeTuple O t) (codeTuple O y) ∈ signedFibers A η ↔
      combine (fun j => splitUnit v s hs (t j)) (0 : Fin l → v.ker) ∈ R := by
  rw [mem_signedFibers_congr v hv A η t (y' := s ∘ (v ∘ y))
    (funext fun j => (LinearMap.congr_fun hs (v (y j))).symm)]
  rw [← htest _ _ hty, ← codeTuple_combine]
  have e : combine t (s ∘ (v ∘ y)) = fun j => s (combine (v ∘ t) (v ∘ y) j) +
      (combine (fun j => splitUnit v s hs (t j)) (0 : Fin l → v.ker) j).val := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [combine_castAdd, combine_castAdd, combine_castAdd]
      change t i = s (v (t i)) + (t i - s (v (t i)))
      abel
    · rw [combine_natAdd, combine_natAdd, combine_natAdd]
      simp
  rw [e]

/-- The fibers in the linear model. -/
@[expose]
def codedFibers {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (η : Fin l → Bool) :
    Set ((Fin k → Additive (PositiveRV O)) × (Fin l → Additive (PositiveRV O))) :=
  {q | combine (codeTuple O q.1) (codeTuple O q.2) ∈ signedFibers A η}

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem mem_codedFibers {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (η : Fin l → Bool) (t : Fin k → Additive (PositiveRV O)) (y : Fin l → Additive (PositiveRV O)) :
    (t, y) ∈ codedFibers A η ↔ combine (codeTuple O t) (codeTuple O y) ∈ signedFibers A η :=
  Iff.rfl

/-! ### The points of a refined chart are definable -/

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem isRVSet_bool_iff {I : Type} {X : Set (I → RV0 O)} (hX : isRVSet _ S X) (a t : Bool) :
    isRVSet _ S {x | (a = true ∧ x ∈ X) ↔ t = true} := by
  cases a <;> cases t
  · convert isRVSet_univ (S := S) (I := I) using 1
    ext x
    simp
  · convert isRVSet_compl (isRVSet_univ (S := S) (I := I)) using 1
    ext x
    simp
  · convert isRVSet_compl hX using 1
    ext x
    simp
  · convert hX using 1
    ext x
    simp

/-- The fiber test of a refined chart, read in `RV`. -/
theorem exists_fiber_iff {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (η : Fin l → Bool) (W : Set (Fin (k + l) → Additive O.ValueGroupˣ))
    (x : Fin k → Additive (PositiveRV O)) :
    (∃ y : Fin l → Additive (PositiveRV O), combine (v ∘ x) (v ∘ y) ∈ W ∧
        (x, y) ∈ codedFibers A η) ↔
      ∃ y' : Fin l → RV0 O, combine (codeTuple O x) y' ∈ positiveSharp O v W ∩ signedFibers A η := by
  simp only [mem_codedFibers]
  constructor
  · rintro ⟨y, hW, hZ⟩
    refine ⟨codeTuple O y, ⟨?_, hZ⟩⟩
    rw [← codeTuple_combine]
    refine ⟨combine x y, ?_, rfl⟩
    change v ∘ combine x y ∈ W
    rw [comp_combine]
    exact hW
  · rintro ⟨y', ⟨w, hw, hcw⟩, hZ⟩
    have hx : w ∘ Fin.castAdd l = x := by
      apply codeTuple_injective O
      change codeTuple O w ∘ Fin.castAdd l = codeTuple O x
      rw [hcw, combine_comp_castAdd]
    have hw' : w = combine x (w ∘ Fin.natAdd k) := by
      conv_lhs => rw [← combine_eta w]
      rw [hx]
    refine ⟨w ∘ Fin.natAdd k, ?_, ?_⟩
    · rw [← comp_combine, ← hw']
      exact hw
    · rw [← codeTuple_combine, ← hw', hcw]
      exact hZ

/-- The points in `RV` of a chart refined by `fibered_refinement` form a definable set. -/
theorem isRVSet_refined_carrier
    (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → isRVSet _ S (positiveSharp O v D))
    (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ}
    {A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))}
    (hA : isRVSet _ S (mixedValuePullback O hO.out A)) {Λ : Type} [Fintype Λ]
    (idx : Λ → Fin l → Bool) (W : Λ → Set (Fin (k + l) → Additive O.ValueGroupˣ))
    (hW : ∀ e, (G : Set (Additive O.ValueGroupˣ)).Definable JG (W e))
    (c p : ChartPiece v G JG k) (hc : isRVSet _ S (codeTuple O '' c.carrier s))
    (S' : Set (Fin c.value.rank → Additive O.ValueGroupˣ))
    (hS' : (G : Set (Additive O.ValueGroupˣ)).Definable JG S') (act τ : Λ → Bool)
    (hchar : ∀ x, x ∈ p.carrier s ↔ x ∈ c.carrier s ∧ (v ∘ x) ∘ c.value.frame.free ∈ S' ∧
      ∀ e, ((act e = true ∧ ∃ y, combine (v ∘ x) (v ∘ y) ∈ W e ∧
        (x, y) ∈ codedFibers A (idx e)) ↔ τ e = true)) :
    isRVSet _ S (codeTuple O '' p.carrier s) := by
  let Ψ (e : Λ) : Set (Fin k → RV0 O) :=
    {t | ∃ y' : Fin l → RV0 O, combine t y' ∈ positiveSharp O v (W e) ∩ signedFibers A (idx e)}
  have hΨ (e : Λ) : isRVSet _ S (Ψ e) := by
    have h := isRVSet_project (M := canonicalStructure (L := J) O hO.out P) (S := S)
      (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
        (finSumFinEquiv.symm : Fin (k + l) → Fin k ⊕ Fin l)
        (isRVSet_inter (pull (hW e)) (isRVSet_signedFibers P S neg hA (idx e))))
    convert h using 1
    ext t
    rfl
  have hfree : isRVSet _ S {t : Fin k → RV0 O | t ∘ c.value.frame.free ∈ positiveSharp O v S'} :=
    isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
      (c.value.frame.free : Fin c.value.rank → Fin k) (pull hS')
  have hdef := isRVSet_inter (isRVSet_inter hc hfree)
    (isRVSet_iInter (S := S) fun e : Λ => isRVSet_bool_iff P S (hΨ e) (act e) (τ e))
  convert hdef using 1
  ext t
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxc, hxS, hpat⟩ := (hchar x).mp hx
    refine ⟨⟨⟨x, hxc, rfl⟩, ⟨x ∘ c.value.frame.free, hxS, rfl⟩⟩, fun e => ?_⟩
    change (act e = true ∧ codeTuple O x ∈ Ψ e) ↔ τ e = true
    rw [← hpat e, exists_fiber_iff v A (idx e) (W e) x]
    rfl
  · rintro ⟨⟨⟨x, hxc, rfl⟩, ⟨z, hz, hzx⟩⟩, hpat⟩
    refine ⟨x, (hchar x).mpr ⟨hxc, ?_, fun e => ?_⟩, rfl⟩
    · have hz' : z = x ∘ c.value.frame.free := codeTuple_injective O hzx
      rw [hz'] at hz
      exact hz
    · rw [exists_fiber_iff v A (idx e) (W e) x]
      exact hpat e

/-! ### The pieces over one chart -/

set_option maxHeartbeats 1600000 in
include hv hs in
/-- **The pieces of Lemma 3.17 over one chart** of a positive set: the chart is refined by
`fibered_refinement` and each refined chart is a piece. -/
theorem exists_pieces_of_chart
    (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
      P e (positiveRVToRV0 O x.toMul))
    (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
    (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → isRVSet _ S (positiveSharp O v D))
    (neg : rv O (-1) ∈ S.carrier .rv) (lang : ValueLanguage (J := JG) G)
    (sat : RealizesAffineAvoidance G (fun _ D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D))
    {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet _ S (mixedValuePullback O hO.out A))
    (N : (Fin l → Bool) → ℕ) (Vc : ∀ η, Fin (N η) → Set (Fin (k + l) → Additive O.ValueGroupˣ))
    (Rc : ∀ η, Fin (N η) → Set (Fin (k + l) → v.ker))
    (hVc : ∀ η i, (G : Set (Additive O.ValueGroupˣ)).Definable JG (Vc η i))
    (huniq : ∀ η a, ∃! i, a ∈ Vc η i)
    (htest : ∀ η a b i, a ∈ Vc η i →
      (codeTuple O (fun j => s (a j) + (b j).val) ∈ signedFibers A η ↔ b ∈ Rc η i))
    (hinv : ∀ η (L : (Additive O.ValueGroupˣ ⧸ G) →ₗ[F] v.ker)
      (x : Fin (k + l) → Additive (PositiveRV O)),
      codeTuple O x ∈ signedFibers A η → codeTuple O (shear v G L ∘ x) ∈ signedFibers A η)
    (c : ChartPiece v G JG k) (hc : isRVSet _ S (codeTuple O '' c.carrier s)) :
    ∃ (m : ℕ) (p : Fin m → FiberedPiece S A), (∀ i, MonomialOn S (p i).domain (p i).map) ∧
      Pairwise (fun i j => Disjoint ((p i).map '' (p i).domain) ((p j).map '' (p j).domain)) ∧
        (⋃ i, (p i).map '' (p i).domain) = codeTuple O '' c.carrier s := by
  classical
  let Zabs := codedFibers (O := O) A
  let Λ := Σ η : Fin l → Bool, Fin (N η)
  let idx : Λ → (Fin l → Bool) := Sigma.fst
  let W : Λ → Set (Fin (k + l) → Additive O.ValueGroupˣ) := fun e => Vc e.1 e.2
  let H : Λ → Set (Fin k → v.ker) := fun e => {a | combine a (0 : Fin l → v.ker) ∈ Rc e.1 e.2}
  have part : ∀ η w, ∃! e : Λ, idx e = η ∧ w ∈ W e := by
    intro η w
    obtain ⟨i, hi, hu⟩ := huniq η w
    refine ⟨⟨η, i⟩, ⟨rfl, hi⟩, ?_⟩
    rintro ⟨η', i'⟩ ⟨h1, h2⟩
    change η' = η at h1
    subst h1
    rw [hu i' h2]
  have inv : ∀ η (L : (Additive O.ValueGroupˣ ⧸ G) →ₗ[F] v.ker)
      (t : Fin k → Additive (PositiveRV O)) (y : Fin l → Additive (PositiveRV O)), (t, y) ∈ Zabs η →
      (shear v G L ∘ t, shear v G L ∘ y) ∈ Zabs η := by
    intro η L t y h
    rw [mem_codedFibers] at h ⊢
    have h' := hinv η L (combine t y) (by rw [codeTuple_combine]; exact h)
    rwa [comp_combine, codeTuple_combine] at h'
  obtain ⟨m, p, Jset, hJ, hdisj, hcover, hlaw, hcar⟩ :=
    fibered_refinement s hs lang sat (Z := Zabs) (idx := idx) (W := W)
      (hW := fun e => hVc e.1 e.2) (H := H) (part := part)
      (sep := by
        intro e t y hw
        exact signedFibers_test v hv s hs A e.1 (Vc e.1 e.2) (Rc e.1 e.2)
          (fun a b ha => htest e.1 a b e.2 ha) t y hw) (inv := inv) (c := c)
  have piece (j : Fin m) :
      ∃ q : FiberedPiece S A, MonomialOn S q.domain q.map ∧
        q.map '' q.domain = codeTuple O '' (p j).carrier s := by
    obtain ⟨S', hS', act, τ, hchar⟩ := hcar j
    have hcarj := isRVSet_refined_carrier v s P S pull neg hA idx W (fun e => hVc e.1 e.2) c
      (p j) hc S' hS' act τ hchar
    exact exists_fiberedPiece P powers v hv s hs S reps pull neg A (p j) hcarj (Jset j) (hJ j)
      (fun η z hz b hb y => (mem_codedFibers A η _ y).symm.trans (hlaw j η z hz b hb y))
  choose q hqm hq using piece
  refine ⟨m, q, hqm, fun i j hij => ?_, ?_⟩
  · change Disjoint ((q i).map '' (q i).domain) ((q j).map '' (q j).domain)
    rw [hq, hq]
    exact (Set.disjoint_image_iff (codeTuple_injective O)).mpr (hdisj hij)
  · simp_rw [hq]
    rw [← Set.image_iUnion, hcover]

/-! ### Lemma 3.17 -/

section Main

variable {JH : Language} [JH.Structure (Residue O)] (B : Set (Residue O))
  (g : F → PositiveField K →* PositiveField K)
  (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (primitives : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
  (base : ∀ t : S.carrier .rv,
    ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
    ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
  (qe : ∀ {n} (φ : SortedFormula J F (FullRVVariables S (Fin n))),
    ∃ q : SortedFormula J F (FullRVVariables S (Fin n)), q.IsQF ∧
      ∀ x, q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)
  (sat : ∀ m (Δ : Set (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m))),
    (∀ t : Finset (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m)), (↑t : Set _) ⊆ Δ →
      ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
    ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → isRVSet _ S (positiveSharp O v D))
  (neg : rv O (-1) ∈ S.carrier .rv)

set_option maxHeartbeats 1600000 in
include hv hs g agrees units clamp powers primitives base reps qe sat pull neg in
/-- **Lemma 3.17** for sets whose first factor is positive. -/
theorem hasFiberedDecomposition_of_positive {k l : ℕ}
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet _ S (mixedValuePullback O hO.out A))
    (hpos : ∀ p ∈ A, ∀ i, IsPositiveRV O (p.1 i)) :
    HasFiberedDecompositionWith S A (MonomialOn S) := by
  classical
  let U : Set (Fin k → RV0 O) := {t | ∃ γ, (t, γ) ∈ A}
  have hU : isRVSet _ S U := by
    have h := isRVSet_project (M := canonicalStructure (L := J) O hO.out P) (S := S) hA
    convert h using 1
    ext x
    constructor
    · rintro ⟨γ, hγ⟩
      choose t nt ht using fun j => signedLabel_rep O hO.out (γ j)
      have hl : signedLabel O hO.out ∘ t = γ := funext ht
      refine ⟨t, ?_⟩
      rw [mem_mixedValuePullback_iff]
      refine ⟨fun j => nt j, ?_⟩
      change (x, signedLabel O hO.out ∘ t) ∈ A
      rw [hl]
      exact hγ
    · rintro ⟨y, hy⟩
      rw [mem_mixedValuePullback_iff] at hy
      exact ⟨_, hy.2⟩
  have hUpos : ∀ x ∈ U, ∀ i, IsPositiveRV O (x i) := fun x ⟨γ, h⟩ i => hpos _ h i
  obtain ⟨n, p, cv, dj, supports, charts⟩ := canonical_rectangles v hv s hs G B hO.out P g
    agrees units clamp powers primitives S base qe sat U hU
  let lang : ValueLanguage (J := JG) G :=
    ⟨definableFun_of_graph primitives.value_mul,
      fun t => definableFun_of_graph (primitives.value_power t)⟩
  obtain ⟨C, hC, -, -, -, himg⟩ :=
    positive_partition_sets O v s hO.out P S lang @pull U hU hUpos p supports charts
  have hcarrier (i : Fin n) :
      (p i).asChart.carrier s = (p i).carrier (codeTuple O ⁻¹' U) :=
    (p i).asChart_carrier s _ (charts i)
  have hcdef (i : Fin n) : isRVSet _ S (codeTuple O '' (p i).asChart.carrier s) := by
    have h : codeTuple O '' (p i).asChart.carrier s = C i := by
      rw [himg i, ChartPiece.carrier, Set.image_image]
      rfl
    rw [h]
    exact hC i
  choose N Vc Rc hVc huniq htest using fun η : Fin l → Bool =>
    canonical_separated_partition v hv s hs G B hO.out P g agrees units clamp powers primitives S
      base qe (signedFibers A η) (isRVSet_signedFibers P S neg hA η)
  have hinv : ∀ (η : Fin l → Bool) (L : (Additive O.ValueGroupˣ ⧸ G) →ₗ[F] v.ker)
      (x : Fin (k + l) → Additive (PositiveRV O)),
      codeTuple O x ∈ signedFibers A η → codeTuple O (shear v G L ∘ x) ∈ signedFibers A η :=
    fun η L x hx => canonical_shear_invariant v hv s hs G B hO.out P g agrees units clamp powers
      S base qe (signedFibers A η) (isRVSet_signedFibers P S neg hA η) L x hx
  choose m q hqmono hqdisj hqcover using fun i : Fin n =>
    exists_pieces_of_chart v hv s hs P S powers reps pull neg lang (lang.avoidance sat) A hA N Vc
      Rc hVc huniq htest hinv (p i).asChart (hcdef i)
  let I := Σ i : Fin n, Fin (m i)
  let e := Fintype.equivFin I
  have hsub (i : Fin n) (a : Fin (m i)) :
      (q i a).map '' (q i a).domain ⊆ codeTuple O '' (p i).carrier (codeTuple O ⁻¹' U) := by
    rw [← hcarrier i, ← hqcover i]
    exact Set.subset_iUnion (fun a => (q i a).map '' (q i a).domain) a
  refine ⟨Fintype.card I, fun j => q (e.symm j).1 (e.symm j).2,
    fun j => hqmono (e.symm j).1 (e.symm j).2, ?_, ?_⟩
  · intro j j' hjj'
    change Disjoint ((q (e.symm j).1 (e.symm j).2).map '' (q (e.symm j).1 (e.symm j).2).domain)
      ((q (e.symm j').1 (e.symm j').2).map '' (q (e.symm j').1 (e.symm j').2).domain)
    have hne : e.symm j ≠ e.symm j' := fun h => hjj' (e.symm.injective h)
    generalize e.symm j = x at hne
    generalize e.symm j' = x' at hne
    obtain ⟨i, a⟩ := x
    obtain ⟨i', a'⟩ := x'
    by_cases hii : i = i'
    · subst hii
      have haa : a ≠ a' := fun h => hne (by rw [h])
      exact hqdisj i haa
    · exact Set.disjoint_of_subset (hsub i a) (hsub i' a')
        ((Set.disjoint_image_iff (codeTuple_injective O)).mpr (dj hii))
  · have h1 : (⋃ j, (q (e.symm j).1 (e.symm j).2).map '' (q (e.symm j).1 (e.symm j).2).domain) =
        ⋃ x : I, (q x.1 x.2).map '' (q x.1 x.2).domain :=
      e.symm.surjective.iUnion_comp (fun x : I => (q x.1 x.2).map '' (q x.1 x.2).domain)
    rw [h1, Set.iUnion_sigma]
    simp_rw [hqcover, hcarrier]
    rw [← Set.image_iUnion]
    have h2 : (⋃ i, (p i).carrier (codeTuple O ⁻¹' U)) = codeTuple O ⁻¹' U := by
      ext x
      rw [Set.mem_iUnion]
      exact (cv x).symm
    rw [h2, Set.image_preimage_eq_of_subset]
    intro x hx
    choose z hz using fun i => exists_positiveRV_of_positive O (hUpos x hx i)
    exact ⟨fun i => Additive.ofMul (z i), funext hz⟩

include hv hs g agrees units clamp powers primitives base reps qe sat pull neg in
/-- **Lemma 3.17**, with injections that are monomial maps on positive domains
(`MonomialOn`): on each piece, the injection is the inverse of a chart of the first paper's
Lemma 4.20, followed by a change of signs. -/
theorem lemma_3_17_monomial {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet _ S (mixedValuePullback O hO.out A)) (hnz : ∀ p ∈ A, ∀ i, p.1 i ≠ 0) :
    HasFiberedDecompositionWith S A (MonomialOn S) :=
  hasFiberedDecompositionWith_of_pos neg (MonomialOn S) (fun _ _ ε h => MonomialOn.signFlip S neg h ε)
    (fun A' hA' hpos' => hasFiberedDecomposition_of_positive v hv s hs P S B g agrees units clamp
      powers primitives base reps qe sat pull neg A' hA' hpos') A hA hnz

include hv hs g agrees units clamp powers primitives base reps qe sat pull neg in
/-- **Lemma 3.17.** Let `A ⊆ RV^k × Γ^l` be definable, with the coordinates of its first factor
nonzero. Then there are finitely many definable injections `ρ_i : V_i → U`, `V_i ⊆ RV^k`, whose
images partition the projection `U` of `A`, such that each set `⋃_{t ∈ V_i} t × A^♯_{ρ_i(t)}` is
`U_i × I_i^♯` with `U_i ⊆ (K^+)^{k_i}`, `I_i ⊆ Γ^{l_i}`, `k_i + l_i = k + l` and `k_i ≤ k`. -/
theorem lemma_3_17 {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet _ S (mixedValuePullback O hO.out A)) (hnz : ∀ p ∈ A, ∀ i, p.1 i ≠ 0) :
    HasFiberedDecomposition S A :=
  (lemma_3_17_monomial v hv s hs P S B g agrees units clamp powers primitives base reps qe sat
    pull neg A hA hnz).hasFiberedDecomposition

end Main

end IntegrationTCVF.Section3
