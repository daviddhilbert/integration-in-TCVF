module

public import TCVFSection3.FiberedCharts
public import TCVFSection3.FiberedDecomposition
public import Section4.RectangleClasses
public import Section4.SignedRectangleFactors
public import Section4.IndependentRectangleMatches
public import Section4.SliceWeights
public import Section4.SignedValueReflection
public import TCVFSection3.Exchange
import all Section4.CanonicalChartMaps
import all Section4.RectangleClasses
import all Section4.SliceComparison
import all Section4.PositiveRectangles
import all Section4.Scissors
import all Section2.RVDefinableEquivalence
import all Section2.RVVectorSpace
import all Section4.SignedRectangleFactors

/-!
# Pieces of Lemma 3.17 from charts

A chart of a positive set in `RV^k` (a frame, a value domain `D` and a residue set `R`) whose
points `assemble z b` carry fibers given by value sets (`(assemble z b, y)` is in the set
`Zrv A η` iff `(v z, v y) ∈ Jset η`) gives a piece of Lemma 3.17 (`exists_fiberedPiece`): the
injection is the inverse of the chart bijection `chartEquiv` (dividing by the monomial lifts, as in
the first paper's `chart_definably_equivalent`), the residue factor is the set of coded residues
and the value factor collects the value sets of the fibers over the sign patterns `η` of the
fiber coordinates.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field F]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]

/-! ### The chart bijection -/

/-- The bijection `f w ↦ y w` between the images of a set under two injective maps. -/
@[expose]
def imageEquiv {α β γ : Type*} (f : α → β) (y : α → γ) (W : Set α) (hf : Function.Injective f)
    (hy : Function.Injective y) : (f '' W) ≃ (y '' W) :=
  (Equiv.Set.imageOfInjOn f W hf.injOn).symm.trans (Equiv.Set.imageOfInjOn y W hy.injOn)

theorem imageEquiv_apply {α β γ : Type*} (f : α → β) (y : α → γ) (W : Set α)
    (hf : Function.Injective f) (hy : Function.Injective y) (w : α) (hw : w ∈ W) :
    imageEquiv f y W hf hy ⟨f w, w, hw, rfl⟩ = ⟨y w, w, hw, rfl⟩ := by
  have h : (Equiv.Set.imageOfInjOn f W hf.injOn).symm ⟨f w, w, hw, rfl⟩ = ⟨w, hw⟩ :=
    (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)
  unfold imageEquiv
  rw [Equiv.trans_apply, h]
  rfl

theorem imageEquiv_symm_apply {α β γ : Type*} (f : α → β) (y : α → γ) (W : Set α)
    (hf : Function.Injective f) (hy : Function.Injective y) (w : α) (hw : w ∈ W) :
    (imageEquiv f y W hf hy).symm ⟨y w, w, hw, rfl⟩ = ⟨f w, w, hw, rfl⟩ :=
  (Equiv.symm_apply_eq _).mpr (imageEquiv_apply f y W hf hy w hw).symm

section ChartEquiv

variable (P : F → RV0 O → RV0 O)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O))
  {G : Submodule F (Additive O.ValueGroupˣ)} {n r m : ℕ}
  (A : ValueFrame G r n) (omitCoord : Fin m ≃ A.dependent)
  (W : Set ((Fin r → Additive (PositiveRV O)) × (A.dependent → v.ker)))

omit hO in
theorem assemble_code_injective :
    Function.Injective (fun w : (Fin r → Additive (PositiveRV O)) × (A.dependent → v.ker) =>
      codeTuple O (A.assemble v s w.1 w.2)) :=
  (codeTuple_injective O).comp
    (A.assemble_injective (T := Additive (PositiveRV O)) (V := Additive O.ValueGroupˣ) v s)

/-- The chart bijection `codeTuple (assemble z b) ↦ codeRectangle (z, b)`. -/
@[expose]
def chartEquiv :
    ((fun w => codeTuple O (A.assemble v s w.1 w.2)) '' W) ≃ (codeRectangle O v A omitCoord '' W) :=
  imageEquiv _ _ W (assemble_code_injective v s A) (codeRectangle_injective O v A omitCoord)

omit hO in
theorem chartEquiv_apply (w : (Fin r → Additive (PositiveRV O)) × (A.dependent → v.ker))
    (hw : w ∈ W) :
    chartEquiv v s A omitCoord W ⟨codeTuple O (A.assemble v s w.1 w.2), w, hw, rfl⟩ =
      ⟨codeRectangle O v A omitCoord w, w, hw, rfl⟩ :=
  imageEquiv_apply _ _ W _ _ w hw

omit hO in
theorem chartEquiv_symm_apply (w : (Fin r → Additive (PositiveRV O)) × (A.dependent → v.ker))
    (hw : w ∈ W) :
    (chartEquiv v s A omitCoord W).symm ⟨codeRectangle O v A omitCoord w, w, hw, rfl⟩ =
      ⟨codeTuple O (A.assemble v s w.1 w.2), w, hw, rfl⟩ :=
  imageEquiv_symm_apply _ _ W _ _ w hw

variable {J : Language} [J.Structure K] [J.Structure (Residue O)]
  (C : SortedSubstructure (canonicalStructure (L := J) O hO.out P))

include powers in
/-- The graph of the chart bijection is definable over a base containing the monomial lifts of the
intercepts. -/
theorem definable_chartEquiv_graph
    (base : ∀ i, positiveRVToRV0 O (s (A.shift i).val).toMul ∈ C.carrier .rv)
    (hd : isRVSet _ C ((fun w => codeTuple O (A.assemble v s w.1 w.2)) '' W)) :
    SortedDefinableOver (canonicalStructure (L := J) O hO.out P) C.carrier
      (rvGraph (X := CanonicalSort O) (fun x => (chartEquiv v s A omitCoord W x).val)) := by
  let f (w : (Fin r → Additive (PositiveRV O)) × (A.dependent → v.ker)) :=
    codeTuple O (A.assemble v s w.1 w.2)
  let u (i : Fin m) : C.carrier .rv := ⟨_, base (omitCoord i).val⟩
  let a (i : Fin m) := A.rows (omitCoord i).val
  let normalize := affineChartTuple O P A.free (fun i => (omitCoord i).val) a (fun i => (u i).val)
  have he (x : f '' W) : (chartEquiv v s A omitCoord W x).val = normalize x.val := by
    obtain ⟨_, w, hw, rfl⟩ := x
    rw [chartEquiv_apply v s A omitCoord W w hw]
    exact (chart_on_assembled O P powers v s A omitCoord w.1 w.2).symm
  change SortedDefinableOver _ _ (rvGraph (X := CanonicalSort O) (D := f '' W)
    (fun x : f '' W => (chartEquiv v s A omitCoord W x).val))
  simp_rw [he]
  exact definable_affineChartTuple_graph O hO.out P (f '' W) hd A.free (fun i => (omitCoord i).val)
    a u

end ChartEquiv

/-! ### Labels of positive tuples -/

section Labels

variable (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))

omit hO in
theorem codeTuple_combine {m n : ℕ} (a : Fin m → Additive (PositiveRV O))
    (b : Fin n → Additive (PositiveRV O)) :
    codeTuple O (combine a b) = combine (codeTuple O a) (codeTuple O b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change positiveRVToRV0 O (combine a b (Fin.castAdd n j)).toMul = _
    rw [combine_castAdd, combine_castAdd]
    rfl
  · change positiveRVToRV0 O (combine a b (Fin.natAdd m j)).toMul = _
    rw [combine_natAdd, combine_natAdd]
    rfl

include hv in
theorem signedLabel_codeTuple {m : ℕ} (y : Fin m → Additive (PositiveRV O)) (j : Fin m) :
    signedLabel O hO.out (codeTuple O y j) = positiveValueLabel O (v (y j)) := by
  rw [hv]
  exact signedLabel_code O hO.out (y j).toMul

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem positiveValueLabel_injective : Function.Injective (positiveValueLabel O) := by
  intro a b h
  have h2 : a.toMul = b.toMul := congrArg Prod.snd h
  exact Additive.toMul.injective h2

include hv in
/-- Membership of a positive tuple in a positive pullback depends only on its labels. -/
theorem mem_positiveSharp_of_label {m : ℕ} {D : Set (Fin m → Additive O.ValueGroupˣ)}
    {x x' : Fin m → RV0 O} (hx' : ∀ j, IsPositiveRV O (x' j))
    (h : signedLabel O hO.out ∘ x = signedLabel O hO.out ∘ x') (hxD : x ∈ positiveSharp O v D) :
    x' ∈ positiveSharp O v D := by
  obtain ⟨z, hz, rfl⟩ := hxD
  choose z' hz' using fun j => exists_positiveRV_of_positive O (hx' j)
  refine ⟨fun j => Additive.ofMul (z' j), ?_, funext hz'⟩
  have e (j : Fin m) : v (Additive.ofMul (z' j)) = v (z j) := by
    apply positiveValueLabel_injective
    rw [← signedLabel_codeTuple v hv (fun j => Additive.ofMul (z' j)) j,
      ← signedLabel_codeTuple v hv z j]
    change signedLabel O hO.out (positiveRVToRV0 O (z' j)) = signedLabel O hO.out (codeTuple O z j)
    rw [hz' j]
    exact (congrFun h j).symm
  change (fun j => v (Additive.ofMul (z' j))) ∈ D
  rw [funext e]
  exact hz

theorem signedLabel_signFlip {I : Type} (η : I → Bool) {t : I → RV0 O} (ht : ∀ i, t i ≠ 0)
    (i : I) : signedLabel O hO.out (signFlip η t i) =
      (if η i then signElement O (-1) else 1) * signedLabel O hO.out (t i) := by
  unfold signFlip
  split_ifs
  · rw [signedLabel_mul O hO.out rv_neg_one_ne_zero (ht i), signedLabel_rv_neg_one]
  · rw [one_mul]

theorem signedLabel_signFlip_congr {I : Type} (η : I → Bool) {t t' : I → RV0 O}
    (ht : ∀ i, t i ≠ 0) (ht' : ∀ i, t' i ≠ 0)
    (h : signedLabel O hO.out ∘ t = signedLabel O hO.out ∘ t') :
    signedLabel O hO.out ∘ signFlip η t = signedLabel O hO.out ∘ signFlip η t' := by
  funext i
  change signedLabel O hO.out (signFlip η t i) = signedLabel O hO.out (signFlip η t' i)
  rw [signedLabel_signFlip η ht, signedLabel_signFlip η ht']
  exact congrArg _ (congrFun h i)

theorem negativePattern_congr {I : Type} {t t' : I → RV0 O}
    (ht : ∀ i, t i ≠ 0) (ht' : ∀ i, t' i ≠ 0)
    (h : signedLabel O hO.out ∘ t = signedLabel O hO.out ∘ t') :
    negativePattern t = negativePattern t' := by
  funext i
  have hp : IsPositiveRV O (t i) ↔ IsPositiveRV O (t' i) := by
    rw [← signedLabel_pos O hO.out (ht i), ← signedLabel_pos O hO.out (ht' i)]
    exact Iff.of_eq (congrArg (fun x => x.1 = 1) (congrFun h i))
  by_cases hi : IsPositiveRV O (t i)
  · have e1 : negativePattern t i = false := by
      rw [← Bool.not_eq_true, negativePattern_eq_true, not_not]
      exact hi
    have e2 : negativePattern t' i = false := by
      rw [← Bool.not_eq_true, negativePattern_eq_true, not_not]
      exact hp.mp hi
    rw [e1, e2]
  · rw [negativePattern_eq_true.mpr hi, negativePattern_eq_true.mpr (fun h' => hi (hp.mpr h'))]

end Labels

/-! ### Tuples in blocks -/

section Blocks

theorem comp_combine {α β : Type*} {m n : ℕ} (f : α → β) (a : Fin m → α) (b : Fin n → α) :
    f ∘ combine a b = combine (f ∘ a) (f ∘ b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [combine_castAdd]
  · simp [combine_natAdd]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
theorem signFlip_combine {m n : ℕ} (ε : Fin m → Bool) (η : Fin n → Bool) (a : Fin m → RV0 O)
    (b : Fin n → RV0 O) :
    signFlip (combine ε η) (combine a b) = combine (signFlip ε a) (signFlip η b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [signFlip, combine_castAdd]
  · simp only [signFlip, combine_natAdd]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
theorem signFlip_false {I : Type} (a : I → RV0 O) : signFlip (fun _ => false) a = a := by
  funext i
  simp [signFlip]

theorem combine_cast_comp {k a b : ℕ} (h : a + b = k) {α : Type*} (u : Fin a → α) (z : Fin b → α) :
    (combine u z ∘ Fin.cast h.symm) ∘ ((finCongr h.symm).trans finSumFinEquiv.symm).symm =
      Sum.elim u z := by
  funext x
  cases x with
  | inl i =>
    change combine u z (Fin.cast h.symm (Fin.cast h (Fin.castAdd b i))) = u i
    rw [Fin.cast_cast, Fin.cast_eq_self, combine_castAdd]
  | inr j =>
    change combine u z (Fin.cast h.symm (Fin.cast h (Fin.natAdd a j))) = z j
    rw [Fin.cast_cast, Fin.cast_eq_self, combine_natAdd]

end Blocks

/-! ### The inverse of a chart bijection -/

section InverseChart

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} (S : SortedSubstructure (canonicalStructure (L := L) O hO.out P))

open Classical in
/-- The inverse of a bijection `e : D ≃ B`, read in the coordinates `τ` of `B`. -/
@[expose]
def inverseChart {I I' M : Type} {D : Set (I → RV0 O)} {B : Set (M → RV0 O)} (e : D ≃ B)
    (τ : I' ≃ M) (t : I' → RV0 O) : I → RV0 O :=
  if h : t ∘ τ.symm ∈ B then (e.symm ⟨_, h⟩).val else fun _ => 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem inverseChart_of_mem {I I' M : Type} {D : Set (I → RV0 O)} {B : Set (M → RV0 O)}
    (e : D ≃ B) (τ : I' ≃ M) {t : I' → RV0 O} (h : t ∘ τ.symm ∈ B) :
    inverseChart e τ t = (e.symm ⟨_, h⟩).val := by
  classical
  unfold inverseChart
  simp only [h, ↓reduceDIte]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem injOn_inverseChart {I I' M : Type} {D : Set (I → RV0 O)} {B : Set (M → RV0 O)}
    (e : D ≃ B) (τ : I' ≃ M) : Set.InjOn (inverseChart e τ) {t | t ∘ τ.symm ∈ B} := by
  intro t ht t' ht' h
  rw [inverseChart_of_mem e τ ht, inverseChart_of_mem e τ ht'] at h
  have h2 := e.symm.injective (Subtype.ext h)
  have h3 : t ∘ τ.symm = t' ∘ τ.symm := congrArg Subtype.val h2
  funext i
  have h4 := congrFun h3 (τ i)
  simpa using h4

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem image_inverseChart {I I' M : Type} {D : Set (I → RV0 O)} {B : Set (M → RV0 O)}
    (e : D ≃ B) (τ : I' ≃ M) : inverseChart e τ '' {t | t ∘ τ.symm ∈ B} = D := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [inverseChart_of_mem e τ ht]
    exact (e.symm _).property
  · intro hx
    let y := e ⟨x, hx⟩
    have hy : (y.val ∘ τ) ∘ τ.symm = y.val := by
      funext i
      simp
    have hm : (y.val ∘ τ) ∘ τ.symm ∈ B := by
      rw [hy]
      exact y.property
    refine ⟨y.val ∘ τ, hm, ?_⟩
    rw [inverseChart_of_mem e τ hm]
    have h' : (⟨(y.val ∘ τ) ∘ τ.symm, hm⟩ : B) = y := Subtype.ext hy
    rw [h', Equiv.symm_apply_apply]

/-- The graph of the inverse of a bijection with definable graph is definable. -/
theorem isRVSet_restrictedGraph_inverseChart {I I' M : Type} [Finite I] [Finite I'] [Finite M]
    {D : Set (I → RV0 O)} {B : Set (M → RV0 O)} (e : D ≃ B) (τ : I' ≃ M)
    (he : SortedDefinableOver (canonicalStructure (L := L) O hO.out P) S.carrier
      (rvGraph (X := CanonicalSort O) (fun x : D => (e x).val))) :
    isRVSet _ S (restrictedGraph {t | t ∘ τ.symm ∈ B} (inverseChart e τ)) := by
  have hG : isRVSet _ S {u : I ⊕ M → RV0 O | ∃ x : D, x.val = u ∘ Sum.inl ∧
      (e x).val = u ∘ Sum.inr} := he
  let pm : I ⊕ M → I' ⊕ I := Sum.elim Sum.inr (Sum.inl ∘ τ.symm)
  have h := isRVSet_precomp (M := canonicalStructure (L := L) O hO.out P) (S := S) pm hG
  have heq : restrictedGraph {t | t ∘ τ.symm ∈ B} (inverseChart e τ) =
      {w : I' ⊕ I → RV0 O | w ∘ pm ∈ {u : I ⊕ M → RV0 O | ∃ x : D, x.val = u ∘ Sum.inl ∧
        (e x).val = u ∘ Sum.inr}} := by
    ext w
    constructor
    · rintro ⟨hw, hwρ⟩
      refine ⟨e.symm ⟨_, hw⟩, ?_, ?_⟩
      · change (e.symm ⟨_, hw⟩).val = w ∘ Sum.inr
        rw [hwρ, inverseChart_of_mem e τ hw]
      · rw [Equiv.apply_symm_apply]
        rfl
    · rintro ⟨x, hx1, hx2⟩
      change x.val = w ∘ Sum.inr at hx1
      change (e x).val = (w ∘ Sum.inl) ∘ τ.symm at hx2
      have hmem : (w ∘ Sum.inl) ∘ τ.symm ∈ B := by
        rw [← hx2]
        exact (e x).property
      refine ⟨hmem, ?_⟩
      rw [inverseChart_of_mem e τ hmem]
      have h' : (⟨(w ∘ Sum.inl) ∘ τ.symm, hmem⟩ : B) = e x := Subtype.ext hx2.symm
      rw [h', Equiv.symm_apply_apply]
      exact hx1.symm
  rw [heq]
  exact h

end InverseChart

/-! ### The inverse of a chart is a monomial map -/

section ChartMonomial

variable (P : F → RV0 O → RV0 O)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O))
  {G : Submodule F (Additive O.ValueGroupˣ)}
  {J : Language} [J.Structure K] [J.Structure (Residue O)]
  (S : SortedSubstructure (canonicalStructure (L := J) O hO.out P))

include powers in
omit hO [Module F (Additive O.ValueGroupˣ)] in
theorem power_zero_of_pos {t : RV0 O} (ht : IsPositiveRV O t) : P 0 t = 1 := by
  obtain ⟨y, rfl⟩ := exists_positiveRV_of_positive O ht
  have h := powers 0 (Additive.ofMul y)
  rw [zero_smul] at h
  exact h.symm.trans (positiveRVToRV0_one O)

include powers in
omit hO [Module F (Additive O.ValueGroupˣ)] in
theorem power_one_of_pos {t : RV0 O} (ht : IsPositiveRV O t) : P 1 t = t := by
  obtain ⟨y, rfl⟩ := exists_positiveRV_of_positive O ht
  have h := powers 1 (Additive.ofMul y)
  rw [one_smul] at h
  exact h.symm

/-- The matrix of exponents of the inverse of a chart. -/
@[expose]
def chartMatrix {r k m : ℕ} (A' : ValueFrame G r k) (e : Fin m ≃ A'.dependent)
    (τ : Fin k ≃ Fin m ⊕ Fin r) : Matrix (Fin k) (Fin k) F := fun i j =>
  Sum.elim (fun i' => if (e i').val = i then (1 : F) else 0) (fun j' => A'.rows i j') (τ j)

/-- The constants of the inverse of a chart: the monomial lifts of the intercepts. -/
@[expose]
def chartConst {r k : ℕ} (A' : ValueFrame G r k) : Fin k → RV0 O :=
  fun i => positiveRVToRV0 O (s (A'.shift i).val).toMul

omit hO in
theorem chartConst_pos {r k : ℕ} (A' : ValueFrame G r k) (i : Fin k) :
    IsPositiveRV O (chartConst s A' i) :=
  positiveRVToRV0_pos O _

omit hO in
/-- The points of a coded rectangle have positive coordinates. -/
theorem pos_of_mem_codeRectangle {r k m : ℕ} (A' : ValueFrame G r k) (e : Fin m ≃ A'.dependent)
    (W : Set ((Fin r → Additive (PositiveRV O)) × (A'.dependent → v.ker)))
    (τ : Fin k ≃ Fin m ⊕ Fin r) :
    ∀ t ∈ {t : Fin k → RV0 O | t ∘ τ.symm ∈ codeRectangle O v A' e '' W}, ∀ i,
      IsPositiveRV O (t i) := by
  rintro t ⟨w, -, hwe⟩ i
  have hti : t i = codeRectangle O v A' e w (τ i) := by
    rw [hwe]
    simp
  rw [hti]
  rcases τ i with i' | j'
  · exact positiveRVToRV0_pos O _
  · exact positiveRVToRV0_pos O _

omit hO [Module F (Additive (PositiveRV O))] [LinearOrder K] [IsStrictOrderedRing K] in
/-- The matrix of exponents of the inverse of a chart is invertible. -/
theorem chartMatrix_det_ne {r k m : ℕ} (A' : ValueFrame G r k) (e : Fin m ≃ A'.dependent)
    (τ : Fin k ≃ Fin m ⊕ Fin r) : (chartMatrix A' e τ).det ≠ 0 := by
  classical
  let M : Matrix (Fin k) (Fin k) F := fun i j =>
    Sum.elim (fun i' => if (e i').val = i then (1 : F) else 0) (fun j' => A'.rows i j') (τ j)
  change M.det ≠ 0
  let ρr : Fin m ⊕ Fin r ≃ Fin k :=
    ((Equiv.sumComm (Fin m) (Fin r)).trans
      (Equiv.sumCongr (Equiv.ofInjective A'.free A'.free.injective) e)).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range A'.free))
  have hρl (i' : Fin m) : ρr (.inl i') = (e i').val := by simp [ρr]
  have hρr (j : Fin r) : ρr (.inr j) = A'.free j := by simp [ρr]
  have hblock : M.submatrix ρr τ.symm =
      Matrix.fromBlocks 1 (fun i' j => A'.rows (e i').val j) 0 1 := by
    ext x y
    rcases x with i' | j <;> rcases y with i'' | j'
    · simp only [Matrix.submatrix_apply, M, Equiv.apply_symm_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, hρl, Matrix.one_apply]
      by_cases h : i'' = i'
      · subst h
        simp
      · have h' : (e i'').val ≠ (e i').val := fun h2 => h (e.injective (Subtype.ext h2))
        have h3 : ¬ i' = i'' := fun h4 => h h4.symm
        simp [h', h3]
    · simp only [Matrix.submatrix_apply, M, Equiv.apply_symm_apply, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, hρl]
    · simp only [Matrix.submatrix_apply, M, Equiv.apply_symm_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₂₁, hρr, Matrix.zero_apply]
      have h' : (e i'').val ≠ A'.free j := fun h2 => (e i'').property ⟨j, h2.symm⟩
      simp [h']
    · simp only [Matrix.submatrix_apply, M, Equiv.apply_symm_apply, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₂, hρr, A'.freeRow, Matrix.one_apply]
  let σ : Equiv.Perm (Fin k) := ρr.symm.trans τ.symm
  have hsub : M.submatrix ρr τ.symm = (M.submatrix id σ).submatrix ρr ρr := by
    ext x y
    simp [σ]
  have hdet : (M.submatrix ρr τ.symm).det = 1 := by
    rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute'] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

include powers in
omit hO in
/-- The inverse of a chart is the monomial map with the constants `chartConst` and the matrix
`chartMatrix`. -/
theorem inverseChart_eq_monomial {r k m : ℕ} (A' : ValueFrame G r k) (e : Fin m ≃ A'.dependent)
    (W : Set ((Fin r → Additive (PositiveRV O)) × (A'.dependent → v.ker)))
    (τ : Fin k ≃ Fin m ⊕ Fin r) (t : Fin k → RV0 O)
    (ht : t ∈ {t : Fin k → RV0 O | t ∘ τ.symm ∈ codeRectangle O v A' e '' W}) :
    inverseChart (chartEquiv v s A' e W) τ t =
      fun i => chartConst s A' i * ∏ j, P (chartMatrix A' e τ i j) (t j) := by
  classical
  let M : Matrix (Fin k) (Fin k) F := fun i j =>
    Sum.elim (fun i' => if (e i').val = i then (1 : F) else 0) (fun j' => A'.rows i j') (τ j)
  have hpos := pos_of_mem_codeRectangle v A' e W τ
  change _ = fun i => positiveRVToRV0 O (s (A'.shift i).val).toMul * ∏ j, P (M i j) (t j)
  obtain ⟨w, hw, hwe⟩ := ht
  have ht' : t ∘ τ.symm ∈ codeRectangle O v A' e '' W := ⟨w, hw, hwe⟩
  rw [inverseChart_of_mem _ τ ht']
  have h' : (⟨t ∘ τ.symm, ht'⟩ : codeRectangle O v A' e '' W) =
      ⟨codeRectangle O v A' e w, w, hw, rfl⟩ := Subtype.ext hwe.symm
  rw [h', chartEquiv_symm_apply v s A' e W w hw]
  have hres (i' : Fin m) : t (τ.symm (.inl i')) = positiveRVToRV0 O (w.2 (e i')).val.toMul :=
    (congrFun hwe (.inl i')).symm
  have hval (j' : Fin r) : t (τ.symm (.inr j')) = codeTuple O w.1 j' :=
    (congrFun hwe (.inr j')).symm
  funext i
  -- the product over the coordinates of `t`
  have hprod : ∏ j, P (M i j) (t j) =
      (∏ i', P (if (e i').val = i then 1 else 0) (t (τ.symm (.inl i')))) *
        ∏ j', P (A'.rows i j') (t (τ.symm (.inr j'))) := by
    rw [Fintype.prod_equiv τ (fun j => P (M i j) (t j))
      (fun x => P (M i (τ.symm x)) (t (τ.symm x))) (fun j => by simp), Fintype.prod_sum_type]
    simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  have hpos' (i' : Fin m) : IsPositiveRV O (t (τ.symm (.inl i'))) := hpos t ht' _
  have hvalprod : positiveRVToRV0 O (actRows A'.rows w.1 i).toMul =
      ∏ j', P (A'.rows i j') (t (τ.symm (.inr j'))) := by
    have hca := congrFun (code_affine O P powers A'.rows
      (0 : Fin k → Additive (PositiveRV O)) w.1) i
    simp only [rvAffineMonomial, add_zero] at hca
    change codeTuple O (actRows A'.rows w.1) i = _
    rw [← hca]
    have h0 : codeTuple O (0 : Fin k → Additive (PositiveRV O)) i = 1 :=
      positiveRVToRV0_one O
    rw [h0, one_mul (M := RV0 O)]
    rw [Finset.prod_map_toList (M := RV0 O) (Finset.univ : Finset (Fin r))
      (fun j => P (A'.rows i j) (codeTuple O w.1 j))]
    exact Finset.prod_congr rfl fun j' _ => by rw [hval]
  rw [hprod, ← hvalprod]
  simp only [codeTuple, ValueFrame.assemble, ValueFrame.lift, Pi.add_apply, toMul_add,
    positiveRVToRV0_mul]
  by_cases hi : i ∈ Set.range A'.free
  · have h1 : ∀ i', P (if (e i').val = i then 1 else 0) (t (τ.symm (.inl i'))) = 1 := by
      intro i'
      have hne : (e i').val ≠ i := fun h2 => (e i').property (h2 ▸ hi)
      simp only [hne, ↓reduceIte]
      exact power_zero_of_pos P powers (hpos' i')
    rw [Finset.prod_eq_one fun i' _ => h1 i']
    simp only [ValueFrame.extendResidues, hi, not_true_eq_false, ↓reduceDIte,
      ZeroMemClass.coe_zero, toMul_zero, positiveRVToRV0_one, one_mul]
    change positiveRVToRV0 O _ * positiveRVToRV0 O _ * 1 =
      positiveRVToRV0 O (s (A'.shift i).val).toMul * _
    rw [mul_one (M := RV0 O), mul_comm (G := RV0 O)]
  · let i0 := e.symm ⟨i, hi⟩
    have he0 : e i0 = ⟨i, hi⟩ := by simp [i0]
    have hres0 : (∏ i', P (if (e i').val = i then 1 else 0) (t (τ.symm (.inl i')))) =
        positiveRVToRV0 O (w.2 ⟨i, hi⟩).val.toMul := by
      rw [Finset.prod_eq_single i0 (fun i' _ hne => ?_)
        (fun h => absurd (Finset.mem_univ _) h)]
      · have : (e i0).val = i := by rw [he0]
        simp only [this, ↓reduceIte]
        rw [power_one_of_pos P powers (hpos' i0), hres, he0]
      · have hne' : (e i').val ≠ i := by
          intro h2
          apply hne
          apply e.injective
          rw [he0]
          exact Subtype.ext h2
        simp only [hne', ↓reduceIte]
        exact power_zero_of_pos P powers (hpos' i')
    rw [hres0]
    simp only [ValueFrame.extendResidues, hi, not_false_eq_true, ↓reduceDIte]
    rw [mul_comm (G := RV0 O) (positiveRVToRV0 O (actRows A'.rows w.1 i).toMul)
      (positiveRVToRV0 O (s (A'.shift i).val).toMul), mul_assoc (G := RV0 O),
      mul_comm (G := RV0 O) (positiveRVToRV0 O (actRows A'.rows w.1 i).toMul)]

include powers in
/-- **The inverse of a chart of the first paper's Lemma 4.20 is a monomial map**: the point with
the residue coordinates `u` and the value coordinates `z` goes to the point whose free coordinates
are `z` and whose dependent coordinates are `c_i u_i Π_j P(a_ij)(z_j)`. Its matrix of exponents is
unipotent up to the orders of the coordinates. -/
theorem monomialOn_inverseChart {r k m : ℕ} (A' : ValueFrame G r k) (e : Fin m ≃ A'.dependent)
    (W : Set ((Fin r → Additive (PositiveRV O)) × (A'.dependent → v.ker)))
    (τ : Fin k ≃ Fin m ⊕ Fin r)
    (base : ∀ i, positiveRVToRV0 O (s (A'.shift i).val).toMul ∈ S.carrier .rv) :
    MonomialOn S {t : Fin k → RV0 O | t ∘ τ.symm ∈ codeRectangle O v A' e '' W}
      (inverseChart (chartEquiv v s A' e W) τ) :=
  ⟨pos_of_mem_codeRectangle v A' e W τ, chartMatrix A' e τ, chartConst s A',
    chartMatrix_det_ne A' e τ, base, fun i => (chartConst_pos s A' i).ne_zero O,
    fun t ht => inverseChart_eq_monomial P powers v s A' e W τ t ht⟩

end ChartMonomial

/-! ### A piece of Lemma 3.17 from a chart -/

section Piece

variable (P : F → RV0 O → RV0 O)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)) (hs : v.comp s = LinearMap.id)
  {G : Submodule F (Additive O.ValueGroupˣ)}
  {J JG : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  (S : SortedSubstructure (canonicalStructure (L := J) O hO.out P))

local instance fiberedPiecesAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

/-- The positive part of the fibers of `A ⊆ RV^k × Γ^l` with the signs `η`, as a set in
`RV^{k + l}`. -/
@[expose]
def signedFibers {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (η : Fin l → Bool) : Set (Fin (k + l) → RV0 O) :=
  {w | (∀ i, IsPositiveRV O (w i)) ∧
    (w ∘ Fin.castAdd l, signedLabel O hO.out ∘ signFlip η (w ∘ Fin.natAdd k)) ∈ A}

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- A piece of Lemma 3.17 from its data. -/
theorem fiberedPiece_of_data {k l : ℕ}
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))) (V : Set (Fin k → RV0 O))
    (hV : isRVSet _ S V) (ρ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hρ : isRVSet _ S (restrictedGraph V ρ)) (hinj : Set.InjOn ρ V) (a b : ℕ) (hab : a + b = k)
    (R : Set (Fin a → RV0 O)) (hR : isRVSet _ S R) (hRpos : ∀ u ∈ R, ∀ j, u j ∈ positiveResidues)
    (I : Set (Fin (b + l) → SignedValueGroup O)) (hI : isRVSet _ S (valuePullback I))
    (hprod : ∀ (u : Fin a → RV0 O) (z : Fin b → RV0 O) (y : Fin l → RV0 O),
      (combine u z ∘ Fin.cast hab.symm, y) ∈ fiberedPullback A V ρ ↔
        u ∈ R ∧ combine z y ∈ valuePullback I) :
    ∃ p : FiberedPiece S A, p.domain = V ∧ p.map = ρ :=
  ⟨{ domain := V
     domain_definable := hV
     map := ρ
     map_definable := hρ
     injOn := hinj
     residueDim := a
     valueDim := b
     dim_eq := hab
     residueSet := R
     residueSet_definable := hR
     residueSet_pos := hRpos
     valueSet := I
     valueSet_definable := hI
     product := hprod }, rfl, rfl⟩

omit [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem mem_signedFibers_iff {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (x : Fin k → Additive (PositiveRV O)) (yc : Fin l → Additive (PositiveRV O))
    (η : Fin l → Bool) :
    combine (codeTuple O x) (codeTuple O yc) ∈ signedFibers A η ↔
      (codeTuple O x, signedLabel O hO.out ∘ signFlip η (codeTuple O yc)) ∈ A := by
  unfold signedFibers
  rw [Set.mem_ofPred_eq, combine_comp_castAdd, combine_comp_natAdd]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  rw [← codeTuple_combine]
  exact positiveRVToRV0_pos O _

set_option maxHeartbeats 8000000 in
include powers hv hs in
/-- **A piece of Lemma 3.17 from a chart.** A chart `q` of a positive set in `RV^k` whose points
carry fibers given by value sets `Jset η` gives a piece of Lemma 3.17 whose image is the set of
points of the chart. -/
theorem exists_fiberedPiece
    (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
    (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → isRVSet _ S (positiveSharp O v D))
    (neg : rv O (-1) ∈ S.carrier .rv)
    {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (q : ChartPiece v G JG k) (hcar : isRVSet _ S (codeTuple O '' q.carrier s))
    (Jset : (Fin l → Bool) → Set (Fin (q.value.rank + l) → Additive O.ValueGroupˣ))
    (hJ : ∀ η, (G : Set (Additive O.ValueGroupˣ)).Definable JG (Jset η))
    (law : ∀ η z, v ∘ z ∈ q.value.domain → ∀ b ∈ q.residue, ∀ y,
      combine (codeTuple O (q.value.frame.assemble v s z b)) (codeTuple O y) ∈ signedFibers A η ↔
        combine (v ∘ z) (v ∘ y) ∈ Jset η) :
    ∃ p : FiberedPiece S A, MonomialOn S p.domain p.map ∧
      p.map '' p.domain = codeTuple O '' q.carrier s := by
  classical
  let A' := q.value.frame
  let r := q.value.rank
  have hr : r ≤ k := by
    have h := Fintype.card_le_of_injective A'.free A'.free.injective
    simpa using h
  have dim : (k - r) + r = k := Nat.sub_add_cancel hr
  let e := residueIndex A'
  let Wset : Set ((Fin r → Additive (PositiveRV O)) × (A'.dependent → v.ker)) :=
    {z | v ∘ z ∈ q.value.domain} ×ˢ q.residue
  have hImg : (fun w => codeTuple O (A'.assemble v s w.1 w.2)) '' Wset =
      codeTuple O '' q.carrier s := by
    rw [ChartPiece.carrier, Set.image_image]
  let ce := chartEquiv v s A' e Wset
  have hgraph := definable_chartEquiv_graph P powers v s A' e Wset S
    (fun i => reps (A'.shift i)) (hImg ▸ hcar)
  let Rect := codeRectangle O v A' e '' Wset
  have hRect : isRVSet _ S Rect := rv_equivalent_target_definable ⟨ce, hgraph⟩
  have hprod : Rect = productSet (codedResidues O v A' e q.residue)
      (positiveSharp O v q.value.domain) :=
    rectangle_image O v A' e {z | v ∘ z ∈ q.value.domain} q.residue
  obtain ⟨α, hα, -⟩ := q.value.independent
  have hres : isRVSet _ S (codedResidues O v A' e q.residue) :=
    first_factor_definable (hprod ▸ hRect) (positiveSharp_nonempty O v s hs _ ⟨α, hα⟩)
  -- the domain and the injection
  let τk : Fin k ≃ Fin (k - r) ⊕ Fin r := (finCongr dim.symm).trans finSumFinEquiv.symm
  have hV : isRVSet _ S {t : Fin k → RV0 O | t ∘ τk.symm ∈ Rect} :=
    isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S) τk.symm hRect
  have hmap := isRVSet_restrictedGraph_inverseChart S ce τk hgraph
  have hinj := injOn_inverseChart ce τk
  have himage := (image_inverseChart ce τk).trans hImg
  let ρ := inverseChart ce τk
  -- the value factor
  let X : Set (Fin (r + l) → RV0 O) := {w | (∀ j, w j ≠ 0) ∧
    w ∘ Fin.castAdd l ∈ positiveSharp O v q.value.domain ∧
    combine (w ∘ Fin.castAdd l) (signFlip (negativePattern (w ∘ Fin.natAdd r)) (w ∘ Fin.natAdd r)) ∈
      positiveSharp O v (Jset (negativePattern (w ∘ Fin.natAdd r)))}
  have hXclosed (x x' : Fin (r + l) → RV0 O) (hx' : ∀ j, x' j ≠ 0)
      (hlab : signedLabel O hO.out ∘ x = signedLabel O hO.out ∘ x') (hx : x ∈ X) : x' ∈ X := by
    obtain ⟨hnz, hD, hJx⟩ := hx
    have hpos1 : ∀ j, IsPositiveRV O (x (Fin.castAdd l j)) := positiveSharp_pos O v _ _ hD
    have hpos1' (j : Fin r) : IsPositiveRV O (x' (Fin.castAdd l j)) := by
      rw [← signedLabel_pos O hO.out (hx' _)]
      have h1 := congrFun hlab (Fin.castAdd l j)
      simp only [Function.comp_apply] at h1
      rw [← h1]
      exact (signedLabel_pos O hO.out (hnz _)).mpr (hpos1 j)
    have hl1 : signedLabel O hO.out ∘ (x ∘ Fin.castAdd l) =
        signedLabel O hO.out ∘ (x' ∘ Fin.castAdd l) :=
      funext fun j => congrFun hlab (Fin.castAdd l j)
    have hl2 : signedLabel O hO.out ∘ (x ∘ Fin.natAdd r) =
        signedLabel O hO.out ∘ (x' ∘ Fin.natAdd r) :=
      funext fun j => congrFun hlab (Fin.natAdd r j)
    have hη : negativePattern (x ∘ Fin.natAdd r) = negativePattern (x' ∘ Fin.natAdd r) :=
      negativePattern_congr (fun j => hnz _) (fun j => hx' _) hl2
    refine ⟨hx', mem_positiveSharp_of_label v hv hpos1' hl1 hD, ?_⟩
    rw [← hη]
    refine mem_positiveSharp_of_label v hv ?_ ?_ hJx
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [combine_castAdd]
        exact hpos1' j
      · rw [combine_natAdd, hη]
        exact signFlip_negativePattern_pos (fun j => hx' _) j
    · rw [comp_combine, comp_combine, hl1,
        signedLabel_signFlip_congr (negativePattern (x ∘ Fin.natAdd r))
          (t := x ∘ Fin.natAdd r) (t' := x' ∘ Fin.natAdd r) (fun j => hnz _) (fun j => hx' _) hl2]
  have hvp : valuePullback ((fun x => signedLabel O hO.out ∘ x) '' X) = X := by
    ext w
    constructor
    · rintro ⟨hnz, x, hx, hxw⟩
      exact hXclosed x w hnz hxw hx
    · intro hw
      exact ⟨hw.1, w, hw, rfl⟩
  have hsf (η : Fin l → Bool) (w : Fin (r + l) → RV0 O) :
      signFlip (combine (fun _ => false) η) w =
        combine (w ∘ Fin.castAdd l) (signFlip η (w ∘ Fin.natAdd r)) := by
    conv_lhs => rw [← combine_eta w]
    rw [signFlip_combine, signFlip_false]
  have hpatt (w : Fin (r + l) → RV0 O) (j : Fin l) :
      IsPositiveRV O (w (Fin.natAdd r j)) ↔ negativePattern (w ∘ Fin.natAdd r) j = false := by
    rw [← Bool.not_eq_true, negativePattern_eq_true, not_not]
    rfl
  have hXdef : isRVSet _ S X := by
    have hnz : isRVSet _ S {w : Fin (r + l) → RV0 O | ∀ j, w j ≠ 0} := by
      have h := isRVSet_iInter (S := S) fun j : Fin (r + l) =>
        isRVSet_compl (isRVSet_eq_param (S := S) j 0 zero_mem_base)
      convert h using 1
      ext w
      simp
    have hpat (η : Fin l → Bool) : isRVSet _ S {w : Fin (r + l) → RV0 O |
        ∀ j, (IsPositiveRV O (w (Fin.natAdd r j)) ↔ η j = false)} := by
      have hj (j : Fin l) : isRVSet _ S {w : Fin (r + l) → RV0 O |
          IsPositiveRV O (w (Fin.natAdd r j)) ↔ η j = false} := by
        cases hηj : η j
        · have h := isRVSet_pos (S := S) (I := Fin (r + l)) (Fin.natAdd r j)
          convert h using 1
          ext w
          show (IsPositiveRV O (w (Fin.natAdd r j)) ↔ false = false) ↔
            IsPositiveRV O (w (Fin.natAdd r j))
          simp only [iff_true]
        · have h := isRVSet_compl (isRVSet_pos (S := S) (I := Fin (r + l)) (Fin.natAdd r j))
          convert h using 1
          ext w
          show (IsPositiveRV O (w (Fin.natAdd r j)) ↔ true = false) ↔
            ¬ IsPositiveRV O (w (Fin.natAdd r j))
          simp only [Bool.true_eq_false, iff_false]
      have h := isRVSet_iInter (S := S) hj
      convert h using 1
      ext w
      simp
    have h := isRVSet_iUnion (M := canonicalStructure (L := J) O hO.out P) (S := S)
      fun η : Fin l → Bool => isRVSet_inter (isRVSet_inter (isRVSet_inter hnz (hpat η))
        (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S) (Fin.castAdd l)
          (pull q.value.definable)))
        (isRVSet_preimage (isRVSet_mapGraph_signFlip neg (combine (fun _ => false) η))
          (pull (hJ η)))
    convert h using 1
    ext w
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hnz', hD, hJw⟩
      refine ⟨negativePattern (w ∘ Fin.natAdd r), ⟨⟨hnz', fun j => hpatt w j⟩, hD⟩, ?_⟩
      rw [hsf]
      exact hJw
    · rintro ⟨η, ⟨⟨hnz', hpw⟩, hD⟩, hJw⟩
      have hηw : negativePattern (w ∘ Fin.natAdd r) = η := by
        funext j
        have h1 := (hpatt w j).symm.trans (hpw j)
        cases h2 : negativePattern (w ∘ Fin.natAdd r) j <;> cases h3 : η j <;> simp_all
      refine ⟨hnz', hD, ?_⟩
      rw [hηw, ← hsf]
      exact hJw
  -- the chart point over a point of the rectangle
  have hchart (u : Fin (k - r) → RV0 O) (z : Fin r → RV0 O)
      (hV' : (combine u z ∘ Fin.cast dim.symm) ∘ τk.symm ∈ Rect) :
      ∃ w ∈ Wset, z = codeTuple O w.1 ∧
        ρ (combine u z ∘ Fin.cast dim.symm) = codeTuple O (A'.assemble v s w.1 w.2) := by
    have hcomp := combine_cast_comp dim u z
    have hR : Sum.elim u z ∈ Rect := hcomp ▸ hV'
    obtain ⟨w, hw, hwe⟩ := hR
    refine ⟨w, hw, funext fun j => (congrFun hwe (.inr j)).symm, ?_⟩
    change inverseChart ce τk _ = _
    rw [inverseChart_of_mem ce τk hV']
    have h' : (⟨(combine u z ∘ Fin.cast dim.symm) ∘ τk.symm, hV'⟩ : Rect) =
        ⟨codeRectangle O v A' e w, w, hw, rfl⟩ := Subtype.ext (hcomp.trans hwe.symm)
    rw [h', chartEquiv_symm_apply v s A' e Wset w hw]
  -- codes of the positive fiber coordinates
  have hcodes (y : Fin l → RV0 O) (hy : ∀ j, y j ≠ 0) :
      ∃ yc : Fin l → Additive (PositiveRV O), codeTuple O yc = signFlip (negativePattern y) y := by
    have hpos := signFlip_negativePattern_pos hy
    choose ŷ hŷ using fun j => exists_positiveRV_of_positive O (hpos j)
    exact ⟨fun j => Additive.ofMul (ŷ j), funext hŷ⟩
  have hcodePos {m : ℕ} (x : Fin m → Additive (PositiveRV O)) (j : Fin m) :
      IsPositiveRV O (codeTuple O x j) := positiveRVToRV0_pos O _
  have hfib (w : (Fin r → Additive (PositiveRV O)) × (A'.dependent → v.ker)) (hw : w ∈ Wset)
      (y : Fin l → RV0 O) (yc : Fin l → Additive (PositiveRV O))
      (hyc : codeTuple O yc = signFlip (negativePattern y) y) :
      (codeTuple O (A'.assemble v s w.1 w.2), signedLabel O hO.out ∘ y) ∈ A ↔
        combine (v ∘ w.1) (v ∘ yc) ∈ Jset (negativePattern y) := by
    rw [← law (negativePattern y) w.1 hw.1 w.2 hw.2 yc, mem_signedFibers_iff, hyc,
      signFlip_signFlip]
  have hRpos : ∀ u ∈ codedResidues O v A' e q.residue, ∀ j, u j ∈ positiveResidues := by
    rintro _ ⟨b, -, rfl⟩ j
    have hk := NormalRectangle.residueRV_kernel (O := O) (v := v) (s := s) (hv := hv) (hs := hs)
      (b (e j))
    refine ⟨kernelResidue v (b (e j)), ?_, hk⟩
    rw [← isPositiveRV_residueRV_iff, hk]
    exact positiveRVToRV0_pos O _
  have hIdef : isRVSet _ S (valuePullback ((fun x => signedLabel O hO.out ∘ x) '' X)) := by
    rw [hvp]
    exact hXdef
  have hprodlaw : ∀ (u : Fin (k - r) → RV0 O) (z : Fin r → RV0 O) (y : Fin l → RV0 O),
      (combine u z ∘ Fin.cast dim.symm, y) ∈ fiberedPullback A {t | t ∘ τk.symm ∈ Rect} ρ ↔
        u ∈ codedResidues O v A' e q.residue ∧
          combine z y ∈ valuePullback ((fun x => signedLabel O hO.out ∘ x) '' X) := by
    intro u z y
    have hcomp := combine_cast_comp dim u z
    rw [hvp]
    constructor
    · rintro ⟨hV', hy, hA⟩
      change (combine u z ∘ Fin.cast dim.symm) ∘ τk.symm ∈ Rect at hV'
      have hP : Sum.elim u z ∈ productSet (codedResidues O v A' e q.residue)
          (positiveSharp O v q.value.domain) := hprod ▸ hcomp ▸ hV'
      obtain ⟨w, hw, hzw, hρt⟩ := hchart u z hV'
      obtain ⟨yc, hyc⟩ := hcodes y hy
      refine ⟨hP.1, fun i => ?_, ?_, ?_⟩
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [combine_castAdd, hzw]
          exact (hcodePos _ j).ne_zero O
        · rw [combine_natAdd]
          exact hy j
      · rw [combine_comp_castAdd]
        exact hP.2
      · have e1 : combine z y ∘ Fin.castAdd l = z := combine_comp_castAdd z y
        have e2 : combine z y ∘ Fin.natAdd r = y := combine_comp_natAdd z y
        have hmem : combine z (signFlip (negativePattern y) y) = codeTuple O (combine w.1 yc) := by
          rw [codeTuple_combine, hyc, hzw]
        rw [e1, e2, hmem]
        refine ⟨combine w.1 yc, ?_, rfl⟩
        show v ∘ combine w.1 yc ∈ Jset (negativePattern y)
        rw [comp_combine]
        rw [hρt] at hA
        exact (hfib w hw y yc hyc).mp hA
    · rintro ⟨hu, hnz, hD, hJ'⟩
      rw [combine_comp_castAdd] at hD
      rw [combine_comp_castAdd, combine_comp_natAdd] at hJ'
      have hP : Sum.elim u z ∈ Rect := hprod ▸ (⟨hu, hD⟩ : Sum.elim u z ∈ productSet _ _)
      have hV' : (combine u z ∘ Fin.cast dim.symm) ∘ τk.symm ∈ Rect := by
        rw [hcomp]
        exact hP
      have hy (j : Fin l) : y j ≠ 0 := by
        have h1 := hnz (Fin.natAdd r j)
        rwa [combine_natAdd] at h1
      obtain ⟨w, hw, hzw, hρt⟩ := hchart u z hV'
      obtain ⟨yc, hyc⟩ := hcodes y hy
      refine ⟨hV', hy, ?_⟩
      change (ρ (combine u z ∘ Fin.cast dim.symm), signedLabel O hO.out ∘ y) ∈ A
      rw [hρt, hfib w hw y yc hyc]
      have hmem : combine z (signFlip (negativePattern y) y) = codeTuple O (combine w.1 yc) := by
        rw [codeTuple_combine, hyc, hzw]
      rw [hmem] at hJ'
      obtain ⟨w', hw', hcw⟩ := hJ'
      have hw'' : w' = combine w.1 yc := codeTuple_injective O hcw
      have h4 : v ∘ combine w.1 yc ∈ Jset (negativePattern y) := hw'' ▸ hw'
      rw [comp_combine] at h4
      exact h4
  obtain ⟨p, hpd, hpm⟩ := fiberedPiece_of_data P S A _ hV ρ hmap hinj (k - r) r dim _ hres hRpos _
    hIdef hprodlaw
  refine ⟨p, ?_, ?_⟩
  · rw [hpd, hpm]
    exact monomialOn_inverseChart P powers v s S A' e Wset τk (fun i => reps (A'.shift i))
  · rw [hpd, hpm]
    exact himage
end Piece

end IntegrationTCVF.Section3
