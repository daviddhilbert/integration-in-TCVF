module

public import TCVFSection4.SpecialCovariant
public import TCVFSection4.Definability

/-!
# The graphs of special covariant bijections are definable over the base

The graph of the regularization (`mixedPred_regularize_graph`), of the lift of a centripetal
transformation with data definable over the base (`Centripetal.mixedPred_lift_graph`) and hence of
every special covariant bijection (`IsSpecialCovariant.mixedPred_graph`) is definable over the
base. For the lift: the locus is read through the `RV`-polydisc of the point, the second clause
`π_{γ_𝔭}(a) = π_{γ_𝔭}(λ(x))` is `v(a - λ(x)) < v(a c) ∨ a = λ(x)` (as `v(c) = γ`), and the two
values `rv(1)`, `rv(2)` of the clause coordinate are read through the elements `e` with `e e = e`,
`e ≠ 0` and `e' - e = e`.
-/

public section

noncomputable section

/-!
## Relations definable over the base

The relations of `Definability` are definable with parameters. To make the maps of Section 4
morphisms of `μVF[k]` (definable over the base `S`), the relations they are built from must be
definable over `S`. A relation between field coordinates given by a formula of the one-sorted
valued field with parameters from `S` is definable over `S` (`mixedPredS_of_formula`, by the first
paper's `sortedDefinable_of_convexDefinable`); the valuation comparisons and the field-term
equalities used below are of this kind (`mixedPredS_val_le`, `mixedPredS_eq_term`).
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ### Field terms of the one-sorted valued field -/

section Terms

variable (F : FieldTerms L) {α : Type*}

/-- The difference of two terms. -/
@[expose]
def cSub (x y : (convexLanguage L).Term α) : (convexLanguage L).Term α :=
  (fieldTermsToConvex F).sub.subst (Fin.cases x (fun _ => y))

/-- The product of two terms. -/
@[expose]
def cMul (x y : (convexLanguage L).Term α) : (convexLanguage L).Term α :=
  (fieldTermsToConvex F).mul.subst (Fin.cases x (fun _ => y))

variable {F}

omit [LinearOrder K] [IsStrictOrderedRing K] hO [L.Structure (Residue O)] in
theorem realize_cSub (hF : InterpretsFieldTerms (K := K) F) (x y : (convexLanguage L).Term α)
    (v : α → K) :
    letI := convexStructure O L
    (cSub F x y).realize v = x.realize v - y.realize v := by
  let := convexStructure O L
  have h := (interpretsFieldTerms_toConvex hF O).sub
  simp only [cSub, Term.realize_subst, h]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO [L.Structure (Residue O)] in
theorem realize_cMul (hF : InterpretsFieldTerms (K := K) F) (x y : (convexLanguage L).Term α)
    (v : α → K) :
    letI := convexStructure O L
    (cMul F x y).realize v = x.realize v * y.realize v := by
  let := convexStructure O L
  have h := (interpretsFieldTerms_toConvex hF O).mul
  simp only [cMul, Term.realize_subst, h]
  rfl

end Terms

/-! ### From one-sorted formulas over the base to `MixedPred` -/

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- A relation given by a formula of the one-sorted valued field with parameters from the base is
definable over the base. -/
theorem mixedPredS_of_formula {S : SortedSubstructure M₀} {Q : Set K} (hQ : Q ⊆ S.carrier .vf)
    {k : ℕ} (φ : (convexLanguage L).Formula (Q ⊕ Fin k)) {Rel : (Fin k → K) → Prop}
    (hφ : letI := convexStructure O L; ∀ w, φ.Realize (Sum.elim (↑) w) ↔ Rel w) {I R : Type}
    (e : Fin k → I) :
    MixedPred (O := O) (J := L) (P := P) S (fun (v : I → K) (_ : R → RV0 O) => Rel (v ∘ e)) := by
  let := convexStructure O L
  have hD : Q.Definable (convexLanguage L) {w : Fin k → K | Rel w} :=
    definable_iff_exists_formula_sum.mpr ⟨φ, Set.ext fun w => (hφ w).symm⟩
  exact IntegrationTCVF.Section4.mixedPredS_of_convex hF hQ hD e

/-- The comparison `v(x) ≤ v(y)` of two terms with parameters from the base is definable over
the base. -/
theorem mixedPredS_val_le {S : SortedSubstructure M₀} {Q : Set K} (hQ : Q ⊆ S.carrier .vf) {k : ℕ}
    (x y : (convexLanguage L).Term (Q ⊕ Fin k)) {I R : Type} (e : Fin k → I) :
    MixedPred (O := O) (J := L) (P := P) S (fun (v : I → K) (_ : R → RV0 O) =>
      letI := convexStructure O L
      O.valuation (x.realize (Sum.elim (↑) (v ∘ e))) ≤
        O.valuation (y.realize (Sum.elim (↑) (v ∘ e)))) := by
  let := convexStructure O L
  refine mixedPredS_of_formula hF hQ (valuationLEFormula (fieldTermsToConvex F.toFieldTerms) x y)
    (Rel := fun w => O.valuation (x.realize (Sum.elim (↑) w)) ≤
      O.valuation (y.realize (Sum.elim (↑) w))) (fun w => ?_) e
  exact realize_valuationLEFormula O (interpretsFieldTerms_toConvex hF.toInterpretsFieldTerms O)
    x y _

/-- An equality of two terms with parameters from the base is definable over the base. -/
theorem mixedPredS_eq_term {S : SortedSubstructure M₀} {Q : Set K} (hQ : Q ⊆ S.carrier .vf)
    {k : ℕ} (x y : (convexLanguage L).Term (Q ⊕ Fin k)) {I R : Type} (e : Fin k → I) :
    MixedPred (O := O) (J := L) (P := P) S (fun (v : I → K) (_ : R → RV0 O) =>
      letI := convexStructure O L
      x.realize (Sum.elim (↑) (v ∘ e)) = y.realize (Sum.elim (↑) (v ∘ e))) := by
  let := convexStructure O L
  exact mixedPredS_of_formula hF hQ (x.equal y)
    (Rel := fun w => x.realize (Sum.elim (↑) w) = y.realize (Sum.elim (↑) w))
    (fun w => Formula.realize_equal) e

end IntegrationTCVF.Section4

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The whole space is definable. -/
theorem mixedPred_true {S : SortedSubstructure M₀} {I R : Type} :
    MixedPred (O := O) (J := L) (P := P) S (fun (_ : I → K) (_ : R → RV0 O) => True) := by
  unfold MixedPred
  exact ⟨.imp .falsum .falsum, fun _ => by simp [SortedFormula.realize]⟩

/-- The graph of the regularization is definable over the base. -/
theorem mixedPred_regularize_graph {S : SortedSubstructure M₀} {n r : ℕ} :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin (n + r))
      (fun v t => regularize O (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  have h1 : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin (n + r))
      (fun v t => ∀ i, v (Sum.inl i) = v (Sum.inr i)) :=
    MixedPred.iInter fun i => MixedPred.eq_vf _ _
  have h2 : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin (n + r))
      (fun v t => ∀ i, t (Sum.inr (Fin.castAdd r i)) = rv O (v (Sum.inl i))) :=
    MixedPred.iInter fun i => mixedPred_rv_eq _ _
  have h3 : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin (n + r))
      (fun v t => ∀ j, t (Sum.inr (Fin.natAdd n j)) = t (Sum.inl j)) :=
    MixedPred.iInter fun j => MixedPred.eq_rv _ _
  refine ((h1.and h2).and h3).congr fun v t => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine Prod.ext (funext fun i => h1 i) (funext fun j => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [regularize, h2 i]
    · simp [regularize, h3 i]
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨⟨fun i => congrFun h1 i, fun i => ?_⟩, fun j => ?_⟩
    · have := congrFun h2 (Fin.castAdd r i)
      simp only [Fin.append_left, Function.comp_apply] at this
      exact this.symm
    · have := congrFun h2 (Fin.natAdd n j)
      simp only [Fin.append_right, Function.comp_apply] at this
      exact this.symm

/-- The graph of a map on a set `A`, as a relation between the coordinates. -/
abbrev GraphOn {k k' r r' : ℕ} (A : Set ((Fin k → K) × (Fin r → RV0 O)))
    (f : (Fin k → K) × (Fin r → RV0 O) → (Fin k' → K) × (Fin r' → RV0 O))
    (v : Fin k ⊕ Fin k' → K) (t : Fin r ⊕ Fin r' → RV0 O) : Prop :=
  (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A ∧ f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)

/-- The source of a definable graph of a map is definable. -/
theorem mixedPred_graph_domain {S : SortedSubstructure M₀} {k k' r r' : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k' → K) × (Fin r' → RV0 O)}
    (hg : MixedPred (J := L) S (GraphOn A g)) :
    MixedPred (J := L) S (fun v t => (v, t) ∈ A) :=
  (hg.exists_mixed (I := Fin k) (R := Fin r) (Y := Fin k') (Z := Fin r')).congr
      fun v t => ⟨fun ⟨_, _, h, _⟩ => h,
        fun h => ⟨(g (v, t)).1, (g (v, t)).2, by simpa [GraphOn] using h⟩⟩

/-- The image of a set under a map with a definable graph is definable. -/
theorem mixedPred_image {S : SortedSubstructure M₀} {k k' r r' : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k' → K) × (Fin r' → RV0 O)}
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ f '' A) := by
  refine ((hf.comap Sum.swap Sum.swap).exists_mixed (Y := Fin k) (Z := Fin r)).congr fun v t => ?_
  rw [Set.mem_image, Prod.exists]
  rfl

/-- The graph of a composite of maps with definable graphs is definable. -/
theorem mixedPred_graph_comp {S : SortedSubstructure M₀} {k₁ k₂ k₃ r₁ r₂ r₃ : ℕ}
    {A : Set ((Fin k₁ → K) × (Fin r₁ → RV0 O))}
    {f : (Fin k₁ → K) × (Fin r₁ → RV0 O) → (Fin k₂ → K) × (Fin r₂ → RV0 O)}
    {g : (Fin k₂ → K) × (Fin r₂ → RV0 O) → (Fin k₃ → K) × (Fin r₃ → RV0 O)}
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (f '' A) g)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn A (g ∘ f)) := by
  have h := (hf.comap (Sum.elim (fun i => (.inl (.inl i) : (Fin k₁ ⊕ Fin k₃) ⊕ Fin k₂)) .inr)
      (Sum.elim (fun j => (.inl (.inl j) : (Fin r₁ ⊕ Fin r₃) ⊕ Fin r₂)) .inr)).and
    (hg.comap (Sum.elim .inr (fun i => .inl (.inr i))) (Sum.elim .inr (fun j => .inl (.inr j))))
  refine (h.exists_mixed (Y := Fin k₂) (Z := Fin r₂)).congr fun v t => ?_
  constructor
  · rintro ⟨y, z, ⟨hx, hfx⟩, -, hgm⟩
    exact ⟨hx, (congrArg g hfx).trans hgm⟩
  · rintro ⟨hx, hgfx⟩
    exact ⟨(f (v ∘ Sum.inl, t ∘ Sum.inl)).1, (f (v ∘ Sum.inl, t ∘ Sum.inl)).2, ⟨hx, rfl⟩,
      ⟨_, hx, rfl⟩, hgfx⟩

namespace Centripetal

variable {n r : ℕ} (T : Centripetal O n r)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The second clause of (CT) through the point `c` of the lift: `v(a - λ(x)) < v(a c)`, as
`v(c) = γ`. -/
theorem collapsed_iff (hap : O.valuation T.liftPoint = T.aperture)
    (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) :
    T.Collapsed y ↔ T.InLocus y ∧ (¬ O.valuation (y.1 T.coord * T.liftPoint) ≤
      O.valuation (y.1 T.coord - T.focus y) ∨ y.1 T.coord = T.focus y) := by
  simp only [Collapsed, SameClass, collapseRadius, not_le, map_mul, hap]

omit hO in
/-- The values of the lift, clause by clause. -/
theorem lift_eq_iff (y : (Fin (n + 1) → K) × (Fin r → RV0 O))
    (z : (Fin (n + 1) → K) × (Fin (r + 1) → RV0 O)) :
    T.lift y = z ↔ (∀ j, z.2 (Fin.castSucc j) = y.2 j) ∧
      (∀ i : {i // i ≠ T.coord}, z.1 i = y.1 i) ∧
      ((T.Collapsed y ∧ z.1 T.coord - y.1 T.coord = T.focus y * T.liftPoint - T.focus y ∧
          z.2 (Fin.last r) = rv O 2) ∨
        (T.InLocus y ∧ ¬ T.Collapsed y ∧ z.1 T.coord = y.1 T.coord - T.focus y ∧
          z.2 (Fin.last r) = rv O 1) ∨
        (¬ T.InLocus y ∧ z.1 T.coord = y.1 T.coord ∧ z.2 (Fin.last r) = rv O 1)) := by
  classical
  have hcl : T.Collapsed y → T.InLocus y := And.left
  constructor
  · rintro rfl
    refine ⟨fun j => by simp [lift], fun i => by simp [lift, Function.update_of_ne i.2], ?_⟩
    by_cases h1 : T.Collapsed y
    · refine Or.inl ⟨h1, ?_, by simp [lift, h1]⟩
      simp only [lift, Function.update_self, ite_eq_left h1]
      ring
    · by_cases h2 : T.InLocus y
      · exact Or.inr (Or.inl ⟨h2, h1, by simp [lift, h1, h2], by simp [lift, h1]⟩)
      · exact Or.inr (Or.inr ⟨h2, by simp [lift, h1, h2], by simp [lift, h1]⟩)
  · rintro ⟨h2, h1, h3⟩
    obtain ⟨z1, z2⟩ := z
    dsimp only at h1 h2 h3
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · by_cases hi : i = T.coord
      · subst hi
        rcases h3 with ⟨hc, hz, -⟩ | ⟨hl, hc, hz, -⟩ | ⟨hl, hz, -⟩
        · simp only [lift, Function.update_self, ite_eq_left hc]
          linear_combination -hz
        · simp [lift, hc, hl, hz]
        · have hc : ¬ T.Collapsed y := fun h => hl (hcl h)
          simp [lift, hc, hl, hz]
      · simp [lift, Function.update_of_ne hi, h1 ⟨i, hi⟩]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rcases h3 with ⟨hc, -, hz⟩ | ⟨-, hc, -, hz⟩ | ⟨hl, -, hz⟩
        · simp [lift, hc, hz]
        · simp [lift, hc, hz]
        · have hc : ¬ T.Collapsed y := fun h => hl (hcl h)
          simp [lift, hc, hz]
      · simp [lift, h2 j]

/-- The locus, read through the `RV`-polydisc of a point, is definable over the base. -/
theorem mixedPred_inLocus {S : SortedSubstructure M₀} {T : Centripetal O n r}
    (hdef : CentripetalDefinable S T) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r)
      (fun v t => T.InLocus (v, t)) := by
  have h : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r ⊕ Fin (n + 1))
      (fun v t => (∀ i, t (.inr i) = rv O (v i)) ∧
        ((fun i => t (.inr i)), (fun j => t (.inl j))) ∈ T.locus) :=
    (MixedPred.iInter fun i => mixedPred_rv_eq i (.inr i)).and
      ((hdef.locus.comap Empty.elim (Sum.elim Sum.inr Sum.inl)).congr fun _ _ => Iff.rfl)
  refine ((h.comap (Sum.inl : Fin (n + 1) → Fin (n + 1) ⊕ Empty) id).exists_mixed
    (Y := Empty) (Z := Fin (n + 1))).congr fun v t => ?_
  constructor
  · rintro ⟨_, u, hu, hl⟩
    have hu' : u = rv O ∘ v := funext fun i => hu i
    subst hu'
    exact hl
  · exact fun h => ⟨Empty.elim, rv O ∘ v, fun _ => rfl, h⟩

end Centripetal

/-! ### The graph of the lift -/

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

namespace Centripetal

variable {n r : ℕ}

local notation "Iₗ" => (Fin (n + 1) ⊕ Fin (n + 1)) ⊕ Fin 3
local notation "Rₗ" => Fin r ⊕ Fin (r + 1)

open Term in
/-- **The graph of the lift of a centripetal transformation with data definable over the base is
definable over the base.** The auxiliary field coordinates are `λ(x)` and the elements `1`, `2`
(characterized by `e e = e`, `e ≠ 0` and `e' - e = e`). -/
theorem mixedPred_lift_graph {S : SortedSubstructure M₀} {T : Centripetal O n r}
    {kind : SpecialKind} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (hT : T.Valid kind A)
    (hdef : CentripetalDefinable S T) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Fin (n + 1))
      (R := Fin r ⊕ Fin (r + 1))
      (fun v t => T.lift (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  have hap : O.valuation T.liftPoint = T.aperture := by
    rw [← hT.center_value, ← hT.liftPoint_rv, unsignedValue_rv]
  have hF' := hF.toInterpretsFieldTerms
  have h₀ : (∅ : Set K) ⊆ S.carrier .vf := empty_subset _
  have hc₀ : ({T.liftPoint} : Set K) ⊆ S.carrier .vf :=
    singleton_subset_iff.mpr hdef.liftPoint
  let q₀ : ({T.liftPoint} : Set K) := ⟨T.liftPoint, rfl⟩
  -- the atoms, in the coordinates `w = (y, z, λ, e₁, e₂)` and `s = (y.2, z.2)`
  have hloc : MixedPred (O := O) (J := L) (P := P) S (I := Iₗ) (R := Rₗ) (fun w s =>
      T.InLocus (fun i => w (.inl (.inl i)), fun j => s (.inl j))) :=
    ((mixedPred_inLocus hdef).comap (fun i => (.inl (.inl i) : Iₗ)) Sum.inl).congr
      fun _ _ => Iff.rfl
  have hfoc : MixedPred (O := O) (J := L) (P := P) S (I := Iₗ) (R := Rₗ) (fun w s =>
      w (.inr 0) = T.focus (fun i => w (.inl (.inl i)), fun j => s (.inl j))) :=
    (hdef.focus.comap (Sum.elim (fun i => .inl (.inl i)) (fun _ => .inr 0)) Sum.inl).congr
      fun _ _ => Iff.rfl
  have he₁ : MixedPred (O := O) (J := L) (P := P) S (I := Iₗ) (R := Rₗ) (fun w _ =>
      w (.inr 1) * w (.inr 1) = w (.inr 1)) :=
    (mixedPredS_eq_term hF h₀ (cMul F.toFieldTerms (var (.inr 0)) (var (.inr 0))) (var (.inr 0))
      ![.inr 1]).congr fun w s => by simp [realize_cMul (O := O) hF']
  have he₂ : MixedPred (O := O) (J := L) (P := P) S (I := Iₗ) (R := Rₗ) (fun w _ =>
      w (.inr 2) - w (.inr 1) = w (.inr 1)) :=
    (mixedPredS_eq_term hF h₀ (cSub F.toFieldTerms (var (.inr 0)) (var (.inr 1))) (var (.inr 1))
      ![.inr 2, .inr 1]).congr fun w s => by simp [realize_cSub (O := O) hF']
  have hval : MixedPred (O := O) (J := L) (P := P) S (I := Iₗ) (R := Rₗ) (fun w _ =>
      ¬ O.valuation (w (.inl (.inl T.coord)) * T.liftPoint) ≤
        O.valuation (w (.inl (.inl T.coord)) - w (.inr 0))) :=
    (mixedPredS_val_le hF hc₀ (cMul F.toFieldTerms (var (.inr 0)) (var (.inl q₀)))
      (cSub F.toFieldTerms (var (.inr 0)) (var (.inr 1))) ![.inl (.inl T.coord), .inr 0]).not.congr
        fun w s => by simp [realize_cMul (O := O) hF', realize_cSub (O := O) hF', q₀]
  have hz₂ : MixedPred (O := O) (J := L) (P := P) S (I := Iₗ) (R := Rₗ) (fun w _ =>
      w (.inl (.inr T.coord)) - w (.inl (.inl T.coord)) =
        w (.inr 0) * T.liftPoint - w (.inr 0)) :=
    (mixedPredS_eq_term hF hc₀ (cSub F.toFieldTerms (var (.inr 0)) (var (.inr 1)))
      (cSub F.toFieldTerms (cMul F.toFieldTerms (var (.inr 2)) (var (.inl q₀))) (var (.inr 2)))
      ![.inl (.inr T.coord), .inl (.inl T.coord), .inr 0]).congr
        fun w s => by simp [realize_cMul (O := O) hF', realize_cSub (O := O) hF', q₀]
  have hz₁ : MixedPred (O := O) (J := L) (P := P) S (I := Iₗ) (R := Rₗ) (fun w _ =>
      w (.inl (.inr T.coord)) = w (.inl (.inl T.coord)) - w (.inr 0)) :=
    (mixedPredS_eq_term hF h₀ (var (.inr 0)) (cSub F.toFieldTerms (var (.inr 1)) (var (.inr 2)))
      ![.inl (.inr T.coord), .inl (.inl T.coord), .inr 0]).congr
        fun w s => by simp [realize_cSub (O := O) hF']
  have hcol := hloc.and (hval.or (MixedPred.eq_vf (.inl (.inl T.coord)) (.inr 0)))
  have hlast := fun (e : Iₗ) => mixedPred_rv_eq (P := P) (S := S) (R := Rₗ) e (.inr (Fin.last r))
  have big := hfoc.and ((he₁.and ((MixedPred.eq_zero hF (.inr 1)).not.and he₂)).and
    ((MixedPred.iInter fun j : Fin r => MixedPred.eq_rv (.inr j.castSucc) (.inl j)).and
    ((MixedPred.iInter fun i : {i // i ≠ T.coord} =>
      MixedPred.eq_vf (.inl (.inr i.1)) (.inl (.inl i.1))).and
    ((hcol.and (hz₂.and (hlast (.inr 2)))).or
      ((hloc.and (hcol.not.and (hz₁.and (hlast (.inr 1))))).or
        (hloc.not.and ((MixedPred.eq_vf (.inl (.inr T.coord)) (.inl (.inl T.coord))).and
          (hlast (.inr 1)))))))))
  refine ((big.comap id (Sum.inl : Rₗ → Rₗ ⊕ Empty)).exists_mixed (Y := Fin 3)
    (Z := Empty)).congr fun v t => ?_
  rw [lift_eq_iff, collapsed_iff T hap]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · rintro ⟨e, -, hl, ⟨he1, he10, he2⟩, hcs, hz, hcase⟩
    have e1 : e 1 = 1 := mul_left_cancel₀ he10 (he1.trans (mul_one _).symm)
    have e2 : e 2 = 2 := by rw [e1] at he2; linear_combination he2
    rw [e1, e2, hl] at hcase
    exact ⟨hcs, hz, hcase⟩
  · rintro ⟨hcs, hz, hcase⟩
    refine ⟨![T.focus (fun i => v (.inl i), fun j => t (.inl j)), 1, 2], Empty.elim, rfl,
      ⟨by norm_num, one_ne_zero, by norm_num⟩, hcs, hz, ?_⟩
    simpa using hcase

end Centripetal

/-- **The graph of a special covariant bijection on a definable set is definable over the
base.** -/
theorem IsSpecialCovariant.mixedPred_graph {S : SortedSubstructure M₀} {kind : SpecialKind}
    {n r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariant S kind A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn A f) := by
  revert hA
  induction h using IsSpecialCovariant.inductionOn with
  | id A _ =>
    intro hA
    refine ((hA.comap Sum.inl Sum.inl).and
      ((MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
        (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j)))).congr fun v t => ?_
    simp [GraphOn, Prod.ext_iff, funext_iff]
  | regularize A _ =>
    exact fun hA => (hA.comap Sum.inl Sum.inl).and mixedPred_regularize_graph
  | centripetal A T hT hdef _ =>
    exact fun hA => (hA.comap Sum.inl Sum.inl).and (T.mixedPred_lift_graph hF hT hdef)
  | comp hf hg ihf ihg =>
    intro hA
    have hf' := ihf hA
    exact mixedPred_graph_comp hf' (ihg (mixedPred_image hf'))
  | congr hf he ih =>
    intro hA
    refine (ih hA).congr fun v t => ?_
    exact and_congr_right fun hx => by rw [he hx]

end IntegrationTCVF.Section4
