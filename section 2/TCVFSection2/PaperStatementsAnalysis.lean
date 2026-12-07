module

public import TCVFSection2.PaperStatementsCited
public import TCVFSection2.DiscToDiscFixedBase
public import TCVFSection2.AdjustC1FixedBase
public import TCVFSection2.DarbouxOMinimal
public import TCVFSection2.RVEuler
public import TCVFSection2.RVClassification
public import TCVFSection2.ResidueDifferential
public import TCVFSection2.UnfoldingsCited
public import TCVFSection2.PaperStatementsCited

/-!
# The numbered statements of Remark 2.11, Theorem 2.12, Lemmas 2.41–2.43 and Lemma 2.44

Lemmas 2.41 and 2.42 in the paper's form under `Section2Standing`: definability is over a base `B`
of named field and `RV` elements (`FixedDef`), and `Γ` of the base is nontrivial, as the paper
assumes from Remark 2.16 on (a named `RV` element `t₀ ≠ 0` with `|vrv(t₀)| ≠ 1`). Lemma 2.43 is
stated for an arbitrary o-minimal field, as in the paper.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set Cardinal
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
open scoped BigOperators

namespace Paper

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [T.IsUniversal]
  {d : CanonicalQEModel T Tv F powerGraph K}

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- **Lemma 2.41.** Let `f` be a continuous definable injection on an open set `A ⊆ VF` such that
every `a ∈ A` lies in an open interval `B_a ⊆ A` on which every derivative of `f` away from `a`
has one value. Then `A` has an `𝔬`-partition `p`, definable over the base, such that `f` has
dtdp on each of its discs. -/
theorem lemma_2_41 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {t₀ : RV0 d.ring}, t₀ ∈ B .rv → t₀ ≠ 0 →
      unsignedValue d.ring t₀ ≠ 1 →
    ∀ {A : Set K} {f : K → K}, IsOpen A →
      FixedDef (L := L) (hO := d.convex) (power := d.rvPowers.pow) B
        {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1} →
      ContinuousOn f A → InjOn f A →
      (∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : d.ring.ValueGroup,
        ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → d.ring.valuation e = α) →
      ∃ p : K → d.ring.ValueGroup, IsOPartition₁ d.ring A p ∧
        FixedDef (L := L) (hO := d.convex) (power := d.rvPowers.pow) B
          {w : Fin 2 → K | w 0 ∈ A ∧ d.ring.valuation (w 1) = p (w 0)} ∧
        ∀ a ∈ A, openDisc d.ring a (p a) ⊆ A ∧
          GeneralizedEuler.Section3.DiscToDiscOn d.ring (openDisc d.ring a (p a))
            (f '' openDisc d.ring a (p a)) f (Function.invFunOn f (openDisc d.ring a (p a))) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := d.models
  intro B t₀ ht ht0 ht1 A f hA hf hcont hinj hloc
  obtain ⟨R, repVF, -, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact exists_fixedDef_isOPartition₁_discToDisc_of_derivative std.section2Inputs R repVF ht ht0
    ht1 hA hf hcont hinj hloc

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- **Lemma 2.42.** For `f` as in Lemma 2.41 there are finitely many open discs `𝔞ᵢ ⊆ A`, each
definable over the base, and a bijection `f*` from `A` onto `f(A)`, definable over the base, with a
continuous derivative on `A`, equal to `f` off the discs, with constant derivative on each disc,
and with `vv((f*)′(a)) = vv(f′(a))` wherever `f′(a)` exists (`vv` the signed valuation). -/
theorem lemma_2_42 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {t₀ : RV0 d.ring}, t₀ ∈ B .rv → t₀ ≠ 0 →
      unsignedValue d.ring t₀ ≠ 1 →
    ∀ {A : Set K} {f : K → K}, IsOpen A →
      FixedDef (L := L) (hO := d.convex) (power := d.rvPowers.pow) B
        {w : Fin 2 → K | w 0 ∈ A ∧ f (w 0) = w 1} →
      ContinuousOn f A → InjOn f A →
      (∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : d.ring.ValueGroup,
        ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → d.ring.valuation e = α) →
      ∃ (N : Finset K) (ρ : K → d.ring.ValueGroup) (s : K → K) (fs fs' : K → K),
        (∀ a ∈ N, ρ a ≠ 0 ∧ openDisc d.ring a (ρ a) ⊆ A) ∧
        (∀ a ∈ N, ∀ b ∈ N, a ≠ b →
          Disjoint (openDisc d.ring a (ρ a)) (openDisc d.ring b (ρ b))) ∧
        (∀ a ∈ N, FixedDef (L := L) (hO := d.convex) (power := d.rvPowers.pow) B
          {w : Fin 1 → K | w 0 ∈ openDisc d.ring a (ρ a)}) ∧
        (∀ x, (∀ a ∈ N, x ∉ openDisc d.ring a (ρ a)) → fs x = f x) ∧
        BijOn fs A (f '' A) ∧
        FixedDef (L := L) (hO := d.convex) (power := d.rvPowers.pow) B
          {w : Fin 2 → K | w 0 ∈ A ∧ fs (w 0) = w 1} ∧
        (∀ x ∈ A, HasOrderDerivativeAt fs x (fs' x)) ∧ ContinuousOn fs' A ∧
        (∀ a ∈ N, ∀ x ∈ openDisc d.ring a (ρ a), fs' x = s a) ∧
        (∀ x ∈ A, ∀ e, HasOrderDerivativeAt f x e →
          signedValuation d.ring d.convex (fs' x) = signedValuation d.ring d.convex e) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := d.models
  intro B t₀ ht ht0 ht1 A f hA hf hcont hinj hloc
  obtain ⟨R, repVF, -, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  obtain ⟨N, ρ, s, fs, fs', hdisc, hdisj, hoff, hbij, hder, hcont', hconst, -, -, hsign, -,
    hdiscs, hgraph⟩ := adjust_C1_of_derivative_fixedBase std.section2Inputs R repVF ht ht0 ht1 hA
      hf hcont hinj hloc
  exact ⟨N, ρ, s, fs, fs', hdisc, hdisj, hdiscs, hoff, hbij, hgraph, hder, hcont', hconst, hsign⟩

/-- **Lemma 2.43.** In an o-minimal field, a definable Darboux function on an open set is
continuous. The inputs `OMinimalFieldLiterature` are o-minimality, definability of the order and
of the field operations, and the monotonicity and extreme value theorems from van den Dries. -/
alias lemma_2_43 := OMinimalFieldLiterature.lemma_2_43

/-- **Lemma 2.43**, second claim: in an o-minimal field, the derivative of a definable function
that is differentiable on an open set is continuous there. -/
alias lemma_2_43_deriv := OMinimalFieldLiterature.lemma_2_43_deriv

section Euler

local notation "O" => d.ring
local notation "M" => d.structureOn
local notation "DefRV[" A "]" U:arg => SortedDefinableOver M A
  (Set.ofPred (fun a : ∀ s, RVVariables _ s → CanonicalSort O s => a TCsort.rv ∈ U))

/-- The Euler characteristic in Remark 2.11 for an RV set with finitely many signed values. -/
@[expose] def rvEuler (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {A : ∀ s, Set (CanonicalSort O s)} {n : ℕ} {U : Set (Fin n → RV0 O)},
      DefRV[A] U → (range fun x : U => signedValue O d.convex ∘ x.val).Finite → ℤ :=
  geometricRVEuler std lit2.euler.some lit2.residueDefinability

/-- The Euler characteristic in Remark 2.11 for a mixed set, summed over its Γ-sections. -/
@[expose] def rvGammaEuler (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {A : ∀ s, Set (CanonicalSort d.ring s)} {n m : ℕ}
    {U : Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring))},
    SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex U) →
    (rvGammaSignedValues d.ring d.convex U).Finite → ℤ :=
  geometricRVGammaEuler std lit2.euler.some lit2.residueDefinability

/-- The Euler characteristic in Remark 2.11 for a finite tagged union of mixed sets. -/
@[expose] def taggedRVEuler (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {A : ∀ s, Set (CanonicalSort d.ring s)} {n m : ℕ}
    {I : Type*} [Fintype I]
    (U : I → Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring)))
    (_hU : ∀ i, SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex (U i)))
    (_fin : ∀ i, (rvGammaSignedValues d.ring d.convex (U i)).Finite), ℤ :=
  geometricTaggedRVEuler std lit2.euler.some lit2.residueDefinability

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- **Remark 2.11.** The Euler characteristic is the sum over signed values `γ` of the
o-minimal Euler characteristic of the translate `U_γ / u_γ`, for any choice of `u_γ ∈ U_γ`. -/
theorem remark_2_11 (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {A : ∀ s, Set (CanonicalSort O s)} {n : ℕ} {U : Set (Fin n → RV0 O)}
      (hU : DefRV[A] U) (fin : (range fun x : U => signedValue O d.convex ∘ x.val).Finite)
      (point : range (fun x : U => signedValue O d.convex ∘ x.val) → Fin n → RV0 O)
      (hp : ∀ γ, point γ ∈ rvSignedFiber O d.convex U γ.val),
      letI := fin.fintype
      rvEuler std lit2 hU fin =
        ∑ γ, lit2.euler.some.weight (rvNormalize O (rvSignedFiber O d.convex U γ.val) (point γ))
          (rvNormalize_signedFiber_definable std lit2.residueDefinability hU (hp γ)) :=
  geometricRVEuler_eq_sum std lit2.euler.some lit2.residueDefinability

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- **Remark 2.11**, the extension to sets in `RVⁿ × Γᵐ`: the Euler characteristic is
the sum of the normalized signed-fiber weights over the finitely many `Γ`-sections. -/
theorem remark_2_11_gamma (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {A : ∀ s, Set (CanonicalSort d.ring s)} {n m : ℕ}
    {U : Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring))}
    (hU : SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex U))
    (fin : (rvGammaSignedValues d.ring d.convex U).Finite)
    (point : ∀ (δ : Prod.snd '' U)
      (_γ : Set.range fun x : rvGammaFiber d.ring U δ.val =>
        signedValue d.ring d.convex ∘ x.val),
      Fin n → RV0 d.ring)
    (mem : ∀ δ γ, point δ γ ∈ rvSignedFiber d.ring d.convex (rvGammaFiber d.ring U δ.val) γ.val),
    letI := (rvGammaValues_finite d.ring d.convex fin).fintype
    rvGammaEuler std lit2 hU fin =
      ∑ δ : Prod.snd '' U,
        letI := (rvGammaFiber_signedValues_finite d.ring d.convex fin δ.val).fintype
        ∑ γ : Set.range (fun x : rvGammaFiber d.ring U δ.val =>
          signedValue d.ring d.convex ∘ x.val),
          lit2.euler.some.weight
            (rvNormalize O (rvSignedFiber O d.convex (rvGammaFiber O U δ.val) γ.val) (point δ γ))
            (rvNormalize_signedFiber_definable std lit2.residueDefinability
              (rvGammaFiber_definable d hU δ.val) (mem δ γ)) :=
  geometricRVGammaEuler_eq_sum std lit2.euler.some lit2.residueDefinability

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- **Remark 2.11**, the extension to finite disjoint unions: the Euler characteristic
is additive under the disjoint union of two tagged families. -/
theorem remark_2_11_tagged (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {A : ∀ s, Set (CanonicalSort d.ring s)} {n m : ℕ}
    {I J : Type*} [Fintype I] [Fintype J]
    (U : I → Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring)))
    (V : J → Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring)))
    (hU : ∀ i, SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex (U i)))
    (hV : ∀ j, SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex (V j)))
    (fU : ∀ i, (rvGammaSignedValues d.ring d.convex (U i)).Finite)
    (fV : ∀ j, (rvGammaSignedValues d.ring d.convex (V j)).Finite),
    taggedRVEuler std lit2 (Sum.elim U V)
      (fun i => Sum.recOn i hU hV) (fun i => Sum.recOn i fU fV) =
      taggedRVEuler std lit2 U hU fU +
        taggedRVEuler std lit2 V hV fV :=
  geometricTaggedRVEuler_append std lit2.euler.some lit2.residueDefinability

set_option linter.style.haveILetI false in
/-- **Theorem 2.12.** Two RV sets definable over a small base, each with finitely many signed
values, are definably bijective over that base exactly when their RV-dimensions and the Euler
characteristics of Remark 2.11 agree. -/
theorem theorem_2_12 (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := rvOrderTopology O d.convex
    ∀ (S : SortedSubstructure M) (_small : #(TaggedVar (fun s => (S.carrier s : Type u))) < #K)
      {n m : ℕ} {U : Set (Fin n → RV0 O)} {V : Set (Fin m → RV0 O)}
      (hU : DefRV[S.carrier] U) (hV : DefRV[S.carrier] V)
      (finU : (range fun x : U => signedValue O d.convex ∘ x.val).Finite)
      (finV : (range fun x : V => signedValue O d.convex ∘ x.val).Finite),
      RVDefinablyEquivalent M S.carrier U V ↔
        projectionDimension U = projectionDimension V ∧
          rvEuler std lit2 hU finU = rvEuler std lit2 hV finV := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := rvOrderTopology O d.convex
  intro S small
  exact rvDefinablyEquivalent_iff_geometricRVEuler std lit2.euler.some lit2.residueDefinability
    lit2.rvDimension S small (lit2.residueClassification lit2.euler.some (residueRV O ⁻¹' S.carrier .rv))

end Euler

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- Every subset of `VF` definable with parameters in the valued field language is a finite union
of convex sets: the Holly normal form (`CanonicalQEModel.canonical_unaryValuativeSet`). -/
theorem _root_.IntegrationTCVF.Section2.Section2Standing.hasValuedUnaryConvexity
    (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    HasValuedUnaryConvexity L d.ring := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  rw [hasValuedUnaryConvexity_iff]
  intro B hB
  let top : SortedSubstructure d.structureOn := topSubstructure
  have hdef : SortedDefinableOver d.structureOn top.carrier
      {v : ∀ s, MixedVariables 1 Empty s → CanonicalSort d.ring s | v .vf 0 ∈ B} :=
    sortedDefinable_of_convexDefinable (O := d.ring) (hO := d.convex) (power := d.rvPowers.pow)
      F.minusOne d.orderedTerms.realize_minusOne (Q := univ) hB top.carrier (subset_univ _)
  exact (CanonicalQEModel.canonical_unaryValuativeSet d std.tcvf std.presentation std.residueModel
    std.powers std.tyne std.vanDenDries top B hdef).finiteConvexUnion d.ring d.convex

omit [IsStrictOrderedRing E] in
set_option linter.style.haveILetI false in
/-- **Lemma 2.44.** Let `W` be a residue-coordinate domain definable over the names `v`, and let
`f j` (field side) and `g j` (residue side) be functions definable over `v` with `f j` reducing to
`g j` over `W`. Outside a set `V ⊆ W` of dimension below `n`, definable over `v`, with `W ∖ V`
open, the given words of partial derivatives exist at every lift on the field side and at the
residue point on the residue side, the residue of each field-side word is the residue-side word,
and differential-polynomial evaluation commutes with residue. -/
theorem lemma_2_44 (std : Section2Standing d) (lit2 : Section2Literature d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    ∀ {n : ℕ} {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort d.ring s)
      {J : Type u} [Finite J] (W : Set (Fin n → Residue d.ring)),
      SortedDefinableOver d.structureOn (fun s => range (v s))
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring W} →
      (∀ t ∈ W, ∀ j, t j ≠ 0) →
    ∀ (f : J → (Fin n → K) → K) (g : J → (Fin n → Residue d.ring) → Residue d.ring),
      (∀ j, ∃ G' : ScalarFunctionGraphFormula L E V .vf n,
        ∀ b : Option (Fin n) → K, G'.realize d.structureOn
          (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f j (b ∘ some)) →
      (∀ j, ∃ G' : ScalarFunctionGraphFormula L E V .rv n,
        ∀ b : Option (Fin n) → Residue d.ring, G'.realize d.structureOn
          (namedScalarAssignment v ⟨residueRV d.ring,residueRV_injective d.ring⟩ b) ↔
          b none = g j (b ∘ some)) →
      (∀ j, ReducesOn d.ring W (f j) (g j)) →
    ∀ (w : J → List (Fin n))
      (poly : (Fin n → d.ring) → MvPolynomial J d.ring)
      (coeff : (Fin n → Residue d.ring) → MvPolynomial J (Residue d.ring)),
      (∀ a, IsLocalRing.residue d.ring ∘ a ∈ W → MvPolynomial.map (IsLocalRing.residue d.ring) (poly a) =
        coeff (IsLocalRing.residue d.ring ∘ a)) →
    ∃ V ⊆ W, (univ : Set (Residue d.ring)).Definable L V ∧
      SortedDefinableOver d.structureOn (fun s => range (v s))
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring V} ∧
      IsOpen (W \ V) ∧ projectionDimensionWithBot (embeddedResidueSet d.ring V) < (n : WithBot ℕ) ∧
      ∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ W \ V →
        ∃ x : J → d.ring, (∀ j, (x j : K) = iteratedOrderPartial (f j) (w j) (Subtype.val ∘ a) ∧
          HasActualWordAt (f j) (Subtype.val ∘ a) (w j) ∧
          HasActualWordAt (g j) (IsLocalRing.residue d.ring ∘ a) (w j) ∧
          IsLocalRing.residue d.ring (x j) =
            iteratedOrderPartial (g j) (w j) (IsLocalRing.residue d.ring ∘ a)) ∧
          IsLocalRing.residue d.ring (MvPolynomial.eval x (poly a)) =
            MvPolynomial.eval (fun j => iteratedOrderPartial (g j) (w j) (IsLocalRing.residue d.ring ∘ a))
              (coeff (IsLocalRing.residue d.ring ∘ a)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro n V v J _ W
  haveI := std.universal
  exact lemma_2_44_actual d std.tcvf std.qe std.qeConvex std.omin std.presentation std.pair
    std.residueModel std.powers std.pullback std.wilkie std.exchange std.tyne std.only
    std.hasValuedUnaryConvexity lit2.pureUnaryCalculus lit2.residueDefinability lit2.residueTame
    (fun _ => lit2.residueDifferentiability) lit2.unaryContinuityCells lit2.residueContinuity
    (fun U hU => std.pureUniformFiniteness U hU) v W

end Paper

end IntegrationTCVF.Section2
