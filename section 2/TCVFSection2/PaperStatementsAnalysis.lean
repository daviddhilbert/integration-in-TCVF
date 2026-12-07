module

public import TCVFSection2.Standing
public import TCVFSection2.DiscToDiscFixedBase
public import TCVFSection2.AdjustC1FixedBase
public import TCVFSection2.DarbouxOMinimal
public import TCVFSection2.RVEuler
public import TCVFSection2.RVClassification
public import TCVFSection2.ResidueDifferential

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

open FirstOrder FirstOrder.Language Set
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5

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

/-- **Remark 2.11.** For a set `U ⊆ RVⁿ` definable over the base with finitely many signed values,
`χ(U)` is the sum over its signed values `γ` of the o-minimal Euler characteristic of the
translate `U_γ / u_γ` in the residue field, for any choice of `u_γ ∈ U_γ`
(`geometricRVEuler`). -/
alias remark_2_11 := geometricRVEuler_eq_sum

/-- **Remark 2.11**, the extension to sets in `RVⁿ × Γᵐ`: `χ(U)` is the sum of `χ` over the
finitely many `Γ`-sections, each computed as in Remark 2.11 (`geometricRVGammaEuler`). -/
alias remark_2_11_gamma := geometricRVGammaEuler_eq_sum

/-- **Remark 2.11**, the extension to finite disjoint unions: `χ` of a tagged union is the sum
of `χ` of its parts (`geometricTaggedRVEuler`). -/
alias remark_2_11_tagged := geometricTaggedRVEuler_append

/-- **Theorem 2.12.** For sets `U, V` in `RV` definable over a small base, each with finitely many
signed values, there is a bijection between them definable over the base exactly when they have
the same `RV`-dimension and the same Euler characteristic `χ` of Remark 2.11. The inputs are the
o-minimal Euler characteristic and the classification by dimension and Euler characteristic in
the residue field (van den Dries, *Tame topology*, Chapter 4, §2 and 8.2.11), the induced
structure on the residue field (Theorem A), and invariance of `RV`-dimension. -/
alias theorem_2_12 := rvDefinablyEquivalent_iff_geometricRVEuler

/-- **Lemma 2.44.** Outside a lower-dimensional set definable over the given names, the words of
partial derivatives of the given functions exist on both the valued-field side and the residue
side, and differential-polynomial evaluation commutes with residue (`lemma_2_44_actual`). -/
alias lemma_2_44 := lemma_2_44_actual

end Paper

end IntegrationTCVF.Section2
