module

public import TCVFSection2.Standing
public import TCVFSection2.InvariantBoundedDerived
public import TCVFSection2.OPartitionBoundedDerived
public import TCVFSection2.DefinableOPartition
public import TCVFSection2.Cited
public import TCVFSection2.FiberContinuityFixedBase
public import TCVFSection2.SignedValueQuotient
public import TCVFSection2.PaperStatementsCited
public import TCVFSection2.PaperStatementsAnalysis
public import TCVFSection2.PaperStatementsValue

/-!
# The numbered statements of Section 2

Each numbered item of Section 2 in the form in which the paper states it, under the standing
hypotheses `Section2Standing` on a canonical model `d` of the first paper, with additional
literature premises gathered in `Section2Literature`. "Definable" means
definable over a base `B` (any choice of named field and `RV` elements), as in the paper.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5

namespace Paper

set_option linter.unusedSectionVars false

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [T.IsUniversal]
  {d : CanonicalQEModel T Tv F powerGraph K}

set_option linter.style.haveILetI false in
/-- **Lemma 2.33.** Let `A ⊆ VF^n × RV^m` have a bounded field projection and a doubly bounded
`RV` projection, and let `f : A → |Γ|` be definable and, for some `γ ∈ |Γ|`, constant on the
part of every open polydisc of radius `γ` in each fiber `A_t`. Then `f(A)` is doubly bounded. -/
theorem lemma_2_33 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {n m : ℕ}
      (A : Set ((Fin n → K) × (Fin m → RV0 d.ring)))
      (f : (Fin n → K) × (Fin m → RV0 d.ring) → d.ring.ValueGroup) (γ : d.ring.ValueGroup),
      γ ≠ 0 → (∀ x ∈ A, f x ≠ 0) →
      (∀ t, IsConstOnDiscs {a | (a, t) ∈ A} γ (fun a => f (a, t))) →
      SortedDefinableOver d.structureOn B
        {x : ∀ s, MixedVariables (n + 1) (Fin m) s → CanonicalSort d.ring s |
          (Fin.init (x .vf), x .rv) ∈ A ∧
            d.ring.valuation (x .vf (Fin.last n)) = f (Fin.init (x .vf), x .rv)} →
      IsBoundedVF d.ring {a | ∃ t, (a, t) ∈ A} →
      IsDoublyBoundedRV d.ring {t | ∃ a, (a, t) ∈ A} →
      IsDoublyValueBounded ((fun x (_ : Unit) => f x) '' A) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  intro B n m A f γ hγ hf0 hf hG
  exact CanonicalQEModel.lemma_2_33 d std.tcvf std.qe std.qeConvex std.omin std.presentation
    std.pair std.residueModel std.powers std.pullback std.wilkie std.exchange std.valueGroup
    std.section2Inputs A f γ hγ hf0 hf (hG.mono fun _ => subset_univ _)

set_option linter.style.haveILetI false in
/-- **Lemma 2.35.** Let `p` be a definable `𝔬`-partition of `A ⊆ VF^n × RV^m`. If every fiber
`A_t` is closed and bounded and `A_RV` is doubly bounded, then `p(A)` is doubly bounded. -/
theorem lemma_2_35 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {n m : ℕ}
      (A : Set ((Fin n → K) × (Fin m → RV0 d.ring)))
      (p : (Fin n → K) × (Fin m → RV0 d.ring) → d.ring.ValueGroup),
      IsDefinableOPartition (L := L) d.ring d.convex d.rvPowers.pow B A p →
      (∀ t, (∃ a, (a, t) ∈ A) →
        IsClosed {a | (a, t) ∈ A} ∧ IsBoundedVF d.ring {a | (a, t) ∈ A}) →
      IsDoublyBoundedRV d.ring {t | ∃ a, (a, t) ∈ A} →
      IsDoublyValueBounded ((fun x (_ : Unit) => p x) '' A) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  intro B n m A p hp
  exact CanonicalQEModel.lemma_2_35 d std.tcvf std.qe std.qeConvex std.omin std.presentation
    std.pair std.residueModel std.powers std.pullback std.wilkie std.exchange std.valueGroup
    std.section2Inputs A p hp.1 (hp.2.mono fun _ => subset_univ _)

set_option linter.style.haveILetI false in
/-- **Lemma 2.36.** A definable continuous function on a closed and bounded set `A ⊆ VF^n` has a
closed and bounded image. Definability is with parameters, which the paper allows here. -/
theorem lemma_2_36 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    ∀ {n m : ℕ} {A : Set (Fin n → K)} {f : (Fin n → K) → Fin m → K},
      Def (convexLanguage L) (graphOn A f) → ContinuousOn f A → IsClosed A →
      IsBoundedVF d.ring A → IsClosed (f '' A) ∧ IsBoundedVF d.ring (f '' A) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := convexStructure d.ring L
  intro n m A f hf hfc hAc hAb
  letI : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := std.section2Inputs.nontrivial
  exact isClosed_and_isBoundedVF_image std.curveInputs d.convex
    (exists_not_mem_of_valuation_lt_one hc0 hc) hf hfc hAc hAb

set_option linter.style.haveILetI false in
/-- **Corollary 2.37.** If the function of Lemma 2.36 is injective, it is a homeomorphism from `A`
onto `f(A)`. -/
theorem corollary_2_37 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    ∀ {n m : ℕ} {A : Set (Fin n → K)} {f : (Fin n → K) → Fin m → K},
      Def (convexLanguage L) (graphOn A f) → ContinuousOn f A → InjOn f A → IsClosed A →
      IsBoundedVF d.ring A → ∃ e : A ≃ₜ (f '' A), ∀ a : A, (e a : Fin m → K) = f a := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := convexStructure d.ring L
  intro n m A f hf hfc hinj hAc hAb
  letI : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := std.section2Inputs.nontrivial
  exact exists_homeomorph_image std.curveInputs hf hfc hinj hAc
    ((isOrderBounded_iff_isBoundedVF d.convex (exists_not_mem_of_valuation_lt_one hc0 hc) A).mpr
      hAb)

set_option linter.style.haveILetI false in
/-- **Remark 2.16 (Holly normal form).** A subset `U ⊆ VF` definable over a substructure `S` is
the union of a unique finite set of pairwise disconnected valuative intervals, and each of them is
definable over `S` (both sorts of `S` may be named). -/
theorem remark_2_16 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn) (U : Set K),
      SortedDefinableOver d.structureOn S.carrier
        {v : ∀ s, MixedVariables 1 Empty s → CanonicalSort d.ring s | v .vf 0 ∈ U} →
      ∃! cells : Finset (Set K), IsHollyDecomposition d.ring U cells ∧
        ∀ C ∈ cells, SortedDefinableOver d.structureOn S.carrier
          {v : ∀ s, MixedVariables 1 Empty s → CanonicalSort d.ring s | v .vf 0 ∈ C} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S U hU
  have hval := CanonicalQEModel.canonical_unaryValuativeSet d std.tcvf std.presentation
    std.residueModel std.powers std.tyne std.vanDenDries S U hU
  obtain ⟨cells, hcells, huniq⟩ := existsUnique_hollyDecomposition d.ring d.convex hval
  exact ⟨cells, ⟨hcells, Cited.remark_2_16_sorted S F d.orderedTerms hU hcells⟩,
    fun q hq => huniq q hq.1⟩

set_option linter.style.haveILetI false in
/-- **Lemma 2.21** in the given model: for every small base, a definable set that meets a disc
and its complement in it gives a point of the base in the disc
(`CanonicalDiscCutPoints`). -/
theorem lemma_2_21 (std : Section2Standing d) : CanonicalDiscCutPoints d std.μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  exact Cited.lemma_2_21_model d
    (d.adjunctionInputs_of_residue_sections d std.qe std.tcvf std.tcvf std.pullback std.wilkie
      std.exchange)
    std.omin std.qe std.qeConvex std.aleph0_le std.small std.functions_le std.saturatedModel
    (std.tyne d std.tcvf)

set_option linter.style.haveILetI false in
/-- **Lemma 2.32** in the given model: for every small base, a field point definable over the
base and finitely many codes of discs of finite radius is definable over the base
(`HasDiscParameterFieldClosure`). -/
theorem lemma_2_32 (std : Section2Standing d) : HasDiscParameterFieldClosure d std.μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  exact Cited.lemma_2_32_model d std.tcvf std.qe std.qeConvex std.omin std.pullback std.wilkie
    std.exchange std.aleph0_le std.small std.functions_le std.saturatedModel (std.tyne d std.tcvf)

set_option linter.style.haveILetI false in
/-- **Lemma 2.38.** Let `f : A → VF`, `A ⊆ VF^(n+1)`, be definable over a base `B` and continuous
on every fiber `A_a`. Then the set of `a` over which `f` is discontinuous somewhere on `A` is
finite and definable over `B`, and `f` is continuous on the part of `A` outside these fibers. -/
theorem lemma_2_38 (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (B : ∀ s, Set (CanonicalSort d.ring s)) {n : ℕ} {A : Set (Fin (n + 1) → K)}
      {f : (Fin (n + 1) → K) → K},
      FixedDef (L := L) (O := d.ring) (hO := d.convex) (power := d.rvPowers.pow) B
        {w : Fin (n + 2) → K |
          w ∘ Fin.castSucc ∈ A ∧ f (w ∘ Fin.castSucc) = w (Fin.last (n + 1))} →
      (∀ a : K, ContinuousOn (fun z : Fin n → K => f (Fin.cons a z)) {z | Fin.cons a z ∈ A}) →
      ∃ C : Set K, C.Finite ∧
        FixedDef (L := L) (O := d.ring) (hO := d.convex) (power := d.rvPowers.pow) B
          {w : Fin 1 → K | w 0 ∈ C} ∧
        C ⊆ {a | ∃ z : Fin n → K, Fin.cons a z ∈ A} ∧
        ContinuousOn f {x | x ∈ A ∧ x 0 ∉ C} ∧
        ∀ a ∈ C, ∃ z : Fin n → K, Fin.cons a z ∈ A ∧ ¬ ContinuousWithinAt f A (Fin.cons a z) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := d.models
  intro B n A f hf hfib
  obtain ⟨R, repVF, -, -⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact lemma_2_38_fixedBase std.section2Inputs R repVF B hf hfib

end Paper

end IntegrationTCVF.Section2
