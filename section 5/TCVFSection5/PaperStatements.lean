module

public import TCVFSection5.PaperIntegration
public import TCVFSection5.PaperBlowups
public import TCVFSection5.Lemma514
public import TCVFSection5.SpecialBlowups
public import TCVFSection5.LiftBlowups
public import TCVFSection5.Lemma515Realization
public import TCVFSection5.Prop525DiamondClasses
public import TCVFSection5.PaperInputsGamma
public import TCVFSection5.Lemma511Zero

/-!
# Section 5 in the paper's form

The numbered items of Section 5, stated in the paper's setting: a canonical model `M` of the first
paper with the hypotheses of `TCVFModel` (hypotheses of the first paper and results from the
literature that the paper cites, and `μ⁺`-saturation), and a base `S` of the paper
(`M.IsPaperBase S`: `VF`-generated, with nontrivial value group, and small). Each statement is
derived from the development; the inputs of the general statements are supplied by
`TCVFModel.context` (`PaperIntegration`).

Definitions and notations that the development encodes directly:

* **Notation 5.1**: `markedPoint`, `multiplierSet` (`Blowups`); the paper's disjoint union of the
  shell and the marked point is the union of the two summands tagged by `1` and `0`.
* **Definition 5.2**: `Aperture`, `Aperture.IsAdmissible`, `elementaryBlowup`, `BlowupData`,
  `BlowupData.IsAdmissible`, `BlowupData.result`, `IsBlowupOfLength`, `IsDbBlowupOfLength`
  (`Blowups`, `PaperBlowups`).
* **Definition 5.8**: `Isp`, `IspDb` (`Blowups`), and on classes `IspLevel`, `IspDbLevel`
  (`BlowupCongruence`).
* **Definitions 5.18, 5.19**: `IsVAffine`, `IsRVAffine`, `IsBalancedIn` and the disc-to-disc
  bijections (`TwoCells`).
* **Definition 5.20**: `IsTwoCellWith`, `IsTwoCell` and `IsTwoCellFamily` (`TwoCells`); the
  labels of the containing `RV`-polydisc range over `RV₀`, so a `2`-cell may lie in a polydisc with
  a zero label.
-/

public section

noncomputable section

set_option linter.style.haveILetI false

namespace IntegrationTCVF.Section5.Paper

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 IntegrationTCVF.Section5 FirstOrder FirstOrder.Language Set

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)} {T : L.Theory}
  [T.IsUniversal] {Tv : (convexLanguage L).Theory}

/-! ### Blowups -/

/-- **Remark 5.3.** The blowups of `μRV[k]` are the admissible blowups of aperture `(∞, 0)`, the
blowups of `μRV^db[k]` are the admissible annular blowups of doubly bounded sources; an elementary
blowup forces `dim_RV U < k`; there is at most one aperture `(∞, 0)`; and a blowup in
`μRV^db[k]` of a doubly bounded object is doubly bounded. -/
theorem remark_5_3 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {d : ℕ},
      (∀ V W : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S (d + 1),
        BlowupStep V W ↔ ∃ D : BlowupData V, D.IsAdmissible ∧ D.IsOrdinary ∧ W = D.result) ∧
      (∀ V W : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj (d + 1),
        DbBlowupStep V W ↔ ∃ D : BlowupData V.1, D.IsAdmissible ∧ D.IsAnnular ∧ W.1 = D.result) ∧
      (∀ (U : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S (d + 1)) (j : Fin (d + 1)), FiniteDelete U j →
        RVDimLT M.d.ring U.carrier (d + 1)) ∧
      (∀ {U : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S (d + 1)} {t t' : Aperture U},
        (∀ x, t.point x = 0) → (∀ x, t'.point x = 0) → t = t') ∧
      (∀ {V : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S (d + 1)}, V.IsDoublyBounded → ∀ D : BlowupData V,
        D.IsAnnular → D.result.IsDoublyBounded) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS d
  let C := M.context hS
  exact ⟨blowupStep_iff_admissible, dbBlowupStep_iff_admissible,
    fun U j hj => finiteDelete_rvDim_lt C.base.rv U j hj,
    fun ht ht' => Aperture.eq_of_point_eq_zero ht ht',
    fun hV D hD => BlowupData.result_isDoublyBounded C.base.rv.sat C.cov.value_bound hV D hD⟩

/-- **Lemma 5.4** in `μRV[k]`: if `[U] = [V]`, the elementary blowups `U♭`, `V♭` of aperture
`(∞, 0)` have blowups `U♭♭`, `V♭♭` of length `1` with `[U♭♭] = [V♭♭]`. -/
theorem lemma_5_4 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {d : ℕ} {U V : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S (d + 1)},
      (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V → ∀ (j j' : Fin (d + 1))
      (hj : FiniteDelete U j) (hj' : FiniteDelete V j'),
      ∃ U₂ V₂ : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S (d + 1),
        IsBlowupOfLength 1 (elementaryBlowup U j hj (Aperture.zero U)) U₂ ∧
        IsBlowupOfLength 1 (elementaryBlowup V j' hj' (Aperture.zero V)) V₂ ∧
        (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U₂ = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V₂ := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS d U V h j j' hj hj'
  exact lemma_5_4_exists (M.context hS).base.rv h j j' hj hj'

/-- **Lemma 5.4** in `μRV^db[k]`: if `[U] = [V]` and `U♭`, `V♭` are annular elementary blowups,
there are blowups `U♭♭`, `V♭♭` of length `1` with `[U♭♭] = [V♭♭]`. -/
theorem lemma_5_4_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S →
    ∀ {d : ℕ} {U V : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj (d + 1)},
      (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U = (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V → ∀ (j j' : Fin (d + 1))
      (hj : FiniteDelete U.1 j) (hj' : FiniteDelete V.1 j') (t : Aperture U.1) (t' : Aperture V.1),
      t.IsAnnular → t'.IsAnnular → ∀ (Ub Vb : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj (d + 1)),
      Ub.1 = elementaryBlowup U.1 j hj t → Vb.1 = elementaryBlowup V.1 j' hj' t' →
      ∃ Ubb Vbb : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj (d + 1), IsDbBlowupOfLength 1 Ub Ubb ∧
        IsDbBlowupOfLength 1 Vb Vbb ∧ (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls Ubb = (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls Vbb := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS d U V h j j' hj hj' t t' ht ht' Ub Vb hUb hVb
  exact IntegrationTCVF.Section5.lemma_5_4_db (M.context hS).base.rv h j j' hj hj' t t' ht ht' Ub Vb hUb hVb

/-- **Corollary 5.5** in `μRV[k]`. -/
theorem corollary_5_5 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {k : ℕ} {U V U₁ V₁ : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S k},
      U.Hom V → IsBlowupOfLength 1 U U₁ → IsBlowupOfLength 1 V V₁ →
      ∃ U₂ V₂ : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S k, IsBlowupOfLength 1 U₁ U₂ ∧ IsBlowupOfLength 1 V₁ V₂ ∧
        (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U₂ = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V₂ := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U V U₁ V₁ F hU hV
  exact IntegrationTCVF.Section5.corollary_5_5 (M.context hS).base.rv F hU hV

/-- **Corollary 5.5** in `μRV^db[k]`. -/
theorem corollary_5_5_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S →
    ∀ {k : ℕ} {U V U₁ V₁ : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k},
      U.1.Hom V.1 → IsDbBlowupOfLength 1 U U₁ → IsDbBlowupOfLength 1 V V₁ →
      ∃ U₂ V₂ : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k, IsDbBlowupOfLength 1 U₁ U₂ ∧ IsDbBlowupOfLength 1 V₁ V₂ ∧
        (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U₂ = (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V₂ := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U V U₁ V₁ F hU hV
  exact IntegrationTCVF.Section5.corollary_5_5_db (M.context hS).base.rv F hU hV

/-- **Lemma 5.6** in `μRV[k]`. -/
theorem lemma_5_6 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S →
    ∀ {k : ℕ} {U V U₁ V₁ : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S k} {m n : ℕ},
      (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V →
      IsBlowupOfLength m U U₁ → IsBlowupOfLength n V V₁ →
      ∃ U₂ V₂ : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S k, IsBlowupOfLength n U₁ U₂ ∧ IsBlowupOfLength m V₁ V₂ ∧
        (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U₂ = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V₂ := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U V U₁ V₁ m n h hU hV
  exact IntegrationTCVF.Section5.lemma_5_6 (M.context hS).base.rv h hU hV

/-- **Lemma 5.6** in `μRV^db[k]`. -/
theorem lemma_5_6_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S →
    ∀ {k : ℕ} {U V U₁ V₁ : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k} {m n : ℕ},
      (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U = (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V →
      IsDbBlowupOfLength m U U₁ → IsDbBlowupOfLength n V V₁ →
      ∃ U₂ V₂ : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k, IsDbBlowupOfLength n U₁ U₂ ∧ IsDbBlowupOfLength m V₁ V₂ ∧
        (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U₂ = (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V₂ := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U V U₁ V₁ m n h hU hV
  exact IntegrationTCVF.Section5.lemma_5_6_db (M.context hS).base.rv h hU hV

/-- **Corollary 5.7** in `μRV[k]`. -/
theorem corollary_5_7 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {k : ℕ} {U U' V V' : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S k},
      (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U' →
      (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V' → Isp U V → Isp U' V' := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U U' V V' hU hV h
  exact IntegrationTCVF.Section5.corollary_5_7 (M.context hS).base.rv hU hV h

/-- **Corollary 5.7** in `μRV^db[k]`. -/
theorem corollary_5_7_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S →
    ∀ {k : ℕ} {U U' V V' : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k},
      (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U = (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U' →
      (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V = (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V' → IspDb U V → IspDb U' V' := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U U' V V' hU hV h
  exact IntegrationTCVF.Section5.corollary_5_7_db (M.context hS).base.rv hU hV h

/-! ### The blowup congruences -/

/-- **Lemma 5.9**: `μI_sp[k]` is a semigroup congruence relation on `K₊ μRV[k]`, and
`μD_sp[k]` one on `K₊ μRV^db[k]`. -/
theorem lemma_5_9 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ k : ℕ,
      (∃ c : AddCon ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).LevelPlus k), ∀ a b, c a b ↔ IspLevel k a b) ∧
      (∃ c : AddCon ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).LevelPlus k), ∀ a b, c a b ↔ IspDbLevel k a b) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k
  exact ⟨IntegrationTCVF.Section5.lemma_5_9 (M.context hS).base.rv k, IntegrationTCVF.Section5.lemma_5_9_db (M.context hS).base.rv k⟩

/-- **Lemma 5.9**: `μI_sp[*] = ⊕_k μI_sp[k]` is a semiring congruence relation on `K₊ μRV[*]`,
and `μD_sp[*]` one on `K₊ μRV^db[*]`. -/
theorem lemma_5_9_graded (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S),
      (∃ c : RingCon (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Semiring, ∀ x y, c x y ↔
        ∀ k, IspLevel k ((muRVPlusProducts (M.context hS).base.rv.laws
          (M.context hS).base.rv.sat).semiringEquiv x k)
          ((muRVPlusProducts (M.context hS).base.rv.laws
            (M.context hS).base.rv.sat).semiringEquiv y k)) ∧
      (∃ c : RingCon (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Semiring, ∀ x y, c x y ↔
        ∀ k, IspDbLevel k ((muRVdbPlusProducts (M.context hS).base.rv.laws
          (M.context hS).base.rv.sat).semiringEquiv x k)
          ((muRVdbPlusProducts (M.context hS).base.rv.laws
            (M.context hS).base.rv.sat).semiringEquiv y k)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  exact ⟨IntegrationTCVF.Section5.lemma_5_9_graded (M.context hS).base.rv, IntegrationTCVF.Section5.lemma_5_9_graded_db (M.context hS).base.rv⟩

/-- **Lemma 5.9**. The pseudo blowup congruence is given by its homogeneous relations
in every degree. -/
theorem ispRingCon_eq_IspLevels (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (hS : M.IsPaperBase S),
      let C := M.context hS
      ∀ (x y : (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Semiring),
        ispRingCon S x y ↔ ∀ k,
          IspLevel k ((muRVPlusProducts C.base.rv.laws C.base.rv.sat).toPlusGraded x k)
            ((muRVPlusProducts C.base.rv.laws C.base.rv.sat).toPlusGraded y k) := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS C x y
  exact IntegrationTCVF.Section5.ispRingCon_eq_IspLevels C.base x y

/-- **Lemma 5.9**. The proper blowup congruence is given by its homogeneous relations
in every degree. -/
theorem ispDbRingCon_eq_IspLevels (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field; letI _instOrder := M.d.order; letI _instOrderedRing := M.d.orderedRing
    letI _instLanguage := M.d.languageStructure; letI _instResidue := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}
      (hS : M.IsPaperBase S),
      let C := M.context hS
      ∀ (x y : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Semiring),
        ispDbRingCon S x y ↔ ∀ k,
          IspDbLevel k ((muRVdbPlusProducts C.base.rv.laws C.base.rv.sat).toPlusGraded x k)
            ((muRVdbPlusProducts C.base.rv.laws C.base.rv.sat).toPlusGraded y k) := by
  letI instField := M.d.field; letI instOrder := M.d.order; letI instOrderedRing := M.d.orderedRing
  letI instLanguage := M.d.languageStructure; letI instResidue := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS C x y
  exact IntegrationTCVF.Section5.ispDbRingCon_eq_IspLevels C.base x y

/-- **Remark 5.10**: `μD_sp[k]` is contained in the congruence induced on `K₊ μRV^db[k]` by
`μI_sp[k]` through the inclusion, and this inclusion is injective on classes. -/
theorem remark_5_10 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {k : ℕ},
      (∀ {a b : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).LevelPlus k}, IspDbLevel k a b →
        IspLevel k (dbToLevel k a) (dbToLevel k b)) ∧
      Function.Injective (dbToLevel (S := S) k) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k
  exact ⟨fun h => IntegrationTCVF.Section5.remark_5_10 (M.context hS).base.rv h,
    dbToLevel_injective (M.context hS).base.rv k⟩

/-! ### Lifts of blowups -/

/-- **Lemma 5.11** in `μRV[k]`, `k > 0`: for a pseudo special covariant bijection `T` of length
`ℓ` on `L(U, f)`, the object `U_T` (the points of `T(L(U, f))` with nonzero field coordinates,
with the form induced by `ω`) is isomorphic to a blowup of `U` of length `ℓ`. -/
theorem lemma_5_11 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {d r ℓ : ℕ}
      (U : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S (d + 1))
      {T : (Fin (d + 1) → K) × (Fin U.arity → RV0 M.d.ring) →
        (Fin (d + 1) → K) × (Fin r → RV0 M.d.ring)},
      IsSpecialCovariantOfLength S .pseudo ℓ (fromSorted (MuRVObject.lift U).carrier) T →
      ∃ (σ : (Fin (d + 1) → K) × (Fin r → RV0 M.d.ring) → RV0 M.d.ring)
        (h : IsFormedPullback (L := L) (P := M.d.rvPowers.pow) S (topImage U T) σ),
        (∀ x ∈ (MuRVObject.lift U).carrier, ∀ hu : x .rv ∈ U.carrier,
          T (x .vf, x .rv) ∈ topImage U T → σ (T (x .vf, x .rv)) = U.form ⟨x .rv, hu⟩) ∧
        ∃ W : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S (d + 1), IsBlowupOfLength ℓ U W ∧ h.object.Isomorphic W := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS d r ℓ U T hT
  let C := M.context hS
  exact IntegrationTCVF.Section5.lemma_5_11 C.base.rv C.base.dim C.base.prep U hT

/-- **Lemma 5.11** in `μRV^db[k]`, `k > 0`: for a proper special covariant bijection `T` of
length `ℓ` on `L(U, f)`, `U_T` is doubly bounded and isomorphic to a blowup of `U` of length `ℓ`
in `μRV^db[k]`. The domain of a proper special covariant bijection is doubly bounded, so the
premise holds only for presentations of `U` whose coordinates are nonzero; every object of
`μRV^db[k]` is isomorphic to one (`exists_nonzero_presentation`). -/
theorem lemma_5_11_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {d r ℓ : ℕ}
      (U : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj (d + 1))
      {T : (Fin (d + 1) → K) × (Fin U.1.arity → RV0 M.d.ring) →
        (Fin (d + 1) → K) × (Fin r → RV0 M.d.ring)},
      IsSpecialCovariantOfLength S .proper ℓ (fromSorted (MuRVObject.lift U.1).carrier) T →
      ∃ (σ : (Fin (d + 1) → K) × (Fin r → RV0 M.d.ring) → RV0 M.d.ring)
        (h : IsFormedPullback (L := L) (P := M.d.rvPowers.pow) S (topImage U.1 T) σ),
        (∀ x ∈ (MuRVObject.lift U.1).carrier, ∀ hu : x .rv ∈ U.1.carrier,
          T (x .vf, x .rv) ∈ topImage U.1 T → σ (T (x .vf, x .rv)) = U.1.form ⟨x .rv, hu⟩) ∧
        h.object.IsDoublyBounded ∧
        ∃ W : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj (d + 1), IsDbBlowupOfLength ℓ U W ∧
          h.object.Isomorphic W.1 := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS d r ℓ U T hT
  let C := M.context hS
  exact IntegrationTCVF.Section5.lemma_5_11_db C.base.rv C.base.dim C.base.prep U hT

/-- **Lemma 5.11** in degree `0`, pseudo case: a special covariant bijection on `L(U, f)` with no
field coordinate is built from identities and regularizations and has length `0`, and `U_T` is
isomorphic to `U`. -/
alias lemma_5_11_zero := IntegrationTCVF.Section5.lemma_5_11_zero

/-- **Lemma 5.11** in degree `0`, proper case. -/
alias lemma_5_11_db_zero := IntegrationTCVF.Section5.lemma_5_11_db_zero

/-- Every object of `μRV^db[k]` is isomorphic to a presentation whose coordinates are nonzero and
doubly bounded (the note after Definition 4.16), the presentation used by Lemma 5.11 in
`μRV^db[k]`. -/
theorem exists_nonzero_presentation (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∀ {k : ℕ} (U : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex
        M.d.rvPowers.pow) S).Obj k),
      ∃ V : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k,
        IsDoublyBoundedRV M.d.ring V.1.carrier ∧ U.1.Isomorphic V.1 := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U
  let C := M.context hS
  obtain ⟨V, _, hV, hc, _, _, _, iso⟩ :=
    exists_diamond_recoding C.base.rv.interpret C.base.rv.laws C.base.rv.sat U.1 U.2
  exact ⟨⟨V, hV⟩, hc, iso⟩

/-- **Lemma 5.12** in `μRV[k]`: the lift of a blowup of `U` of any length is isomorphic to the
lift of `U` in `μVF[k]`. -/
theorem lemma_5_12 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {k ℓ : ℕ} {U V : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S k},
      IsBlowupOfLength ℓ U V → (MuRVObject.lift V).Isomorphic (MuRVObject.lift U) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k ℓ U V h
  let C := M.context hS
  exact (muVFLevels_lpcls_eq_iff C.base.dim).mp
    (IntegrationTCVF.Section5.lemma_5_12 C.base.rv C.base.dim C.base.prep C.base.lift h)

/-- **Lemma 5.12** in `μRV^db[k]`: the lift of a blowup of `U` of any length is related to the
lift of `U` by a morphism of `μVF^◇[k]`. The lifts are taken of the doubly bounded presentations
of `diamondLiftClass` (Section 4's recoding of the carrier); when the carriers of `U` and of the
blowup are themselves doubly bounded, the morphism is between the lifts of `U` and of the blowup.
-/
theorem lemma_5_12_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S) {k ℓ : ℕ}
      {U V : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k}, IsDbBlowupOfLength ℓ U V →
      (∃ U' V' : (muVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).Obj k,
        (muVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).lpcls U' =
          diamondLiftClass (M.context hS).base.rv (M.context hS).cov U ∧
        (muVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).lpcls V' =
          diamondLiftClass (M.context hS).base.rv (M.context hS).cov V ∧
        Nonempty (DiamondHom V'.1 U'.1)) ∧
      ∀ (hU : IsDoublyBoundedRV M.d.ring U.1.carrier) (hV : IsDoublyBoundedRV M.d.ring V.1.carrier),
        Nonempty (DiamondHom (MuRVObject.lift V.1) (MuRVObject.lift U.1)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k ℓ U V h
  let C := M.context hS
  have he := IntegrationTCVF.Section5.lemma_5_12_db C.base.rv C.cov C.base.dim C.base.prep C.base.lift h
  refine ⟨⟨_, _, rfl, rfl, (muVFDiamondLevels_lpcls_eq_iff_hom C.cov C.base.dim).mp he⟩, ?_⟩
  intro hU hV
  rw [diamondLiftClass_eq C.base.rv C.cov C.base.dim C.base.prep C.base.lift V hV,
    diamondLiftClass_eq C.base.rv C.cov C.base.dim C.base.prep C.base.lift U hU] at he
  exact (muVFDiamondLevels_lpcls_eq_iff_hom C.cov C.base.dim).mp he

/-! ### Standard contractions -/

/-- **Lemma 5.14**: a proper invariant pair admits a proper standard contraction of its form graph
with the given head start, in every order. -/
theorem lemma_5_14 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {n m k : ℕ} (A : ContractionPair S n m k),
      IsProperInvariantPair (L := L) (P := M.d.rvPowers.pow) A.carrier A.form →
      ∀ order : Equiv.Perm (Fin n), Nonempty (StandardContraction .proper A.graphFamily order) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS n m k A hp order
  let C := M.context hS
  exact IntegrationTCVF.Section5.ContractionPair.lemma_5_14 A C.cov C.base.prep (M.baseVFPoints hS.1) hp order

/-! ### The kernel of the lift -/

/-- **Proposition 5.25**: `[𝕃 U] = [𝕃 V]` in `K₊ μVF[k]` if and only if `(U, V) ∈ μI_sp[k]`. -/
theorem prop_5_25 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {k : ℕ} (U V : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S k),
      (muVFLevels M.d.ring L M.d.rvPowers.pow S).lpcls (MuRVObject.lift U) =
        (muVFLevels M.d.ring L M.d.rvPowers.pow S).lpcls (MuRVObject.lift V) ↔ Isp U V := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U V
  let C := M.context hS
  exact IntegrationTCVF.Section5.prop_5_25 C.base C.fibers C.cov U V

/-- **Proposition 5.25**, proper version: `[𝕃 U] = [𝕃 V]` in `K₊ μVF^◇[k]` if and only if
`(U, V) ∈ μD_sp[k]`. The lift is that of `diamondLiftClass`, which does not depend on the inputs
(`diamondLiftClass` takes the class of the lift of a doubly bounded presentation of `U`, chosen
independently of them). -/
theorem prop_5_25_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S) {k : ℕ}
      (U V : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
      diamondLiftClass (M.context hS).base.rv (M.context hS).cov U =
        diamondLiftClass (M.context hS).base.rv (M.context hS).cov V ↔ IspDb U V := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U V
  let C := M.context hS
  exact IntegrationTCVF.Section5.prop_5_25_db C.base C.fibers C.cov U V

/-! ### The integration isomorphisms with `RV`-valued forms -/

/-- **Theorem 5.28** in degree `k`: `K₊ μVF[k] ≅ K₊ μRV[k]/μI_sp[k]`, characterized on lifts. -/
theorem theorem_5_28 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ k : ℕ,
      ∃ c : AddCon ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).LevelPlus k), (∀ a b, c a b ↔ IspLevel k a b) ∧
      ∃ e : (muVFLevels M.d.ring L M.d.rvPowers.pow S).LevelPlus k ≃+ c.Quotient,
        ∀ (a : (muVFLevels M.d.ring L M.d.rvPowers.pow S).LevelPlus k) (U : (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
          e a = c.mk' ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U) ↔
            a = (muVFLevels M.d.ring L M.d.rvPowers.pow S).lpcls (MuRVObject.lift U) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k
  let C := M.context hS
  exact ⟨_, (IntegrationTCVF.Section5.lemma_5_9 C.base.rv k).choose_spec, IntegrationTCVF.Section5.theorem_5_28 C.base C.fibers C.cov k⟩

/-- **Theorem 5.28**, proper version in degree `k`: `K₊ μVF^◇[k] ≅ K₊ μRV^db[k]/μD_sp[k]`,
characterized on lifts. -/
theorem theorem_5_28_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S) (k : ℕ),
      ∃ c : AddCon ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).LevelPlus k), (∀ a b, c a b ↔ IspDbLevel k a b) ∧
      ∃ e : (muVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).LevelPlus k ≃+ c.Quotient,
        ∀ (a : (muVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).LevelPlus k)
          (U : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
          e a = c.mk' ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U) ↔
            a = diamondLiftClass (M.context hS).base.rv (M.context hS).cov U := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k
  let C := M.context hS
  exact ⟨_, (IntegrationTCVF.Section5.lemma_5_9_db C.base.rv k).choose_spec, IntegrationTCVF.Section5.theorem_5_28_db C.base C.fibers C.cov k⟩

/-- **Theorem 5.28** on the graded semirings: `K₊ μVF[*] ≅ K₊ μRV[*]/μI_sp[*]`, taking the class
of the lift of `U` to the class of `U`; it is graded, matching the components of degree `k`. -/
theorem theorem_5_28_graded (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S →
      ∃ e : (muVF S).Semiring ≃+* (ispRingCon S).Quotient,
        (∀ {k} (U : (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
          e ((muVF S).cls (MuRVObject.lift U)) = (ispRingCon S).mk' ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls U)) ∧
        ∀ k : ℕ, e '' ((muVF S).homogeneous k : Set _) =
          (ispRingCon S).mk' '' ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).homogeneous k : Set _) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  exact ⟨_, (IntegrationTCVF.Section5.theorem_5_28_graded C.base C.fibers C.cov).choose_spec,
    IntegrationTCVF.Section5.theorem_5_28_graded_homogeneous C.base C.fibers C.cov⟩

/-- **Theorem 5.28** on the graded proper semirings: `K₊ μVF^◇[*] ≅ K₊ μRV^db[*]/μD_sp[*]`, taking
the class of the lift of `U` to the class of `U`; it is graded. -/
theorem theorem_5_28_db_graded (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S),
      ∃ e : (muVFDiamond S).Semiring ≃+* (ispDbRingCon S).Quotient,
        (∀ {k} (U : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
          e ((muVFDiamond S).levelPlusToSemiring k
              (diamondLiftClass (M.context hS).base.rv (M.context hS).cov U)) =
            (ispDbRingCon S).mk' ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls U)) ∧
        ∀ k : ℕ, e '' ((muVFDiamond S).homogeneous k : Set _) =
          (ispDbRingCon S).mk' '' ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).homogeneous k : Set _) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  exact ⟨_, (IntegrationTCVF.Section5.theorem_5_28_db_graded C.base C.fibers C.cov).choose_spec,
    IntegrationTCVF.Section5.theorem_5_28_db_graded_homogeneous C.base C.fibers C.cov⟩

/-! ### Remark 5.27 for `RV`-valued forms -/

/-- **Remark 5.27**: the kernel of the lift in degree `k` is generated by the degree-one pair
`([1], [RV°°])`, and the ideal of the Grothendieck ring generated by the differences of related
classes is generated by `[1] − [RV°°]`. -/
theorem remark_5_27 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ {k : ℕ} (U V : (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
      ((muVFLevels M.d.ring L M.d.rvPowers.pow S).lpcls (MuRVObject.lift U) =
        (muVFLevels M.d.ring L M.d.rvPowers.pow S).lpcls (MuRVObject.lift V) ↔
        ringConGen (fun x y => x = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls (oneObjRV (S := S)) ∧
          y = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls (rvooObjRV (S := S))) ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls U) ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls V)) ∧
      Ideal.span {z | ∃ a b, ispRingCon S a b ∧ z = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).toRing a - (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).toRing b} =
        Ideal.span {(muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).rcls (oneObjRV (S := S)) -
          (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).rcls (rvooObjRV (S := S))} := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k U V
  let C := M.context hS
  exact IntegrationTCVF.Section5.remark_5_27 C.base C.fibers C.cov U V

/-- **Remark 5.27**, proper version: on each degree the kernel of the proper lift is generated by
the elementary pairs (`elementaryDbAddCon`), and on the whole semiring by the elementary pairs of
all degrees; the ideal of the Grothendieck ring generated by the differences of related classes
is `J_var`. -/
theorem remark_5_27_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S),
      (∀ {k : ℕ} (U V : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
        diamondLiftClass (M.context hS).base.rv (M.context hS).cov U =
          diamondLiftClass (M.context hS).base.rv (M.context hS).cov V ↔
        elementaryDbAddCon S k ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U) ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls V)) ∧
      ispDbRingCon S = ringConGen (elementaryDbPair (S := S) id) ∧
      Ideal.span {z | ∃ a b, ispDbRingCon S a b ∧
        z = (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).toRing a - (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).toRing b} = Jvar S := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  exact ⟨fun U V => IntegrationTCVF.Section5.remark_5_27_db C.base C.fibers C.cov U V,
    ispDbRingCon_eq_generated C.base, remark_5_27_db_ideal C.base⟩

/-- **Remark 5.27** on the whole semirings: the kernel of the graded lift with `RV`-valued forms is
the congruence generated by `([1], [RV°°])`, and that of the proper graded lift is generated by
the elementary pairs. -/
theorem remark_5_27_graded (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S),
      RingCon.ker (muGradedLift (M.context hS).base) = ringConGen (fun x y =>
        x = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls (oneObjRV (S := S)) ∧ y = (muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls (rvooObjRV (S := S))) ∧
      RingCon.ker (muDbGradedLift (M.context hS).base (M.context hS).cov) =
        ringConGen (elementaryDbPair (S := S) id) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  exact ⟨IntegrationTCVF.Section5.remark_5_27_graded C.base C.fibers C.cov,
    remark_5_27_db_graded C.base C.fibers C.cov⟩

/-! ### `Γ`-valued forms -/

/-- **Remark 5.26**: with `Γ`-valued forms, `[𝕃 U] = [𝕃 V]` in `K₊ μΓVF[*]` if and only if
`[U]`, `[V]` are related by the join of `μI_sp[*]` and the kernel of forgetting the form to its
signed value; that join is the pullback of the generated congruence, and the forgetful map is
surjective. -/
theorem remark_5_26 (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S →
      (∀ {k : ℕ} (U V : MuRVObject (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S k),
        (muGammaVF S).cls (MuGammaRVObject.lift U.toGamma) =
          (muGammaVF S).cls (MuGammaRVObject.lift V.toGamma) ↔
        (ispRingCon S ⊔ RingCon.ker (muRVToGammaSemiring S)) ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls U)
          ((muRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls V)) ∧
      (gammaIspRingCon S).comap (muRVToGammaSemiring S) =
        ispRingCon S ⊔ RingCon.ker (muRVToGammaSemiring S) ∧
      Function.Surjective (muRVToGammaSemiring S) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  have Γ := M.gammaLiftInputs hS
  exact ⟨fun U V => IntegrationTCVF.Section5.remark_5_26 C.base C.fibers C.cov Γ U V,
    remark_5_26_comap Γ, remark_5_26_surjective Γ⟩

/-- **Remark 5.26**, proper version: with `Γ`-valued forms, the proper lifts of `U`, `V` have the
same class if and only if `[U]`, `[V]` are related by the join of `μD_sp[*]` and the kernel of
forgetting the form; that join is the pullback of the generated congruence, and the forgetful
map is surjective. -/
theorem remark_5_26_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S),
      (∀ {k : ℕ} (U V : (muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
        gammaDiamondLiftLevel (M.context hS).base (M.context hS).cov (M.gammaLiftInputs hS) k
            ((muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls (dbToGammaObj U)) =
          gammaDiamondLiftLevel (M.context hS).base (M.context hS).cov (M.gammaLiftInputs hS) k
            ((muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls (dbToGammaObj V)) ↔
        (ispDbRingCon S ⊔ RingCon.ker (muRVdbToGammaSemiring S)) ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls U)
          ((muRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls V)) ∧
      (gammaIspDbRingCon S).comap (muRVdbToGammaSemiring S) =
        ispDbRingCon S ⊔ RingCon.ker (muRVdbToGammaSemiring S) ∧
      Function.Surjective (muRVdbToGammaSemiring S) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  have Γ := M.gammaLiftInputs hS
  exact ⟨fun U V => IntegrationTCVF.Section5.remark_5_26_db C.base C.fibers C.cov Γ U V,
    remark_5_26_db_comap Γ, remark_5_26_db_surjective Γ⟩

/-- **Remark 5.27** for `Γ`-valued forms: the kernel of the graded lift is the congruence
generated by the images of `[1]`, `[RV°°]`, and that of the proper graded lift is generated by the
images of the elementary pairs. -/
theorem remark_5_27_gamma (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S),
      RingCon.ker (gammaGradedLift (M.context hS).base (M.gammaLiftInputs hS)) =
        ringConGen (fun x y => x = (muGammaRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls (oneObjRV (S := S)).toGamma ∧
          y = (muGammaRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls (rvooObjRV (S := S)).toGamma) ∧
      RingCon.ker (gammaDiamondGradedLift (M.context hS).base (M.context hS).cov
          (M.gammaLiftInputs hS)) =
        ringConGen (elementaryDbPair (S := S) (muRVdbToGammaSemiring S)) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  have Γ := M.gammaLiftInputs hS
  exact ⟨remark_5_27_gamma_graded C.base C.fibers C.cov Γ,
    remark_5_27_gamma_db_graded C.base C.fibers C.cov Γ⟩

/-- **Theorem 5.28** for `Γ`-valued forms in degree `k`: `K₊ μΓVF[k]` is the quotient of
`K₊ μΓRV[k]` by the congruence induced by the graded one, characterized on lifts. -/
theorem theorem_5_28_gamma_level (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S → ∀ k : ℕ,
      let c := levelOfRingCon (muGammaRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S) (gammaIspRingCon S) k
      ∃ e : (muGammaVFLevels M.d.ring L M.d.rvPowers.pow S).LevelPlus k ≃+ c.Quotient,
        ∀ (a : (muGammaVFLevels M.d.ring L M.d.rvPowers.pow S).LevelPlus k) (U : (muGammaRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
          e a = c.mk' ((muGammaRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U) ↔ a = (muGammaVFLevels M.d.ring L M.d.rvPowers.pow S).lpcls (MuGammaRVObject.lift U) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k
  let C := M.context hS
  exact IntegrationTCVF.Section5.theorem_5_28_gamma_level C.base C.fibers C.cov
    (M.gammaLiftInputs hS) k

/-- **Theorem 5.28** for proper `Γ`-valued forms in degree `k`, characterized on lifts. -/
theorem theorem_5_28_gamma_db_level (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S) (k : ℕ),
      let c := levelOfRingCon (muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S) (gammaIspDbRingCon S) k
      ∃ e : (muGammaVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).LevelPlus k ≃+ c.Quotient,
        ∀ (a : (muGammaVFDiamondLevels M.d.ring L M.d.rvPowers.pow S).LevelPlus k) (U : (muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
          e a = c.mk' ((muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U) ↔
            a = gammaDiamondLiftLevel (M.context hS).base (M.context hS).cov
              (M.gammaLiftInputs hS) k ((muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS k
  let C := M.context hS
  exact IntegrationTCVF.Section5.theorem_5_28_gamma_db_level C.base C.fibers C.cov
    (M.gammaLiftInputs hS) k

/-- **Theorem 5.28** on the graded semirings with `Γ`-valued forms, characterized on lifts and
graded. -/
theorem theorem_5_28_gamma (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)}, M.IsPaperBase S →
      ∃ e : (muGammaVF S).Semiring ≃+* (gammaIspRingCon S).Quotient,
        (∀ {k} (U : (muGammaRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k),
          e ((muGammaVF S).cls (MuGammaRVObject.lift U)) =
            (gammaIspRingCon S).mk' ((muGammaRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls U)) ∧
        ∀ k : ℕ, e '' ((muGammaVF S).homogeneous k : Set _) =
          (gammaIspRingCon S).mk' '' ((muGammaRV (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).homogeneous k : Set _) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  have Γ := M.gammaLiftInputs hS
  exact ⟨_, (IntegrationTCVF.Section5.theorem_5_28_gamma C.base C.fibers C.cov Γ).choose_spec,
    IntegrationTCVF.Section5.theorem_5_28_gamma_homogeneous C.base C.fibers C.cov Γ⟩

/-- **Theorem 5.28** on the graded proper semirings with `Γ`-valued forms, characterized on lifts
and graded. -/
theorem theorem_5_28_gamma_db (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)} (hS : M.IsPaperBase S),
      ∃ e : (muGammaVFDiamond S).Semiring ≃+* (gammaIspDbRingCon S).Quotient,
        (∀ {k} (U : (muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).Obj k), e ((muGammaVFDiamond S).levelPlusToSemiring k
          (gammaDiamondLiftLevel (M.context hS).base (M.context hS).cov (M.gammaLiftInputs hS) k
            ((muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).lpcls U))) = (gammaIspDbRingCon S).mk' ((muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).cls U)) ∧
        ∀ k : ℕ, e '' ((muGammaVFDiamond S).homogeneous k : Set _) =
          (gammaIspDbRingCon S).mk' '' ((muGammaRVdb (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) S).homogeneous k : Set _) := by
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  let C := M.context hS
  have Γ := M.gammaLiftInputs hS
  exact ⟨_, (IntegrationTCVF.Section5.theorem_5_28_gamma_db C.base C.fibers C.cov Γ).choose_spec,
    IntegrationTCVF.Section5.theorem_5_28_gamma_db_homogeneous C.base C.fibers C.cov Γ⟩

end IntegrationTCVF.Section5.Paper
