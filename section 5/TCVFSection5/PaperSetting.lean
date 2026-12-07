module

public import TCVFSection4.PaperSetting
public import Section5.HeadlineTheorem
public import Section3.TorsorRegularity
public import Section2.SaturatedElementaryExtension

/-!
# The setting of Section 5

The paper states the results of Section 5 in a saturated model of `T_convex` over a small base
`S` that is `VF`-generated and has nontrivial value group. `TCVFModel` bundles a canonical model of
the first paper with the hypotheses under which the first paper proves its main theorem and
under which Sections 2–4 prove the results used here (Section 4's `PaperModel`), the remaining
hypotheses of the first paper's main theorem (`generalized_euler_main_canonical`), two results of
o-minimality; Section 4's `PaperModel` includes the saturation of the model. Every field is a
hypothesis of the first paper or a result from the literature that the paper cites; no field is a
result of this paper.

A base `S` is admissible (`TCVFModel.IsPaperBase`) when it satisfies the standing assumption
(`IsStandingBase`) and has at most `μ` elements.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4
  FirstOrder FirstOrder.Language Set Cardinal

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u}

/-- **The setting of Section 5.** A canonical model of the first paper with

* the hypotheses of Section 4's `PaperModel` (quantifier elimination for `T` and `T_convex`,
  o-minimality, the first paper's construction of canonical models, Tyne's valuation property,
  van den Dries' Proposition 7.6, the literature on the value group, the first paper's facts used
  in Section 2, generic smoothness of definable maps of `VF`, and the first paper's
  Hypothesis 5.11);
* the remaining hypotheses of the first paper's main theorem: the induced residue structure, cell
  decomposition and smooth partitions (`geometry`), the Euler characteristics of the value group
  (`euler`), monotonicity of positive powers (`hmono`), and Corollary 4.4, Theorem 4.7 and
  Theorem 4.12 of Macpherson, Marker and Steinhorn;
* o-minimal generic smoothness and constant rank fibers, and the one-variable calculus of definable
  functions, in models of `T`.

Section 4's `PaperModel` contains the saturation of the model: a cardinal `μ` bounding `ℵ₀` and the
language, below the cardinality of the model, with saturation over every set of at most `μ`
names. -/
structure TCVFModel (T : L.Theory) [T.IsUniversal] (Tv : (convexLanguage L).Theory)
    (F : OrderedFieldTerms L) (powerGraph : E → L.Formula (Fin 2)) (K : Type u)
    extends PaperModel T Tv F powerGraph K where
  /-- The induced residue structure, nowhere density, `RV`-cell decomposition and smooth
  partitions (first paper). -/
  geometry : ∀ {A : Type u} (c : CanonicalQEModel T Tv F powerGraph A),
    c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c
  /-- The Euler characteristics of the value group (first paper). -/
  euler : ∀ {A : Type u} (c : CanonicalQEModel T Tv F powerGraph A), c.satisfiesTCVF →
    letI := c.field
    ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base
  /-- Positive powers are strictly increasing (van den Dries). -/
  hmono : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
    InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
    ∀ (g : NamedFieldPowers A powerGraph) (e : E), 0 < e → StrictMono (g.pow e)
  /-- Macpherson–Marker–Steinhorn, Corollary 4.4. -/
  mms44 : MMSFiniteUnionDimension.{u}
  /-- Macpherson–Marker–Steinhorn, Theorem 4.7. -/
  mms47 : MMSBijectionDimension.{u}
  /-- Macpherson–Marker–Steinhorn, Theorem 4.12. -/
  mms412 : MMSRankDimension.{u}
  /-- O-minimal generic smoothness and constant rank fibers in models of `T`. -/
  omCalculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
    letI := Preorder.topology N
    haveI : OrderTopology N := ⟨rfl⟩
    N ⊨ T → InterpretsOrderedFieldTerms (A := N) F →
      HasOMinimalGenericSmoothness L N ∧ HasConstantRankFibers L N
  /-- The one-variable calculus of definable functions in models of `T`. -/
  pureCalculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
    N ⊨ T → InterpretsOrderedFieldTerms (A := N) F → HasPureUnaryCalculus (K := N) L

namespace TCVFModel

variable {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)} {T : L.Theory}
  [T.IsUniversal] {Tv : (convexLanguage L).Theory}

/-- A base of the paper: it satisfies the standing assumption (`VF`-generated with nontrivial
value group) and has at most `μ` elements. -/
@[expose] def IsPaperBase (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) → Prop :=
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  fun S => IntegrationTCVF.Section4.IsStandingBase S ∧ #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ M.μ

end TCVFModel

end IntegrationTCVF.Section5
