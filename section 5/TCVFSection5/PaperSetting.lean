module

public import TCVFSection4.PaperSetting
public import Section5.HeadlineTheorem
public import Section3.TorsorRegularity
public import Section2.SaturatedElementaryExtension
public import TCVFSection3.Standing

/-!
# The setting of Section 5

The paper states the results of Section 5 in a saturated model of `T_convex` over a small base
`S` that is `VF`-generated and has nontrivial value group. `TCVFModel` bundles a canonical model of
the first paper with the hypotheses under which the first paper proves its main theorem and
under which Sections 2–4 prove the results used here (Section 4's `PaperModel`, which includes the
saturation of the model), and the literature used in Sections 2 and 3 (Section 3's
`PaperLiterature`). Every field is a hypothesis of the first paper or a result from the literature
that the paper cites; no field is a result of this paper. The literature results used below are
accessed through `TCVFModel.geometry`, `euler`, `hmono`, `mms44`, `mms47`, `mms412`, `omCalculus`
and `pureCalculus`.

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

/-- **The setting of Section 5.** A canonical model of the first paper with the hypotheses of
Section 4's `PaperModel` (quantifier elimination for `T` and `T_convex`, o-minimality, the first
paper's construction of canonical models, Tyne's valuation property, van den Dries'
Proposition 7.6, the literature on the value group, generic smoothness of definable maps of `VF`,
the first paper's Hypothesis 5.11, and the saturation of the model) and the literature used in
Sections 2 and 3 (`literature`, Section 3's `PaperLiterature`: Macpherson–Marker–Steinhorn, o-minimal
generic smoothness, constant-rank fibers and calculus in models of `T`, the first paper's
geometric and Euler hypotheses, monotonicity of positive powers, and the Euler characteristics
of `|Γ|`). -/
structure TCVFModel (T : L.Theory) [T.IsUniversal] (Tv : (convexLanguage L).Theory)
    (F : OrderedFieldTerms L) (powerGraph : E → L.Formula (Fin 2)) (K : Type u)
    extends PaperModel T Tv F powerGraph K where
  /-- The literature used in Sections 2 and 3 (Section 3's `PaperLiterature`). -/
  literature : IntegrationTCVF.Section3.PaperLiterature d

namespace TCVFModel

set_option linter.overlappingInstances false

variable {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)} {T : L.Theory}
  [T.IsUniversal] {Tv : (convexLanguage L).Theory}

omit [IsStrictOrderedRing E] in
/-- The induced residue structure, cell decomposition and smooth partitions (first paper). -/
theorem geometry (M : TCVFModel T Tv F powerGraph K) :
    ∀ {A : Type u} (c : CanonicalQEModel T Tv F powerGraph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c :=
  M.literature.geometry

omit [IsStrictOrderedRing E] in
/-- The Euler characteristics of the value group (first paper). -/
theorem euler (M : TCVFModel T Tv F powerGraph K) :
    ∀ {A : Type u} (c : CanonicalQEModel T Tv F powerGraph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base :=
  M.literature.euler

omit [IsStrictOrderedRing E] in
/-- Positive powers are strictly increasing (van den Dries). -/
theorem hmono (M : TCVFModel T Tv F powerGraph K) :
    ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
      ∀ (g : NamedFieldPowers A powerGraph) (e : E), 0 < e → StrictMono (g.pow e) :=
  M.literature.hmono

omit [IsStrictOrderedRing E] in
/-- Macpherson–Marker–Steinhorn, Corollary 4.4. -/
theorem mms44 (M : TCVFModel T Tv F powerGraph K) : MMSFiniteUnionDimension.{u} :=
  M.literature.lit2.mms44

omit [IsStrictOrderedRing E] in
/-- Macpherson–Marker–Steinhorn, Theorem 4.7. -/
theorem mms47 (M : TCVFModel T Tv F powerGraph K) : MMSBijectionDimension.{u} :=
  M.literature.lit2.mms47

omit [IsStrictOrderedRing E] in
/-- Macpherson–Marker–Steinhorn, Theorem 4.12. -/
theorem mms412 (M : TCVFModel T Tv F powerGraph K) : MMSRankDimension.{u} :=
  M.literature.mms412

omit [IsStrictOrderedRing E] in
/-- O-minimal generic smoothness and constant rank fibers in models of `T`. -/
theorem omCalculus (M : TCVFModel T Tv F powerGraph K) :
    ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      haveI : OrderTopology N := ⟨rfl⟩
      N ⊨ T → InterpretsOrderedFieldTerms (A := N) F →
        HasOMinimalGenericSmoothness L N ∧ HasConstantRankFibers L N :=
  M.literature.omCalculus

omit [IsStrictOrderedRing E] in
/-- The one-variable calculus of definable functions in models of `T`. -/
theorem pureCalculus (M : TCVFModel T Tv F powerGraph K) :
    ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      N ⊨ T → InterpretsOrderedFieldTerms (A := N) F → HasPureUnaryCalculus (K := N) L :=
  M.literature.pureCalculus

/-- A base of the paper: it satisfies the standing assumption (`VF`-generated with nontrivial
value group) and has at most `μ` elements (Section 3's `IsSmallBase`). -/
@[expose] def IsPaperBase (M : TCVFModel T Tv F powerGraph K) :
    letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
    letI := M.d.languageStructure; letI := M.d.residueStructure
    letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow) → Prop :=
  letI := M.d.field; letI := M.d.order; letI := M.d.orderedRing
  letI := M.d.languageStructure; letI := M.d.residueStructure
  letI : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  fun S => IntegrationTCVF.Section4.IsStandingBase S ∧ IsSmallBase M.toSection2Standing S

end TCVFModel

end IntegrationTCVF.Section5
