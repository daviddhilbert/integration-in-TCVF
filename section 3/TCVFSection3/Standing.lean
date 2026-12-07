module

public import TCVFSection2.Standing
public import TCVFSection3.ConvolutionRing
public import TCVFSection3.ResidueReflections
public import Section2.PowerBounded
public import Section2.NativeCoordinateGraphs
public import Section2.WeaklyOMinimalTheory
public import Section3.TorsorRegularity
public import Section3.PiecewiseOrderCalculus
public import Section4.SemilinearBoxDecomposition
public import Section5.CanonicalValueModuleOrder
public import Section5.HeadlineTheorem

/-!
# The standing setting of Section 3

The paper works in a sufficiently saturated model of `TCVF` over a small base `S`. In Lean the
model is a canonical model `d` of the first paper with the standing hypotheses of Section 2,
`Section2Standing d`, and the base is a substructure `S` satisfying `IsStandingBase S`
(`VF`-generated with nontrivial value group). This file adds

* `IsSmallBase std S`: `S` has at most `μ` elements, where `μ` is the saturation cardinal of
  `std`;
* `PaperLiterature d`: the results from the literature that Section 3 uses beyond the standing
  hypotheses of Section 2. They are results on o-minimal structures, on weakly o-minimal
  structures and on ordered vector spaces, together with the remaining hypotheses of the first
  paper's main theorem. Every field is a hypothesis of the first paper or a result from the
  literature; no field is a result of this paper.

The fields on the residue field are stated for every model `N` of `T` whose ordered-field
operations are named by `F`; the residue field of `d` is such a model by
`Section2Standing.residueModel`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open FirstOrder FirstOrder.Language Set Cardinal
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
/-- **The base is small.** The paper fixes a small substructure `S`: it has at most `μ`
elements, where `μ` is the cardinal over which the model is saturated. -/
@[expose] def IsSmallBase [T.IsUniversal] {d : CanonicalQEModel T Tv F powerGraph K}
    (std : Section2Standing d) :
    letI := d.field; letI := d.order; letI := d.orderedRing
    letI := d.languageStructure; letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    SortedSubstructure (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow) → Prop :=
  letI := d.field; letI := d.order; letI := d.orderedRing
  letI := d.languageStructure; letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  fun S => #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ std.μ

set_option linter.style.haveILetI false in
/-- **The literature used in Section 3** for a canonical model `d`, beyond the standing
hypotheses of Section 2:

* the literature premises of Section 2 (`lit2 : Section2Literature d`), among them Corollary 4.4
  and Theorem 4.7 of Macpherson, Marker and Steinhorn (`PaperLiterature.mms44`,
  `PaperLiterature.mms47`);
* Theorem 4.12 of Macpherson, Marker and Steinhorn (`mms412`);
* o-minimal generic smoothness and constant rank fibres, and the one-variable calculus of
  definable functions, in models of `T` (`omCalculus`, `pureCalculus`);
* the remaining hypotheses of the first paper's main theorem: the induced residue structure,
  nowhere density, `RV`-cell decomposition and smooth partitions (`geometry`), the Euler
  characteristics of the value group and of the residue field (`euler`) and monotonicity of
  positive powers (`hmono`);
* semilinearity of the sets definable over a parameter submodule of the value group
  (`semilinear`);
* cell decomposition over parameters in models of `T` (`residueCells`);
* power-boundedness of `T` (`powerBounded`). -/
structure PaperLiterature [T.IsUniversal] (d : CanonicalQEModel T Tv F powerGraph K) : Prop where
  /-- The literature premises of Section 2 (`Section2Literature`), among them
  Macpherson–Marker–Steinhorn, Corollary 4.4 and Theorem 4.7 (`PaperLiterature.mms44`,
  `PaperLiterature.mms47`). -/
  lit2 : IntegrationTCVF.Section2.Section2Literature d
  /-- Macpherson–Marker–Steinhorn, Theorem 4.12: dimension is the rank of the projections. -/
  mms412 : MMSRankDimension.{u}
  /-- O-minimal generic smoothness and constant rank fibres in models of `T` (van den Dries,
  *Tame topology and o-minimal structures*, Chapter 7). -/
  omCalculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
    letI := Preorder.topology N
    haveI : OrderTopology N := ⟨rfl⟩
    N ⊨ T → InterpretsOrderedFieldTerms (A := N) F →
      HasOMinimalGenericSmoothness L N ∧ HasConstantRankFibers L N
  /-- The one-variable calculus of definable functions in models of `T`: differentiability off a
  finite set and the mean value theorem (van den Dries, *Tame topology and o-minimal
  structures*, Chapters 3 and 7). -/
  pureCalculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
    N ⊨ T → InterpretsOrderedFieldTerms (A := N) F → HasPureUnaryCalculus (K := N) L
  /-- The induced residue structure (van den Dries 1997, Theorem A), nowhere density of
  residue sets with empty interior, `RV`-cell decomposition and smooth partitions of definable
  unary functions: the geometric hypotheses of the first paper's main theorem. -/
  geometry : ∀ {A : Type u} (c : CanonicalQEModel T Tv F powerGraph A),
    c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c
  /-- The Euler characteristics of the first paper's main theorem: semilinearity over the
  value submodule of the base (van den Dries, Theorem B), closed-interval Euler data on the value
  group with weight `-1` on the positive ray, and the o-minimal Euler characteristic of the
  residue field over the residues of the base with weight `-1` on the positive residue ray
  (van den Dries, *Tame topology and o-minimal structures*, Chapter 4). -/
  euler : ∀ {A : Type u} (c : CanonicalQEModel T Tv F powerGraph A), c.satisfiesTCVF →
    letI := c.field
    ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base
  /-- Positive powers are strictly increasing (van den Dries). -/
  hmono : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
    InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
    ∀ (g : NamedFieldPowers A powerGraph) (e : E), 0 < e → StrictMono (g.pow e)
  /-- Semilinearity over parameters: a set of tuples of the value group of `d` that is definable,
  in the language of ordered `E`-vector spaces, over a submodule `G` is a finite Boolean
  combination of affine inequalities with coefficients in `E` and constants in `G` (van den
  Dries, Theorem B, with quantifier elimination for ordered vector spaces over an ordered
  field). -/
  semilinear :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := unsignedValueModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul d.rvPowers.units
    ∀ (G : Submodule E (Additive d.ring.ValueGroupˣ)) {k : ℕ}
      (D : Set (Fin k → Additive d.ring.ValueGroupˣ)),
      (G : Set (Additive d.ring.ValueGroupˣ)).Definable (orderedValueLanguage E) D →
        Polyhedral.SemilinearOver G D
  /-- Cell decomposition over parameters in models of `T`: every set definable over `B` is a
  finite disjoint union of cells definable over `B` (van den Dries, *Tame topology and o-minimal
  structures*, Chapter 3, (2.11)). -/
  residueCells : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
    letI := Preorder.topology N
    haveI : OrderTopology N := ⟨rfl⟩
    N ⊨ T → InterpretsOrderedFieldTerms (A := N) F → ∀ B : Set N, HasCellDecomposition L B
  /-- `T` is power-bounded: in every model of `T`, every definable function is eventually bounded
  by a definable power function (Miller's dichotomy setting). -/
  powerBounded : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
    N ⊨ T → InterpretsOrderedFieldTerms (A := N) F → IsPowerBounded (K := N) L
  /-- The geometric Euler characteristic `χ_g` of `|Γ|`: the o-minimal Euler characteristic of the
  sets definable with parameters in the ordered `E`-vector space `|Γ|`, additive, invariant under
  definable bijections, with finitely many values on the fibres of a definable family, level sets
  definable over the parameters of the family and the projection formula; its value on a half-line
  is `-1` (van den Dries, *Tame topology and o-minimal structures*, Chapter 4, §2). -/
  eulerGeometric :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := positiveRVModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul
    letI := unsignedValueModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul d.rvPowers.units
    ∃ χ : EulerCharacteristic (Additive d.ring.ValueGroupˣ) (orderedValueLanguage E),
      χ.rayValue = -1
  /-- The bounded Euler characteristic `χ_b` of `|Γ|`, with value `0` on a half-line
  (Kageyama–Fujita, *Grothendieck rings of o-minimal expansions of ordered abelian groups*,
  arXiv math/0505341: Definition 24, with Lemmas 17–18 and 21–22, Proposition 19, Corollary 20
  and Proposition 23; see also Hrushovski–Kazhdan, *Integration in valued fields*, §9). Their
  Lemmas 21–22, Proposition 23 and Definition 24 assume the Bounded Condition (a set in definable
  bijection with a bounded set is bounded), which their Example 12 checks for divisible ordered
  abelian groups. For `|Γ|`, an ordered vector space over the field of exponents, the same argument
  applies: by their Proposition 11 it suffices that no definable injection maps a half-line into a
  bounded set, and on a final segment such a map is `x ↦ λx + μ` with `λ ≠ 0`. Additivity,
  invariance under definable bijections and the values on points and half-lines are stated there.
  The finiteness of the values on the fibres of a definable family, the definability of their level
  sets and the projection formula are not stated verbatim: they follow from Proposition 19 (on each
  cell of a decomposition of the base the fibres have a constant value, and the part over the cell
  has the product value) with Lemma 18 and Corollary 20, by summing over the finitely many cells. -/
  eulerBounded :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := positiveRVModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul
    letI := unsignedValueModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul d.rvPowers.units
    ∃ χ : EulerCharacteristic (Additive d.ring.ValueGroupˣ) (orderedValueLanguage E),
      χ.rayValue = 0

namespace PaperLiterature

variable [T.IsUniversal] {d : CanonicalQEModel T Tv F powerGraph K}

/-- Macpherson–Marker–Steinhorn, Corollary 4.4: a finite union of definable sets has the largest
of their dimensions (the field of `Section2Literature`). -/
theorem mms44 (lit : PaperLiterature d) : MMSFiniteUnionDimension.{u} := lit.lit2.mms44

/-- Macpherson–Marker–Steinhorn, Theorem 4.7: definable bijections preserve dimension (the field
of `Section2Literature`). -/
theorem mms47 (lit : PaperLiterature d) : MMSBijectionDimension.{u} := lit.lit2.mms47

end PaperLiterature

end IntegrationTCVF.Section3
