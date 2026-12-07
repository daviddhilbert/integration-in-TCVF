module

public import TCVFSection3.Standing
public import TCVFSection3.ResidueBoxes
public import TCVFSection3.RemainderTensors
public import TCVFSection3.ConvolutionRing
public import Section2.ValueFormulaPullback
public import Section4.FixedBaseFiberPartition
public import Section4.ValueParameterFiberPartition
public import Section5.CanonicalTensorPresentation
import all Section5.CanonicalTensorPresentation
import all Section2.RVSplitCoordinates
import all Section2.RVCoordinatePrimitives
import all Section4.SignedRectangleFactors
import all Section4.SignedShears

/-!
# The value-group data of a standing base

The statements of §3.2 (Notation 3.20 to Proposition 3.31) take as hypotheses the exponent action
on `|Γ|`, a linear value section, the parameter sets `G`, `A`, `B` of the base, the definability of
the coordinate primitives, the residue–value separation of definable `RV`-sets, the ordered
`E`-vector space structure of `|Γ|`, the o-minimal Euler characteristic of the residue field and
the two Euler characteristics of `|Γ|`.
In the paper these are facts about the saturated model and the small base `S`. This file derives
each of them for a canonical model `d` under the standing hypotheses of Section 2
(`std : Section2Standing d`), the literature of Section 3 (`lit : PaperLiterature d`) and, where
saturation is used, the smallness of `S` (`IsSmallBase std S`). The derived data have exactly the
types of the hypotheses of the statements in `TCVFSection3.PaperStatements`.

* The exponent action and the value map: `v`, `hv`, `powers`, `g`, `agrees`, `units`, `clamp`,
  and the monotonicity of the positive powers, `hmono` (from `PaperLiterature.hmono`).
* The parameter sets of the base: `G` (the `E`-submodule of `|Γ|` of the values of the base), `A`
  (the signed values over `G`), `B` (the residues of the base), with the value section `s`, `hs`,
  `reps`, `base`, `baseG` and `T`.
* The languages: `|Γ|` carries the ordered `E`-vector space language `orderedValueLanguage E`, and
  `Γ` the signed language `JS d S` with its structure `signedStructure d S`; `interpret`, `semi`,
  `defSharp`, `pull`, `primitives`, `gsat`, `lang`, `affine`, `hV`, `hmul` and `he`; quantifier
  elimination with the points of the base named, `rvQE` (any index type) and `rvQEFin`.
* The order of `|Γ|`: `isStrictOrderedModule`, `denselyOrdered`, `nontrivial`.
* The residue–value separation for `T`: `separate` (the form taken by Remarks 3.9, 3.12 and
  Lemma 3.16 over the base) and `separateValue` (value factors with definable pullbacks, the form
  taken by Lemma 3.16 with parameters), and the residue traces `trace`.
* The Euler characteristic of `K₊ RES[*]`: `ordinary`, with `unitLine`.
* The Euler characteristics `χ_g` and `χ_b` of `|Γ|` (Notation 3.20): `chiG` and `chiB`, with
  `chiG_rayValue` and `chiB_rayValue` (from `PaperLiterature.eulerGeometric` and
  `PaperLiterature.eulerBounded`).

Only `gsat` and `affine` use the smallness of `S`; the other data exist for every substructure `S`.

The macros `canonical% d`, `values% d` and `signed% d S` (scoped in this namespace) put the
instances of `d`, the exponent action and the signed structure in scope.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3.Standing

open FirstOrder FirstOrder.Language Set Cardinal
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section4.ValueObject GeneralizedEuler.Section5 IntegrationTCVF.Section2

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- `canonical% d body`: `body` with the field, order, language and residue structures of the
canonical model `d`, and the order-convexity of its valuation ring, as local instances. -/
scoped macro "canonical% " d:term:max ppSpace body:term : term =>
  `(letI := ($d).field; letI := ($d).order; letI := ($d).orderedRing;
    letI := ($d).languageStructure; letI := ($d).residueStructure;
    letI : Fact (IsOrderConvex ($d).ring) := ⟨($d).convex⟩; $body)

/-- `values% d body`: `canonical% d body` with the exponent actions on the positive `RV`-elements
and on `|Γ|` induced by the named powers of `d`. -/
scoped macro "values% " d:term:max ppSpace body:term : term =>
  `(canonical% $d
    letI := positiveRVModule ($d).ring ($d).powers.pow ($d).rvPowers.pow ($d).rvPowers.agrees
      ($d).powers.zero ($d).powers.one ($d).powers.add ($d).powers.mul;
    letI := unsignedValueModule ($d).ring ($d).powers.pow ($d).rvPowers.pow ($d).rvPowers.agrees
      ($d).powers.zero ($d).powers.one ($d).powers.add ($d).powers.mul ($d).rvPowers.units;
    $body)

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {Th : L.Theory} [Th.IsUniversal] {Tv : (convexLanguage L).Theory}
  {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}

set_option hygiene false in
/-- The canonical sorted structure of `d`. -/
local macro "M₀[" d:term "]" : term =>
  `(canonicalStructure (L := L) ($d).ring ($d).convex ($d).rvPowers.pow)

/-! ### The exponent action -/

/-- The value map `PositiveRV → |Γ|`, linear for the exponent action. -/
abbrev v (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d (Additive (PositiveRV d.ring) →ₗ[E] Additive d.ring.ValueGroupˣ) :=
  values% d positiveValueLinearMap d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees
    d.powers.zero d.powers.one d.powers.add d.powers.mul d.rvPowers.units

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- `v` is the value map. -/
theorem hv (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ x, v d x = Additive.ofMul (positiveValueMap d.ring x.toMul) :=
  values% d positiveValueLinearMap_apply d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees
    d.powers.zero d.powers.one d.powers.add d.powers.mul d.rvPowers.units

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- The exponent action on the positive `RV`-elements is given by the named `RV`-powers. -/
theorem powers (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ e (x : Additive (PositiveRV d.ring)),
      positiveRVToRV0 d.ring (e • x).toMul = d.rvPowers.pow e (positiveRVToRV0 d.ring x.toMul) :=
  values% d positiveRVToRV0_smul d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees
    d.powers.zero d.powers.one d.powers.add d.powers.mul

/-- The named field powers. -/
abbrev g (d : CanonicalQEModel Th Tv F powerGraph K) :
    canonical% d (E → PositiveField K →* PositiveField K) :=
  canonical% d d.powers.pow

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- The named `RV`-powers are the shadows of the field powers. -/
theorem agrees (d : CanonicalQEModel Th Tv F powerGraph K) :
    canonical% d ∀ e, AgreesWithFieldPower d.ring (g d e) (d.rvPowers.pow e) :=
  canonical% d d.rvPowers.agrees

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- The field powers preserve the units of the valuation ring. -/
theorem units (d : CanonicalQEModel Th Tv F powerGraph K) :
    canonical% d ∀ e (x : PositiveField K), d.ring.valuation (x : K) = 1 →
      d.ring.valuation (g d e x : K) = 1 :=
  canonical% d d.rvPowers.units

omit [IsStrictOrderedRing E] in
/-- The field powers with a positive exponent are strictly increasing (`PaperLiterature.hmono`). -/
theorem hmono {d : CanonicalQEModel Th Tv F powerGraph K} (lit : PaperLiterature d) :
    canonical% d ∀ e : E, 0 < e → StrictMono (g d e) :=
  canonical% d lit.hmono K d.orderedTerms d.models d.powers

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- The `RV`-powers vanish off the positive elements. -/
theorem clamp (d : CanonicalQEModel Th Tv F powerGraph K) :
    canonical% d ∀ e t, ¬ IsPositiveRV d.ring t → d.rvPowers.pow e t = 0 :=
  canonical% d d.rvPowers.offPositive

/-! ### The order of `|Γ|` -/

/-- `|Γ|` is a strictly ordered `E`-vector space (positive powers are strictly increasing). -/
theorem isStrictOrderedModule {d : CanonicalQEModel Th Tv F powerGraph K}
    (lit : PaperLiterature d) :
    values% d IsStrictOrderedModule E (Additive d.ring.ValueGroupˣ) :=
  CanonicalQEModel.unsignedValueModule_isStrictOrderedModule lit.hmono d

omit [IsStrictOrderedRing E] in
/-- The valuation of `d` is nontrivial. -/
private theorem valuation_nontrivial {d : CanonicalQEModel Th Tv F powerGraph K}
    (std : Section2Standing d) : canonical% d d.ring.valuation.IsNontrivial :=
  canonical% d
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  std.tcvf.1.nontrivial

omit [IsStrictOrderedRing E] in
/-- `|Γ|` is densely ordered. -/
theorem denselyOrdered {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    canonical% d DenselyOrdered d.ring.ValueGroupˣ :=
  canonical% d by
  have dense := d.powers.value_denselyOrdered d.ring (valuation_nontrivial std)
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨c, hac, hcb⟩ := exists_between (show (a : d.ring.ValueGroup) < b from hab)
  have hc : c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hac)
  exact ⟨Units.mk0 c hc, hac, hcb⟩

omit [IsStrictOrderedRing E] in
/-- `|Γ|` is nontrivial. -/
theorem nontrivial {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    canonical% d Nontrivial d.ring.ValueGroupˣ :=
  canonical% d by
  obtain ⟨x, hx, hsmall⟩ :=
    (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp (valuation_nontrivial std)
  let t := Units.mk0 (d.ring.valuation x) ((map_ne_zero d.ring.valuation).mpr hx)
  exact ⟨⟨t, 1, fun h => hsmall.ne (congrArg Units.val h)⟩⟩

/-! ### The parameter sets of the base -/

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- `rv(-1)` lies in every substructure. -/
theorem negOne_mem (d : CanonicalQEModel Th Tv F powerGraph K) :
    canonical% d ∀ S : SortedSubstructure M₀[d], rv d.ring (-1) ∈ S.carrier .rv :=
  canonical% d by
  intro S
  let D := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
  have mem : (-1 : K) ∈ S.carrier .vf :=
    (mem_subfieldOfFieldSubstructure F d.orderedTerms D _).mp (neg_mem (one_mem _))
  rw [← canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow (L := L)]
  exact S.rvMap_mem mem

/-- `G`: the `E`-submodule of `|Γ|` of the values of the base. -/
abbrev G (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d SortedSubstructure M₀[d] → Submodule E (Additive d.ring.ValueGroupˣ) :=
  values% d fun S => fixedBaseValueSubmodule d.ring S (v d) (powers d)

/-- `A`: the signed values over `G`, the parameters of the signed structure on `Γ`. -/
abbrev A (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d SortedSubstructure M₀[d] → Set (SignedValueGroup d.ring) :=
  values% d fun S => fixedBaseSignedParameters (S := S) (v d) (powers d)

/-- `B`: the residues of the base. -/
abbrev B (d : CanonicalQEModel Th Tv F powerGraph K) :
    canonical% d SortedSubstructure M₀[d] → Set (Residue d.ring) :=
  canonical% d fun S => fixedBaseResidueParameters d.ring S

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- A linear section of `v` that maps `G` into the base, and whose coordinates of the base points
lie in `G × B`. -/
theorem exists_section (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d],
      ∃ (s : Additive d.ring.ValueGroupˣ →ₗ[E] Additive (PositiveRV d.ring))
        (hs : (v d).comp s = LinearMap.id),
        (∀ γ : G d S, positiveRVToRV0 d.ring (s γ.val).toMul ∈ S.carrier .rv) ∧
        ∀ t : S.carrier .rv,
          ((linearValueSection (v d) (hv d) s hs).encode t.val).1 ∈
            (G d S : Set (Additive d.ring.ValueGroupˣ)) ∧
          ((linearValueSection (v d) (hv d) s hs).encode t.val).2 ∈ B d S :=
  values% d fun S =>
    exists_fixedBase_linearValueSection d.ring S (v d) (hv d) (powers d) (negOne_mem d S)

/-- The linear section `s : |Γ| → PositiveRV` of `v`. -/
def s (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ _S : SortedSubstructure M₀[d],
      Additive d.ring.ValueGroupˣ →ₗ[E] Additive (PositiveRV d.ring) :=
  values% d fun S => (exists_section d S).choose

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- `s` is a section of `v`. -/
theorem hs (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d], (v d).comp (s d S) = LinearMap.id :=
  values% d fun S => (exists_section d S).choose_spec.choose

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- `s` maps `G` into the base. -/
theorem reps (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d],
      ∀ γ : G d S, positiveRVToRV0 d.ring (s d S γ.val).toMul ∈ S.carrier .rv :=
  values% d fun S => (exists_section d S).choose_spec.choose_spec.1

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- The coordinates of the base points for `s` lie in `G × B`. -/
theorem base (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d], ∀ t : S.carrier .rv,
      ((linearValueSection (v d) (hv d) (s d S) (hs d S)).encode t.val).1 ∈
        (G d S : Set (Additive d.ring.ValueGroupˣ)) ∧
      ((linearValueSection (v d) (hv d) (s d S) (hs d S)).encode t.val).2 ∈ B d S :=
  values% d fun S => (exists_section d S).choose_spec.choose_spec.2

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- The values of the base points lie in `G`. -/
theorem baseG (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d], ∀ t : S.carrier .rv,
      Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ G d S :=
  values% d fun S t => valueCoordinate_mem_fixedBaseValueSubmodule d.ring S (v d) (hv d)
    (powers d) (negOne_mem d S) t

/-- The value section `T` of `RV`, given by `s`. -/
abbrev T (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d SortedSubstructure M₀[d] → RVValueSection d.ring :=
  values% d fun S => linearValueSection (v d) (hv d) (s d S) (hs d S)

/-! ### The languages of `|Γ|` and `Γ` -/

/-- The signed language of `Γ` over `G`: the sign of each coordinate and the sets of `|Γ|`
definable over `G` in the ordered `E`-vector space language. -/
abbrev JS (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d SortedSubstructure M₀[d] → Language.{u, u} :=
  values% d fun S =>
    signedDisjointLanguage SignTypeˣ (G d S : Set (Additive d.ring.ValueGroupˣ))
      (orderedValueLanguage E)

/-- The structure of `Γ` for `JS d S`. -/
abbrev signedStructure (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d], (JS d S).Structure (SignedValueGroup d.ring) :=
  values% d fun S => signedDisjointStructure (Z := SignTypeˣ) (J := orderedValueLanguage E)
    (G d S : Set (Additive d.ring.ValueGroupˣ))

/-- `signed% d S body`: `body` with the structure `signedStructure d S` of `Γ` as a local
instance. -/
scoped macro "signed% " d:term:max ppSpace S:term:max ppSpace body:term : term =>
  `(letI : (JS $d $S).Structure (SignedValueGroup ($d).ring) := signedStructure $d $S; $body)

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- A set of tuples of `Γ` is definable over `A` exactly when its sign strata are definable over
`G` in `|Γ|`. -/
theorem interpret (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d],
      SignedInterpretation (J := orderedValueLanguage E) (H := JS d S)
        (G d S : Set (Additive d.ring.ValueGroupˣ)) (A d S) :=
  values% d fun S => fixedBaseSignedInterpretation (S := S) (JG := orderedValueLanguage E)
    (v d) (powers d)

omit [IsStrictOrderedRing E] in
/-- Semilinearity over `G` (van den Dries, Theorem B, with parameters). -/
theorem semi {d : CanonicalQEModel Th Tv F powerGraph K} (lit : PaperLiterature d) :
    values% d ∀ S : SortedSubstructure M₀[d], ∀ {k} (D : Set (Fin k → Additive d.ring.ValueGroupˣ)),
      (G d S : Set (Additive d.ring.ValueGroupˣ)).Definable (orderedValueLanguage E) D →
        Polyhedral.SemilinearOver (G d S) D :=
  values% d fun S _ D hD => lit.semilinear (G d S) D hD

/-- The sharp `D^♯` of a set `D` of tuples of `Γ` definable over `A` is an `RV`-set definable over
the base. -/
theorem defSharp {d : CanonicalQEModel Th Tv F powerGraph K} (lit : PaperLiterature d) :
    values% d ∀ S : SortedSubstructure M₀[d], signed% d S
      ∀ {k} {D : Set (Fin k → SignedValueGroup d.ring)}, (A d S).Definable (JS d S) D →
        isRVSet M₀[d] S (sharp M₀[d] (signedLabel d.ring d.convex) D) :=
  values% d fun S => signed% d S
  letI := isStrictOrderedModule lit
  fun hD => fixedBaseSharpDefinable (v d) (hv d) (powers d) (negOne_mem d S) (A d S)
    (interpret d S) (semi lit S) hD

/-- The positive sharp of a set of tuples of `|Γ|` definable over `G` is an `RV`-set definable
over the base. -/
theorem pull {d : CanonicalQEModel Th Tv F powerGraph K} (lit : PaperLiterature d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      ∀ {r} {D : Set (Fin r → Additive d.ring.ValueGroupˣ)},
        (G d S : Set (Additive d.ring.ValueGroupˣ)).Definable (orderedValueLanguage E) D →
          isRVSet M₀[d] S (positiveSharp d.ring (v d) D) :=
  values% d fun S => signed% d S fun hD => by
    rw [← signed_sharp_positive (J := L) d.ring d.convex (v d) (hv d) d.rvPowers.pow]
    exact defSharp lit S (positiveStratum_definable (v d) (powers d) (A d S) (interpret d S) hD)

/-! ### Quantifier elimination and the coordinate primitives -/

omit [IsStrictOrderedRing E] in
/-- Quantifier elimination in the canonical model: every sorted formula is equivalent in `d` to a
quantifier-free one. -/
private theorem sortedQE {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    canonical% d ∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ x, ψ.realize M₀[d] x ↔ φ.realize M₀[d] x :=
  canonical% d fun φ => by
  obtain ⟨ψ, hψ, eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs std.qe std.qeConvex
    std.omin std.presentation std.pair std.residueModel std.powers std.pullback std.wilkie
    std.exchange φ
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact ⟨ψ, hψ, fun x =>
    (eq ⟨CanonicalSort d.ring, d.structureOn, x, fun s => by cases s <;> exact ⟨0⟩, models⟩).symm⟩

omit [IsStrictOrderedRing E] in
/-- Quantifier elimination for formulas with the points of the base named, for any index type of
the `RV`-variables. -/
theorem rvQE {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    canonical% d ∀ S : SortedSubstructure M₀[d],
      ∀ {I : Type} (φ : SortedFormula L E (FullRVVariables S I)),
        ∃ q : SortedFormula L E (FullRVVariables S I), q.IsQF ∧
          ∀ x, q.realize M₀[d] x ↔ φ.realize M₀[d] x :=
  canonical% d fun _ _ φ => sortedQE std φ

omit [IsStrictOrderedRing E] in
/-- Quantifier elimination for formulas with the points of the base named. -/
theorem rvQEFin {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    canonical% d ∀ S : SortedSubstructure M₀[d], ∀ {n} (φ : SortedFormula L E (FullRVVariables S (Fin n))),
      ∃ q : SortedFormula L E (FullRVVariables S (Fin n)), q.IsQF ∧
        ∀ x, q.realize M₀[d] x ↔ φ.realize M₀[d] x :=
  canonical% d fun _ _ φ => sortedQE std φ

omit [IsStrictOrderedRing E] in
/-- The coordinate primitives (multiplication, inverse, order and powers in `|Γ|`; the field
operations and order of the residue field) are definable over `G` and `B`. -/
theorem primitives {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      RVCoordinateDefinability (L := L) (JG := orderedValueLanguage E) (JH := L) d.convex
        (G d S : Set (Additive d.ring.ValueGroupˣ)) (B d S) (fun e γ => (e • Additive.ofMul γ).toMul)
        d.rvPowers.pow :=
  values% d fun S => by
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  have residueTerms := d.residueOrderedTerms std.tcvf
  obtain ⟨residuePowers, _⟩ := std.powers (Residue d.ring) residueTerms std.tcvf.1.residueModel
  exact fixedBaseNativeCoordinateDefinability (S := S) (v d) (powers d) d.orderedTerms d.powers
    d.rvPowers rfl (canonical_powers_continuous d std.powers) std.tcvf.1.matching residuePowers
    residueTerms

/-! ### Saturation and the arithmetic of `|Γ|` -/

/-- Saturation of `|Γ|` over `G`: a finitely satisfiable set of formulas with parameters in `G` is
satisfiable. -/
theorem gsat {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d)
    (lit : PaperLiterature d) :
    values% d ∀ S : SortedSubstructure M₀[d], IsSmallBase std S →
      ∀ m (Δ : Set ((orderedValueLanguage E)[[(G d S : Set (Additive d.ring.ValueGroupˣ))]].Formula
          (Fin m))),
        (∀ t : Finset ((orderedValueLanguage E)[[(G d S : Set (Additive d.ring.ValueGroupˣ))]].Formula
            (Fin m)), (↑t : Set _) ⊆ Δ →
          ∃ x : Fin m → Additive d.ring.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
        ∃ x : Fin m → Additive d.ring.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x :=
  values% d fun S small m => signed% d S by
  letI := convexStructure d.ring L
  obtain ⟨R, _, _, _⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  exact realizes_unsigned_value_types_of_rv_saturation S (G d S : Set _) (A d S) (interpret d S)
    (defSharp lit S) m
    (realizes_fixed_base_types_of_field_saturation R std.aleph0_le std.saturated S.carrier small
      (RVVariables (Fin m)))

omit [IsStrictOrderedRing E] in
/-- The value boxes: `+`, the scalar multiplications and `<` are definable over `G`. -/
theorem box {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      PaddedBox.BoxLanguage (J := orderedValueLanguage E) (G d S) :=
  values% d fun S => fixedBaseValueBoxes (v d) (powers d) (primitives std S)

omit [IsStrictOrderedRing E] in
/-- Addition and the scalar multiplications of `|Γ|` are definable over `G`. -/
theorem lang {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d], ValueLanguage (J := orderedValueLanguage E) (G d S) :=
  values% d fun S => (box std S).arithmetic

/-- Signed affine partitions: a definable bijection between sets of tuples of `Γ` is piecewise
affine over `G`. -/
theorem affine {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d)
    (lit : PaperLiterature d) :
    values% d ∀ S : SortedSubstructure M₀[d], IsSmallBase std S →
      HasSignedAffinePartitions (JG := orderedValueLanguage E) (JS := JS d S) (G d S) (A d S) :=
  values% d fun S small => by
  letI := isStrictOrderedModule lit
  haveI := nontrivial std
  exact signedAffinePartitions_of_semilinearity (interpret d S) (box std S).arithmetic (semi lit S)
    ((box std S).arithmetic.avoidance (gsat std lit S small))

omit [IsStrictOrderedRing E] in
/-- Addition, negation and the order of `|Γ|` are definable over `G`. -/
theorem hV {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      OrderedValueData (orderedValueLanguage E) (G d S).toAddSubgroup :=
  values% d fun S => by
  have l := lang std S
  refine ⟨l.add, ?_, (primitives std S).value_lt⟩
  have h := (l.smul (-1)).comp (g := fun (x : Fin 1 → Additive d.ring.ValueGroupˣ) (_ : Unit) => x 0)
    (fun _ => Set.DefinableFun.proj _)
  simp only [neg_one_smul] at h
  exact h

omit [IsStrictOrderedRing E] in
/-- Multiplication of `Γ` is definable over `A`. -/
theorem hmul {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d], signed% d S
      (A d S).Definable (JS d S) {v : Fin 3 → SignedValueGroup d.ring | v 2 = v 0 * v 1} :=
  values% d fun S => signed% d S by
  apply (interpret d S _).mpr
  intro b
  have l := lang std S
  by_cases hb : b 2 = b 0 * b 1
  · have eq : signInsert b ⁻¹'
        {v : Fin 3 → SignedValueGroup d.ring | v 2 = v 0 * v 1} =
        {x : Fin 3 → Additive d.ring.ValueGroupˣ | x 2 = x 0 + x 1} := by
      ext x
      change ((b 2, x 2) : SignTypeˣ × d.ring.ValueGroupˣ) = (b 0, x 0) * (b 1, x 1) ↔ _
      rw [Prod.mk_mul_mk, Prod.mk.injEq, hb]
      exact and_iff_right rfl
    rw [eq]
    exact (Set.DefinableFun.proj _).ofPred_eq
      (l.addFun (Set.DefinableFun.proj _) (Set.DefinableFun.proj _))
  · have eq : signInsert b ⁻¹'
        {v : Fin 3 → SignedValueGroup d.ring | v 2 = v 0 * v 1} = ∅ := by
      ext x
      change ((b 2, x 2) : SignTypeˣ × d.ring.ValueGroupˣ) = (b 0, x 0) * (b 1, x 1) ↔ False
      rw [Prod.mk_mul_mk, Prod.mk.injEq, iff_false]
      exact fun h => hb h.1
    rw [eq]
    exact Set.definable_empty

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- The point `1` of `Γ` is definable over `A`. -/
theorem he (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d], signed% d S
      (A d S).Definable (JS d S) ({1} : Set (Fin 1 → SignedValueGroup d.ring)) :=
  values% d fun S => signed% d S
    fixedBaseSignedUnitDefinable (v d) (powers d) (A d S) (interpret d S)

/-! ### Residue–value separation for `T` -/

omit [LinearOrder E] [IsStrictOrderedRing E] [Th.IsUniversal] in
/-- The `RV`-powers commute with the representatives of `T`. -/
theorem commuting (d : CanonicalQEModel Th Tv F powerGraph K) :
    values% d ∀ S : SortedSubstructure M₀[d], ∀ (e : E) (a : d.ring.ValueGroupˣ),
      d.rvPowers.pow e ((T d S).representative a) =
        (T d S).representative (e • Additive.ofMul a).toMul :=
  values% d fun S e a => by
  change d.rvPowers.pow e (positiveRVToRV0 d.ring (s d S (Additive.ofMul a)).toMul) =
    positiveRVToRV0 d.ring (s d S (Additive.ofMul (e • Additive.ofMul a).toMul)).toMul
  rw [← powers d, ← (s d S).map_smul]
  rfl

omit [IsStrictOrderedRing E] in
/-- **Residue–value separation.** For an `RV`-set `D` definable over the base, the set of pairs
`(γ, r)` of value and residue coordinates with `T.join γ r ∈ D` is a finite union of products. -/
theorem separate {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      ∀ {I : Type} [Finite I] (D : Set (I → RV0 d.ring)), isRVSet M₀[d] S D →
        SeparatedSets (fun _ => True) (fun _ => True)
          {w : (I → d.ring.ValueGroupˣ) × (I → Residue d.ring) |
            (fun i => (T d S).join (w.1 i) (w.2 i)) ∈ D} :=
  values% d fun S {I} _ D dD => by
  let p := primitives std S
  let Q := (T d S).canonicalCoordinatePresentation p d.powers.pow d.rvPowers.agrees
    d.rvPowers.offPositive d.rvPowers.units (commuting d S)
  have hSep := Q.separated_rv_pullback S dD (fun φ => rvQE std S φ) (base d S)
    ((T d S).separated_decoded_coordinate_graph p)
  exact SeparatedSets.preimage id id (fun _ => trivial) (fun _ => trivial) hSep

omit [IsStrictOrderedRing E] in
/-- **Residue–value separation, with definable value factors.** As `separate`, with value factors
whose pullbacks to `RV` are definable over the base. -/
theorem separateValue {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      ∀ {I : Type} [Finite I] (D : Set (I → RV0 d.ring)), isRVSet M₀[d] S D →
        SeparatedSets (fun G : Set (I → d.ring.ValueGroupˣ) =>
            isRVSet M₀[d] S (nonzeroValuePullback d.ring G)) (fun _ => True)
          {w : (I → d.ring.ValueGroupˣ) × (I → Residue d.ring) |
            (fun i => (T d S).join (w.1 i) (w.2 i)) ∈ D} :=
  values% d fun S {I} _ D dD => by
  have powerPos (e : E) (t : RV0 d.ring) (ht : IsPositiveRV d.ring t) :
      IsPositiveRV d.ring (d.rvPowers.pow e t) :=
    leadingTermPower_pos d.ring (d.rvPowers.agrees e) ht
  have powerValue (e : E) (t : RV0 d.ring) (ht : IsPositiveRV d.ring t) :
      rvValue d.ring (d.rvPowers.pow e t) = e • rvValue d.ring t := by
    obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive d.ring ht
    have hp : positiveRVToRV0 d.ring (e • Additive.ofMul x).toMul =
        d.rvPowers.pow e (positiveRVToRV0 d.ring x) :=
      powers d e (Additive.ofMul x)
    rw [← hp]
    change Additive.ofMul (RVValueSection.valueCoordinate _) =
      e • Additive.ofMul (RVValueSection.valueCoordinate _)
    rw [valueCoordinate_positiveRV, valueCoordinate_positiveRV, ← hv d (e • Additive.ofMul x),
      (v d).map_smul, hv d (Additive.ofMul x)]
    rfl
  have reps' : ∀ a ∈ (G d S : Set (Additive d.ring.ValueGroupˣ)),
      ∃ t ∈ S.carrier .rv, IsPositiveRV d.ring t ∧ rvValue d.ring t = a := by
    intro a ha
    obtain ⟨x, hx, he⟩ := ha
    refine ⟨positiveRVToRV0 d.ring x.toMul, hx, positiveRVToRV0_pos d.ring x.toMul, ?_⟩
    change Additive.ofMul (RVValueSection.valueCoordinate (positiveRVToRV0 d.ring x.toMul)) = a
    rw [hv d] at he
    simpa only [valueCoordinate_positiveRV] using he
  let p := primitives std S
  let Q := (T d S).canonicalCoordinatePresentation p d.powers.pow d.rvPowers.agrees
    d.rvPowers.offPositive d.rvPowers.units (commuting d S)
  have hSep := Q.separated_rv_pullback S dD (fun φ => rvQE std S φ) (base d S)
    ((T d S).separated_decoded_coordinate_graph p)
  exact SeparatedSets.preimage id id
    (fun {U} hU => definable_nonzero_value_pullback powerPos powerValue reps' U hU)
    (fun _ => trivial) hSep

omit [IsStrictOrderedRing E] in
/-- The residue coordinate slices of an `RV`-set definable over the base are definable over `B`. -/
theorem residueSlice {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      ∀ {I : Type} [Finite I] (D : Set (I → RV0 d.ring)), isRVSet M₀[d] S D →
        ∀ γ, (B d S).Definable L (residueCoordinateSlice d.ring (T d S) γ D) :=
  values% d fun S {_} _ D dD γ =>
    residue_coordinate_slice_definable d.ring d.convex d.rvPowers.pow S (B d S)
      (G d S : Set (Additive d.ring.ValueGroupˣ)) (T d S) (fun e a => (e • Additive.ofMul a).toMul)
      (primitives std S) d.powers.pow d.rvPowers.agrees d.rvPowers.offPositive d.rvPowers.units
      (commuting d S) (fun φ => rvQE std S φ) (base d S) D dD γ

omit [IsStrictOrderedRing E] in
/-- The residue traces of `RV`-sets definable over the base are definable over the residues of
the base. -/
theorem trace {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      ∀ {I : Type} [Finite I] (D : Set (I → RV0 d.ring)), isRVSet M₀[d] S D →
        (residueRV d.ring ⁻¹' S.carrier .rv).Definable L (residueTrace d.ring D) :=
  values% d fun S {_} _ D dD =>
    residue_trace_definable d.ring d.convex d.rvPowers.pow S (B d S)
      (G d S : Set (Additive d.ring.ValueGroupˣ)) (T d S) (fun e a => (e • Additive.ofMul a).toMul)
      (primitives std S) d.powers.pow d.rvPowers.agrees d.rvPowers.offPositive d.rvPowers.units
      (commuting d S) (fun φ => rvQE std S φ) (base d S) D dD

/-! ### The Euler characteristic of `K₊ RES[*]` -/

omit [IsStrictOrderedRing E] in
/-- The o-minimal Euler characteristic of the residue field over the residues of the base, with
value `-1` on the positive ray (`PaperLiterature.euler`). -/
theorem exists_residueEuler {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d)
    (lit : PaperLiterature d) :
    canonical% d ∀ S : SortedSubstructure M₀[d],
      ∃ chi : OrdinaryResidueEuler.{u} L (B d S),
        ∀ w : (B d S).Definable L (residuePositiveRay d.ring d.convex), chi.weight _ w = -1 :=
  canonical% d fun S => by
  have h := lit.euler d std.tcvf S
  unfold CanonicalEulerGeometryLiterature at h
  obtain ⟨chi, ray, -⟩ := h.2.2
  exact ⟨chi, ray⟩

/-- The o-minimal Euler characteristic of the residue field over the residues of the base. -/
def residueEuler {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d)
    (lit : PaperLiterature d) :
    canonical% d ∀ S : SortedSubstructure M₀[d], OrdinaryResidueEuler.{u} L (B d S) :=
  canonical% d fun S => (exists_residueEuler std lit S).choose

/-- The Euler characteristic `K₊ RES[*] → ℤ`: the class of a residue object is the sum, over its
finitely many value tuples, of the o-minimal Euler characteristics of the residue coordinate
slices. -/
def ordinary {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d)
    (lit : PaperLiterature d) :
    values% d ∀ S : SortedSubstructure M₀[d],
      ResidueSemiring M₀[d] S (signedLabel d.ring d.convex) →+* ℤ :=
  values% d fun S => residueFamilyEuler d.ring d.convex d.rvPowers.pow S (T d S)
    (residueEuler std lit S) (residueSlice std S)

/-- The unit line `1^♯` has Euler characteristic `-1`. -/
theorem unitLine {d : CanonicalQEModel Th Tv F powerGraph K} (std : Section2Standing d)
    (lit : PaperLiterature d) :
    values% d ∀ S : SortedSubstructure M₀[d], signed% d S
      ordinary std lit S (unitLineClass (defSharp lit S) (ones_definable (hmul std S) 1)) = -1 :=
  values% d fun S => signed% d S by
  unfold ordinary unitLineClass
  rw [residueFamilyEuler_class, residueWeight]
  exact residueFamilyWeight_unitLine d.ring d.convex d.rvPowers.pow S (T d S)
    (residueEuler std lit S) (residueSlice std S) _ _ _ rfl
    (exists_residueEuler std lit S).choose_spec

/-! ### The Euler characteristics `χ_g` and `χ_b` of `|Γ|` -/

/-- The geometric Euler characteristic `χ_g = χ_{Γ,g}` of `|Γ|`, in the language of ordered
`E`-vector spaces (`PaperLiterature.eulerGeometric`). -/
def chiG {d : CanonicalQEModel Th Tv F powerGraph K} (lit : PaperLiterature d) :
    values% d EulerCharacteristic (Additive d.ring.ValueGroupˣ) (orderedValueLanguage E) :=
  values% d lit.eulerGeometric.choose

omit [IsStrictOrderedRing E] in
/-- `χ_g(0, ∞) = -1`. -/
theorem chiG_rayValue {d : CanonicalQEModel Th Tv F powerGraph K} (lit : PaperLiterature d) :
    values% d (chiG lit).rayValue = -1 :=
  values% d lit.eulerGeometric.choose_spec

/-- The bounded Euler characteristic `χ_b = χ_{Γ,b}` of `|Γ|`, in the language of ordered
`E`-vector spaces (`PaperLiterature.eulerBounded`). -/
def chiB {d : CanonicalQEModel Th Tv F powerGraph K} (lit : PaperLiterature d) :
    values% d EulerCharacteristic (Additive d.ring.ValueGroupˣ) (orderedValueLanguage E) :=
  values% d lit.eulerBounded.choose

omit [IsStrictOrderedRing E] in
/-- `χ_b(0, ∞) = 0`. -/
theorem chiB_rayValue {d : CanonicalQEModel Th Tv F powerGraph K} (lit : PaperLiterature d) :
    values% d (chiB lit).rayValue = 0 :=
  values% d lit.eulerBounded.choose_spec

end IntegrationTCVF.Section3.Standing
