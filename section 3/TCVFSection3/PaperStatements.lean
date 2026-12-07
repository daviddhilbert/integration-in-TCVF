module

public import TCVFSection3.PaperStatementsStanding
public import TCVFSection3.SignedEuler
public import TCVFSection3.SignedFn
public import TCVFSection3.ResidueDegreeZero
public import TCVFSection3.Notation322
public import TCVFSection3.RetractionTarget
public import TCVFSection3.Proposition323
public import TCVFSection3.Remark324
public import TCVFSection3.Remark324Forcing
public import TCVFSection3.DoublyBounded
public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.LambdaDoublyBounded
public import TCVFSection3.Remark327
public import TCVFSection3.FnDoublyBounded
public import TCVFSection3.EulerBounded
public import TCVFSection3.UnsignedPhi
public import TCVFSection3.Notation330
public import TCVFSection3.Proposition331
public import TCVFSection3.ResidueRingIdentities
public import TCVFSection3.Remark324Value
public import TCVFSection3.ResidueEulerUnique

/-!
# Section 3 · The statements of the paper

Every numbered item 3.1–3.31 of Section 3, in order, under the paper's number (3.25 is a reserved
number without a statement), in the namespace `IntegrationTCVF.Section3.Paper`. The items 3.1–3.19
(§3.1) are in `TCVFSection3.PaperStatementsStanding`; this file has the items 3.20–3.31 (§3.2).
Definitions and notations whose Lean encodings are faithful are described in section comments
naming the encoding declarations.

Every statement is in the paper's standing setting: a canonical model `d` with the standing
hypotheses of Section 2 (`std : Section2Standing d`), the literature used in Section 3
(`lit : PaperLiterature d`), and a base `S` that is `VF`-generated with nontrivial value group
(`hS : IsStandingBase S`) and small (`hsmall : IsSmallBase std S`). Besides these a statement takes
only the hypotheses of the paper's statement. All other inputs are derived in
`TCVFSection3.StandingModel` and `TCVFSection3.StandingBase`: the value section
`T = Standing.T d S`, the value submodule `G = Standing.G d S` of `|Γ|`, the parameters
`A = Standing.A d S` of `Γ` with its language `Standing.JS d S`, the language of ordered
`E`-vector spaces on `|Γ|`, the Euler characteristic `Standing.ordinary` of `K₊ RES[*]`, and the
two Euler characteristics of `|Γ|` of Notation 3.20, `χ_g = Standing.chiG lit` with
`χ_g(0, ∞) = -1` and `χ_b = Standing.chiB lit` with `χ_b(0, ∞) = 0`
(`PaperLiterature.eulerGeometric`, `PaperLiterature.eulerBounded`). Where the paper writes `χ` for
either of them, the statement is made for both.
Where the proof goes through Proposition 3.19 it uses the derivatives at `1` of the residue
powers, `Standing.pd std lit S` (Miller's theorem, proved from the model by
`powerDerivativesOfModel`), and the constant-rank fibres of the residue field,
`Standing.constRank std lit`, from which the Jacobian of a definable bijection of the residue
field has constant sign on two definable pieces off a set with empty interior
(`hasJacobianSignPieces_of_constantRank`).

The standing conventions are those of the README: definable means definable over the base `S`, the
signed value group `Γ` is `SignedValueGroup O`, and the unsigned value group `|Γ|` is
`O.ValueGroupˣ` with the order reversed and written multiplicatively.
-/

public section

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder FirstOrder.Language
open GeneralizedEuler.Section4.Polyhedral Set Polynomial
open IntegrationTCVF.Section2 (Section2Standing IsStandingBase)
open scoped IntegrationTCVF.Section3.Standing

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace IntegrationTCVF.Section3.Paper

set_option hygiene false in
/-- `full% f`: `f` applied to the value-group data of the base, through the constant-rank fibres
of the residue field. It refers to the binders `d std lit S hS hsmall` of the statements. -/
local macro "full% " f:ident : term =>
  `($f (Standing.hv d) (Standing.hs d S) (Standing.powers d) (Standing.reps d S)
    (Standing.interpret d S) (Standing.defSharp lit S) (Standing.witness std S hS)
    (Standing.lang std S) (Standing.semi lit S) (Standing.affine std lit S hsmall)
    (Standing.laws std lit) (Standing.sat std S hsmall) (Standing.pd std lit S) (Standing.B d S)
    (Standing.g d) (Standing.agrees d) (Standing.units d) (Standing.clamp d)
    (Standing.primitives std S) (Standing.base d S) (Standing.rvQEFin std S)
    (Standing.gsat std lit S hsmall) (Standing.pull lit S) (Standing.negOne_mem d S)
    (Standing.hres std) (Standing.trace std S) (Standing.cells std lit S) (Standing.smooth std lit)
    (Standing.T d S) (Standing.separate std S) (Standing.hmul std S) (Standing.ominRes std)
    (Standing.constRank std lit))

set_option hygiene false in
/-- `𝔼` for the Euler characteristic `c`. -/
local notation "𝔼⟪" c "⟫" => (full% eulerRetraction) c (Standing.hV std S)
  (Standing.ordinary std lit S) (Standing.unitLine std lit S)

set_option hygiene false in
/-- `𝔼^db` for the Euler characteristic `c`. -/
local notation "𝔼db⟪" c "⟫" => (full% eulerRetractionDB) c (Standing.hV std S)
  (Standing.ordinary std lit S) (Standing.unitLine std lit S)

set_option hygiene false in
/-- `φ` for the Euler characteristic `c`. -/
local notation "φ⟪" c "⟫" => phiRing c (Standing.hV std S) (Standing.T d S)
  (Standing.separate std S) (Standing.witness std S hS) (Standing.ordinary std lit S)
  (Standing.baseG d S)

set_option hygiene false in
/-- `χ_g`: the geometric Euler characteristic of `|Γ|` (Notation 3.20), `Standing.chiG lit`. -/
local notation "χ_g" => Standing.chiG lit

set_option hygiene false in
/-- `χ_b`: the bounded Euler characteristic of `|Γ|` (Notation 3.20), `Standing.chiB lit`. -/
local notation "χ_b" => Standing.chiB lit

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}

/-! ## 3.2 Retractions -/

/-- **Notation 3.20** — the two Euler characteristics `χ_g = χ_{Γ,g}` and `χ_b = χ_{Γ,b}` of `|Γ|`
(`Standing.chiG lit`, `Standing.chiB lit`), in the language of ordered `E`-vector spaces, are
distinguished by their values `-1` and `0` on the ray `(0, ∞)`. The Euler characteristic of `Γ`,
as a double cover of `|Γ|`, is the sum `signedChi` of the Euler characteristics of the strata over
the sign patterns, and for both `χ_g` and `χ_b` it is invariant under bijections whose graphs have
definable strata. The Euler characteristic `χ_K` of the residue field and its uniqueness are
`notation_3_20_residue`, `notation_3_20_residue_existsUnique` and
`notation_3_20_residue_definable`. -/
theorem notation_3_20 (d : CanonicalQEModel T Tv F powerGraph K) (lit : PaperLiterature d) :
    values% d
    (Standing.chiG lit).rayValue = -1 ∧ (Standing.chiB lit).rayValue = 0 ∧
    ∀ {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
      {D : Set (I → SignedValueGroup d.ring)} {D' : Set (I' → SignedValueGroup d.ring)}
      (e : D ≃ D'),
      StrataDefinable (JG := orderedValueLanguage E)
          {w : I ⊕ I' → SignedValueGroup d.ring |
            ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        signedChi χ_g D = signedChi χ_g D' ∧
          signedChi χ_b D = signedChi χ_b D' :=
  values% d ⟨Standing.chiG_rayValue lit, Standing.chiB_rayValue lit, fun e hgraph =>
    ⟨signedChi_iso _ e hgraph, signedChi_iso _ e hgraph⟩⟩

/-- **Notation 3.20, `χ_K`** — there is an Euler characteristic in the `K`-sort, and only one:
`Standing.residueEuler std lit S` is an Euler characteristic of residue geometry on the sets of
residue tuples definable over the residues `B` of the base, and every other one equals it. -/
theorem notation_3_20_residue (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d ∀ chi : OrdinaryResidueEuler.{u} L (Standing.B d S),
      chi = Standing.residueEuler std lit S :=
  canonical% d fun chi => Standing.residueEuler_unique std lit S chi

/-- **Notation 3.20, `χ_K`, as unique existence** — there is exactly one Euler characteristic of
residue geometry on the sets of residue tuples definable over the residues `B` of the base. -/
theorem notation_3_20_residue_existsUnique (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d ∃! _chi : OrdinaryResidueEuler.{u} L (Standing.B d S), True :=
  canonical% d ⟨Standing.residueEuler std lit S, trivial,
    fun chi _ => Standing.residueEuler_unique std lit S chi⟩

/-- **Notation 3.20, `χ_K`, for every Euler characteristic in the `K`-sort** — an integer valued
invariant of the sets of residue tuples, additive on disjoint unions of sets definable over the
residues `B` of the base, invariant under bijections with `B`-definable graph and equal to `1` on
a point, agrees with `Standing.residueEuler std lit S` on every `B`-definable set. -/
theorem notation_3_20_residue_definable (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d ∀ (χ : DefinableEulerCharacteristic L (Standing.B d S)) {I : Type} [Finite I]
      (D : Set (I → Residue d.ring)) (hD : (Standing.B d S).Definable L D),
      χ.chi D = (Standing.residueEuler std lit S).weight D hD :=
  canonical% d fun χ {_} _ D hD => Standing.residueEuler_unique_definable std lit S χ D hD

/-- **Remark 3.21, generation** — `fn(Γ, ℤ)` is generated as a `ℤ`-module by the `r_±`, `p_γ`,
`q_γ` (`γ` in the value submodule `G` of the base), for the product of `χ_g` and for that of
`χ_b`. -/
theorem remark_3_21 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    AddSubgroup.closure
      (Set.range (fun s : SignTypeˣ => (signedR s : SignedFn χ_g (Standing.hV std S))) ∪
        Set.range (fun p : SignTypeˣ × Standing.G d S =>
          (signedP p.1 p.2.1 p.2.2 : SignedFn χ_g (Standing.hV std S))) ∪
        Set.range (fun p : SignTypeˣ × Standing.G d S =>
          (signedQ p.1 p.2.1 p.2.2 : SignedFn χ_g (Standing.hV std S)))) = ⊤ ∧
    AddSubgroup.closure
      (Set.range (fun s : SignTypeˣ => (signedR s : SignedFn χ_b (Standing.hV std S))) ∪
        Set.range (fun p : SignTypeˣ × Standing.G d S =>
          (signedP p.1 p.2.1 p.2.2 : SignedFn χ_b (Standing.hV std S))) ∪
        Set.range (fun p : SignTypeˣ × Standing.G d S =>
          (signedQ p.1 p.2.1 p.2.2 : SignedFn χ_b (Standing.hV std S)))) = ⊤ :=
  gamma% d std lit S ⟨signedFn_closure_eq_top (fun D hD => Standing.semi lit S D hD),
    signedFn_closure_eq_top (fun D hD => Standing.semi lit S D hD)⟩

/-- **Remark 3.21** — `r_α p_β = r_{sgn αβ}`, for `χ_g` and for `χ_b`. -/
theorem remark_3_21_rp (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ∀ (s s' : SignTypeˣ) {u : Additive d.ring.ValueGroupˣ}
      (hu : u ∈ (Standing.G d S).toAddSubgroup),
      (signedR s : SignedFn χ_g (Standing.hV std S)) * signedP s' u hu =
          signedR (s * s') ∧
        (signedR s : SignedFn χ_b (Standing.hV std S)) * signedP s' u hu =
          signedR (s * s') :=
  gamma% d std lit S fun s s' _ hu => ⟨signedR_mul_signedP s s' hu, signedR_mul_signedP s s' hu⟩

/-- **Remark 3.21** — `p_α p_β = p_{αβ}`, for `χ_g` and for `χ_b`. -/
theorem remark_3_21_pp (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ∀ (s s' : SignTypeˣ) {u u' : Additive d.ring.ValueGroupˣ}
      (hu : u ∈ (Standing.G d S).toAddSubgroup) (hu' : u' ∈ (Standing.G d S).toAddSubgroup),
      (signedP s u hu : SignedFn χ_g (Standing.hV std S)) * signedP s' u' hu' =
          signedP (s * s') (u + u') ((Standing.G d S).toAddSubgroup.add_mem hu hu') ∧
        (signedP s u hu : SignedFn χ_b (Standing.hV std S)) * signedP s' u' hu' =
          signedP (s * s') (u + u') ((Standing.G d S).toAddSubgroup.add_mem hu hu') :=
  gamma% d std lit S fun s s' _ _ hu hu' =>
    ⟨signedP_mul_signedP s s' hu hu', signedP_mul_signedP s s' hu hu'⟩

/-- **Remark 3.21** — `p_α q_β = q_{αβ}`, for `χ_g` and for `χ_b`. -/
theorem remark_3_21_pq (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ∀ (s s' : SignTypeˣ) {u u' : Additive d.ring.ValueGroupˣ}
      (hu : u ∈ (Standing.G d S).toAddSubgroup) (hu' : u' ∈ (Standing.G d S).toAddSubgroup),
      (signedP s u hu : SignedFn χ_g (Standing.hV std S)) * signedQ s' u' hu' =
          signedQ (s * s') (u + u') ((Standing.G d S).toAddSubgroup.add_mem hu hu') ∧
        (signedP s u hu : SignedFn χ_b (Standing.hV std S)) * signedQ s' u' hu' =
          signedQ (s * s') (u + u') ((Standing.G d S).toAddSubgroup.add_mem hu hu') :=
  gamma% d std lit S fun s s' _ _ hu hu' =>
    ⟨signedP_mul_signedQ s s' hu hu', signedP_mul_signedQ s s' hu hu'⟩

/-- **Remark 3.21** — `q_α q_β = -q_{αβ}`, for `χ_g` and for `χ_b`. -/
theorem remark_3_21_qq (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ∀ (s s' : SignTypeˣ) {u u' : Additive d.ring.ValueGroupˣ}
      (hu : u ∈ (Standing.G d S).toAddSubgroup) (hu' : u' ∈ (Standing.G d S).toAddSubgroup),
      (signedQ s u hu : SignedFn χ_g (Standing.hV std S)) * signedQ s' u' hu' =
          -signedQ (s * s') (u + u') ((Standing.G d S).toAddSubgroup.add_mem hu hu') ∧
        (signedQ s u hu : SignedFn χ_b (Standing.hV std S)) * signedQ s' u' hu' =
          -signedQ (s * s') (u + u') ((Standing.G d S).toAddSubgroup.add_mem hu hu') :=
  gamma% d std lit S fun s s' _ _ hu hu' =>
    ⟨signedQ_mul_signedQ s s' hu hu', signedQ_mul_signedQ s s' hu hu'⟩

/-- **Remark 3.21, geometric case** — for `χ = χ_g`, `r_α r_β = -r_{sgn αβ}` and
`r_α q_β = -r_{sgn αβ}`. -/
theorem remark_3_21_geometric (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ∀ s s' : SignTypeˣ,
      (signedR s : SignedFn χ_g (Standing.hV std S)) * signedR s' =
          -signedR (s * s') ∧
        ∀ {u : Additive d.ring.ValueGroupˣ} (hu : u ∈ (Standing.G d S).toAddSubgroup),
          (signedR s : SignedFn χ_g (Standing.hV std S)) * signedQ s' u hu =
            -signedR (s * s') :=
  gamma% d std lit S fun s s' => geometric_signed (Standing.chiG_rayValue lit) s s'

/-- **Remark 3.21, bounded case** — for `χ = χ_b`, `r_α r_β = r_{sgn αβ}` and `r_α q_β = 0`. -/
theorem remark_3_21_bounded (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ∀ s s' : SignTypeˣ,
      (signedR s : SignedFn χ_b (Standing.hV std S)) * signedR s' =
          signedR (s * s') ∧
        ∀ {u : Additive d.ring.ValueGroupˣ} (hu : u ∈ (Standing.G d S).toAddSubgroup),
          (signedR s : SignedFn χ_b (Standing.hV std S)) * signedQ s' u hu = 0 :=
  gamma% d std lit S fun s s' => bounded_signed (Standing.chiB_rayValue lit) s s'

/-- **Notation 3.22** — `φ : K μΓRES[*] → ℤΓ ⊕ X ℤ|Γ|[X]`, `[U] ↦ φ_U X^k`, is a ring isomorphism
(`phiRing`, corestricted to `phiTarget`), for the ring `ℤΓ ⊕ X fn(|Γ|, ℤ)[X]` formed with `χ_g`
and for that formed with `χ_b`. Its injectivity uses the constant sign of the Jacobian of a
definable bijection of the residue field on two definable pieces off a set with empty interior
(`hasJacobianSignPieces_of_constantRank`, with `Standing.constRank std lit`). -/
theorem notation_3_22 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    Function.Bijective (φ⟪χ_g⟫.codRestrict phiTarget
      (phiRing_mem χ_g (Standing.hV std S) (Standing.T d S) (Standing.separate std S)
        (Standing.witness std S hS) (Standing.ordinary std lit S) (Standing.baseG d S)
        (Standing.laws std lit) (Standing.sat std S hsmall))) ∧
    Function.Bijective (φ⟪χ_b⟫.codRestrict phiTarget
      (phiRing_mem χ_b (Standing.hV std S) (Standing.T d S) (Standing.separate std S)
        (Standing.witness std S hS) (Standing.ordinary std lit S) (Standing.baseG d S)
        (Standing.laws std lit) (Standing.sat std S hsmall))) :=
  gamma% d std lit S
  ⟨_root_.IntegrationTCVF.Section3.notation_3_22 χ_g
    (Standing.hV std S)
    (Standing.T d S) (Standing.separate std S) (Standing.witness std S hS)
    (Standing.ordinary std lit S) (Standing.baseG d S) (Standing.defSharp lit S)
    (Standing.hmul std S) (Standing.laws std lit) (Standing.sat std S hsmall) (Standing.hres std)
    (Standing.negOne_mem d S) (Standing.trace std S) (Standing.cells std lit S)
    (Standing.smooth std lit) (Standing.ominRes std) (Standing.constRank std lit) (Standing.hv d)
    (Standing.hs d S) (Standing.reps d S) (Standing.unitLine std lit S),
  _root_.IntegrationTCVF.Section3.notation_3_22 χ_b
    (Standing.hV std S)
    (Standing.T d S) (Standing.separate std S) (Standing.witness std S hS)
    (Standing.ordinary std lit S) (Standing.baseG d S) (Standing.defSharp lit S)
    (Standing.hmul std S) (Standing.laws std lit) (Standing.sat std S hsmall) (Standing.hres std)
    (Standing.negOne_mem d S) (Standing.trace std S) (Standing.cells std lit S)
    (Standing.smooth std lit) (Standing.ominRes std) (Standing.constRank std lit) (Standing.hv d)
    (Standing.hs d S) (Standing.reps d S) (Standing.unitLine std lit S)⟩

/-- **Notation 3.22, degree `0`** — `K μΓRES[0] ≅ ℤΓ`, by `[U] ↦ Σ_t χ(U_t) p_t`, where `Γ` is the
signed value group of the base (`baseSignedGroup E G`). -/
def notation_3_22_muGamma_zero (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hS : canonical% d IsStandingBase S)
    (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    ((muGammaRES M₀[d] S).Level 0 ≃+ MonoidAlgebra ℤ (baseSignedGroup E (Standing.G d S))) :=
  gamma% d std lit S muGammaRESLevelZeroEquiv (Standing.T d S) (Standing.separate std S)
    (Standing.witness std S hS) (Standing.ordinary std lit S) (Standing.baseG d S)
    (Standing.laws std lit) (Standing.sat std S hsmall) (Standing.hv d) (Standing.hs d S)
    (Standing.reps d S) (Standing.negOne_mem d S)

/-- **Notation 3.22, degree `0`** — `K vΓRES[0] ≅ ℤ`, by the number of points. -/
def notation_3_22_volGamma_zero (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hsmall : IsSmallBase std S) :
    canonical% d ((volGammaRES M₀[d] S).Level 0 ≃+ ℤ) :=
  canonical% d volGammaRESLevelZeroEquiv (Standing.laws std lit) (Standing.sat std S hsmall)

/-- **Proposition 3.23** — with the Euler characteristics `χ_g`, `χ_b` of `|Γ|` of Notation 3.20
(`χ_g(0, ∞) = -1` and `χ_b(0, ∞) = 0`), `B = ℤΓ ⊕ X fn(|Γ|, ℤ)[X]` with the corresponding product,
and `I` the ideal generated by `(p₀ + 2q₀) X`. The ring homomorphisms `𝔼_g, 𝔼_b : K μΓRV[*] → B / I`
(`eulerRetraction`) kill `P`, agree with `φ / I` on `K μΓRES[*]`, satisfy
`𝔼_g(gh) = 2 p₀ X / I ≠ 0` and `𝔼_b(gh) = 0`, and are graded (the class of an object of `μΓRV[k]`
goes to the image of the part of degree `k`); `B / I` vanishes in degrees at least two. -/
theorem proposition_3_23 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    (𝔼⟪χ_g⟫ (Pclass (S := S) (Standing.negOne_mem d S)) = 0 ∧
      𝔼⟪χ_b⟫ (Pclass (S := S) (Standing.negOne_mem d S)) = 0) ∧
    (∀ x : (muGammaRES M₀[d] S).Ring,
      𝔼⟪χ_g⟫ ((muGammaRES M₀[d] S).ringLift ((muGammaRV M₀[d] S).toRing.comp
          (GradedScissors.fullInclusion (muGammaRV M₀[d] S)
            (fun U => MuGammaRVObject.IsResidue U))) x) =
          Ideal.Quotient.mk (retractionIdeal χ_g (Standing.hV std S)) (φ⟪χ_g⟫ x) ∧
        𝔼⟪χ_b⟫ ((muGammaRES M₀[d] S).ringLift ((muGammaRV M₀[d] S).toRing.comp
          (GradedScissors.fullInclusion (muGammaRV M₀[d] S)
            (fun U => MuGammaRVObject.IsResidue U))) x) =
          Ideal.Quotient.mk (retractionIdeal χ_b (Standing.hV std S)) (φ⟪χ_b⟫ x)) ∧
    (𝔼⟪χ_g⟫ ((muGammaRV M₀[d] S).rcls (ghObj (Standing.interpret d S) (Standing.defSharp lit S)
          (Standing.hmul std S) (Standing.hV std S))) =
        Ideal.Quotient.mk (retractionIdeal χ_g (Standing.hV std S))
          (homogElt 1 one_ne_zero (2 : EulerFn χ_g (Standing.hV std S))) ∧
      Ideal.Quotient.mk (retractionIdeal χ_g (Standing.hV std S))
          (homogElt 1 one_ne_zero (2 : EulerFn χ_g (Standing.hV std S))) ≠ 0 ∧
      𝔼⟪χ_b⟫ ((muGammaRV M₀[d] S).rcls (ghObj (Standing.interpret d S) (Standing.defSharp lit S)
          (Standing.hmul std S) (Standing.hV std S))) = 0) ∧
    (∀ {k : ℕ} (W : MuGammaRVObject M₀[d] S k),
      (∃ b ∈ homogPart χ_g (Standing.hV std S) k,
        𝔼⟪χ_g⟫ ((muGammaRV M₀[d] S).rcls W) =
          Ideal.Quotient.mk (retractionIdeal χ_g (Standing.hV std S)) b) ∧
      ∃ b ∈ homogPart χ_b (Standing.hV std S) k,
        𝔼⟪χ_b⟫ ((muGammaRV M₀[d] S).rcls W) =
          Ideal.Quotient.mk (retractionIdeal χ_b (Standing.hV std S)) b) ∧
    (∀ {k : ℕ} (hk : 2 ≤ k) (f : EulerFn χ_g (Standing.hV std S)),
      Ideal.Quotient.mk (retractionIdeal χ_g (Standing.hV std S)) (homogElt k (by omega) f) = 0) ∧
    ∀ {k : ℕ} (hk : 2 ≤ k) (f : EulerFn χ_b (Standing.hV std S)),
      Ideal.Quotient.mk (retractionIdeal χ_b (Standing.hV std S)) (homogElt k (by omega) f) = 0 :=
  gamma% d std lit S
  ⟨⟨(full% prop_3_23_P) χ_g (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S),
      (full% prop_3_23_P) χ_b (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S)⟩,
    fun x => ⟨(full% prop_3_23_residue_ring) χ_g (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S) x,
      (full% prop_3_23_residue_ring) χ_b (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S) x⟩,
    ⟨((full% prop_3_23_gh_geometric) χ_g (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S) (Standing.chiG_rayValue lit)).1,
      ((full% prop_3_23_gh_geometric) χ_g (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S) (Standing.chiG_rayValue lit)).2,
      (full% prop_3_23_gh_bounded) χ_b (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S) (Standing.chiB_rayValue lit)⟩,
    fun W => ⟨(full% prop_3_23_graded) χ_g (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S) W,
      (full% prop_3_23_graded) χ_b (Standing.hV std S) (Standing.ordinary std lit S)
        (Standing.unitLine std lit S) W⟩,
    fun hk f => prop_3_23_vanish χ_g (Standing.hV std S) hk f,
    fun hk f => prop_3_23_vanish χ_b (Standing.hV std S) hk f⟩

/-- **Remark 3.24, in `μΓ[2]` and `K μΓ[*]`** — `(t, x) ↦ (t, x/t)` is a morphism `E → E'` and
`(a, b) ↦ (ab, b)` a morphism from `H²` (volume form `1`) onto `{t < x < 1}` (volume form `x⁻¹`),
with linear parts of determinant `1`; `E` is cut into `{t < x < 1}`, `H × e` and `E'`; hence
`[H]² + [H][e] = 0` in `K μΓ[*]`. -/
theorem remark_3_24_value (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    (Nonempty (MuValueObject.Hom E
          (Eval (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S))
          (E'val (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S))) ∧
      Nonempty (MuValueObject.Hom E
          (HHval (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S))
          (Midval (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S))) ∧
      (∀ p, (((quotValHom (F := E) (Standing.hV std S) (Standing.interpret d S)
          (Standing.hmul std S)).toEquiv p).2 : Fin 2 → SignedValueGroup d.ring) =
        ![p.2.val 0, p.2.val 1 / p.2.val 0]) ∧
      (∀ p, HasLinearPartAt E (quotValHom (F := E) (Standing.hV std S) (Standing.interpret d S)
          (Standing.hmul std S)).toEquiv p (quotValMatrix E)) ∧
      (quotValMatrix E).det = 1 ∧
      (∀ p, (((prodValHom (F := E) (Standing.hV std S) (Standing.interpret d S)
          (Standing.hmul std S)).toEquiv p).2 : Fin 2 → SignedValueGroup d.ring) =
        ![p.2.val 0 * p.2.val 1, p.2.val 1]) ∧
      (∀ p, HasLinearPartAt E (prodValHom (F := E) (Standing.hV std S) (Standing.interpret d S)
          (Standing.hmul std S)).toEquiv p (prodValMatrix E)) ∧
      (prodValMatrix E).det = 1 ∧
      (muGamma (J := Standing.JS d S) (Standing.A d S) E).cls
          (Eval (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S)) =
        (muGamma (J := Standing.JS d S) (Standing.A d S) E).cls
            (Midval (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S)) +
          (muGamma (J := Standing.JS d S) (Standing.A d S) E).cls
            (Lineval (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S)) +
          (muGamma (J := Standing.JS d S) (Standing.A d S) E).cls
            (E'val (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S)) ∧
      (muGamma (J := Standing.JS d S) (Standing.A d S) E).rcls
          (halfVal (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S) 1) *
        (muGamma (J := Standing.JS d S) (Standing.A d S) E).rcls
          (halfVal (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S) 1) +
      (muGamma (J := Standing.JS d S) (Standing.A d S) E).rcls
          (halfVal (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S) 1) *
        (muGamma (J := Standing.JS d S) (Standing.A d S) E).rcls (eVal (Standing.hmul std S)) =
        0) :=
  gamma% d std lit S
  ⟨⟨quotValHom (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S)⟩,
    ⟨prodValHom (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S)⟩,
    quotValHom_apply (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S),
    quotValHom_linearPart (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S),
    quotValMatrix_det E,
    prodValHom_apply (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S),
    prodValHom_linearPart (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S),
    prodValMatrix_det E,
    cls_Eval_cut (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S),
    relation_H_sq_value (Standing.hV std S) (Standing.interpret d S) (Standing.hmul std S)⟩

/-- **Remark 3.24** — a ring homomorphism on `K μΓRV[*]` that kills `P` sends `[H^♯]` and `[1]` to
elements of square `0`. The relation `[H]² + [H][e] = 0` behind it is `remark_3_24_value` in
`K μΓ[*]`, with its two morphisms in `μΓ[2]`, and `remark_3_24_relation` for the lifts to `RV`. -/
theorem remark_3_24 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) :
    canonical% d
    ∀ {R : Type u} [Ring R] (D : (muGammaRV M₀[d] S).Ring →+* R),
      D (Pclass (S := S) (Standing.negOne_mem d S)) = 0 →
        D ((muGammaRV M₀[d] S).rcls (Hobj (S := S) (Standing.negOne_mem d S))) ^ 2 = 0 ∧
          D ((muGammaRV M₀[d] S).rcls (oneObj (S := S))) ^ 2 = 0 :=
  canonical% d fun D hP =>
    _root_.IntegrationTCVF.Section3.remark_3_24 (Standing.negOne_mem d S) (Standing.laws std lit)
      (Standing.sat std S hsmall) (Standing.hres std) D hP

/-- **Remark 3.24, the relation** — `[H^♯]² + [H^♯][K⁺] = 0` in `K μΓRV[*]`, for the lifts to `RV`
of the classes of `μΓ[1]`. -/
theorem remark_3_24_relation (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hsmall : IsSmallBase std S) :
    canonical% d
    (muGammaRV M₀[d] S).rcls (Hobj (Standing.negOne_mem d S)) *
        (muGammaRV M₀[d] S).rcls (Hobj (Standing.negOne_mem d S)) +
      (muGammaRV M₀[d] S).rcls (Hobj (Standing.negOne_mem d S)) *
        (muGammaRV M₀[d] S).rcls (Tobj (S := S)) = 0 :=
  canonical% d relation_H_sq (Standing.laws std lit) (Standing.sat std S hsmall)
    (Standing.negOne_mem d S)

/-! ### 3.25

The number 3.25 is reserved; it carries no statement. -/

/-! ### Definition 3.26

Doubly bounded objects: `RVObject.IsDoublyBounded`, `MuRVObject.IsDoublyBounded`,
`MuGammaRVObject.IsDoublyBounded` (the values `|vrv|` of the coordinates of `f(U)` are bounded on
both sides) and `MuValueObject.IsDoublyBounded`; the full subcategories `RV^db[*]`, `μRV^db[*]`,
`μΓRV^db[*]` and `μΓ^db[*]` are `rvdb`, `muRVdb`, `muGammaRVdb` and `muGammaDB` (modules
`DoublyBounded`, `DoublyBoundedRV`, `LambdaDoublyBounded`). As a groupoid, `RV^db[k]` is the full
subcategory `RVdbCat` of `RV[k]` (module `PlainSubcategories`, `RVdbCat.instGroupoid`). -/

/-- **Remark 3.27** — `μΓD` restricts to an isomorphism of graded semirings
`μΓD^db : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ^db[*] → K₊ μΓRV^db[*]`. -/
theorem remark_3_27 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    letI := finiteValueCommSemiring E (Standing.hmul std S)
    letI := residueAlgebra (Standing.interpret d S) (Standing.defSharp lit S)
      (Standing.witness std S hS) (Standing.laws std lit) (Standing.sat std S hsmall)
      (Standing.baseG d S) (Standing.negOne_mem d S) (Standing.hres std) (Standing.trace std S)
      (Standing.cells std lit S) (Standing.smooth std lit) (Standing.T d S)
      (Standing.separate std S) (Standing.hmul std S)
    letI := dbValueAlgebra (Standing.interpret d S) (Standing.semi lit S) (Standing.hmul std S)
    letI := valueAlgebra (A := Standing.A d S) (JS := Standing.JS d S) (F := E)
      (Standing.hmul std S)
    IsGradedIso
      (tensorGrading (R := (muGammaFinite (J := Standing.JS d S) (Standing.A d S) E).Semiring)
        (muGammaRES M₀[d] S).homogeneous
        ((muGamma (J := Standing.JS d S) (Standing.A d S) E).full
          fun U => MuValueObject.IsDoublyBounded U).homogeneous)
      (muGammaRVdb M₀[d] S).homogeneous
      (muGammaDdb (Standing.hv d) (Standing.hs d S) (Standing.powers d) (Standing.reps d S)
          (Standing.interpret d S) (Standing.defSharp lit S) (Standing.witness std S hS)
          (Standing.lang std S) (Standing.semi lit S) (Standing.affine std lit S hsmall)
          (Standing.laws std lit) (Standing.sat std S hsmall) (Standing.pd std lit S)
          (Standing.B d S) (Standing.g d) (Standing.agrees d) (Standing.units d) (Standing.clamp d)
          (Standing.primitives std S) (Standing.base d S) (Standing.rvQEFin std S)
          (Standing.gsat std lit S hsmall) (Standing.pull lit S) (Standing.negOne_mem d S)
          (Standing.hres std)
          (Standing.trace std S) (Standing.cells std lit S) (Standing.smooth std lit)
          (Standing.T d S) (Standing.separate std S) (Standing.hmul std S)) :=
  gamma% d std lit S full% remark_3_27_graded

/-- **Notation 3.28** — the quotient of `B^db = ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]` (`dbTarget`) by the ideal
`P` generated by the `p_γ - p₀` and `(o_γ + p₀) X` (`dbIdeal`) is identified with `ℤ[X]`, for the
product of `fn^db(|Γ|, ℤ)` formed with `χ_g` and for that formed with `χ_b` (the pair of the two
identifications). -/
def notation_3_28 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ((dbTarget χ_g (Standing.hV std S) ⧸ dbIdeal χ_g (Standing.hV std S)) ≃+* ℤ[X]) ×
      ((dbTarget χ_b (Standing.hV std S) ⧸ dbIdeal χ_b (Standing.hV std S)) ≃+* ℤ[X]) :=
  gamma% d std lit S
  (dbQuotientEquiv χ_g (Standing.hV std S) (fun D hD => Standing.semi lit S D hD),
    dbQuotientEquiv χ_b (Standing.hV std S) (fun D hD => Standing.semi lit S D hD))

/-- **Notation 3.28, the kernel** — the Euler integral of the coefficients `B^db → ℤ[X]` has kernel
exactly `P`, for `χ_g` and for `χ_b`. -/
theorem notation_3_28_kernel (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    RingHom.ker (dbEuler χ_g (Standing.hV std S)) = dbIdeal χ_g (Standing.hV std S) ∧
      RingHom.ker (dbEuler χ_b (Standing.hV std S)) = dbIdeal χ_b (Standing.hV std S) :=
  gamma% d std lit S
  ⟨ker_dbEuler χ_g (Standing.hV std S) (fun D hD => Standing.semi lit S D hD),
    ker_dbEuler χ_b (Standing.hV std S) (fun D hD => Standing.semi lit S D hD)⟩

/-- **Notation 3.29** — there is only one `λ : K μΓ^db[*] → ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]`: the maps
obtained from `χ_g` and `χ_b` have the same coefficients, as functions on `|Γ|`
(`notation_3_29_any`: the same for any two Euler characteristics). The homomorphism
`K μΓRES[*] → ℤ|Γ|[X]` induced by `φ` is `phiUnsigned`. -/
theorem notation_3_29 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) :
    gamma% d std lit S
    ∀ (x : (muGammaDB (JS := Standing.JS d S) E (Standing.A d S)).Ring) (n : ℕ),
      (((muGammaDB (JS := Standing.JS d S) E (Standing.A d S)).ringLift
          (lambdaDB (Standing.defSharp lit S) (Standing.witness std S hS) (Standing.baseG d S)
            (Standing.hmul std S) χ_g (Standing.interpret d S) (Standing.hV std S)
            (Standing.semi lit S)) x).val.coeff n).toFun =
        (((muGammaDB (JS := Standing.JS d S) E (Standing.A d S)).ringLift
          (lambdaDB (Standing.defSharp lit S) (Standing.witness std S hS) (Standing.baseG d S)
            (Standing.hmul std S) χ_b (Standing.interpret d S) (Standing.hV std S)
            (Standing.semi lit S)) x).val.coeff n).toFun :=
  gamma% d std lit S lambdaDB_indep_ring (Standing.defSharp lit S) (Standing.witness std S hS)
    (Standing.baseG d S) (Standing.hmul std S) χ_g χ_b (Standing.interpret d S) (Standing.hV std S)
    (Standing.semi lit S)

/-- **Notation 3.29, the Euler characteristics** — `χ_g` and `χ_b` agree on every doubly bounded set
definable over the base (`notation_3_29_chi_any`: the same for any two Euler characteristics). -/
theorem notation_3_29_chi (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ∀ {n : ℕ} {D : Set (Fin n → Additive d.ring.ValueGroupˣ)},
      (Standing.G d S : Set (Additive d.ring.ValueGroupˣ)).Definable (orderedValueLanguage E) D →
        ValueTupleBounded D → (χ_g).chi D = (χ_b).chi D :=
  gamma% d std lit S fun hD hb =>
    EulerCharacteristic.chi_eq_of_bounded (Standing.hV std S) χ_g χ_b (Standing.semi lit S) hD hb

/-- **Notation 3.29, any two Euler characteristics** — the maps `λ` obtained from any two Euler
characteristics of `|Γ|` have the same coefficients, as functions on `|Γ|`. -/
theorem notation_3_29_any (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S)
    (χ χ' : values% d EulerCharacteristic (Additive d.ring.ValueGroupˣ) (orderedValueLanguage E)) :
    gamma% d std lit S
    ∀ (x : (muGammaDB (JS := Standing.JS d S) E (Standing.A d S)).Ring) (n : ℕ),
      (((muGammaDB (JS := Standing.JS d S) E (Standing.A d S)).ringLift
          (lambdaDB (Standing.defSharp lit S) (Standing.witness std S hS) (Standing.baseG d S)
            (Standing.hmul std S) χ (Standing.interpret d S) (Standing.hV std S)
            (Standing.semi lit S)) x).val.coeff n).toFun =
        (((muGammaDB (JS := Standing.JS d S) E (Standing.A d S)).ringLift
          (lambdaDB (Standing.defSharp lit S) (Standing.witness std S hS) (Standing.baseG d S)
            (Standing.hmul std S) χ' (Standing.interpret d S) (Standing.hV std S)
            (Standing.semi lit S)) x).val.coeff n).toFun :=
  gamma% d std lit S lambdaDB_indep_ring (Standing.defSharp lit S) (Standing.witness std S hS)
    (Standing.baseG d S) (Standing.hmul std S) χ χ' (Standing.interpret d S) (Standing.hV std S)
    (Standing.semi lit S)

/-- **Notation 3.29, the Euler characteristics, any two** — two Euler characteristics of `|Γ|` agree
on every doubly bounded set definable over the base. -/
theorem notation_3_29_chi_any (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d])
    (χ χ' : values% d EulerCharacteristic (Additive d.ring.ValueGroupˣ) (orderedValueLanguage E)) :
    gamma% d std lit S
    ∀ {n : ℕ} {D : Set (Fin n → Additive d.ring.ValueGroupˣ)},
      (Standing.G d S : Set (Additive d.ring.ValueGroupˣ)).Definable (orderedValueLanguage E) D →
        ValueTupleBounded D → χ.chi D = χ'.chi D :=
  gamma% d std lit S fun hD hb =>
    EulerCharacteristic.chi_eq_of_bounded (Standing.hV std S) χ χ' (Standing.semi lit S) hD hb

/-- **Notation 3.30, the sets `RV°°_δ`** — for every extended radius `δ ∈ |Γ|_∞` (an element of
`O.ValueGroup`, whose `0` is the paper's `∞`), `RV°°_δ = rv(𝔐_δ ∖ 0)` (`RVooRadius`, by
definition) is the set of nonzero `x` with `|vrv(x)| < δ`; `RV°°_1 = RV°°` (the paper's `RV°°_0`)
and `RV°°_0 = ∅` (the paper's `RV°°_∞`). -/
theorem notation_3_30_sets (d : CanonicalQEModel T Tv F powerGraph K) :
    canonical% d
    (∀ (δ : d.ring.ValueGroup) (x : Fin 1 → RV0 d.ring),
      x ∈ RVooRadius d.ring δ ↔ x 0 ≠ 0 ∧ unsignedValue d.ring (x 0) < δ) ∧
    RVooRadius d.ring 1 = RVoo d.ring ∧ RVooRadius d.ring 0 = ∅ :=
  canonical% d ⟨fun _ _ => mem_RVooRadius_iff, RVooRadius_one, RVooRadius_zero⟩

/-- **Notation 3.30, the annulus** — for `|γ| > 0` with `|γ|` in the base, the set of the annulus
object `annulusObj` used in `P_γ` is `RV°° ∖ RV°°_{|γ|}`, in Lean's orientation. -/
theorem notation_3_30_annulus (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d]) :
    gamma% d std lit S
    ∀ {u : d.ring.ValueGroupˣ} (hg : Additive.ofMul u ∈ Standing.G d S),
      (annulusObj (Standing.interpret d S) (Standing.defSharp lit S) (Standing.hmul std S)
          (Standing.hV std S) hg).carrier =
        RVoo d.ring \ RVooRadius d.ring (u : d.ring.ValueGroup) :=
  gamma% d std lit S fun hg => annulusObj_carrier_eq_diff (Standing.interpret d S)
    (Standing.defSharp lit S) (Standing.hmul std S) (Standing.hV std S) hg

/-- **Notation 3.30, in `K RV^db[*]`** — `[{t}] = [1]` for every nonzero point `t` over the base.
The element `P_γ` is `PgammaRV`, `PgammaMuRV` and `Pgamma` in the three rings; it is built from the
annulus `RV°° ∖ RV°°_{|γ|}` (`annulusObj`, `notation_3_30_annulus`). It holds over every base. -/
theorem notation_3_30_rv (d : CanonicalQEModel T Tv F powerGraph K)
    (S : canonical% d SortedSubstructure M₀[d]) :
    canonical% d
    ∀ {t : RV0 d.ring} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0),
      (rvdb M₀[d] S).rcls ⟨(tpointObj ht ht0).toRVObject, tpointObj_isDoublyBounded ht ht0⟩ =
        (rvdb M₀[d] S).rcls ⟨(oneObj (S := S)).toRVObject, oneObj_isDoublyBounded⟩ :=
  canonical% d fun ht ht0 => rvdb_point_eq_one ht ht0

/-- **Notation 3.30, choice of `t_γ`** — `P_γ` does not depend on the choice of the point `t_γ`. -/
theorem notation_3_30_congr (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    ∀ {t t' : RV0 d.ring} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) (ht' : t' ∈ S.carrier .rv)
      (ht0' : t' ≠ 0) (hG : Additive.ofMul (signedLabel d.ring d.convex t).2 ∈ Standing.G d S)
      (hG' : Additive.ofMul (signedLabel d.ring d.convex t').2 ∈ Standing.G d S)
      (hlt : (signedLabel d.ring d.convex t).2 < 1)
      (hlt' : (signedLabel d.ring d.convex t').2 < 1),
      signedLabel d.ring d.convex t = signedLabel d.ring d.convex t' →
        Pgamma (Standing.interpret d S) (Standing.defSharp lit S) (Standing.hmul std S)
            (Standing.hV std S) ht ht0 hG hlt =
          Pgamma (Standing.interpret d S) (Standing.defSharp lit S) (Standing.hmul std S)
            (Standing.hV std S) ht' ht0' hG' hlt' :=
  gamma% d std lit S fun ht ht0 ht' ht0' hG hG' hlt hlt' h =>
    Pgamma_congr (Standing.interpret d S) (Standing.defSharp lit S) (Standing.laws std lit)
      (Standing.sat std S hsmall) (Standing.hmul std S) (Standing.hV std S) ht ht0 ht' ht0' hG hG'
      hlt hlt' h

/-- **Notation 3.30, in `K μRV^db[*]`** — for degree-one classes, `[{t_γ}] = [1]` exactly when
`|γ| = 0`. The statement does not involve an Euler characteristic of `|Γ|`; the proof of the
direction `|γ| ≠ 0 → [{t_γ}] ≠ [1]` goes through Proposition 3.19 and uses `χ_g`. -/
theorem notation_3_30_muRV (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    ∀ {t : RV0 d.ring} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0),
      (muRVdb M₀[d] S).rcls ⟨RVObject.withUnitForm (tpointObj ht ht0).toRVObject,
          tpointObj_isDoublyBounded ht ht0⟩ =
        (muRVdb M₀[d] S).rcls ⟨RVObject.withUnitForm (oneObj (S := S)).toRVObject,
          oneObj_isDoublyBounded⟩ ↔
      (signedLabel d.ring d.convex t).2 = 1 :=
  gamma% d std lit S fun ht ht0 => (full% muRV_point_eq_one_iff) χ_g (Standing.hV std S)
    (Standing.ordinary std lit S) (Standing.unitLine std lit S) ht ht0

/-- **Notation 3.30, in `K μΓRV^db[*]`** — for degree-one classes, `[{t_γ}] = [1]` exactly when
`|γ| = 0`. The statement does not involve an Euler characteristic of `|Γ|`; the proof of the
direction `|γ| ≠ 0 → [{t_γ}] ≠ [1]` goes through Proposition 3.19 and uses `χ_g`. -/
theorem notation_3_30 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    ∀ {t : RV0 d.ring} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0),
      (muGammaRVdb M₀[d] S).rcls ⟨tpointObj ht ht0, tpointObj_isDoublyBounded ht ht0⟩ =
          (muGammaRVdb M₀[d] S).rcls ⟨oneObj (S := S), oneObj_isDoublyBounded⟩ ↔
        (signedLabel d.ring d.convex t).2 = 1 :=
  gamma% d std lit S fun ht ht0 => (full% tpoint_eq_one_iff) χ_g (Standing.hV std S)
    (Standing.ordinary std lit S) (Standing.unitLine std lit S) ht ht0

/-- **Proposition 3.31** — the graded ring homomorphism `𝔼^db : K μΓRV^db[*] → ℤ[X]`
(`eulerRetractionDB`, the composite with `B^db / P ≅ ℤ[X]`) kills every `P_γ`, agrees with
`φ / P` on `K μΓRES[*]`, and sends the class of an object of `μΓRV^db[k]` to `ℤ X^k`; for `𝔼^db`
built from `λ` and `fn^db(|Γ|, ℤ)` with `χ_g` and for that built with `χ_b`. -/
theorem proposition_3_31 (d : CanonicalQEModel T Tv F powerGraph K) (std : Section2Standing d)
    (lit : PaperLiterature d) (S : canonical% d SortedSubstructure M₀[d])
    (hS : canonical% d IsStandingBase S) (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    (∀ {t : RV0 d.ring} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
        (hG : Additive.ofMul (signedLabel d.ring d.convex t).2 ∈ Standing.G d S)
        (hlt : (signedLabel d.ring d.convex t).2 < 1),
        𝔼db⟪χ_g⟫ (Pgamma (Standing.interpret d S) (Standing.defSharp lit S) (Standing.hmul std S)
            (Standing.hV std S) ht ht0 hG hlt) = 0 ∧
          𝔼db⟪χ_b⟫ (Pgamma (Standing.interpret d S) (Standing.defSharp lit S)
            (Standing.hmul std S) (Standing.hV std S) ht ht0 hG hlt) = 0) ∧
      (∀ x : (muGammaRES M₀[d] S).Ring,
        𝔼db⟪χ_g⟫ ((muGammaRES M₀[d] S).ringLift ((muGammaRVdb M₀[d] S).toRing.comp
            (resToDB (Standing.T d S) (Standing.separate std S) (Standing.witness std S hS))) x) =
            eulerPoly χ_g (Standing.hV std S) (φ⟪χ_g⟫ x) ∧
          𝔼db⟪χ_b⟫ ((muGammaRES M₀[d] S).ringLift ((muGammaRVdb M₀[d] S).toRing.comp
            (resToDB (Standing.T d S) (Standing.separate std S) (Standing.witness std S hS))) x) =
            eulerPoly χ_b (Standing.hV std S) (φ⟪χ_b⟫ x)) ∧
      ∀ {k : ℕ} (W : (muGammaRVdb M₀[d] S).Obj k),
        (∃ c : ℤ, 𝔼db⟪χ_g⟫ ((muGammaRVdb M₀[d] S).rcls W) = monomial k c) ∧
          ∃ c : ℤ, 𝔼db⟪χ_b⟫ ((muGammaRVdb M₀[d] S).rcls W) = monomial k c :=
  gamma% d std lit S
  ⟨fun ht ht0 hG hlt =>
    ⟨(full% prop_3_31_Pgamma) χ_g (Standing.hV std S)
      (Standing.ordinary std lit S) (Standing.unitLine std lit S) ht ht0 hG hlt,
    (full% prop_3_31_Pgamma) χ_b (Standing.hV std S)
      (Standing.ordinary std lit S) (Standing.unitLine std lit S) ht ht0 hG hlt⟩,
    fun x => ⟨(full% prop_3_31_residue_ring) χ_g (Standing.hV std S) (Standing.ordinary std lit S)
      (Standing.unitLine std lit S) x,
    (full% prop_3_31_residue_ring) χ_b (Standing.hV std S) (Standing.ordinary std lit S)
      (Standing.unitLine std lit S) x⟩,
    fun W => ⟨(full% prop_3_31_graded) χ_g (Standing.hV std S) (Standing.ordinary std lit S)
      (Standing.unitLine std lit S) W,
    (full% prop_3_31_graded) χ_b (Standing.hV std S) (Standing.ordinary std lit S)
      (Standing.unitLine std lit S) W⟩⟩

/-- **Proposition 3.31, with values in `B^db / P`** — `𝔼^db : K μΓRV^db[*] → B^db / P`
(`eulerRetractionDBQuot`), followed by the identification `B^db / P ≅ ℤ[X]` of Notation 3.28, is
`eulerRetractionDB`, for `χ_g` and for `χ_b`. -/
theorem proposition_3_31_quotient (d : CanonicalQEModel T Tv F powerGraph K)
    (std : Section2Standing d) (lit : PaperLiterature d)
    (S : canonical% d SortedSubstructure M₀[d]) (hS : canonical% d IsStandingBase S)
    (hsmall : IsSmallBase std S) :
    gamma% d std lit S
    ∀ x : (muGammaRVdb M₀[d] S).Ring,
      dbQuotientEquiv χ_g (Standing.hV std S) (fun D hD => Standing.semi lit S D hD)
          ((full% eulerRetractionDBQuot) χ_g (Standing.hV std S) (Standing.ordinary std lit S)
            (Standing.unitLine std lit S) x) =
        𝔼db⟪χ_g⟫ x ∧
      dbQuotientEquiv χ_b (Standing.hV std S) (fun D hD => Standing.semi lit S D hD)
          ((full% eulerRetractionDBQuot) χ_b (Standing.hV std S) (Standing.ordinary std lit S)
            (Standing.unitLine std lit S) x) =
        𝔼db⟪χ_b⟫ x :=
  gamma% d std lit S fun x =>
  ⟨(full% dbQuotientEquiv_eulerRetractionDBQuot) χ_g (Standing.hV std S)
    (Standing.ordinary std lit S) (Standing.unitLine std lit S) x,
  (full% dbQuotientEquiv_eulerRetractionDBQuot) χ_b (Standing.hV std S)
    (Standing.ordinary std lit S) (Standing.unitLine std lit S) x⟩

end IntegrationTCVF.Section3.Paper
