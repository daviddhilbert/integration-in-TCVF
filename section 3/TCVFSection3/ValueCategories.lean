module

public import TCVFSection3.Jacobians
public import Section4.Factors
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Definitions 3.13–3.14 · The `Γ`-categories with volume forms

Definition 3.13 is taken from the first paper: `Γ[k]` has the tagged finite unions of definable
subsets of `Γ^k` as objects (`GeneralizedEuler.Section4.ValueObject.Over A`, definable in a
language `J` on the signed value group over parameters `A`) and definable bijections as morphisms;
`Γ^c[k]` keeps the finite objects (`ValueObject.IsFinite`).

Definition 3.14 adds a definable volume form `ω : I → Γ`. The objects of `μΓ[k]` are
`MuValueObject`, with underlying data `ValueFormedSet`; the morphisms are `ValueFormedSet.Hom`
(`MuValueObject.Hom`, isomorphism relation `MuValueObject.Isomorphic`). A morphism is a definable
bijection `F` subject to two conditions involving the `Γ`-Jacobian `jcb_Γ F(α) = (Π α)⁻¹ Π F(α)`
(`valueJacobian`):

* `everywhere`: the `|Γ|`-components of `ω` and of `σ ∘ F · jcb_Γ F` agree at every point;
* `generic`: off a definable set of `Γ`-dimension `< k` (`GammaDimLT`), `ω = σ ∘ F · jcb_Γ F`
  holds with the extra sign `sgn det D`, where `D` is the linear part of `F` at the point
  (`HasLinearPartAt`).

Linear parts make sense because, by Lemma 2.29 (first paper, Lemma 4.12), a definable bijection is
piecewise affine `γ ↦ Dγ + δ` with `D ∈ GL_k(𝕂)` in the additive coordinates of `|Γ|`, where the
field of exponents `𝕂` acts on `Additive O.ValueGroupˣ` (in a canonical model this is the first
paper's `unsignedValueModule`). The paper's additive coordinates on `|Γ|` and the Lean ones differ
by an order-reversing linear isomorphism, which does not change `det D`.

`Γ` carries the product of the discrete topology on signs with the order topology on `|Γ|`
(`gammaTopology`); `Γ`-dimension is the first paper's projection dimension for it.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

variable (O) in
/-- The topology of the signed value group: discrete on the signs, the order topology on `|Γ|`. -/
@[expose, instance_reducible]
def gammaTopology : TopologicalSpace (SignedValueGroup O) :=
  @instTopologicalSpaceProd _ _ ⊥ (Preorder.topology _)

variable (O) in
/-- A set in `Γ^n` has `Γ`-dimension less than `k`, with `⊥` for the empty set. -/
@[expose]
def GammaDimLT {n : ℕ} (D : Set (Fin n → SignedValueGroup O)) (k : ℕ) : Prop :=
  @projectionDimensionWithBot _ (gammaTopology O) n D < (k : WithBot ℕ)

variable (O) in
/-- §2.3: the `Γ`-Jacobian `(Π α)⁻¹ Π β` of a correspondence at `(α, β)` in `Γ^k × Γ^k`. -/
@[expose]
def valueJacobian {k : ℕ} (α β : Fin k → SignedValueGroup O) : SignedValueGroup O :=
  (∏ i, α i)⁻¹ * ∏ i, β i

/-- The data `(I, ω)` of an object of Definition 3.14, without the definability conditions: a
finite tagged family of sets `I_t ⊆ Γ^k` with a volume form on each. -/
structure ValueFormedSet (k : ℕ) where
  /-- The number of pieces. -/
  tags : ℕ
  piece : Fin tags → Set (Fin k → SignedValueGroup O)
  /-- The volume form on each piece. -/
  form : ∀ t, piece t → SignedValueGroup O

/-- The points of a tagged family, a point of a piece together with its tag (the first paper's
`ValueObject.points`). -/
abbrev ValueFormedSet.points {k : ℕ} (U : ValueFormedSet (O := O) k) := Σ t, U.piece t

/-- The volume form at a point. -/
abbrev ValueFormedSet.formAt {k : ℕ} (U : ValueFormedSet (O := O) k) (p : U.points) :
    SignedValueGroup O :=
  U.form p.1 p.2

/-- The product of two tagged families: the pieces are the products of the pieces, the
coordinates of the first factor come first, and the volume forms are multiplied. -/
@[expose]
def ValueFormedSet.prod {k l : ℕ} (U : ValueFormedSet (O := O) k)
    (V : ValueFormedSet (O := O) l) : ValueFormedSet (O := O) (k + l) where
  tags := U.tags * V.tags
  piece t := {w | w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece (finProdFinEquiv.symm t).1 ∧
    w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.piece (finProdFinEquiv.symm t).2}
  form _ x := U.form _ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
    V.form _ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩

variable {J : Language} [J.Structure (SignedValueGroup O)] (A : Set (SignedValueGroup O))

/-- Definition 3.14: an object `(I, ω)` of `μΓ[k]`, an object of `Γ[k]` with a definable
volume form `ω : I → Γ` on each of its pieces. -/
structure MuValueObject (k : ℕ) extends ValueObject.Over (J := J) A k where
  /-- The volume form on each piece. -/
  form : ∀ t, piece t → SignedValueGroup O
  form_definable : ∀ t, A.Definable J
    {v : Fin (k + 1) → SignedValueGroup O | ∃ x : piece t, x.val = Fin.init v ∧
      v (Fin.last k) = form t x}

variable {A}

/-- The data `(I, ω)` of an object of `μΓ[k]`. -/
@[expose]
def MuValueObject.data {k : ℕ} (U : MuValueObject (J := J) A k) : ValueFormedSet (O := O) k :=
  ⟨U.tags, U.piece, U.form⟩

/-- Definition 3.14: the object is in `μΓ^c[k]` when its pieces are finite (the underlying
object is in the category `Γ^c[k]` of Definition 3.13). -/
@[expose]
def MuValueObject.IsFinite {k : ℕ} (U : MuValueObject (J := J) A k) : Prop :=
  U.toValueObject.IsFinite

variable (𝕂 : Type*) [Field 𝕂] [Module 𝕂 (Additive O.ValueGroupˣ)]

/-- The linear part of a map `F` between tagged families at the point `p` is `D`: on a
neighbourhood of `p` in the same piece and with the same signs, `F` keeps its target piece and
signs and is `γ ↦ Dγ + δ` in the additive coordinates of `|Γ|`. -/
@[expose]
def HasLinearPartAt {k : ℕ} {U V : ValueFormedSet (O := O) k} (F : U.points → V.points)
    (p : U.points) (D : Matrix (Fin k) (Fin k) 𝕂) : Prop :=
  ∃ N : Set (Fin k → SignedValueGroup O),
    @IsOpen _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O) N ∧ p.2.val ∈ N ∧
    ∃ δ : Fin k → Additive O.ValueGroupˣ, ∀ q : U.points, q.1 = p.1 →
      (∀ i, (q.2.val i).1 = (p.2.val i).1) → q.2.val ∈ N →
        (F q).1 = (F p).1 ∧ (∀ i, ((F q).2.val i).1 = ((F p).2.val i).1) ∧
        ∀ i, Additive.ofMul ((F q).2.val i).2 =
          ∑ j, D i j • Additive.ofMul (q.2.val j).2 + δ i

variable (A) in
/-- Definition 3.14: a morphism of `μΓ[k]` between `(I, ω)` and `(J, σ)`. -/
structure ValueFormedSet.Hom [LinearOrder 𝕂] {k : ℕ} (U V : ValueFormedSet (O := O) k) where
  /-- The underlying bijection, a morphism of `Γ[k]`. -/
  toEquiv : U.points ≃ V.points
  /-- Its graph is definable on each pair of pieces. -/
  definable : ∀ i j, A.Definable J {v : Fin k ⊕ Fin k → SignedValueGroup O |
    ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧ ∃ y : V.piece j,
      y.val = v ∘ Sum.inr ∧ toEquiv ⟨i, x⟩ = ⟨j, y⟩}
  /-- The identity of total weights in `|Γ|` at every point. -/
  everywhere : ∀ p : U.points,
    (U.formAt p).2 = (V.formAt (toEquiv p)).2 * (valueJacobian O p.2.val (toEquiv p).2.val).2
  /-- The signed identity outside a definable subset of `Γ`-dimension less than `k`. -/
  generic : ∃ N : Fin U.tags → Set (Fin k → SignedValueGroup O),
    (∀ t, A.Definable J (N t)) ∧ (∀ t, GammaDimLT O (N t) k) ∧
    ∀ p : U.points, p.2.val ∉ N p.1 → ∃ (D : Matrix (Fin k) (Fin k) 𝕂) (s : SignTypeˣ),
      HasLinearPartAt 𝕂 toEquiv p D ∧ (s : SignType) = SignType.sign D.det ∧
      U.formAt p = V.formAt (toEquiv p) * valueJacobian O p.2.val (toEquiv p).2.val * (s, 1)

/-- Definition 3.14: a morphism of `μΓ[k]`. -/
abbrev MuValueObject.Hom [LinearOrder 𝕂] {k : ℕ} (U V : MuValueObject (J := J) A k) :=
  ValueFormedSet.Hom (J := J) A 𝕂 U.data V.data

/-- Two objects of `μΓ[k]` are isomorphic. -/
@[expose]
def MuValueObject.Isomorphic [LinearOrder 𝕂] {k : ℕ} (U V : MuValueObject (J := J) A k) :
    Prop :=
  Nonempty (MuValueObject.Hom 𝕂 U V)

end IntegrationTCVF.Section3
