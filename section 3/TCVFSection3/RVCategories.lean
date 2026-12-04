module

public import TCVFSection3.Jacobians
public import Section5.GradedRVProducts
public import Section4.FiniteScissors

/-!
# Definitions 3.6–3.11 · The `RV`- and `RES`-categories with volume forms

The objects of `RV[k]` (Definition 3.6) and `RES[k]` (Definition 3.8) are those of the first
paper: an object of `RV[k]` is a pair `(U, f)` with `U` a definable set in `RV₀` and
`f : U → RV^k` a definable finite-to-one function (`GeneralizedEuler.Section4.RVObject`, whose
`label` is `f`); it is in `RES[k]` when `vrv(U)` is finite (`RVObject.IsResidue`, with `vrv` the
first paper's `signedLabel`). Any definable bijection between the sets is a morphism of
`RV[k]` (`RVObject.Isomorphic`).

Definition 3.10 adds a volume form. An object of `μRV[k]` is a triple `(U, f, ω)` with
`ω : U → RV` definable; an object of `μΓRV[k]` has instead `ω : U → Γ`, the signed value group.
A morphism `(U, f, ω) → (V, g, σ)` is an `RV[k]`-morphism `F : U → V` such that, with
`F† = {(f(u), g(F(u)))}` the induced correspondence (Remark 3.9),

* `ω(u) = σ(F(u)) · jcb_RV F†(f(u), g(F(u)))` for every `u ∈ U` outside a definable subset of
  `RV`-dimension less than `k`; for `μΓRV[k]` the same with `vrv(jcb_RV F†)`;
* `|vrv(ω(u))| = |vrv(σ(F(u)))| + jcb_|Γ| F†(f(u), g(F(u)))` for every `u ∈ U`; for `μΓRV[k]`
  the same with `|ω|`, `|σ|`.

The second condition is in the unsigned value group `|Γ|`; the
first one records the orientation through `vrv(jcb_RV)`, which is `jcb_Γ` times the sign of the
normalized Jacobian (`signedValue_rvJacobian`). In Lean the existence of the Jacobian at the
points of the first condition is part of that condition, and "definable" means definable over
the base `S` of the first paper's objects.

`μRES[k]` and `μΓRES[k]` are the full subcategories of objects in `RES[k]`
(Definition 3.10), and the categories with volumes `volRV[k]`, `volΓRV[k]`, `volRES[k]`,
`volΓRES[k]` are those of objects with the volume form `1` (Definition 3.11).

Lean states the categories for any sorted structure on the canonical sorts `(K, RV₀)` of the
first paper, with a base `S`; the Jacobians use only the valued field.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language} {E : Type*}
  (M : SortedStructure L E (CanonicalSort O)) (S : SortedSubstructure M)

/-! ### Definable `Γ`-valued functions -/

/-- The `RV`-pullback of the graph of a function `f : D → Γ` on a set `D ⊆ RV^n`: the pairs
`(x, s)` with `x ∈ D` and `vrv(s) = f(x)`. A `Γ`-valued function on a set in `RV` is
definable when this set is. -/
@[expose]
def gammaGraph {n : ℕ} {D : Set (Fin n → RV0 O)} (f : D → SignedValueGroup O) :
    Set (∀ s, RVVariables (Fin n ⊕ Fin 1) s → CanonicalSort O s) :=
  {a | ∃ x : D, x.val = a .rv ∘ Sum.inl ∧
    signedValue O hO.out (a .rv (.inr 0)) = (f x : WithZero (SignedValueGroup O))}

/-! ### Objects -/

/-- Definition 3.10: an object `(U, f, ω)` of `μRV[k]`, an object of `RV[k]` with a definable
`RV`-volume form `ω : U → RV`. -/
structure MuRVObject (k : ℕ) extends RVObject M S k where
  /-- The volume form. -/
  form : carrier → RV0 O
  form_ne_zero : ∀ x, form x ≠ 0
  form_graph : SortedDefinableOver M S.carrier
    (rvGraph (fun x : carrier => fun _ : Fin 1 => (form x : CanonicalSort O .rv)))

/-- Definition 3.10: an object `(U, f, ω)` of `μΓRV[k]`, an object of `RV[k]` with a definable
`Γ`-volume form `ω : U → Γ`. -/
structure MuGammaRVObject (k : ℕ) extends RVObject M S k where
  /-- The volume form, with values in the signed value group. -/
  form : carrier → SignedValueGroup O
  form_graph : SortedDefinableOver M S.carrier (gammaGraph form)

variable {M S}

/-! ### Labelled sets with volume forms and their morphisms -/

/-- The data `(U, f, ω)` of an object of Definition 3.10, without the definability conditions:
a set `U` in `RV₀`, a label `f : U → RV^k` and a volume form `ω : U → W`, where `W` is `RV` or
`Γ`. Products and morphisms are stated on this data. -/
structure FormedSet (k : ℕ) (W : Type*) where
  /-- The number of coordinates of `U`. -/
  arity : ℕ
  carrier : Set (Fin arity → RV0 O)
  /-- The function `f : U → RV^k`. -/
  label : carrier → Fin k → RV0 O
  /-- The volume form. -/
  form : carrier → W

/-- Remark 3.9: the correspondence `F† = {(f(u), g(F(u))) : u ∈ U} ⊆ f(U) × g(V)` induced by a
map `F : U → V`. -/
@[expose]
def FormedSet.correspondence {k : ℕ} {W : Type*} (U V : FormedSet (O := O) k W)
    (F : U.carrier → V.carrier) : Set ((Fin k → RV0 O) × (Fin k → RV0 O)) :=
  Set.range fun x => (U.label x, V.label (F x))

variable (M S) in
/-- Definition 3.10: a morphism of `μRV[k]` between `(U, f, ω)` and `(V, g, σ)`. -/
structure FormedSet.RVHom {k : ℕ} (U V : FormedSet (O := O) k (RV0 O)) where
  /-- The underlying definable bijection, a morphism of `RV[k]`. -/
  toEquiv : U.carrier ≃ V.carrier
  definable : SortedDefinableOver M S.carrier
    (rvGraph (X := CanonicalSort O) (fun x => (toEquiv x).val))
  /-- The Jacobian identity outside a definable set of `RV`-dimension less than `k`. -/
  generic : ∃ B : Set (Fin U.arity → RV0 O), isRVSet M S B ∧ RVDimLT O B k ∧
    ∀ x : U.carrier, x.val ∉ B → ∃ J : Residue O,
      HasNormalizedJacobian O (U.correspondence V toEquiv) (U.label x) (V.label (toEquiv x)) J ∧
      U.form x = V.form (toEquiv x) * rvJacobian O (U.label x) (V.label (toEquiv x)) J
  /-- The identity of total weights in `|Γ|` at every point. -/
  everywhere : ∀ x : U.carrier, unsignedValue O (U.form x) =
    unsignedValue O (V.form (toEquiv x)) * absGammaJacobian O (U.label x) (V.label (toEquiv x))

variable (M S) in
/-- Definition 3.10: a morphism of `μΓRV[k]` between `(U, f, ω)` and `(V, g, σ)`. -/
structure FormedSet.GammaHom {k : ℕ} (U V : FormedSet (O := O) k (SignedValueGroup O)) where
  /-- The underlying definable bijection, a morphism of `RV[k]`. -/
  toEquiv : U.carrier ≃ V.carrier
  definable : SortedDefinableOver M S.carrier
    (rvGraph (X := CanonicalSort O) (fun x => (toEquiv x).val))
  /-- The Jacobian identity with `vrv(jcb_RV)` outside a definable set of `RV`-dimension less
  than `k`. -/
  generic : ∃ B : Set (Fin U.arity → RV0 O), isRVSet M S B ∧ RVDimLT O B k ∧
    ∀ x : U.carrier, x.val ∉ B → ∃ J : Residue O,
      HasNormalizedJacobian O (U.correspondence V toEquiv) (U.label x) (V.label (toEquiv x)) J ∧
      (U.form x : WithZero (SignedValueGroup O)) =
        V.form (toEquiv x) * signedValue O hO.out (rvJacobian O (U.label x) (V.label (toEquiv x)) J)
  /-- The identity of total weights in `|Γ|` at every point. -/
  everywhere : ∀ x : U.carrier,
    (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
      ((V.form (toEquiv x)).2 : O.ValueGroupˣ) *
        absGammaJacobian O (U.label x) (V.label (toEquiv x))

/-- The data `(U, f, ω)` of an object of `μRV[k]`. -/
@[expose]
def MuRVObject.data {k : ℕ} (U : MuRVObject M S k) : FormedSet (O := O) k (RV0 O) :=
  ⟨U.arity, U.carrier, U.label, U.form⟩

/-- The data `(U, f, ω)` of an object of `μΓRV[k]`. -/
@[expose]
def MuGammaRVObject.data {k : ℕ} (U : MuGammaRVObject M S k) :
    FormedSet (O := O) k (SignedValueGroup O) :=
  ⟨U.arity, U.carrier, U.label, U.form⟩

/-- Definition 3.10: a morphism of `μRV[k]`. -/
abbrev MuRVObject.Hom {k : ℕ} (U V : MuRVObject M S k) := FormedSet.RVHom M S U.data V.data

/-- Definition 3.10: a morphism of `μΓRV[k]`. -/
abbrev MuGammaRVObject.Hom {k : ℕ} (U V : MuGammaRVObject M S k) :=
  FormedSet.GammaHom M S U.data V.data

/-- Two objects of `μRV[k]` are isomorphic. -/
@[expose]
def MuRVObject.Isomorphic {k : ℕ} (U V : MuRVObject M S k) : Prop := Nonempty (U.Hom V)

/-- Two objects of `μΓRV[k]` are isomorphic. -/
@[expose]
def MuGammaRVObject.Isomorphic {k : ℕ} (U V : MuGammaRVObject M S k) : Prop :=
  Nonempty (U.Hom V)

/-! ### Products and points -/

/-- The product `(U × V, f × g, ω σ)` of two labelled sets: the coordinates of `U` come first,
then those of `V`, and likewise for the labels. -/
@[expose]
def FormedSet.prod {k l : ℕ} {W : Type*} [Mul W] (U : FormedSet (O := O) k W)
    (V : FormedSet (O := O) l W) : FormedSet (O := O) (k + l) W where
  arity := U.arity + V.arity
  carrier := {w | w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.carrier ∧
    w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.carrier}
  label x := Sum.elim (U.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩)
    (V.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩) ∘ finSumFinEquiv.symm
  form x := U.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
    V.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩

/-- The point of degree `0` with volume form `c`. -/
@[expose]
def FormedSet.point {W : Type*} (c : W) : FormedSet (O := O) 0 W where
  arity := 0
  carrier := Set.univ
  label _ := Fin.elim0
  form _ := c

/-! ### Full subcategories -/

/-- Definition 3.10: an object of `μRV[k]` is in `μRES[k]` when `vrv(U)` is finite. -/
@[expose]
def MuRVObject.IsResidue {k : ℕ} (U : MuRVObject M S k) : Prop :=
  U.toRVObject.IsResidue M S (signedLabel O hO.out)

/-- Definition 3.10: an object of `μΓRV[k]` is in `μΓRES[k]` when `vrv(U)` is finite. -/
@[expose]
def MuGammaRVObject.IsResidue {k : ℕ} (U : MuGammaRVObject M S k) : Prop :=
  U.toRVObject.IsResidue M S (signedLabel O hO.out)

/-- Definition 3.11: an object of `μRV[k]` is in `volRV[k]` when its volume form is `1`. -/
@[expose]
def MuRVObject.HasUnitForm {k : ℕ} (U : MuRVObject M S k) : Prop := ∀ x, U.form x = 1

/-- Definition 3.11: an object of `μΓRV[k]` is in `volΓRV[k]` when its volume form is `1`. -/
@[expose]
def MuGammaRVObject.HasUnitForm {k : ℕ} (U : MuGammaRVObject M S k) : Prop := ∀ x, U.form x = 1

/-! ### Restriction to a definable subset -/

section Restrict

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The graph of a definable `RV`-valued function restricted to a definable subset is
definable. -/
theorem rvGraph_restrict {n m : ℕ} {D A : Set (Fin n → RV0 O)} (hAD : A ⊆ D)
    (f : D → Fin m → CanonicalSort O .rv) (hf : SortedDefinableOver M S.carrier (rvGraph f))
    (hA : isRVSet M S A) :
    SortedDefinableOver M S.carrier (rvGraph (fun x : A => f ⟨x.val, hAD x.property⟩)) := by
  have hpre : isRVSet M S {w : Fin n ⊕ Fin m → RV0 O | w ∘ Sum.inl ∈ A} :=
    isRVSet_precomp Sum.inl hA
  have key : rvGraph (fun x : A => f ⟨x.val, hAD x.property⟩) =
      rvGraph f ∩ {a : ∀ s, RVVariables (Fin n ⊕ Fin m) s → CanonicalSort O s |
        a .rv ∈ {w : Fin n ⊕ Fin m → RV0 O | w ∘ Sum.inl ∈ A}} := by
    ext a
    constructor
    · rintro ⟨x, hx, hl⟩
      exact ⟨⟨⟨x.val, hAD x.property⟩, hx, hl⟩, show a .rv ∘ Sum.inl ∈ A from hx ▸ x.property⟩
    · rintro ⟨⟨x, hx, hl⟩, hA⟩
      exact ⟨⟨x.val, hx ▸ (hA : a .rv ∘ Sum.inl ∈ A)⟩, hx, hl⟩
  rw [key]
  exact hf.inter hpre

/-- The graph of a definable `Γ`-valued function restricted to a definable subset is
definable. -/
theorem gammaGraph_restrict {n : ℕ} {D A : Set (Fin n → RV0 O)} (hAD : A ⊆ D)
    (f : D → SignedValueGroup O) (hf : SortedDefinableOver M S.carrier (gammaGraph f))
    (hA : isRVSet M S A) :
    SortedDefinableOver M S.carrier (gammaGraph (fun x : A => f ⟨x.val, hAD x.property⟩)) := by
  have hpre : isRVSet M S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A} :=
    isRVSet_precomp Sum.inl hA
  have key : gammaGraph (fun x : A => f ⟨x.val, hAD x.property⟩) =
      gammaGraph f ∩ {a : ∀ s, RVVariables (Fin n ⊕ Fin 1) s → CanonicalSort O s |
        a .rv ∈ {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A}} := by
    ext a
    constructor
    · rintro ⟨x, hx, hl⟩
      exact ⟨⟨⟨x.val, hAD x.property⟩, hx, hl⟩, show a .rv ∘ Sum.inl ∈ A from hx ▸ x.property⟩
    · rintro ⟨⟨x, hx, hl⟩, hA⟩
      exact ⟨⟨x.val, hx ▸ (hA : a .rv ∘ Sum.inl ∈ A)⟩, hx, hl⟩
  rw [key]
  exact hf.inter hpre

variable {k : ℕ} (U : RVObject M S k)

/-- An object of `RV[k]` restricted to a definable subset of its set. -/
@[expose]
def restrictRVObject (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M S A)
    (hAU : A ⊆ U.carrier) : RVObject M S k where
  arity := U.arity
  carrier := A
  definable := hA
  label x := U.label ⟨x.val, hAU x.property⟩
  graph := rvGraph_restrict hAU U.label U.graph hA
  nonzero _ := U.nonzero _
  finiteFibers y := by
    apply ((U.finiteFibers y).image (fun x : U.carrier => x.val)).preimage
      (f := fun x : A => x.val) (fun a _ b _ h => Subtype.ext h) |>.subset
    intro x hx
    exact ⟨⟨x.val, hAU x.property⟩, hx, rfl⟩

end Restrict

/-- An object of `μRV[k]` restricted to a definable subset of its set. -/
@[expose]
def MuRVObject.restrict {k : ℕ} (U : MuRVObject M S k) (A : Set (Fin U.arity → RV0 O))
    (hA : isRVSet M S A) (hAU : A ⊆ U.carrier) : MuRVObject M S k where
  toRVObject := restrictRVObject U.toRVObject A hA hAU
  form x := U.form ⟨x.val, hAU x.property⟩
  form_ne_zero _ := U.form_ne_zero _
  form_graph :=
    rvGraph_restrict hAU (fun x (_ : Fin 1) => (U.form x : CanonicalSort O .rv)) U.form_graph hA

/-- An object of `μΓRV[k]` restricted to a definable subset of its set. -/
@[expose]
def MuGammaRVObject.restrict {k : ℕ} (U : MuGammaRVObject M S k)
    (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M S A) (hAU : A ⊆ U.carrier) :
    MuGammaRVObject M S k where
  toRVObject := restrictRVObject U.toRVObject A hA hAU
  form x := U.form ⟨x.val, hAU x.property⟩
  form_graph := gammaGraph_restrict hAU U.form U.form_graph hA

end IntegrationTCVF.Section3
