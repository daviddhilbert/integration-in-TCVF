module

public import TCVFSection3.DoublyBounded
import all Section4.Scissors

/-!
# Definition 3.26 · `RV^db[*]` and `μRV^db[*]`

`K₊ RV[*]` is presented, like `K₊ μRV[*]` and `K₊ μΓRV[*]`, by the objects of `RV[k]` (the first
paper's `RVObject`) and the relations of the first paper (`rvScissors`): isomorphisms are definable
bijections, a cut is a definable partition into two parts definably equivalent to two objects, and
a product is an object definably equivalent to the product of the sets. The class of an object is
sent to its class in the first paper's semiring `RVSemiring` (`rvToFirst`).

An object `(U, f)` is doubly bounded when `f(U)` is (`RVObject.IsDoublyBounded`); this gives the full
subcategories `RV^db[*]` (`rvdb`) and `μRV^db[*]` (`muRVdb`, `MuRVObject.IsDoublyBounded`). For
`μΓRV` the condition is the same, on the underlying object of `RV` (`MuGammaRVObject.IsDoublyBounded`).

Composing the `RV`-volume forms with `vrv` maps `μRV` to `μΓRV`: an isomorphism of `μRV` is one of
`μΓRV` after applying `vrv` to both sides of its identities (`FormedSet.RVHom.toGammaHom`). This gives
homomorphisms `K μRV[*] → K μΓRV[*]` and `K μRV^db[*] → K μΓRV^db[*]` (`muRVToGammaRV`,
`muRVdbToGamma`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### `K₊ RV[*]` -/

section Plain

variable {L : Language} {E : Type*} (M : SortedStructure L E (CanonicalSort O))
  (S : SortedSubstructure M)

/-- The presentation of `K₊ RV[*]`, with the relations of the first paper's `RVSemiring`. -/
@[expose]
def rvScissors : GradedScissors where
  Obj k := RVObject M S k
  Iso U V := U.Isomorphic M S V
  IsEmpty U := U.carrier = ∅
  IsUnit U := ∃ x, U.carrier = {x}
  IsCut U V W := ∃ (A B : Set (Fin U.arity → RV0 O)), isRVSet M S A ∧ isRVSet M S B ∧
    Disjoint A B ∧ A ∪ B = U.carrier ∧ RVDefinablyEquivalent M S.carrier A V.carrier ∧
      RVDefinablyEquivalent M S.carrier B W.carrier
  IsProduct U V W :=
    RVDefinablyEquivalent M S.carrier (productSet U.carrier V.carrier) W.carrier

/-- **`K₊ RV[*]` maps to the first paper's `RVSemiring`**, class to class. -/
@[expose]
def rvToFirst : (rvScissors M S).Semiring →+* RVSemiring M S :=
  (rvScissors M S).semiringLift (fun U => objectClass M S ⟨_, U⟩)
    (fun {k U V} h => scissors_sound M S (RVRelation.iso U V h))
    (fun {k U} h => (scissors_sound M S (RVRelation.zero U h)).trans (map_zero _))
    (fun {U} h => (scissors_sound M S (RVRelation.one U h)).trans (map_one _))
    (fun {k U V W} h => by
      obtain ⟨A, B, hA, hB, hdisj, hcov, hV, hW⟩ := h
      exact (scissors_sound M S (RVRelation.cut U V W A B hA hB hdisj hcov hV hW)).trans
        (map_add _ _ _))
    (fun {k l U V W} h => (scissors_sound M S (RVRelation.prod U V W h)).trans (map_mul _ _ _))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvToFirst_cls {k : ℕ} (U : RVObject M S k) :
    rvToFirst M S ((rvScissors M S).cls U) = objectClass M S ⟨k, U⟩ := by
  simp [rvToFirst, GradedScissors.semiringLift, GradedScissors.cls]

variable {M S}

/-- **Definition 3.26**: an object `(U, f)` of `RV[k]` is *doubly bounded* when `f(U)` is: the values
`|vrv|` of the coordinates of its labels lie in `[-γ, γ]` for some `γ ∈ |Γ|`. -/
@[expose]
def RVObject.IsDoublyBounded {k : ℕ} (U : RVObject M S k) : Prop :=
  ∃ γ : Additive O.ValueGroupˣ, ∀ (x : U.carrier) (j : Fin k),
    |Additive.ofMul (signedLabel O hO.out (U.label x j)).2| ≤ γ

variable (M S) in
/-- The presentation of `K₊ RV^db[*]` (Definition 3.26). -/
@[expose]
def rvdb : GradedScissors := (rvScissors M S).full fun U => RVObject.IsDoublyBounded U

/-- **Definition 3.26** for `μRV[k]`: `(U, f, ω)` is doubly bounded when `(U, f)` is. -/
@[expose]
def MuRVObject.IsDoublyBounded {k : ℕ} (U : MuRVObject M S k) : Prop :=
  RVObject.IsDoublyBounded U.toRVObject

variable (M S) in
/-- The presentation of `K₊ μRV^db[*]` (Definition 3.26). -/
@[expose]
def muRVdb : GradedScissors := (muRV M S).full fun U => MuRVObject.IsDoublyBounded U

/-- For `μΓRV` the condition is that of the underlying object of `RV`. -/
theorem MuGammaRVObject.isDoublyBounded_iff_toRVObject {k : ℕ} (U : MuGammaRVObject M S k) :
    U.IsDoublyBounded ↔ RVObject.IsDoublyBounded U.toRVObject :=
  Iff.rfl

theorem RVObject.restrict_isDoublyBounded {k : ℕ} {U : RVObject M S k}
    (hU : RVObject.IsDoublyBounded U) (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M S A)
    (hAU : A ⊆ U.carrier) : RVObject.IsDoublyBounded (restrictRVObject U A hA hAU) :=
  let ⟨γ, h⟩ := hU
  ⟨γ, fun x j => h ⟨x.val, hAU x.property⟩ j⟩

theorem MuRVObject.restrict_isDoublyBounded {k : ℕ} {U : MuRVObject M S k}
    (hU : U.IsDoublyBounded) (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M S A)
    (hAU : A ⊆ U.carrier) : (U.restrict A hA hAU).IsDoublyBounded :=
  RVObject.restrict_isDoublyBounded hU A hA hAU

end Plain

/-! ### From `RV`-volume forms to `Γ`-volume forms -/

section ToGamma

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "lab" => signedLabel O hO.out

/-- The data `(U, f, vrv ∘ ω)`. -/
@[expose]
def FormedSet.toGamma {k : ℕ} (X : FormedSet (O := O) k (RV0 O)) :
    FormedSet (O := O) k (SignedValueGroup O) :=
  ⟨X.arity, X.carrier, X.label, fun x => lab (X.form x)⟩

/-- **A morphism of `μRV[k]` is a morphism of `μΓRV[k]` for the forms `vrv ∘ ω`**: apply `vrv` to
its identities. -/
@[expose]
def FormedSet.RVHom.toGammaHom {k : ℕ} {X Y : FormedSet (O := O) k (RV0 O)}
    (hX : ∀ x, X.form x ≠ 0) (hY : ∀ y, Y.form y ≠ 0) (φ : FormedSet.RVHom M₀ S X Y) :
    FormedSet.GammaHom M₀ S X.toGamma Y.toGamma where
  toEquiv := φ.toEquiv
  definable := φ.definable
  generic := by
    obtain ⟨B, hB, hdim, h⟩ := φ.generic
    refine ⟨B, hB, hdim, fun x hx => ?_⟩
    obtain ⟨J, hJ, hform⟩ := h x hx
    refine ⟨J, hJ, ?_⟩
    change ((lab (X.form x) : SignedValueGroup O) : WithZero (SignedValueGroup O)) =
      (lab (Y.form (φ.toEquiv x)) : SignedValueGroup O) *
        signedValue O hO.out (rvJacobian O (X.label x) (Y.label (φ.toEquiv x)) J)
    rw [signedLabel_coe O hO.out (hX x), signedLabel_coe O hO.out (hY _), hform, map_mul]
  everywhere x := by
    change (((lab (X.form x)).2 : O.ValueGroupˣ) : O.ValueGroup) =
      ((lab (Y.form (φ.toEquiv x))).2 : O.ValueGroupˣ) *
        absGammaJacobian O (X.label x) (Y.label (φ.toEquiv x))
    rw [signedLabel_snd (hX x), signedLabel_snd (hY _)]
    exact φ.everywhere x

/-- `vrv` of a product of nonzero volume forms is the product of the `vrv`. -/
theorem FormedSet.prod_toGamma {k l : ℕ} (X : FormedSet (O := O) k (RV0 O))
    (Y : FormedSet (O := O) l (RV0 O)) (hX : ∀ x, X.form x ≠ 0) (hY : ∀ y, Y.form y ≠ 0) :
    (X.prod Y).toGamma = X.toGamma.prod Y.toGamma := by
  simp only [FormedSet.toGamma, FormedSet.prod]
  congr 1
  funext x
  exact signedLabel_mul' (hX _) (hY _)

/-- The volume form `vrv ∘ ω` of an object of `μRV` is definable. -/
theorem MuRVObject.definable_gammaForm {k : ℕ} (U : MuRVObject M₀ S k) :
    SortedDefinableOver M₀ S.carrier (gammaGraph fun x : U.carrier => lab (U.form x)) := by
  have hF : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => U.form x) = w ∘ Sum.inr} := U.form_graph
  -- coordinates `(x, s)` followed by `r = ω(x)`
  let pF : Fin U.arity ⊕ Fin 1 → (Fin U.arity ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ => Sum.inr 0)
  have h := isRVSet_project (M := M₀) (S := S)
    (isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) pF hF)
      (isRVSet_signedValue_eq (S := S) (I := (Fin U.arity ⊕ Fin 1) ⊕ Fin 1)
        (.inl (.inr 0)) (.inr 0)))
  unfold isRVSet at h
  convert h using 1
  ext a
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨fun _ => U.form x, ⟨x, hx, rfl⟩, ?_⟩
    change signedValue O hO.out (a .rv (.inr 0)) = signedValue O hO.out (U.form x)
    rw [hs, signedLabel_coe O hO.out (U.form_ne_zero x)]
  · rintro ⟨r, ⟨x, hx, hr⟩, hs⟩
    refine ⟨x, hx, ?_⟩
    change signedValue O hO.out (a .rv (.inr 0)) = signedValue O hO.out (r 0) at hs
    rw [hs, show r 0 = U.form x from (congrFun hr 0).symm,
      signedLabel_coe O hO.out (U.form_ne_zero x)]

/-- The object `(U, f, vrv ∘ ω)` of `μΓRV[k]`. -/
@[expose]
def MuRVObject.toGamma {k : ℕ} (U : MuRVObject M₀ S k) : MuGammaRVObject M₀ S k where
  toRVObject := U.toRVObject
  form x := lab (U.form x)
  form_graph := U.definable_gammaForm

theorem MuRVObject.isDoublyBounded_toGamma {k : ℕ} {U : MuRVObject M₀ S k}
    (h : U.IsDoublyBounded) : U.toGamma.IsDoublyBounded :=
  h

theorem MuRVObject.isomorphic_toGamma {k : ℕ} {U V : MuRVObject M₀ S k} (h : U.Isomorphic V) :
    U.toGamma.Isomorphic V.toGamma :=
  let ⟨φ⟩ := h
  ⟨φ.toGammaHom U.form_ne_zero V.form_ne_zero⟩

theorem MuRVObject.isProduct_toGamma {k l : ℕ} {U : MuRVObject M₀ S k}
    {V : MuRVObject M₀ S l} {W : MuRVObject M₀ S (k + l)}
    (h : Nonempty (FormedSet.RVHom M₀ S (U.data.prod V.data) W.data)) :
    Nonempty (FormedSet.GammaHom M₀ S (U.toGamma.data.prod V.toGamma.data) W.toGamma.data) := by
  obtain ⟨φ⟩ := h
  have hX : ∀ x, (U.data.prod V.data).form x ≠ 0 := fun _ =>
    mul_ne_zero (U.form_ne_zero _) (V.form_ne_zero _)
  have e : (U.data.prod V.data).toGamma = U.toGamma.data.prod V.toGamma.data :=
    FormedSet.prod_toGamma U.data V.data U.form_ne_zero V.form_ne_zero
  exact ⟨e ▸ φ.toGammaHom hX W.form_ne_zero⟩

theorem MuRVObject.isUnit_toGamma {U : MuRVObject M₀ S 0}
    (h : ∃ x, U.carrier = {x} ∧ ∀ y, U.form y = 1) :
    ∃ x, U.toGamma.carrier = {x} ∧ ∀ y, U.toGamma.form y = 1 := by
  obtain ⟨x, hx, h1⟩ := h
  refine ⟨x, hx, fun y => ?_⟩
  change lab (U.form y) = 1
  rw [h1 y, signedLabel_one]

variable (S) in
/-- **`K μRV[*] → K μΓRV[*]`**, `[(U, f, ω)] ↦ [(U, f, vrv ∘ ω)]`. -/
@[expose]
def muRVToGammaRV : (muRV M₀ S).Ring →+* (muGammaRV M₀ S).Ring :=
  GradedScissors.ringMap (muRV M₀ S) (muGammaRV M₀ S) (fun U => U.toGamma)
    (fun h => MuRVObject.isomorphic_toGamma h) id (fun h => MuRVObject.isUnit_toGamma h)
    (fun {_ U V W} h => by
      obtain ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, hV, hW⟩ := h
      exact ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, MuRVObject.isomorphic_toGamma hV,
        MuRVObject.isomorphic_toGamma hW⟩)
    (fun h => MuRVObject.isProduct_toGamma h)

theorem muRVToGammaRV_rcls {k : ℕ} (U : MuRVObject M₀ S k) :
    muRVToGammaRV S ((muRV M₀ S).rcls U) = (muGammaRV M₀ S).rcls U.toGamma := by
  simp [muRVToGammaRV, GradedScissors.ringMap, GradedScissors.rcls]

variable (S) in
/-- **`K μRV^db[*] → K μΓRV^db[*]`**, `[(U, f, ω)] ↦ [(U, f, vrv ∘ ω)]`. -/
@[expose]
def muRVdbToGamma : (muRVdb M₀ S).Ring →+* (muGammaRVdb M₀ S).Ring :=
  GradedScissors.ringMap (muRVdb M₀ S) (muGammaRVdb M₀ S) (fun U => ⟨U.1.toGamma, MuRVObject.isDoublyBounded_toGamma U.2⟩)
    (fun h => MuRVObject.isomorphic_toGamma h) id (fun h => MuRVObject.isUnit_toGamma h)
    (fun {_ U V W} h => by
      obtain ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, hV, hW⟩ := h
      exact ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, MuRVObject.isomorphic_toGamma hV,
        MuRVObject.isomorphic_toGamma hW⟩)
    (fun h => MuRVObject.isProduct_toGamma h)

theorem muRVdbToGamma_rcls {k : ℕ} (U : (muRVdb M₀ S).Obj k) :
    muRVdbToGamma S ((muRVdb M₀ S).rcls U) =
      (muGammaRVdb M₀ S).rcls ⟨U.1.toGamma, MuRVObject.isDoublyBounded_toGamma U.2⟩ := by
  simp [muRVdbToGamma, GradedScissors.ringMap, GradedScissors.rcls]

/-- The graph of the constant `RV`-volume form `1` on a definable set is definable. -/
theorem definable_unit_rvForm {k : ℕ} (U : RVObject M₀ S k) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun _ : U.carrier =>
        fun _ : Fin 1 => ((1 : RV0 O) : CanonicalSort O .rv)) := by
  have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
    (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin 1) U.definable)
    (isRVSet_eq_param (S := S) (I := Fin U.arity ⊕ Fin 1) (.inr 0) 1 one_mem_base)
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧ (fun _ : Fin 1 => (1 : RV0 O)) = a .rv ∘ Sum.inr) ↔
    a .rv ∘ Sum.inl ∈ U.carrier ∧ a .rv (.inr 0) = 1
  constructor
  · rintro ⟨x, hx, h1⟩
    exact ⟨hx ▸ x.property, (congrFun h1 0).symm⟩
  · rintro ⟨hx, h1⟩
    refine ⟨⟨_, hx⟩, rfl, funext fun j => ?_⟩
    rw [Fin.fin_one_eq_zero j]
    exact h1.symm

/-- `(U, f)` with the constant `RV`-volume form `1`, an object of `μRV[k]`. -/
@[expose]
def RVObject.withUnitForm {k : ℕ} (U : RVObject M₀ S k) : MuRVObject M₀ S k where
  toRVObject := U
  form _ := 1
  form_ne_zero _ := rv_one_ne_zero
  form_graph := definable_unit_rvForm U

/-- An object of `μΓRV` with the volume form `1` is `vrv` of its object with the `RV`-volume
form `1`. -/
theorem withUnitForm_toGamma {k : ℕ} (U : MuGammaRVObject M₀ S k) (h : ∀ x, U.form x = 1) :
    (RVObject.withUnitForm U.toRVObject).toGamma = U := by
  obtain ⟨U0, ω, hω⟩ := U
  have hf : (fun _ : U0.carrier => signedLabel O hO.out (1 : RV0 O)) = ω :=
    funext fun x => by rw [signedLabel_one]; exact (h x).symm
  change MuGammaRVObject.mk U0 (fun _ => signedLabel O hO.out (1 : RV0 O)) _ =
    MuGammaRVObject.mk U0 ω hω
  congr 1

end ToGamma

end IntegrationTCVF.Section3
