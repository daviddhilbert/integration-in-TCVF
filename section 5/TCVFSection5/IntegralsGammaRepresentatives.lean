module

public import TCVFSection5.Integrals
public import TCVFSection5.IntegralsGammaBaseLifts
public import TCVFSection5.IntegralsGammaFiberComparison
public import TCVFSection4.DiamondMorphisms
public import Section5.NestedGeneratedBases
public import Mathlib.Algebra.Module.Opposite
import all TCVFSection5.MainTheorems
import all TCVFSection5.Integrals
import all TCVFSection5.DefinableFunctions
import all TCVFSection5.DefFnRight
import all TCVFSection5.IntegralsPatterns
import all TCVFSection5.IntegralsAddition
import all TCVFSection5.IntegralsCongr
import all TCVFSection5.IntegralsBoundedAddition
import all TCVFSection5.ContractionComparison
import all TCVFSection5.IntegralsChangeVariables
import all TCVFSection5.IntegralsRealization
import TCVFSection5.IntegralsProper
import all TCVFSection5.MainTheoremsAux
import all TCVFSection4.GammaDiamond
import all TCVFSection4.DiamondComposition
import all TCVFSection5.IntegralsDiamondChange

/-!
Signed volume forms on definable families, with fiber classes and sharp charts.
Proper representatives use signed forms that are constant on field polydiscs.
-/


public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set
open scoped BigOperators Classical

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Γ₀" => WithZero (SignedValueGroup O)
local notation "sv" => signedValue O hO.out

local instance instPreorderTopologyGamma : TopologicalSpace K := Preorder.topology K

variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ} {A B : Set (Fin n → K)}


abbrev GammaIspQuotient (S : SortedSubstructure M₀) := (gammaIspRingCon S).Quotient
abbrev GammaIspDbQuotient (S : SortedSubstructure M₀) := (gammaIspDbRingCon S).Quotient

/-- Definition 5.30. The form graph is expressed using its pullback to RV. -/
structure DefFnGammaRep (S : SortedSubstructure M₀) (A : Set (Fin n → K)) where
  m : ℕ
  l : ℕ
  carrier : Set ((Fin n → K) × (Fin (m + l) → RV0 O))
  subset : ∀ x ∈ carrier, x.1 ∈ A
  definable : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ carrier)
  tag_ne_zero : ∀ x ∈ carrier, ∀ j : Fin l, x.2 (Fin.natAdd m j) ≠ 0
  finiteFibers : ∀ (a : Fin n → K) (y : Fin m → RV0 O),
    {t : Fin (m + l) → RV0 O | (a, t) ∈ carrier ∧ t ∘ Fin.castAdd l = y}.Finite
  form : carrier → Γ₀
  form_ne_zero : ∀ x, form x ≠ 0
  form_graph : MixedPred (O := O) (J := L) (P := P) S (fun v (t : Fin (m + l) ⊕ Fin 1 → RV0 O) =>
    ∃ h : (v, t ∘ Sum.inl) ∈ carrier, sv (t (.inr 0)) = form ⟨_, h⟩)

local notation "ΓRep" => DefFnGammaRep (L := L) (O := O) (P := P)
local notation "MP" => MixedPred (J := L) (O := O) (P := P)

/-- Signed-value equality on two RV coordinates. -/
theorem mixedPred_signedValue_eq {I R : Type} (i j : R) :
    MP S (fun (_ : I → K) (t : R → RV0 O) => sv (t i) = sv (t j)) :=
  DefFnRep.mixedOfRV (isRVSet_signedValue_eq i j)

/-- A multiplicative identity of signed values can be tested on RV representatives. -/
theorem mixedPred_signedValue_mul {I R : Type} (i j k : R) :
    MP S (fun (_ : I → K) (t : R → RV0 O) => sv (t k) = sv (t i) * sv (t j)) := by
  have hm := DefFnRep.mixedOfRV (I := I)
    (isRVSet_mul (S := S) (.inl i) (.inl j) (.inr () : R ⊕ Unit))
  refine (DefFnRep.mixedExistsRV (hm.and (mixedPred_signedValue_eq (.inl k) (.inr ())))).congr
    fun _ t => ?_
  change (∃ z : Unit → RV0 O, z () = t i * t j ∧ sv (t k) = sv (z ())) ↔ _
  constructor
  · rintro ⟨z, hz, hk⟩
    simpa only [hz, map_mul] using hk
  · intro hk
    exact ⟨fun _ => t i * t j, rfl, (map_mul sv _ _).symm ▸ hk⟩

namespace DefFnGammaRep

/-- The underlying family with constant RV form, for reuse of RV coordinate constructions. -/
@[expose] def unitForm (R : ΓRep S A) : DefFnRep (L := L) (O := O) (P := P) S A where
  m := R.m
  l := R.l
  carrier := R.carrier
  subset := R.subset
  definable := R.definable
  tag_ne_zero := R.tag_ne_zero
  finiteFibers := R.finiteFibers
  form _ := 1
  form_ne_zero _ := rv_one_ne_zero
  form_graph := (R.definable.comap id Sum.inl |>.and (DefFnRep.mixedRVOne (.inr 0))).congr
    fun _ _ => ⟨fun ⟨h, he⟩ => ⟨h, he.symm⟩, fun ⟨h, he⟩ => ⟨h, he.symm⟩⟩

@[expose] def fiberSet (R : ΓRep S A) (a : Fin n → K) :=
  R.unitForm.fiberSet a

@[expose] def fiberLe (R : ΓRep S A) (a : Fin n → K) :=
  R.unitForm.fiberLe a

theorem fiberComponent_graph (R : ΓRep S A) (a : Fin n → K) (i : ℕ) :
    SortedDefinableOver M₀ (baseAt S a).carrier
      (gammaGraph (fun x : ((R.fiberLe a).component i).carrier =>
        WithZero.unzero (R.form_ne_zero ⟨(a, x.val), x.property.1⟩))) := by
  let ω (x : R.fiberSet a) := WithZero.unzero (R.form_ne_zero ⟨(a, x.val), x.property⟩)
  have hω : SortedDefinableOver M₀ (baseAt S a).carrier (gammaGraph ω) := by
    let ρ : ∀ s, VRVars (Fin n) (Fin (R.m + R.l) ⊕ Fin 1) s →
        SumVariables (MixedVariables n Empty) (RVVariables (Fin (R.m + R.l) ⊕ Fin 1)) s
      | .vf => Sum.inl
      | .rv => Sum.inr
    obtain ⟨ψ, hψ⟩ := definable_scheme_at_fiber (fieldTupleAssignment (X := CanonicalSort O) a) _
      (SortedDefinableOver.pullback_relabel R.form_graph ρ)
    rw [IntegrationTCVF.Section3.DegreeZero.gammaGraph_eq]
    refine ⟨ψ, fun t => Iff.trans ?_ (hψ t)⟩
    change _ ↔ ∃ hx : (a, t .rv ∘ Sum.inl) ∈ R.carrier, sv (t .rv (.inr 0)) = R.form ⟨_, hx⟩
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, he.trans (WithZero.coe_unzero _)⟩,
      fun ⟨hx, he⟩ => ⟨hx, he.trans (WithZero.coe_unzero _).symm⟩⟩
  exact gammaGraph_restrict (fun _ hx => hx.1) ω hω ((R.fiberLe a).component i).definable

@[expose] def fiberComponent (R : ΓRep S A) (a : Fin n → K) (i : ℕ) :
    MuGammaRVObject M₀ (baseAt S a) i where
  toRVObject := (R.fiberLe a).component i
  form x := WithZero.unzero (R.form_ne_zero ⟨(a, x.val), x.property.1⟩)
  form_graph := R.fiberComponent_graph a i

@[expose] def fiberClass (R : ΓRep S A) (a : Fin n → K) :
    (muGammaRV M₀ (baseAt S a)).Semiring :=
  ∑ i : Fin (R.m + 1), (muGammaRV M₀ (baseAt S a)).cls (R.fiberComponent a i)

@[expose] def value (R : ΓRep S A) (a : Fin n → K) : GammaIspQuotient (L := L) (O := O) (P := P) (baseAt S a) :=
  (gammaIspRingCon (baseAt S a)).mk' (R.fiberClass a)

@[expose] def Equiv (R T : ΓRep S A) : Prop :=
  ∃ N : Set (Fin n → K), MixedPred (O := O) (J := L) (P := P) S (R := Empty) (fun v _ => v ∈ N) ∧
    VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n ∧ ∀ a ∈ A, a ∉ N → R.value a = T.value a

theorem equiv_of_value_eq {R T : ΓRep S A}
    (h : ∀ a : Fin n → K, R.value a = T.value a) : R.Equiv T :=
  ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty n, fun a _ _ => h a⟩

@[expose] def zero (S : SortedSubstructure M₀) (A : Set (Fin n → K)) : ΓRep S A where
  m := 0
  l := 0
  carrier := ∅
  subset _ h := h.elim
  definable := ⟨.falsum, fun _ => Iff.rfl⟩
  tag_ne_zero _ h := h.elim
  finiteFibers _ _ := Set.finite_empty.subset (fun _ h => h.1)
  form x := x.property.elim
  form_ne_zero x := x.property.elim
  form_graph := ⟨.falsum, fun _ => ⟨fun ⟨h, _⟩ => h, False.elim⟩⟩

/-- Replace the form on a given RV family by a signed form. -/
@[expose] def ofForm (U : DefFnRep (L := L) (O := O) (P := P) S A) (ω : U.carrier → Γ₀)
    (hn : ∀ x, ω x ≠ 0)
    (hg : MixedPred (O := O) (J := L) (P := P) S (fun v (t : Fin (U.m + U.l) ⊕ Fin 1 → RV0 O) =>
      ∃ h : (v, t ∘ Sum.inl) ∈ U.carrier, sv (t (.inr 0)) = ω ⟨_, h⟩)) :
    ΓRep S A where
  m := U.m
  l := U.l
  carrier := U.carrier
  subset := U.subset
  definable := U.definable
  tag_ne_zero := U.tag_ne_zero
  finiteFibers := U.finiteFibers
  form := ω
  form_ne_zero := hn
  form_graph := hg

end DefFnGammaRep

/-- Forget an RV form while keeping the underlying definable family. -/
@[expose] def DefFnRep.toGamma (R : DefFnRep (L := L) (O := O) (P := P) S A) : ΓRep S A :=
  DefFnGammaRep.ofForm R (fun x => sv (R.form x))
    (fun x => (map_ne_zero _).mpr (R.form_ne_zero x)) <| by
      let D := Fin (R.m + R.l) ⊕ Fin 1
      have hg := R.form_graph.comap id
        (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr : D → D ⊕ Fin 1)
      refine (DefFnRep.mixedExistsRV (hg.and
        (mixedPred_signedValue_eq (.inl (.inr 0)) (.inr 0)))).congr fun _ t => ?_
      change (∃ z : Fin 1 → RV0 O, (∃ h : (_, t ∘ Sum.inl) ∈ R.carrier, R.form ⟨_, h⟩ = z 0) ∧
        sv (t (.inr 0)) = sv (z 0)) ↔ _
      exact ⟨fun ⟨z, ⟨h, he⟩, hs⟩ => ⟨h, hs.trans (congrArg sv he.symm)⟩,
        fun ⟨h, he⟩ => ⟨fun _ => R.form ⟨_, h⟩, ⟨h, rfl⟩, he⟩⟩

theorem DefFnRep.toGamma_fiberComponent (R : DefFnRep (L := L) (O := O) (P := P) S A)
    (a : Fin n → K) (i : ℕ) :
    R.toGamma.fiberComponent a i = (R.fiberComponent a i).toGamma := by
  refine (MuGammaRVObject.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext fun x => ?_)⟩
  apply WithZero.coe_injective
  exact (WithZero.coe_unzero _).trans (signedLabel_coe O hO.out (R.form_ne_zero _)).symm

theorem DefFnGammaRep.exists_toGamma (I : MuVFInputs (O := O) (J := L) (P := P) S)
    (prep : PreparationInputs (L := L) (P := P) S) (G : GammaLiftInputs S) (R : ΓRep S A) :
    ∃ U : DefFnRep (L := L) (O := O) (P := P) S A, U.toGamma = R := by
  let ω (p : R.carrier) := WithZero.unzero (R.form_ne_zero p)
  have hω : MP S (fun v (t : Fin (R.m + R.l) ⊕ Fin 1 → RV0 O) =>
      ∃ h : (v, t ∘ Sum.inl) ∈ R.carrier, sv (t (.inr 0)) = (ω ⟨_, h⟩ : Γ₀)) :=
    R.form_graph.congr fun _ _ => exists_congr fun _ => by dsimp only [ω]; rw [WithZero.coe_unzero]
  obtain ⟨w, hw0, hw, hwgraph⟩ := exists_rvForm_of_mixedGammaForm I prep G R.carrier ω R.definable hω
  let U : DefFnRep (L := L) (O := O) (P := P) S A :=
    { m := R.m, l := R.l, carrier := R.carrier, subset := R.subset, definable := R.definable,
      tag_ne_zero := R.tag_ne_zero, finiteFibers := R.finiteFibers, form := w,
      form_ne_zero := hw0, form_graph := hwgraph.congr fun _ _ => exists_congr fun _ => eq_comm }
  refine ⟨U, ?_⟩
  have he : (fun p : R.carrier => sv (w p)) = R.form :=
    funext fun p => (hw p).trans (WithZero.coe_unzero _)
  cases R
  exact (DefFnGammaRep.mk.injEq ..).mpr ⟨rfl, rfl, HEq.rfl, heq_of_eq he⟩

namespace DefFnGammaRep

@[expose] def addForm (R T : ΓRep S A) (p : (R.unitForm.add T.unitForm).carrier) : Γ₀ :=
  if h : R.unitForm.addBranch (le_max_left R.m T.m) (le_max_left R.l T.l) 1 p.val.1 p.val.2
  then R.form ⟨_, h.1⟩ else T.form ⟨_, (p.property.resolve_left h).1⟩

private theorem addForm_left (R T : ΓRep S A) {p : (R.unitForm.add T.unitForm).carrier}
    (h : R.unitForm.addBranch (le_max_left R.m T.m) (le_max_left R.l T.l) 1 p.val.1 p.val.2) :
    R.addForm T p = R.form ⟨_, h.1⟩ :=
  dite_eq_left h

private theorem addForm_right (R T : ΓRep S A) {p : (R.unitForm.add T.unitForm).carrier}
    (h : T.unitForm.addBranch (le_max_right R.m T.m) (le_max_right R.l T.l)
      (rv O (-1)) p.val.1 p.val.2) :
    R.addForm T p = T.form ⟨_, h.1⟩ := by
  have hn (hl : R.unitForm.addBranch (le_max_left R.m T.m) (le_max_left R.l T.l)
      1 p.val.1 p.val.2) : False :=
    DefFnRep.rvNegOne_ne_one ((T.unitForm.addBranch_last h).symm.trans
      (R.unitForm.addBranch_last hl))
  exact dite_eq_right hn

theorem addForm_graph (R T : ΓRep S A) :
    MixedPred (O := O) (J := L) (P := P) S (fun v (t : Fin ((R.unitForm.add T.unitForm).m +
      (R.unitForm.add T.unitForm).l) ⊕ Fin 1 → RV0 O) =>
      ∃ h : (v, t ∘ Sum.inl) ∈ (R.unitForm.add T.unitForm).carrier,
        sv (t (.inr 0)) = R.addForm T ⟨_, h⟩) := by
  let hl := R.unitForm.addBranch (le_max_left R.m T.m) (le_max_left R.l T.l) 1
  let hr := T.unitForm.addBranch (le_max_right R.m T.m) (le_max_right R.l T.l) (rv O (-1))
  have hLeft := ((R.unitForm.addBranch_definable (le_max_left R.m T.m)
    (le_max_left R.l T.l) 1 DefFnRep.mixedRVOne).comap id Sum.inl).and
    (R.form_graph.comap id (Sum.map (R.unitForm.addIndex (le_max_left R.m T.m)
      (le_max_left R.l T.l)) id))
  have hRight := ((T.unitForm.addBranch_definable (le_max_right R.m T.m)
    (le_max_right R.l T.l) (rv O (-1)) DefFnRep.mixedRVNegOne).comap id Sum.inl).and
    (T.form_graph.comap id (Sum.map (T.unitForm.addIndex (le_max_right R.m T.m)
      (le_max_right R.l T.l)) id))
  refine (hLeft.or hRight).congr fun v t => ?_
  change ((hl v (t ∘ Sum.inl) ∧
      ∃ h : (v, R.unitForm.addDecode (le_max_left R.m T.m) (le_max_left R.l T.l)
        (t ∘ Sum.inl)) ∈ R.carrier, sv (t (.inr 0)) = R.form ⟨_, h⟩) ∨
    (hr v (t ∘ Sum.inl) ∧
      ∃ h : (v, T.unitForm.addDecode (le_max_right R.m T.m) (le_max_right R.l T.l)
        (t ∘ Sum.inl)) ∈ T.carrier, sv (t (.inr 0)) = T.form ⟨_, h⟩)) ↔ _
  constructor
  · rintro (⟨h₁, _, he⟩ | ⟨h₂, _, he⟩)
    · exact ⟨Or.inl h₁, he.trans (R.addForm_left T (p := ⟨(v, t ∘ Sum.inl), Or.inl h₁⟩) h₁).symm⟩
    · exact ⟨Or.inr h₂, he.trans (R.addForm_right T (p := ⟨(v, t ∘ Sum.inl), Or.inr h₂⟩) h₂).symm⟩
  · rintro ⟨h, he⟩
    by_cases h₁ : hl v (t ∘ Sum.inl)
    · exact Or.inl ⟨h₁, h₁.1, he.trans (R.addForm_left T h₁)⟩
    · have h₂ := h.resolve_left h₁
      exact Or.inr ⟨h₂, h₂.1, he.trans (R.addForm_right T h₂)⟩

@[expose] def add (R T : ΓRep S A) : ΓRep S A :=
  ofForm (R.unitForm.add T.unitForm) (R.addForm T)
    (fun p => by unfold addForm; split <;> exact form_ne_zero _ _) (R.addForm_graph T)

theorem _root_.IntegrationTCVF.Section5.DefFnRep.toGamma_add
    (R T : DefFnRep (L := L) (O := O) (P := P) S A) :
    (R.add T).toGamma = R.toGamma.add T.toGamma := by
  refine (DefFnGammaRep.mk.injEq ..).mpr ⟨rfl, rfl, HEq.rfl, heq_of_eq (funext fun p => ?_)⟩
  rcases p with ⟨⟨v, t⟩, h | h⟩
  · exact (congrArg sv (R.add_form_left T h)).trans
      (R.toGamma.addForm_left T.toGamma (p := ⟨(v,t), Or.inl h⟩) h).symm
  · exact (congrArg sv (R.add_form_right T h)).trans
      (R.toGamma.addForm_right T.toGamma (p := ⟨(v,t), Or.inr h⟩) h).symm

@[expose] def rightFiber {q d : ℕ} (R : ΓRep S A)
    (t : Fin ((R.m + q) + (R.l + d)) → RV0 O) : Fin (R.m + R.l) → RV0 O :=
  Fin.append (t ∘ Fin.castAdd (R.l + d) ∘ Fin.castAdd q)
    (t ∘ Fin.natAdd (R.m + q) ∘ Fin.castAdd d)

private theorem rightFiber_eq_comp {q d : ℕ} (R : ΓRep S A)
    (t : Fin ((R.m + q) + (R.l + d)) → RV0 O) :
    R.rightFiber t = t ∘ Fin.addCases (Fin.castAdd (R.l + d) ∘ Fin.castAdd q)
      (Fin.natAdd (R.m + q) ∘ Fin.castAdd d) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [rightFiber]

/-- Encode an arbitrary RV tuple by nonzero tags, distinguishing zero with a marker. -/
@[expose] def encodeScalar {d : ℕ} (t : Fin d → RV0 O) : Fin (d + d) → RV0 O :=
  Fin.append (fun j => if t j = 0 then 1 else t j)
    (fun j => if t j = 0 then rv O (-1) else 1)

@[expose] def decodeScalar {d : ℕ} (t : Fin (d + d) → RV0 O) : Fin d → RV0 O :=
  fun j => if t (Fin.natAdd d j) = 1 then t (Fin.castAdd d j) else 0

theorem encodeScalar_ne_zero {d : ℕ} (t : Fin d → RV0 O) (j : Fin (d + d)) :
    encodeScalar t j ≠ 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [encodeScalar, Fin.append_left]
    split
    · exact rv_one_ne_zero
    · assumption
  · simp only [encodeScalar, Fin.append_right]
    split
    · exact rv_neg_one_ne_zero
    · exact rv_one_ne_zero

@[expose] def rightTags {q d : ℕ} (R : ΓRep S A)
    (t : Fin ((R.m + q) + (R.l + d)) → RV0 O) : Fin d → RV0 O :=
  t ∘ Fin.natAdd (R.m + q) ∘ Fin.natAdd R.l

@[expose] def rightCarrier {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k) :
    Set ((Fin n → K) × (Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → RV0 O)) :=
  {p | let t := R.rightTags p.2
       (p.1, R.rightFiber p.2) ∈ R.carrier ∧
       t = encodeScalar (decodeScalar t : Fin W.arity → RV0 O) ∧
       ∃ hw : decodeScalar t ∈ W.carrier,
         p.2 ∘ Fin.castAdd (R.l + (W.arity + W.arity)) ∘ Fin.natAdd R.m = W.label ⟨_, hw⟩}

@[simp] theorem decodeScalar_encodeScalar {d : ℕ} (w : Fin d → RV0 O) :
    decodeScalar (encodeScalar w) = w := by
  funext j
  simp only [encodeScalar, decodeScalar, Fin.append_right, Fin.append_left]
  by_cases h : w j = 0 <;> simp [h, DefFnRep.rvNegOne_ne_one]

@[expose] def rightTuple {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → RV0 O :=
  Fin.append (Fin.append (t ∘ Fin.castAdd R.l) (W.label w))
    (Fin.append (t ∘ Fin.natAdd R.m) (encodeScalar w.val))

@[simp] theorem rightFiber_rightTuple {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    R.rightFiber (R.rightTuple W t w) = t := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp [rightFiber, rightTuple]

@[simp] theorem rightTags_rightTuple {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (t : Fin (R.m + R.l) → RV0 O) (w : W.carrier) :
    R.rightTags (R.rightTuple W t w) = encodeScalar w.val := by
  funext j
  simp [rightTags, rightTuple]

private theorem mixedPred_encodeScalar {I J : Type} {d : ℕ}
    (f : Fin d → J) (g : Fin (d + d) → J) :
    MP S (fun (_ : I → K) (u : J → RV0 O) => u ∘ g = encodeScalar (u ∘ f)) := by
  refine (MixedPred.iInter fun j : Fin (d + d) => ?_).congr fun _ _ => funext_iff.symm
  have hz (j : Fin d) := DefFnRep.mixedRVZero (S := S) (I := I) (f j)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine (((hz j).and (DefFnRep.mixedRVOne (g (Fin.castAdd d j)))).or
      ((hz j).not.and (MixedPred.eq_rv (g (Fin.castAdd d j)) (f j)))).congr fun _ t => ?_
    by_cases h : t (f j) = 0 <;> simp [encodeScalar, h]
  · refine (((hz j).and (DefFnRep.mixedRVNegOne (g (Fin.natAdd d j)))).or
      ((hz j).not.and (DefFnRep.mixedRVOne (g (Fin.natAdd d j))))).congr fun _ t => ?_
    simp only [encodeScalar, Fin.append_right, Function.comp_apply]
    by_cases h : t (f j) = 0 <;> simp [h]

theorem rightTuple_definable {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    {I J : Type} (f : Fin (R.m + R.l) → J) (g : Fin W.arity → J)
    (e : Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → J) :
    MP S (fun (_ : I → K) (u : J → RV0 O) =>
      ∃ hw : u ∘ g ∈ W.carrier, R.rightTuple W (u ∘ f) ⟨_, hw⟩ = u ∘ e) := by
  let d : ℕ := W.arity + W.arity
  have hs := MixedPred.iInter (fun j : Fin R.m => MixedPred.eq_rv (I := I) (S := S)
    (f (Fin.castAdd R.l j)) (e (Fin.castAdd (R.l + d) (Fin.castAdd k j))))
  have ht := MixedPred.iInter (fun j : Fin R.l => MixedPred.eq_rv (I := I) (S := S)
    (f (Fin.natAdd R.m j)) (e (Fin.natAdd (R.m + k) (Fin.castAdd d j))))
  have hW : isRVSet M₀ S {t : Fin W.arity ⊕ Fin k → RV0 O |
      ∃ w : W.carrier, w.val = t ∘ Sum.inl ∧ W.label w = t ∘ Sum.inr} := W.graph
  have hg := (DefFnRep.mixedOfRV (I := I) hW).comap id
    (Sum.elim g (e ∘ Fin.castAdd (R.l + d) ∘ Fin.natAdd R.m))
  have henc := mixedPred_encodeScalar (S := S) (I := I) g
    (e ∘ Fin.natAdd (R.m + k) ∘ Fin.natAdd R.l)
  refine (hs.and (ht.and (hg.and henc))).congr fun _ u => ?_
  change ((_ ∧ _ ∧
    (∃ w : W.carrier, w.val = u ∘ g ∧ W.label w = u ∘ e ∘
      Fin.castAdd (R.l + d) ∘ Fin.natAdd R.m) ∧ _) ↔ _)
  constructor
  · rintro ⟨hS, hT, ⟨w, hw, hL⟩, hE⟩
    refine ⟨hw ▸ w.property, funext fun j => ?_⟩
    have he : (⟨_, hw ▸ w.property⟩ : W.carrier) = w := Subtype.ext hw.symm
    rw [he]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) i
      · simpa only [rightTuple, Fin.append_left, Function.comp_apply] using hS r
      · simpa only [rightTuple, Fin.append_left, Fin.append_right, Function.comp_apply] using congrFun hL r
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) i
      · simpa only [rightTuple, Fin.append_left, Fin.append_right, Function.comp_apply] using hT r
      · simpa only [rightTuple, Fin.append_right, Function.comp_apply, hw] using (congrFun hE r).symm
  · rintro ⟨hw, he⟩
    refine ⟨fun j => ?_, fun j => ?_, ⟨⟨_, hw⟩, rfl, funext fun j => ?_⟩, funext fun j => ?_⟩
    · simpa only [d, rightTuple, Fin.append_left, Function.comp_apply] using
        congrFun he (Fin.castAdd (R.l + d) (Fin.castAdd k j))
    · simpa only [d, rightTuple, Fin.append_left, Fin.append_right, Function.comp_apply] using
        congrFun he (Fin.natAdd (R.m + k) (Fin.castAdd d j))
    · simpa only [d, rightTuple, Fin.append_left, Fin.append_right, Function.comp_apply] using
        congrFun he (Fin.castAdd (R.l + d) (Fin.natAdd R.m j))
    · simpa only [d, rightTuple, Fin.append_right, Function.comp_apply] using
        (congrFun he (Fin.natAdd (R.m + k) (Fin.natAdd R.l j))).symm

private theorem rightFamily_definable {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    {J : Type} (f : Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → J) (g : Fin W.arity → J) :
    MP S (fun v (u : J → RV0 O) => (v, R.rightFiber (u ∘ f)) ∈ R.carrier ∧
      R.rightTags (u ∘ f) = encodeScalar (u ∘ g) ∧
      ∃ hw : u ∘ g ∈ W.carrier,
        (u ∘ f) ∘ Fin.castAdd (R.l + (W.arity + W.arity)) ∘ Fin.natAdd R.m = W.label ⟨_, hw⟩) := by
  have hr : MP S (fun v (u : J → RV0 O) => (v, R.rightFiber (u ∘ f)) ∈ R.carrier) :=
    (R.definable.comap id (Fin.addCases (f ∘ Fin.castAdd _ ∘ Fin.castAdd _)
      (f ∘ Fin.natAdd _ ∘ Fin.castAdd _))).congr fun _ t => by
      rw [rightFiber_eq_comp]
      have he : (t ∘ Fin.addCases (f ∘ Fin.castAdd _ ∘ Fin.castAdd _)
          (f ∘ Fin.natAdd _ ∘ Fin.castAdd _)) =
          (t ∘ f) ∘ Fin.addCases (Fin.castAdd (R.l + (W.arity + W.arity)) ∘ Fin.castAdd k)
            (Fin.natAdd (R.m + k) ∘ Fin.castAdd (W.arity + W.arity)) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      rw [Function.comp_id, he]
  have hW : isRVSet M₀ S {t : Fin W.arity ⊕ Fin k → RV0 O |
      ∃ w : W.carrier, w.val = t ∘ Sum.inl ∧ W.label w = t ∘ Sum.inr} := W.graph
  have hg := (DefFnRep.mixedOfRV (I := Fin n) hW).comap id
    (Sum.elim g (f ∘ Fin.castAdd _ ∘ Fin.natAdd R.m))
  refine hr.and ((mixedPred_encodeScalar g _).and (hg.congr fun _ t => ?_))
  constructor
  · rintro ⟨w, hw, hl⟩
    exact ⟨hw ▸ w.property, hl.symm.trans (congrArg W.label (Subtype.ext hw))⟩
  · rintro ⟨hw, hl⟩
    exact ⟨⟨_, hw⟩, rfl, hl.symm⟩

theorem rightCarrier_definable {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ R.rightCarrier W) := by
  refine (DefFnRep.mixedExistsRV (R.rightFamily_definable W Sum.inl Sum.inr)).congr fun _ t => ?_
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨u, hf, he, hw, hl⟩
    have hu : decodeScalar (R.rightTags t) = u :=
      (congrArg decodeScalar he).trans (decodeScalar_encodeScalar u)
    subst u
    exact ⟨hf, he, hw, hl⟩
  · rintro ⟨hf, he, hw, hl⟩
    exact ⟨decodeScalar (R.rightTags t), hf, he, hw, hl⟩

theorem rightCarrier_finite {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (a : Fin n → K) (y : Fin (R.m + k) → RV0 O) :
    {t | (a, t) ∈ R.rightCarrier W ∧ t ∘ Fin.castAdd (R.l + (W.arity + W.arity)) = y}.Finite := by
  refine (((R.finiteFibers a (y ∘ Fin.castAdd k)).prod
    (W.finiteFibers (y ∘ Fin.natAdd R.m))).image
    (fun p => R.rightTuple W p.1 p.2)).subset ?_
  rintro t ⟨⟨hf, he, hw, hl⟩, hy⟩
  let w : W.carrier := ⟨decodeScalar (R.rightTags t), hw⟩
  refine ⟨(R.rightFiber t, w), ⟨⟨hf, ?_⟩, ?_⟩, ?_⟩
  · funext j
    simpa [rightFiber] using congrFun hy (Fin.castAdd k j)
  · exact hl.symm.trans (congrArg (· ∘ Fin.natAdd R.m) hy)
  · funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) i
      · simp [rightTuple, rightFiber]
      · simpa only [rightTuple, Fin.append_left, Fin.append_right, w, Function.comp_apply] using
          (congrFun hl r).symm
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) i
      · simp [rightTuple, rightFiber]
      · simpa only [rightTuple, Fin.append_right, rightTags, w, Function.comp_apply] using (congrFun he r).symm

theorem mem_rightCarrier {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    {a : Fin n → K} {t : Fin ((R.m + k) + (R.l + (W.arity + W.arity))) → RV0 O} :
    (a, t) ∈ R.rightCarrier W ↔
      ∃ (u : Fin (R.m + R.l) → RV0 O) (w : W.carrier), (a, u) ∈ R.carrier ∧ R.rightTuple W u w = t := by
  constructor
  · rintro ⟨hf, he, hw, hl⟩
    refine ⟨R.rightFiber t, ⟨decodeScalar (R.rightTags t), hw⟩, hf, ?_⟩
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) i
      · simp [rightTuple, rightFiber]
      · simpa only [rightTuple, Fin.append_left, Fin.append_right, Function.comp_apply] using
          (congrFun hl r).symm
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) i
      · simp [rightTuple, rightFiber]
      · simpa only [rightTuple, Fin.append_right, rightTags, Function.comp_apply] using (congrFun he r).symm
  · rintro ⟨u, w, hu, rfl⟩
    have hw : decodeScalar (R.rightTags (R.rightTuple W u w)) ∈ W.carrier := by
      simpa only [rightTags_rightTuple, decodeScalar_encodeScalar] using w.property
    refine ⟨by simpa only [rightFiber_rightTuple], ?_, hw, ?_⟩
    · simp only [rightTags_rightTuple, decodeScalar_encodeScalar]
    · have he : (⟨_, hw⟩ : W.carrier) = w :=
        Subtype.ext (by simp only [rightTags_rightTuple, decodeScalar_encodeScalar])
      rw [he]
      funext j
      simp [rightTuple]

@[expose] def rightForm {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    (p : R.rightCarrier W) : Γ₀ :=
  R.form ⟨_, p.property.1⟩ * (W.form ⟨_, p.property.2.2.choose⟩ : Γ₀)

theorem rightForm_rightTuple {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k)
    {a : Fin n → K} {u : Fin (R.m + R.l) → RV0 O} (hu : (a, u) ∈ R.carrier) (w : W.carrier) :
    R.rightForm W ⟨(a, R.rightTuple W u w), (R.mem_rightCarrier W).mpr ⟨u, w, hu, rfl⟩⟩ =
      R.form ⟨_, hu⟩ * (W.form w : Γ₀) := by
  unfold rightForm
  congr 2
  · exact Subtype.ext (Prod.ext rfl (rightFiber_rightTuple R W u w))
  · apply congrArg W.form
    apply Subtype.ext
    change decodeScalar (R.rightTags (R.rightTuple W u w)) = w.val
    rw [rightTags_rightTuple, decodeScalar_encodeScalar]

theorem rightForm_graph {k : ℕ} (R : ΓRep S A) (W : MuGammaRVObject M₀ S k) :
    MixedPred (O := O) (J := L) (P := P) S (fun v (t : Fin ((R.m + k) + (R.l + (W.arity + W.arity))) ⊕ Fin 1 → RV0 O) =>
      ∃ h : (v, t ∘ Sum.inl) ∈ R.rightCarrier W, sv (t (.inr 0)) = R.rightForm W ⟨_, h⟩) := by
  let D := Fin ((R.m + k) + (R.l + (W.arity + W.arity)))
  let Z := Fin W.arity ⊕ (Fin 1 ⊕ Fin 1)
  let i : D → (D ⊕ Fin 1) ⊕ Z := Sum.inl ∘ Sum.inl
  let g : Fin W.arity → (D ⊕ Fin 1) ⊕ Z := Sum.inr ∘ Sum.inl
  let jR : Fin 1 → (D ⊕ Fin 1) ⊕ Z := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let jW : Fin 1 → (D ⊕ Fin 1) ⊕ Z := Sum.inr ∘ Sum.inr ∘ Sum.inr
  have hW := W.form_graph
  rw [IntegrationTCVF.Section3.DegreeZero.gammaGraph_eq] at hW
  have hg := (DefFnRep.mixedOfRV (I := Fin n) hW).comap id (Sum.elim g jW)
  have hr := R.form_graph.comap id
    (Sum.elim (i ∘ Fin.addCases (Fin.castAdd _ ∘ Fin.castAdd _) (Fin.natAdd _ ∘ Fin.castAdd _)) jR)
  have h := (R.rightFamily_definable W i g).and
    (hr.and (hg.and (mixedPred_signedValue_mul (jR 0) (jW 0) (.inl (.inr 0)))))
  refine (DefFnRep.mixedExistsRV h).congr fun v t => ?_
  let p := (v, t ∘ Sum.inl)
  let q := R.rightFiber p.2
  let s := R.rightTags p.2
  change (∃ z : Z → RV0 O, ((v, q) ∈ R.carrier ∧ s = encodeScalar (z ∘ Sum.inl) ∧
      ∃ hw : z ∘ Sum.inl ∈ W.carrier,
        p.2 ∘ Fin.castAdd _ ∘ Fin.natAdd R.m = W.label ⟨_, hw⟩) ∧
      (∃ h : (v, (t ∘ Sum.inl) ∘ Fin.addCases (Fin.castAdd _ ∘ Fin.castAdd _)
        (Fin.natAdd _ ∘ Fin.castAdd _)) ∈ R.carrier, sv (z (.inr (.inl 0))) = R.form ⟨_, h⟩) ∧
      (∃ hw : z ∘ Sum.inl ∈ W.carrier, sv (z (.inr (.inr 0))) = (W.form ⟨_, hw⟩ : Γ₀)) ∧
      sv (t (.inr 0)) = sv (z (.inr (.inl 0))) * sv (z (.inr (.inr 0)))) ↔
    ∃ h : p ∈ R.rightCarrier W, sv (t (.inr 0)) = R.rightForm W ⟨_, h⟩
  rw [← R.rightFiber_eq_comp]
  constructor
  · rintro ⟨z, ⟨hy, he, hw, hl⟩, ⟨_, hR⟩, ⟨_, hW⟩, hm⟩
    have hd : decodeScalar s = z ∘ Sum.inl := by
      rw [he, decodeScalar_encodeScalar]
    have hc : p ∈ R.rightCarrier W := ⟨hy, he.trans (congrArg encodeScalar hd).symm,
      hd.symm ▸ hw, hl.trans (congrArg W.label (Subtype.ext hd.symm))⟩
    refine ⟨hc, hm.trans ?_⟩
    rw [hR, hW, rightForm]
    exact congrArg (fun w : W.carrier => R.form ⟨_, hy⟩ * (W.form w : Γ₀))
      (Subtype.ext hd.symm)
  · rintro ⟨hc, hm⟩
    let w : W.carrier := ⟨decodeScalar s, hc.2.2.choose⟩
    obtain ⟨r, hr⟩ := exists_signedValue_eq (WithZero.unzero (R.form_ne_zero ⟨_, hc.1⟩))
    obtain ⟨u, hu⟩ := exists_signedValue_eq (W.form w)
    let z : Z → RV0 O := Sum.elim w.val (Sum.elim (fun _ => r) (fun _ => u))
    exact ⟨z, ⟨hc.1, hc.2.1, w.property, hc.2.2.choose_spec⟩,
      ⟨hc.1, hr.trans (WithZero.coe_unzero _)⟩, ⟨w.property, hu⟩,
      hm.trans (congrArg₂ (· * ·) (hr.trans (WithZero.coe_unzero _)).symm hu.symm)⟩

/-- The scalar object is appended on the right, with all structural coordinates first. -/
@[expose] def smulObj {k : ℕ} (W : MuGammaRVObject M₀ S k) (R : ΓRep S A) :
    ΓRep S A where
  m := R.m + k
  l := R.l + (W.arity + W.arity)
  carrier := R.rightCarrier W
  subset _ h := R.subset _ h.1
  definable := R.rightCarrier_definable W
  tag_ne_zero p h := Fin.addCases
    (fun j => by simpa [rightFiber, Function.comp_def] using R.tag_ne_zero _ h.1 j)
    (fun j => by
      change R.rightTags p.2 j ≠ 0
      rw [h.2.1]
      exact encodeScalar_ne_zero _ _)
  finiteFibers := R.rightCarrier_finite W
  form := R.rightForm W
  form_ne_zero _ := mul_ne_zero (R.form_ne_zero _) WithZero.coe_ne_zero
  form_graph := R.rightForm_graph W


@[expose] def unpackPattern (R : ΓRep S A) (J : Finset (Fin R.m))
    (t : Fin (J.card + R.l) → RV0 O) : Fin (R.m + R.l) → RV0 O :=
  Fin.addCases (fun j => if h : j ∈ J then
    t (Fin.castAdd R.l ((J.orderIsoOfFin rfl).symm ⟨j, h⟩)) else 0)
    (t ∘ Fin.natAdd J.card)

@[expose] def patternCarrier (R : ΓRep S A) (J : Finset (Fin R.m)) :
    Set ((Fin n → K) × (Fin (J.card + R.l) → RV0 O)) :=
  {p | (p.1, R.unpackPattern J p.2) ∈ R.carrier ∧ ∀ j : Fin J.card, p.2 (Fin.castAdd R.l j) ≠ 0}

theorem patternCarrier_definable (R : ΓRep S A) (J : Finset (Fin R.m)) :
    MP S (fun v t => (v, t) ∈ R.patternCarrier J) := by
  exact MixedPred.of_set (R.unitForm.patternPair J).definable

theorem unpackPattern_tag (R : ΓRep S A) (J : Finset (Fin R.m))
    (t : Fin (J.card + R.l) → RV0 O) (j : Fin R.l) :
    R.unpackPattern J t (Fin.natAdd R.m j) = t (Fin.natAdd J.card j) :=
  Fin.addCases_right j

theorem patternCarrier_finite (R : ΓRep S A) (J : Finset (Fin R.m))
    (a : Fin n → K) (y : Fin J.card → RV0 O) :
    {t | (a, t) ∈ R.patternCarrier J ∧ t ∘ Fin.castAdd R.l = y}.Finite := by
  exact (R.unitForm.patternPair J).head.finite a y

theorem patternForm_graph (R : ΓRep S A) (J : Finset (Fin R.m)) :
    MP S (fun v (t : Fin (J.card + R.l) ⊕ Fin 1 → RV0 O) =>
      ∃ h : (v, t ∘ Sum.inl) ∈ R.patternCarrier J, sv (t (.inr 0)) = R.form ⟨_, h.1⟩) := by
  let i : Fin (J.card + R.l) → Fin (J.card + R.l) ⊕ Fin 1 := Sum.inl
  have hg := R.form_graph.comap id
    (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) :
      Fin (R.m + R.l) ⊕ Fin 1 → (Fin (J.card + R.l) ⊕ Fin 1) ⊕ Fin (R.m + R.l))
  refine ((DefFnRep.mixedExistsRV (hg.and (R.unitForm.unpackPattern_pred J i))).and
    (patternHead_pred (S := S) i)).congr fun v t => ?_
  change ((∃ u, (∃ h : (v, u) ∈ R.carrier, sv (t (.inr 0)) = R.form ⟨_, h⟩) ∧
    u = R.unpackPattern J (t ∘ Sum.inl)) ∧ _) ↔ _
  exact ⟨fun ⟨⟨_, ⟨h, he⟩, rfl⟩, hn⟩ => ⟨⟨h, hn⟩, he⟩,
    fun ⟨h, he⟩ => ⟨⟨_, ⟨h.1, he⟩, rfl⟩, h.2⟩⟩

/-- A chart with the zero structural coordinates removed. -/
@[expose] def patternPair (R : ΓRep S A) (J : Finset (Fin R.m)) : ΓRep S A where
  m := J.card
  l := R.l
  carrier := R.patternCarrier J
  subset _ h := R.subset _ h.1
  definable := R.patternCarrier_definable J
  tag_ne_zero p h j := R.unpackPattern_tag J p.2 j ▸ R.tag_ne_zero _ h.1 j
  finiteFibers := R.patternCarrier_finite J
  form p := R.form ⟨_, p.property.1⟩
  form_ne_zero _ := R.form_ne_zero _
  form_graph := R.patternForm_graph J

@[expose] def sharpPred (Q : ΓRep S A) (v : Fin (n + Q.m) → K)
    (t : Fin (Q.m + Q.l) → RV0 O) : Prop :=
  (v ∘ Fin.castAdd Q.m, t) ∈ Q.carrier ∧
    rv O ∘ v ∘ Fin.natAdd n = t ∘ Fin.castAdd Q.l

theorem sharpPred_definable (Q : ΓRep S A) : MP S Q.sharpPred := by
  refine ((Q.definable.comap (Fin.castAdd Q.m) id).and
    (MixedPred.iInter fun i : Fin Q.m =>
      mixedPred_rv_eq (S := S) (Fin.natAdd n i) (Fin.castAdd Q.l i))).congr ?_
  intro v t
  exact and_congr_right fun _ => ⟨fun h => funext fun i => (h i).symm,
    fun h i => (congrFun h i).symm⟩

/-- Lift the structural labels, keeping the form on the resulting points. -/
@[expose] def sharp (Q : ΓRep S A) : MuGammaVFObject M₀ S (n + Q.m) where
  rvArity := Q.m + Q.l
  carrier := {x | Q.sharpPred (x .vf) (x .rv)}
  definable := Q.sharpPred_definable.to_set
  dimension := vfDimension_le_arity _
  finiteFibers b := by
    refine (Q.finiteFibers (b ∘ Fin.castAdd Q.m) (rv O ∘ b ∘ Fin.natAdd n)).subset ?_
    intro t ht
    have h := (mem_mixedTuple_image_iff b t).mp ht
    exact ⟨h.1, h.2.symm⟩
  form x := WithZero.unzero (Q.form_ne_zero ⟨_, x.property.1⟩)
  form_graph := (definableRelation_of_mixedPred_rv
    (Q := fun v t r => Q.sharpPred v t ∧
      ∃ h : (v ∘ Fin.castAdd Q.m, t) ∈ Q.carrier, sv r = Q.form ⟨_, h⟩)
    ((Q.sharpPred_definable.comap id Sum.inl).and
      (Q.form_graph.comap (Fin.castAdd Q.m) id))).congr fun _ _ =>
        ⟨fun ⟨h, _, he⟩ => ⟨h, he.trans (WithZero.coe_unzero _).symm⟩,
          fun ⟨h, he⟩ => ⟨h, h.1, he.trans (WithZero.coe_unzero _)⟩⟩

theorem sharp_formExt_of_mem (R : ΓRep S A)
    {p : (Fin (n + R.m) → K) × (Fin (R.m + R.l) → RV0 O)}
    (hp : p ∈ fromSorted R.sharp.carrier) :
    MuGammaVFObject.formExt R.sharp p = R.form ⟨(p.1 ∘ Fin.castAdd R.m, p.2), hp.1⟩ := by
  rcases p with ⟨v, t⟩
  exact (gammaFormExt_eq R.sharp (mixedPoint v t) hp).trans (WithZero.coe_unzero _)

/-- Dropping the final form tag of the RV sharp chart gives the signed sharp chart. -/
private theorem sharp_tag_projection (R : ΓRep S A) (Q : ContractionPair S n (R.m + R.l) R.m)
    (hc : Q.carrier = R.carrier) (hf : ∀ p (hp : p ∈ Q.carrier), sv (Q.form p) = R.form ⟨p, hc ▸ hp⟩) :
    (BijOn (retainTags Fin.castSucc) (fromSorted Q.sharp.carrier) (fromSorted R.sharp.carrier)) ∧
      ∀ p ∈ fromSorted Q.sharp.carrier,
        MuGammaVFObject.formExt (MuVFObject.toGamma Q.sharp) p =
          MuGammaVFObject.formExt R.sharp (retainTags Fin.castSucc p) := by
  let d := R.m + R.l
  have hs (v : Fin (n + R.m) → K) (t : Fin (d + 1) → RV0 O) :
      (v, t) ∈ fromSorted Q.sharp.carrier ↔
        ((v ∘ Fin.castAdd R.m, Fin.init t) ∈ Q.carrier ∧
          Q.form (v ∘ Fin.castAdd R.m, Fin.init t) = t (Fin.last d)) ∧
        rv O ∘ v ∘ Fin.natAdd n = Fin.init t ∘ Fin.castAdd R.l := by
    change (v ∘ Fin.castAdd R.m ∈ vfFiber (IntegrationTCVF.Section4.formGraph Q.form '' Q.carrier) t ∧
      rv O ∘ v ∘ Fin.natAdd n = t ∘ Q.graphFamily.select) ↔ _
    rw [vfFiber_formGraph_image]
    have hlabel : t ∘ Q.graphFamily.select = Fin.init t ∘ Fin.castAdd R.l :=
      funext fun j => congrArg t (Fin.ext rfl)
    rw [hlabel]
    exact and_congr_left fun _ => and_congr_right fun _ =>
      ⟨fun h => congrFun h 0, fun h => funext fun j => (Fin.fin_one_eq_zero j).symm ▸ h⟩
  have hm : MapsTo (retainTags Fin.castSucc) (fromSorted Q.sharp.carrier) (fromSorted R.sharp.carrier) := by
    rintro ⟨v, t⟩ hp
    obtain ⟨⟨h, _⟩, h'⟩ := (hs v t).mp hp
    exact ⟨hc ▸ h, h'⟩
  refine ⟨⟨hm, ?_, ?_⟩, ?_⟩
  · rintro ⟨v, t⟩ hp ⟨v', t'⟩ hp' he
    obtain ⟨hv, ht⟩ := Prod.ext_iff.mp he
    change Fin.init t = Fin.init t' at ht
    change v = v' at hv
    subst v'
    have hw := ((hs v t).mp hp).1.2
    have hw' := ((hs v t').mp hp').1.2
    have he' : t (Fin.last d) = t' (Fin.last d) := hw.symm.trans (ht ▸ hw')
    refine Prod.ext rfl ?_
    exact (Fin.snoc_init_self t).symm.trans ((congrArg₂ (Fin.snoc (α := fun _ => RV0 O)) ht he').trans
      (Fin.snoc_init_self t'))
  · rintro ⟨v, t⟩ hp
    change R.sharpPred v t at hp
    let s := Fin.snoc (α := fun _ => RV0 O) t (Q.form (v ∘ Fin.castAdd R.m, t))
    have hinit : Fin.init s = t := Fin.init_snoc _ _
    refine ⟨(v, s), (hs v s).mpr ?_, Prod.ext rfl hinit⟩
    rw [hinit]
    exact ⟨⟨hc.symm ▸ hp.1, (Fin.snoc_last (α := fun _ => RV0 O) _ _).symm⟩, hp.2⟩
  · rintro ⟨v, t⟩ hp
    have hmem := (hs v t).mp hp
    calc
      _ = sv (MuVFObject.formExt Q.sharp (v, t)) := gammaFormExt_toGamma Q.sharp _ hp
      _ = sv (t (Fin.last d)) := congrArg sv (MuVFObject.formExt_of_mem Q.sharp hp)
      _ = sv (Q.form (v ∘ Fin.castAdd R.m, Fin.init t)) := congrArg sv hmem.1.2.symm
      _ = R.form ⟨_, hc ▸ hmem.1.1⟩ := hf _ hmem.1.1
      _ = _ := (R.sharp_formExt_of_mem (p := (v, Fin.init t)) (hm hp)).symm

theorem sharp_isomorphic_of_chart (I : MuVFInputs S) (R : ΓRep S A)
    (Q : ContractionPair S n (R.m + R.l) R.m) (hc : Q.carrier = R.carrier)
    (hf : ∀ p (hp : p ∈ Q.carrier), sv (Q.form p) = R.form ⟨p, hc ▸ hp⟩) :
    (MuVFObject.toGamma Q.sharp).Isomorphic R.sharp := by
  obtain ⟨hbij, hform⟩ := R.sharp_tag_projection Q hc hf
  let U := MuVFObject.toGamma Q.sharp
  let F := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    U.definable R.sharp.definable hbij.injOn hbij.image_eq (retainTags_graph _ U.definable)
  refine ⟨⟨F, ?_⟩⟩
  obtain ⟨N, hN, hk, hreg⟩ := I.reg F
  refine ⟨N, hN, hk, fun x hx => ⟨1, ?_, ?_⟩⟩
  · obtain ⟨V, hV, hxV, hval⟩ := (hreg x hx).1
    refine ⟨V, id, hV, hxV, fun a ha => ?_, 1, fun i j => ?_, Matrix.det_one⟩
    · obtain ⟨h, hrv⟩ := hval a ha
      exact ⟨h, hrv, rfl⟩
    · simpa only [id, Matrix.one_apply] using
        IntegrationTCVF.Section4.hasOrderDerivativeAt_update_coord (x.val .vf) i j
  · have hx' := (mem_fromSorted_iff x.val).mp (F.domain_subset x.property)
    have he := hform _ hx'
    change MuGammaVFObject.formExt U (x.val .vf, x.val .rv) =
      MuGammaVFObject.formExt R.sharp ((F.equiv x).val .vf, (F.equiv x).val .rv) at he
    rw [map_one, mul_one]
    exact ((gammaFormExt_eq U x.val (F.domain_subset x.property)).symm.trans
      he).trans (gammaFormExt_eq R.sharp (F.equiv x).val (F.range_subset (F.equiv x).property))

theorem sharp_isomorphic_of_chart_diamond {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R : ΓRep S A)
    (Q : ContractionPair S n (R.m + R.l) R.m) (hc : Q.carrier = R.carrier)
    (hf : ∀ p (hp : p ∈ Q.carrier), sv (Q.form p) = R.form ⟨p, hc ▸ hp⟩)
    (hQ : MuVFObject.IsProperInvariantObject Q.sharp)
    (hR : MuGammaVFObject.IsProperInvariantObject R.sharp) :
    (muGammaVFDiamond S).Iso (⟨MuVFObject.toGamma Q.sharp, MuVFObject.IsProperInvariantObject.toGamma cov hQ⟩)
      ⟨R.sharp, hR⟩ := by
  obtain ⟨hbij, hform⟩ := R.sharp_tag_projection Q hc hf
  exact ⟨retainTagsGammaDiamondStep cov Fin.castSucc hQ.1 hR.1 hbij.injOn hbij.image_eq hform⟩

private theorem sharp_mem_append (R : ΓRep S A) (a : Fin n → K) (x : Fin R.m → K)
    (t : Fin (R.m + R.l) → RV0 O) (hx : rv O ∘ x = t ∘ Fin.castAdd R.l) :
    (Fin.append a x, t) ∈ fromSorted R.sharp.carrier ↔ (a, t) ∈ R.carrier := by
  change R.sharpPred (Fin.append a x) t ↔ _
  unfold sharpPred
  have ha : Fin.append a x ∘ Fin.castAdd R.m = a := funext (Fin.append_left _ _)
  have hxr : rv O ∘ Fin.append a x ∘ Fin.natAdd n = rv O ∘ x :=
    funext fun j => congrArg (rv O) (Fin.append_right _ _ j)
  rw [ha, hxr, hx]
  exact and_iff_left rfl

private theorem append_mem_openPolydisc (R : ΓRep S A) {γ : O.ValueGroup}
    (hγ : γ ≠ 0) {a b : Fin n → K} (h : b ∈ openPolydisc O a γ) (x : Fin R.m → K) :
    Fin.append b x ∈ openPolydisc O (Fin.append a x) γ := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using h i
  · simp only [Fin.append_right, sub_self, map_zero]
    exact zero_lt_iff.mpr hγ

theorem properCarrier_of_sharp (R : ΓRep S A)
    (h : MuGammaVFObject.IsProperInvariantObject R.sharp) : IsProperInvariant O R.carrier := by
  classical
  have hchoose (t : Fin (R.m + R.l) → RV0 O) :
      ∃ x : Fin R.m → K, rv O ∘ x = t ∘ Fin.castAdd R.l := by
    choose x hx using fun j : Fin R.m => rv_surjective O (t (Fin.castAdd R.l j))
    exact ⟨x, funext hx⟩
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp h.1.bounded
  obtain ⟨δ, hδ, hdb⟩ := (isDoublyBoundedRV_iff _).mp h.1.doublyBounded
  obtain ⟨γ, hγ, hi⟩ := h.1.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩,
    γ, hγ, fun t => (isInvariant_const_iff hγ).mpr ?_⟩
  · rintro _ ⟨⟨a,t⟩, hp, rfl⟩ i
    obtain ⟨x, hx⟩ := hchoose t
    have hm := (R.sharp_mem_append a x t hx).mpr hp
    have he := hb _ ⟨(Fin.append a x, t), hm, rfl⟩ (Fin.castAdd R.m i)
    change O.valuation (Fin.append a x (Fin.castAdd R.m i)) ≤ β at he
    rwa [Fin.append_left] at he
  · rintro _ ⟨⟨a,t⟩, hp, rfl⟩ i
    obtain ⟨x, hx⟩ := hchoose t
    exact hdb _ ⟨(Fin.append a x, t), (R.sharp_mem_append a x t hx).mpr hp, rfl⟩ i
  · intro a ha b hb
    obtain ⟨x, hx⟩ := hchoose t
    exact (R.sharp_mem_append b x t hx).mp
      ((isInvariant_const_iff hγ).mp (hi t) _ ((R.sharp_mem_append a x t hx).mpr ha)
        (R.append_mem_openPolydisc hγ hb x))

theorem properForm_of_sharp (R : ΓRep S A)
    (h : MuGammaVFObject.IsProperInvariantObject R.sharp) :
    (∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a t (ha : (a,t) ∈ R.carrier) b,
      b ∈ openPolydisc O a γ → ∀ hb : (b,t) ∈ R.carrier,
      R.form ⟨(b,t), hb⟩ = R.form ⟨(a,t), ha⟩) ∧
    ∃ δ : Additive O.ValueGroupˣ, ∀ p : R.carrier,
      |Additive.ofMul (WithZero.unzero (R.form_ne_zero p)).2| ≤ δ := by
  classical
  have hchoose (t : Fin (R.m + R.l) → RV0 O) :
      ∃ x : Fin R.m → K, rv O ∘ x = t ∘ Fin.castAdd R.l := by
    choose x hx using fun j : Fin R.m => rv_surjective O (t (Fin.castAdd R.l j))
    exact ⟨x, funext hx⟩
  obtain ⟨⟨γ, hγ, hf⟩, δ, hd⟩ := h.2
  refine ⟨⟨γ, hγ, ?_⟩, δ, ?_⟩
  · intro a t ha b hb hm
    obtain ⟨x, hx⟩ := hchoose t
    have ha' := (R.sharp_mem_append a x t hx).mpr ha
    have hb' := (R.sharp_mem_append b x t hx).mpr hm
    have hh := hf _ ha' _ (R.append_mem_openPolydisc hγ hb x) hb'
    have hEq := (R.sharp_formExt_of_mem hb').symm.trans (hh.trans (R.sharp_formExt_of_mem ha'))
    simpa only [Function.comp_def, Fin.append_left] using hEq
  · rintro ⟨⟨a,t⟩, hp⟩
    obtain ⟨x, hx⟩ := hchoose t
    have hm := (R.sharp_mem_append a x t hx).mpr hp
    let p : R.carrier := ⟨(Fin.append a x ∘ Fin.castAdd R.m, t), hm.1⟩
    have he : p = ⟨(a,t), hp⟩ := Subtype.ext (Prod.ext (funext (Fin.append_left _ _)) rfl)
    have hbd : |Additive.ofMul (WithZero.unzero (R.form_ne_zero p)).2| ≤ δ :=
      hd ⟨mixedPoint (Fin.append a x) t, hm⟩
    exact he ▸ hbd

theorem sharp_proper_of_form (R : ΓRep S A) (h : IsProperInvariant O R.carrier)
    (hf : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a t (ha : (a,t) ∈ R.carrier) b,
      b ∈ openPolydisc O a γ → ∀ hb : (b,t) ∈ R.carrier,
      R.form ⟨(b,t), hb⟩ = R.form ⟨(a,t), ha⟩)
    (hd : ∃ δ : Additive O.ValueGroupˣ, ∀ p : R.carrier,
      |Additive.ofMul (WithZero.unzero (R.form_ne_zero p)).2| ≤ δ) :
    MuGammaVFObject.IsProperInvariantObject R.sharp := by
  obtain ⟨γ, hγ, hf⟩ := hf
  obtain ⟨δ, hd⟩ := hd
  refine ⟨isProperInvariant_pad h (Fin.castAdd R.l), ⟨γ, hγ, ?_⟩, δ, ?_⟩
  · rintro ⟨a,t⟩ ha b hb hb'
    exact (R.sharp_formExt_of_mem hb').trans
      ((hf _ t ha.1 _ (fun j => hb (Fin.castAdd R.m j)) hb'.1).trans
        (R.sharp_formExt_of_mem ha).symm)
  · intro p
    exact hd ⟨_, p.property.1⟩

theorem sharp_proper_of_rvChart {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R : ΓRep S A)
    (Q : ContractionPair S n (R.m + R.l) R.m) (hc : Q.carrier = R.carrier)
    (hf : ∀ p (hp : p ∈ Q.carrier), sv (Q.form p) = R.form ⟨p, hc ▸ hp⟩)
    (hQ : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form) :
    MuGammaVFObject.IsProperInvariantObject R.sharp := by
  apply R.sharp_proper_of_form (hc ▸ hQ.1)
  · obtain ⟨γ, hγ, hunif⟩ := hQ.2.exists_uniform cov
    refine ⟨γ, hγ, fun a t ha b hb hb' => ?_⟩
    let f := formValue Q.form
    have ha' : a ∈ fiberDom Q.carrier f t (f (a,t)).2 := ⟨hc.symm ▸ ha, rfl⟩
    obtain ⟨_, _, _, hinv, _⟩ := hunif t (f (a,t)).2 ⟨a, ha'⟩
    have hform : Q.form (b,t) = Q.form (a,t) :=
      congrFun ((isInvariant_const_iff hγ).mp hinv a ha' hb).2 0
    exact (hf _ (hc.symm ▸ hb')).symm.trans ((congrArg sv hform).trans (hf _ (hc.symm ▸ ha)))
  · obtain ⟨δ, hδ, hd⟩ := (isDoublyBoundedRV_iff _).mp hQ.2.doublyBounded_ran
    refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun p => ?_⟩
    have hp : p.val ∈ Q.carrier := hc.symm ▸ p.property
    have hω := hd _ ⟨formValue Q.form p.val, ⟨p.val, hp, rfl⟩, rfl⟩ 0
    change δ ≤ unsignedValue O (Q.form p.val) ∧ unsignedValue O (Q.form p.val) ≤ δ⁻¹ at hω
    have hl : WithZero.unzero (R.form_ne_zero p) = signedLabel O hO.out (Q.form p.val) := by
      apply WithZero.coe_injective
      exact (WithZero.coe_unzero _).trans ((hf _ hp).symm.trans
        (signedLabel_coe O hO.out (Q.nonzero _ hp)).symm)
    rw [hl]
    refine abs_le.mpr ⟨Units.val_le_val.mp ((signedLabel_snd (Q.nonzero _ hp)).symm ▸ hω.1), ?_⟩
    change (signedLabel O hO.out (Q.form p.val)).2 ≤ (Units.mk0 δ hδ)⁻¹
    apply Units.val_le_val.mp
    rw [Units.val_inv_eq_inv_val, signedLabel_snd (Q.nonzero _ hp)]
    exact hω.2

@[expose] def liftClass (R : ΓRep S A) : (muGammaVF S).Semiring :=
  ∑ J : Finset (Fin R.m), (muGammaVF S).cls (R.patternPair J).sharp

end DefFnGammaRep

local notation "ΓQ" => GammaIspQuotient (L := L) (O := O) (P := P)
local notation "ΓQdb" => GammaIspDbQuotient (L := L) (O := O) (P := P)

/-- Forget an RV form after passing to the ordinary blowup quotient. -/
@[expose] def ispQuotientToGamma (S : SortedSubstructure M₀) : IspQuotient S →+* ΓQ S :=
  (ispRingCon S).lift ((gammaIspRingCon S).mk'.comp (muRVToGammaSemiring S)) (by
    intro a b h
    change (gammaIspRingCon S).mk' (muRVToGammaSemiring S a) =
      (gammaIspRingCon S).mk' (muRVToGammaSemiring S b)
    apply (gammaIspRingCon S).eq.mpr
    unfold gammaIspRingCon
    exact RingCon.le_ringConGen _ _ ⟨a, b, h, rfl, rfl⟩)

/-- Forget an RV form after passing to the doubly bounded blowup quotient. -/
@[expose] def ispDbQuotientToGamma (S : SortedSubstructure M₀) :
    (ispDbRingCon S).Quotient →+* ΓQdb S :=
  (ispDbRingCon S).lift ((gammaIspDbRingCon S).mk'.comp (muRVdbToGammaSemiring S)) (by
    intro a b h
    change (gammaIspDbRingCon S).mk' (muRVdbToGammaSemiring S a) =
      (gammaIspDbRingCon S).mk' (muRVdbToGammaSemiring S b)
    apply (gammaIspDbRingCon S).eq.mpr
    unfold gammaIspDbRingCon
    exact RingCon.le_ringConGen _ _ ⟨a, b, h, rfl, rfl⟩)

theorem ispQuotientToGamma_cls {k : ℕ} (U : MuRVObject M₀ S k) :
    ispQuotientToGamma S ((ispRingCon S).mk' ((muRV M₀ S).cls U)) =
      (gammaIspRingCon S).mk' ((muGammaRV M₀ S).cls U.toGamma) := by
  change (gammaIspRingCon S).mk' (muRVToGammaSemiring S ((muRV M₀ S).cls U)) = _
  simp [muRVToGammaSemiring, GradedScissors.semiringMap, GradedScissors.cls]

theorem ispDbQuotientToGamma_cls {k : ℕ} (U : (muRVdb M₀ S).Obj k) :
    ispDbQuotientToGamma S ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls U)) =
      (gammaIspDbRingCon S).mk' ((muGammaRVdb M₀ S).cls (dbToGammaObj U)) := by
  change (gammaIspDbRingCon S).mk' (muRVdbToGammaSemiring S ((muRVdb M₀ S).cls U)) = _
  simp [muRVdbToGammaSemiring, GradedScissors.semiringMap, GradedScissors.cls, dbToGammaObj]

@[expose] def defFnGammaSetoid (I : VFDimensionInputs (J := L) (P := P) S)
    (A : Set (Fin n → K)) : Setoid (ΓRep S A) where
  r := DefFnGammaRep.Equiv
  iseqv :=
    ⟨fun _ => DefFnGammaRep.equiv_of_value_eq fun _ => rfl,
      fun ⟨B, hB, dB, h⟩ => ⟨B, hB, dB, fun a ha hn => (h a ha hn).symm⟩,
      fun ⟨B, hB, dB, h⟩ ⟨C, hC, dC, h'⟩ =>
        ⟨B ∪ C, hB.or hC, DefFnRep.exceptional_union I hB hC dB dC,
          fun a ha hn => (h a ha (fun hb => hn (Or.inl hb))).trans
            (h' a ha (fun hc => hn (Or.inr hc)))⟩⟩

abbrev DefFnGamma (I : VFDimensionInputs (J := L) (P := P) S) (A : Set (Fin n → K)) :=
  Quotient (defFnGammaSetoid I A)

/-- Properness is checked on each zero-pattern chart, using the Γ proper VF category. -/
structure DefFnGammaDiamondRep (S : SortedSubstructure M₀) (A : Set (Fin n → K))
    extends ΓRep S A where
  proper (J : Finset (Fin toDefFnGammaRep.m)) :
    MuGammaVFObject.IsProperInvariantObject (toDefFnGammaRep.patternPair J).sharp

local notation "ΓDRep" => DefFnGammaDiamondRep (L := L) (O := O) (P := P)

/-- The RV proper representative with its form forgotten to signed values. -/
@[expose] def DefFnDiamondRep.toGamma {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F)
    (R : DefFnDiamondRep (L := L) (O := O) (P := P) S A) : ΓDRep S A where
  toDefFnGammaRep := R.toDefFnRep.toGamma
  proper J := by
    let Z := R.toDefFnRep
    let Q := Z.patternPair J
    apply (Z.toGamma.patternPair J).sharp_proper_of_rvChart cov Q rfl ?_ (R.proper J)
    intro p hp
    exact congrArg sv (Z.patternPair_form_of_mem J p hp.1)

namespace DefFnGammaDiamondRep

private theorem form_controls (R : ΓDRep S A) :
    (∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a t (ha : (a,t) ∈ R.carrier) b,
      b ∈ openPolydisc O a γ → ∀ hb : (b,t) ∈ R.carrier,
      R.form ⟨(b,t), hb⟩ = R.form ⟨(a,t), ha⟩) ∧
    (∃ δ : Additive O.ValueGroupˣ, ∀ p : R.carrier,
      |Additive.ofMul (WithZero.unzero (R.form_ne_zero p)).2| ≤ δ) := by
  classical
  let U := R.toDefFnGammaRep
  choose γ hγ hloc using fun J => ((U.patternPair J).properForm_of_sharp (R.proper J)).1
  choose δ hδ using fun J => ((U.patternPair J).properForm_of_sharp (R.proper J)).2
  obtain ⟨J₀, _, hmin⟩ := Set.exists_min_image Set.univ γ (Set.finite_univ) ⟨∅, Set.mem_univ _⟩
  obtain ⟨d, hd⟩ := (Set.finite_range δ).bddAbove
  have hp (a : Fin n → K) (t : Fin (R.m + R.l) → RV0 O) (ha : (a,t) ∈ R.carrier) :
      let J := RVLeObject.support (t ∘ Fin.castAdd R.l)
      let w := U.unitForm.packPattern J t
      ∃ h : (a,w) ∈ (U.patternPair J).carrier, (U.patternPair J).form ⟨_,h⟩ = R.form ⟨_,ha⟩ := by
    dsimp only
    let J := RVLeObject.support (t ∘ Fin.castAdd R.l)
    let w := U.unitForm.packPattern J t
    have he : U.unpackPattern J w = t := U.unitForm.unpack_packPattern J t rfl
    have hm : (a,w) ∈ (U.patternPair J).carrier := by
      refine ⟨he.symm ▸ ha, fun j => ?_⟩
      change w (Fin.castAdd R.l j) ≠ 0
      have hpack : w (Fin.castAdd R.l j) = t (Fin.castAdd R.l (J.orderEmbOfFin rfl j)) :=
        Fin.append_left _ _ j
      rw [hpack]
      exact (RVLeObject.mem_support (y := t ∘ Fin.castAdd R.l)).mp (J.orderEmbOfFin_mem rfl j)
    exact ⟨hm, congrArg R.form (Subtype.ext (Prod.ext rfl he))⟩
  refine ⟨⟨γ J₀, hγ J₀, ?_⟩, d, ?_⟩
  · intro a t ha b hb hb'
    obtain ⟨p, ep⟩ := hp a t ha
    obtain ⟨q, eq⟩ := hp b t hb'
    exact eq.symm.trans ((hloc _ a _ p b (fun j => (hb j).trans_le (hmin _ (Set.mem_univ _) )) q).trans ep)
  · rintro ⟨⟨a,t⟩, h⟩
    obtain ⟨p, ep⟩ := hp a t h
    have he : WithZero.unzero ((U.patternPair _).form_ne_zero ⟨_, p⟩) =
        WithZero.unzero (R.form_ne_zero ⟨(a,t),h⟩) := by
      apply WithZero.coe_injective
      rwa [WithZero.coe_unzero, WithZero.coe_unzero]
    exact (he ▸ hδ _ ⟨_,p⟩).trans (hd (Set.mem_range_self _))

theorem proper_fiberComponent_doublyBounded (R : ΓDRep S A) (a : Fin n → K)
    (J : Finset (Fin R.m)) (i : ℕ) :
    ((R.toDefFnGammaRep.patternPair J).fiberComponent a i).IsDoublyBounded := by
  let Q := R.toDefFnGammaRep.patternPair J
  have hp := Q.properCarrier_of_sharp (R.proper J)
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hp.doublyBounded
  exact component_isDoublyBounded_of_labels (Q.fiberLe a) i hδ
    (fun x j => hb x.val ⟨(a, x.val), x.property, rfl⟩ (Fin.castAdd Q.l j))

@[expose] def fiberClass (R : ΓDRep S A) (a : Fin n → K) : (muGammaRVdb M₀ (baseAt S a)).Semiring :=
  ∑ J : Finset (Fin R.m), ∑ i : Fin (J.card + 1),
    (muGammaRVdb M₀ (baseAt S a)).cls
      ⟨(R.toDefFnGammaRep.patternPair J).fiberComponent a i, R.proper_fiberComponent_doublyBounded a J i⟩

@[expose] def value (R : ΓDRep S A) (a : Fin n → K) : ΓQdb (baseAt S a) :=
  (gammaIspDbRingCon (baseAt S a)).mk' (R.fiberClass a)

@[expose] def Equiv (R T : ΓDRep S A) : Prop :=
  ∃ N : Set (Fin n → K), MP S (R := Empty) (fun v _ => v ∈ N) ∧
    VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n ∧ ∀ a ∈ A, a ∉ N → R.value a = T.value a

theorem zero_proper (J : Finset (Fin (DefFnGammaRep.zero S A).m)) :
    MuGammaVFObject.IsProperInvariantObject ((DefFnGammaRep.zero S A).patternPair J).sharp := by
  let Q := (DefFnGammaRep.zero S A).patternPair J
  have hz : Q.carrier = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.1
  have hp := (properInvariantPair_empty (L := L) (P := P)
    (fun _ : (Fin n → K) × (Fin (J.card + Q.l) → RV0 O) => 1)).1
  exact Q.sharp_proper_of_form (hz.symm ▸ hp)
    ⟨1, one_ne_zero, fun _ _ ha => ha.1.elim⟩ ⟨0, fun p => p.property.1.elim⟩

@[expose] def zero (S : SortedSubstructure M₀) (A : Set (Fin n → K)) : ΓDRep S A :=
  ⟨DefFnGammaRep.zero S A, zero_proper⟩

theorem add_proper {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F) (R T : ΓDRep S A)
    (J : Finset (Fin (R.toDefFnGammaRep.add T.toDefFnGammaRep).m)) :
    MuGammaVFObject.IsProperInvariantObject
      ((R.toDefFnGammaRep.add T.toDefFnGammaRep).patternPair J).sharp := by
  let U := R.toDefFnGammaRep
  let V := T.toDefFnGammaRep
  let Q := (U.add V).patternPair J
  have hunit (W : ΓDRep S A) (I : Finset (Fin W.m)) :
      IsProperInvariantPair (L := L) (P := P) (W.toDefFnGammaRep.unitForm.patternPair I).carrier
        (W.toDefFnGammaRep.unitForm.patternPair I).form := by
    let E := W.toDefFnGammaRep.unitForm.patternPair I
    have hp := (W.toDefFnGammaRep.patternPair I).properCarrier_of_sharp (W.proper I)
    obtain ⟨γ, hγ, hInv⟩ := hp.radius
    apply E.proper_of_form_radius cov hp.bounded hp.doublyBounded
    refine ⟨γ, hγ, fun p hp b hb => ?_⟩
    have he : (b, p.2) ∈ E.carrier := (isInvariant_const_iff hγ).mp (hInv p.2) p.1 hp hb
    exact ⟨he, (W.toDefFnGammaRep.unitForm.patternPair_form_of_mem I _ he.1).trans
      (W.toDefFnGammaRep.unitForm.patternPair_form_of_mem I _ hp.1).symm⟩
  have hcarrier : IsProperInvariant O Q.carrier :=
    (DefFnRep.add_patternPair_proper cov U.unitForm V.unitForm (hunit R) (hunit T) J).1
  obtain ⟨⟨γ, hγ, hloc⟩, δ, hδ⟩ := R.form_controls
  obtain ⟨⟨γ', hγ', hloc'⟩, δ', hδ'⟩ := T.form_controls
  apply Q.sharp_proper_of_form hcarrier
  · refine ⟨min γ γ', (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hγ')).ne', ?_⟩
    intro a t ha b hb hb'
    let u := (U.add V).unpackPattern J t
    change U.addForm V ⟨(b,u), hb'.1⟩ = U.addForm V ⟨(a,u), ha.1⟩
    rcases (ha.1 : _ ∨ _) with h | h
    · rcases (hb'.1 : _ ∨ _) with h' | h'
      · rw [U.addForm_left V h', U.addForm_left V h]
        exact hloc _ _ h.1 _ (fun j => (hb j).trans_le (min_le_left _ _)) h'.1
      · exact (DefFnRep.rvNegOne_ne_one ((V.unitForm.addBranch_last h').symm.trans
          (U.unitForm.addBranch_last h))).elim
    · rcases (hb'.1 : _ ∨ _) with h' | h'
      · exact (DefFnRep.rvNegOne_ne_one ((V.unitForm.addBranch_last h).symm.trans
          (U.unitForm.addBranch_last h'))).elim
      · rw [U.addForm_right V h', U.addForm_right V h]
        exact hloc' _ _ h.1 _ (fun j => (hb j).trans_le (min_le_right _ _)) h'.1
  · refine ⟨max δ δ', fun p => ?_⟩
    rcases (p.property.1 : _ ∨ _) with h | h
    · have he := U.addForm_left V (p := ⟨_, p.property.1⟩) h
      have he' : WithZero.unzero (Q.form_ne_zero p) =
          WithZero.unzero (U.form_ne_zero ⟨_, h.1⟩) := WithZero.coe_injective (by
        rw [WithZero.coe_unzero, WithZero.coe_unzero]
        exact he)
      exact he'.symm ▸ (hδ ⟨_, h.1⟩).trans (le_max_left _ _)
    · have he := U.addForm_right V (p := ⟨_, p.property.1⟩) h
      have he' : WithZero.unzero (Q.form_ne_zero p) =
          WithZero.unzero (V.form_ne_zero ⟨_, h.1⟩) := WithZero.coe_injective (by
        rw [WithZero.coe_unzero, WithZero.coe_unzero]
        exact he)
      exact he'.symm ▸ (hδ' ⟨_, h.1⟩).trans (le_max_right _ _)

@[expose] def add {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F)
    (R T : ΓDRep S A) : ΓDRep S A :=
  ⟨R.toDefFnGammaRep.add T.toDefFnGammaRep, add_proper cov R T⟩

@[expose] def liftClass (R : ΓDRep S A) : (muGammaVFDiamond S).Semiring :=
  ∑ J : Finset (Fin R.m), (muGammaVFDiamond S).cls
    ⟨(R.toDefFnGammaRep.patternPair J).sharp, R.proper J⟩

end DefFnGammaDiamondRep

@[expose] def gammaDiamondSetoid (S : SortedSubstructure M₀) (A : Set (Fin n → K)) :
    Setoid (ΓDRep S A) :=
  Setoid.ker (fun R => fun a : A => R.value a.val)

abbrev DefFnGammaDiamond (S : SortedSubstructure M₀) (A : Set (Fin n → K)) :=
  Quotient (gammaDiamondSetoid S A)

local notation "ΓDFn" => DefFnGammaDiamond (L := L) (O := O) (P := P)
local notation "ΓFn" => DefFnGamma (L := L) (O := O) (P := P)

@[expose] def DefFnGammaDiamond.value (f : ΓDFn S A) (a : A) : ΓQdb (baseAt S a.val) :=
  Quotient.liftOn f (fun R => R.value a.val) (fun _ _ h => congrFun h a)

theorem DefFnGammaDiamond.ext {f g : ΓDFn S A} (h : ∀ a, f.value a = g.value a) : f = g := by
  revert h
  refine Quotient.inductionOn₂ f g fun _ _ h => ?_
  exact Quotient.sound (funext h)

end IntegrationTCVF.Section5
