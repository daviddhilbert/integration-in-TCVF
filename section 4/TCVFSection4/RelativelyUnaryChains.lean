module

public import TCVFSection4.DiamondCategories
public import TCVFSection4.LiftJacobian
public import TCVFSection4.BijectionLift
public import TCVFSection4.ResidueDifferential
public import TCVFSection4.RelativelyUnaryRV
public import TCVFSection4.NormalizedJacobianChain
import TCVFSection3.VFProducts
import TCVFSection4.LiftMorphisms
import Section5.UnaryFactorizationInduction
import Section5.MixedFiberFiniteness

/-!
# Definition 4.21 and Lemma 4.22 · Relatively unary chains

Definition 4.21 for objects in `RV`: a map of points is relatively unary in the `i`-th coordinate of
the labels if it fixes the other label coordinates (`IsRelativelyUnaryLabels`); a map fixing all
label coordinates is allowed as a step as well (so that `k = 0` is covered). For objects in `VF`:
the essential bijection fixes the other field coordinates (`EssentialBijection.IsRelativelyUnary`).

`MuRVObject.UnaryChain Q U V Φ`: `Φ` is a composite of relatively unary morphisms of `μRV[k]`
through objects satisfying `Q` (`Q := MuRVObject.IsDoublyBounded` for `μRV^db[k]`).
`RVObject.UnaryChain` does the same for `RV[k]` and `MuVFObject.UnaryChain` for `μVF[k]`.
`EssentialBijection.UnaryChain` is the version for essential bijections between sets with
`k` field coordinates, compared by agreement off definable sets of `VF`-dimension less
than `k` (Remark 3.5). The unmeasured category `VF[k]` uses actual definable bijections.
Its factorization theorems are `lemma_4_22_vf_unmeasured` and `lemma_4_22_vf_unmeasured_padded`
in `UnmeasuredFactorization`.

**Lemma 4.22**: `lemma_4_22_muRV`, `lemma_4_22_muRVdb`, `lemma_4_22_rv`, `lemma_4_22_rvdb`,
`lemma_4_22_muVF`, `lemma_4_22_vf`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ### Definition 4.21 -/

/-- **Definition 4.21** for objects in `RV`: `Φ` fixes every label coordinate except the `i`-th, or
fixes all label coordinates. -/
@[expose]
def IsRelativelyUnaryLabels {S : SortedSubstructure M₀} {k : ℕ} {U V : RVObject M₀ S k}
    (Φ : U.carrier → V.carrier) : Prop :=
  (∃ i : Fin k, ∀ x, ∀ j, j ≠ i → V.label (Φ x) j = U.label x j) ∨ ∀ x, V.label (Φ x) = U.label x

/-- **Definition 4.21** for objects in `VF`: the essential bijection fixes every field coordinate
except the `i`-th on its domain, or fixes all field coordinates. -/
@[expose]
def EssentialBijection.IsRelativelyUnary {S : SortedSubstructure M₀} {k r r' : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {D' : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    (F : EssentialBijection (M := M₀) (S := S) k D D') : Prop :=
  (∃ i : Fin k, ∀ x : F.domain, ∀ j, j ≠ i → (F.equiv x).val .vf j = x.val .vf j) ∨
    ∀ x : F.domain, (F.equiv x).val .vf = x.val .vf

/-! ### Composites -/

/-- Composites of relatively unary morphisms of `μRV[k]` through objects satisfying `Q`. -/
inductive MuRVObject.UnaryChain {S : SortedSubstructure M₀} {k : ℕ}
    (Q : MuRVObject M₀ S k → Prop) :
    (U V : MuRVObject M₀ S k) → (U.carrier → V.carrier) → Prop
  | step {U V : MuRVObject M₀ S k} (hU : Q U) (hV : Q V) (F : U.Hom V)
      (hF : IsRelativelyUnaryLabels (U := U.toRVObject) (V := V.toRVObject) F.toEquiv) :
      MuRVObject.UnaryChain Q U V F.toEquiv
  | comp {U V W : MuRVObject M₀ S k} {Φ : U.carrier → V.carrier} {Ψ : V.carrier → W.carrier} :
      MuRVObject.UnaryChain Q U V Φ → MuRVObject.UnaryChain Q V W Ψ →
        MuRVObject.UnaryChain Q U W (Ψ ∘ Φ)

/-- Composites of relatively unary morphisms of `RV[k]` (definable bijections) through objects
satisfying `Q`. -/
inductive RVObject.UnaryChain {S : SortedSubstructure M₀} {k : ℕ} (Q : RVObject M₀ S k → Prop) :
    (U V : RVObject M₀ S k) → (U.carrier → V.carrier) → Prop
  | step {U V : RVObject M₀ S k} (hU : Q U) (hV : Q V) (e : U.carrier ≃ V.carrier)
      (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
      (hF : IsRelativelyUnaryLabels (U := U) (V := V) e) : RVObject.UnaryChain Q U V e
  | comp {U V W : RVObject M₀ S k} {Φ : U.carrier → V.carrier} {Ψ : V.carrier → W.carrier} :
      RVObject.UnaryChain Q U V Φ → RVObject.UnaryChain Q V W Ψ → RVObject.UnaryChain Q U W (Ψ ∘ Φ)

/-- Composites of relatively unary morphisms of `μVF[k]`, up to the congruence of Remark 3.5. -/
inductive MuVFObject.UnaryChain {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ} :
    (𝒜 ℬ : MuVFObject M₀ S k) → 𝒜.Hom ℬ → Prop
  | step {𝒜 ℬ : MuVFObject M₀ S k} (F : 𝒜.Hom ℬ)
      (hF : EssentialBijection.IsRelativelyUnary F.toEssential) :
      MuVFObject.UnaryChain I 𝒜 ℬ F
  | comp {𝒜 ℬ 𝒞 : MuVFObject M₀ S k} {F : 𝒜.Hom ℬ} {G : ℬ.Hom 𝒞} :
      MuVFObject.UnaryChain I 𝒜 ℬ F → MuVFObject.UnaryChain I ℬ 𝒞 G →
        MuVFObject.UnaryChain I 𝒜 𝒞 (MuVFObject.Hom.comp I F G)
  | congr {𝒜 ℬ : MuVFObject M₀ S k} {F G : 𝒜.Hom ℬ} :
      MuVFObject.UnaryChain I 𝒜 ℬ F → F.toEssential.Congruent G.toEssential →
        MuVFObject.UnaryChain I 𝒜 ℬ G

/-- Composites of relatively unary essential bijections between sets with `k` field
coordinates, up to agreement off definable sets of `VF`-dimension less than `k` (Remark 3.5). -/
inductive EssentialBijection.UnaryChain {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    {k : ℕ} : {r r' : ℕ} →
      (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))) →
      (D' : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))) →
      SortedDefinableOver M₀ S.carrier D → SortedDefinableOver M₀ S.carrier D' →
      EssentialBijection (M := M₀) (S := S) k D D' → Prop
  | step {r r' : ℕ} {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
      {D' : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
      (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
      (F : EssentialBijection (M := M₀) (S := S) k D D')
      (hF : EssentialBijection.IsRelativelyUnary F) :
      EssentialBijection.UnaryChain I D D' hD hD' F
  | comp {r r' r'' : ℕ} {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
      {D' : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
      {D'' : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r'')))}
      {hD : SortedDefinableOver M₀ S.carrier D} {hD' : SortedDefinableOver M₀ S.carrier D'}
      {hD'' : SortedDefinableOver M₀ S.carrier D''}
      {F : EssentialBijection (M := M₀) (S := S) k D D'}
      {G : EssentialBijection (M := M₀) (S := S) k D' D''} :
      EssentialBijection.UnaryChain I D D' hD hD' F →
      EssentialBijection.UnaryChain I D' D'' hD' hD'' G →
        EssentialBijection.UnaryChain I D D'' hD hD'' (EssentialBijection.comp I hD hD' hD'' F G)
  | congr {r r' : ℕ} {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
      {D' : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
      {hD : SortedDefinableOver M₀ S.carrier D} {hD' : SortedDefinableOver M₀ S.carrier D'}
      {F G : EssentialBijection (M := M₀) (S := S) k D D'} :
      EssentialBijection.UnaryChain I D D' hD hD' F → F.Congruent G →
        EssentialBijection.UnaryChain I D D' hD hD' G

/-- A definable mixed bijection is built from field-fixed or relatively unary steps. -/
private inductive VFGraphChain {S : SortedSubstructure M₀} {k : ℕ} :
    {r r' : ℕ} → {A : MixedCarrier (CanonicalSort O) k (Fin r)} →
      {B : MixedCarrier (CanonicalSort O) k (Fin r')} → MixedGraphIso M₀ S A B → Prop
  | step {r r' : ℕ} {A : MixedCarrier (CanonicalSort O) k (Fin r)}
      {B : MixedCarrier (CanonicalSort O) k (Fin r')}
      (f : MixedGraphIso M₀ S A B)
      (h : (∃ i : Fin k, FixesOutside f {i}) ∨ FixesOutside f ∅) : VFGraphChain f
  | trans {r r' r'' : ℕ} {A : MixedCarrier (CanonicalSort O) k (Fin r)}
      {B : MixedCarrier (CanonicalSort O) k (Fin r')}
      {C : MixedCarrier (CanonicalSort O) k (Fin r'')}
      {f : MixedGraphIso M₀ S A B} {g : MixedGraphIso M₀ S B C} :
      VFGraphChain f → VFGraphChain g → VFGraphChain (f.trans g)

section VFGraphFactorization

local notation "X" => CanonicalSort O
local notation "Point[" k ", " I "]" => SortedAssignment X (MixedVariables k I)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem mixed_assignment_ext {k : ℕ} {I : Type} {x y : Point[k, I]}
    (hv : x .vf = y .vf) (hr : x .rv = y .rv) : x = y :=
  mixedTuple_injective (Prod.ext hv hr)

private def vfGraphRefl {S : SortedSubstructure M₀} {k : ℕ} {I : Type} [Finite I]
    {A : MixedCarrier X k I} (hA : SortedDefinableOver M₀ S.carrier A) :
    MixedGraphIso M₀ S A A :=
  ⟨Equiv.refl _, (DefinableRelation.diagonal.inter_left hA).congr fun _ _ =>
    ⟨fun ⟨e, h⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨e, h⟩⟩⟩

private abbrev unaryGraph {S : SortedSubstructure M₀} {k : ℕ} {I J : Type}
    {A : MixedCarrier X k I} {B : MixedCarrier X k J} (f : MixedGraphIso M₀ S A B) : Prop :=
  (∃ i : Fin k, FixesOutside f {i}) ∨ FixesOutside f ∅

/-- A chain of mixed isomorphisms whose RV coordinates have arbitrary finite index types. -/
private inductive VFGraphChainAux {S : SortedSubstructure M₀} {k : ℕ} :
    {I J : Type} → {A : MixedCarrier X k I} → {B : MixedCarrier X k J} →
    MixedGraphIso M₀ S A B → Prop
  | step {I J : Type} [Finite I] [Finite J] {A : MixedCarrier X k I} {B : MixedCarrier X k J}
      (f : MixedGraphIso M₀ S A B) (hf : unaryGraph f) : VFGraphChainAux f
  | trans {I J R : Type} [Finite I] [Finite J] [Finite R] {A : MixedCarrier X k I}
      {B : MixedCarrier X k J} {C : MixedCarrier X k R}
      {f : MixedGraphIso M₀ S A B} {g : MixedGraphIso M₀ S B C}
      (hf : VFGraphChainAux f) (hg : VFGraphChainAux g) : VFGraphChainAux (f.trans g)

private theorem VFGraphChainAux.symm {S : SortedSubstructure M₀} {k : ℕ} {I J : Type}
    {A : MixedCarrier X k I} {B : MixedCarrier X k J} {f : MixedGraphIso M₀ S A B}
    (h : VFGraphChainAux f) : VFGraphChainAux f.symm := by
  induction h with
  | step f h =>
    have inv {C : Finset (Fin k)} (hf : FixesOutside f C) : FixesOutside f.symm C := by
      intro b i hi
      simpa only [MixedGraphIso.symm_apply, Equiv.apply_symm_apply] using
        (hf (f.equiv.symm b) i hi).symm
    exact .step _ (h.imp (fun ⟨i, hi⟩ => ⟨i, inv hi⟩) inv)
  | trans _ _ hf hg =>
    convert VFGraphChainAux.trans hg hf using 1
    exact MixedGraphIso.ext fun _ => rfl

private def padRV {k : ℕ} {I J : Type} (a b : RV0 O) (x : Point[k, I]) :
    Point[k, Unit ⊕ (I ⊕ J)] :=
  mixedAssignment (x .vf) (Sum.elim (fun _ => a) (Sum.elim (x .rv) (fun _ => b)))

private def padRVRight {k : ℕ} {I J : Type} (a b : RV0 O) (x : Point[k, J]) :
    Point[k, Unit ⊕ (I ⊕ J)] :=
  mixedAssignment (x .vf) (Sum.elim (fun _ => b) (Sum.elim (fun _ => a) (x .rv)))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem padRV_injective {k : ℕ} {I J : Type} (a b : RV0 O) :
    Function.Injective (padRV (k := k) (I := I) (J := J) a b) :=
  fun _ _ h => mixed_assignment_ext (congrFun h .vf)
    (funext fun i => congrFun (congrFun h .rv) (.inr (.inl i)))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem padRVRight_injective {k : ℕ} {I J : Type} (a b : RV0 O) :
    Function.Injective (padRVRight (k := k) (I := I) (J := J) a b) :=
  fun _ _ h => mixed_assignment_ext (congrFun h .vf)
    (funext fun j => congrFun (congrFun h .rv) (.inr (.inr j)))

/-- Copying RV coordinates or filling them with parameters gives a definable graph. -/
private theorem rvCoordinateGraph {S : SortedSubstructure M₀} {k : ℕ} {I W : Type} [Finite W]
    (p : W → I ⊕ S.carrier .rv) :
    DefinableRelation M₀ S.carrier fun (x : Point[k, I]) (y : Point[k, W]) =>
      mixedAssignment (x .vf) (fun j => Sum.elim (x .rv) Subtype.val (p j)) = y := by
  let V := SumVariables (MixedVariables k I) (MixedVariables k W)
  have hv := SortedDefinableOver.iInter fun i : Fin k =>
    SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := V) .vf (.inl i) (.inr i)
  have hr (j : W) : DefinableRelation M₀ S.carrier fun (x : Point[k, I]) (y : Point[k, W]) =>
      y .rv j = Sum.elim (x .rv) Subtype.val (p j) := by
    unfold DefinableRelation
    cases p j
    · exact SortedDefinableOver.coordinate_eq (Var := V) .rv (.inr j) (.inl _)
    · exact SortedDefinableOver.coordinate_eq_parameter (Var := V) .rv (.inr j) _
  unfold DefinableRelation at *
  convert hv.inter (SortedDefinableOver.iInter hr) using 1
  ext w
  symm
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  exact ⟨fun ⟨h, g⟩ => mixed_assignment_ext (funext h) (funext fun j => (g j).symm),
    fun h => ⟨congrFun (congrFun h .vf), fun j => (congrFun (congrFun h .rv) j).symm⟩⟩

private theorem padRV_graph {S : SortedSubstructure M₀} {k : ℕ} {I J : Type}
    [Finite I] [Finite J] (a b : S.carrier .rv) :
    DefinableRelation M₀ S.carrier (fun (x : Point[k, I]) y => padRV (J := J) a.1 b.1 x = y) :=
  (rvCoordinateGraph (fun
    | .inl () => .inr a
    | .inr (.inl i) => .inl i
    | .inr (.inr _) => .inr b)).congr fun _ _ => by
      apply Iff.of_eq
      congr 1
      exact mixed_assignment_ext rfl (funext fun j => by rcases j with ⟨⟩ | i | j <;> rfl)

private theorem padRVRight_graph {S : SortedSubstructure M₀} {k : ℕ} {I J : Type}
    [Finite I] [Finite J] (a b : S.carrier .rv) :
    DefinableRelation M₀ S.carrier
      (fun (x : Point[k, J]) y => padRVRight (I := I) a.1 b.1 x = y) :=
  (rvCoordinateGraph (fun
    | .inl () => .inr b
    | .inr (.inl _) => .inr a
    | .inr (.inr j) => .inl j)).congr fun _ _ => by
      apply Iff.of_eq
      congr 1
      exact mixed_assignment_ext rfl (funext fun j => by rcases j with ⟨⟩ | i | j <;> rfl)

/-- The union of two mixed carriers after adding branch tags. -/
private def joinedCarrier {k : ℕ} {I J : Type} (a b : RV0 O)
    (A : MixedCarrier X k I) (B : MixedCarrier X k J) : MixedCarrier X k (Unit ⊕ (I ⊕ J)) :=
  padRV a b '' A ∪ padRVRight a b '' B

private noncomputable def joinedEquiv {k : ℕ} {I J : Type} {a b : RV0 O} (hab : a ≠ b)
    (A : MixedCarrier X k I) (B : MixedCarrier X k J) :
    A ⊕ B ≃ joinedCarrier a b A B := by
  classical
  have disj : Disjoint (padRV (J := J) a b '' A) (padRVRight (I := I) a b '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩
    exact hab (congrFun (congrFun hy .rv) (.inl ())).symm
  exact (Equiv.sumCongr (Equiv.Set.image _ _ (padRV_injective a b))
    (Equiv.Set.image _ _ (padRVRight_injective a b))).trans (Equiv.Set.union disj).symm

/-- The mixed isomorphism acting on each branch of a tagged union. -/
private def joinedIso {S : SortedSubstructure M₀} {k : ℕ} {I J I' J' : Type}
    [Finite I] [Finite J] [Finite I'] [Finite J']
    {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A : MixedCarrier X k I} {B : MixedCarrier X k J}
    {A' : MixedCarrier X k I'} {B' : MixedCarrier X k J'}
    (f : MixedGraphIso M₀ S A A') (g : MixedGraphIso M₀ S B B') :
    MixedGraphIso M₀ S (joinedCarrier a.val b.val A B) (joinedCarrier a.val b.val A' B') := by
  let left := joinedEquiv hab A B
  let right := joinedEquiv hab A' B'
  let e := left.symm.trans ((Equiv.sumCongr f.equiv g.equiv).trans right)
  refine ⟨e, ?_⟩
  have h₁ := (padRV_graph (J := J) a b).transpose.comp
    (f.definable.comp (padRV_graph (J := J') a b))
  have h₂ := (padRVRight_graph (I := I) a b).transpose.comp
    (g.definable.comp (padRVRight_graph (I := I') a b))
  refine (h₁.union h₂).congr fun x y => ?_
  constructor
  · rintro (⟨v, rfl, _, ⟨hv, rfl⟩, rfl⟩ | ⟨v, rfl, _, ⟨hv, rfl⟩, rfl⟩)
    · refine ⟨(left (.inl ⟨v, hv⟩)).property, ?_⟩
      change (e (left (.inl ⟨v, hv⟩))).val = _
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl]
      rfl
    · refine ⟨(left (.inr ⟨v, hv⟩)).property, ?_⟩
      change (e (left (.inr ⟨v, hv⟩))).val = _
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr]
      rfl
  · rintro ⟨hx, rfl⟩
    have he := left.apply_symm_apply ⟨x, hx⟩
    rcases h : left.symm ⟨x, hx⟩ with v | v <;> rw [h] at he
    · exact Or.inl ⟨v.val, congrArg Subtype.val he, _, ⟨v.property, rfl⟩, by simp [e, h]; rfl⟩
    · exact Or.inr ⟨v.val, congrArg Subtype.val he, _, ⟨v.property, rfl⟩, by simp [e, h]; rfl⟩

/-- On a tagged point, the joined isomorphism applies the map for its branch. -/
private theorem joinedIso_apply {S : SortedSubstructure M₀} {k : ℕ} {I J I' J' : Type}
    [Finite I] [Finite J] [Finite I'] [Finite J']
    {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A : MixedCarrier X k I} {B : MixedCarrier X k J}
    {A' : MixedCarrier X k I'} {B' : MixedCarrier X k J'}
    (f : MixedGraphIso M₀ S A A') (g : MixedGraphIso M₀ S B B') (x : A ⊕ B) :
    (joinedIso hab f g).equiv (joinedEquiv hab A B x) =
      joinedEquiv hab A' B' (Sum.map f.equiv g.equiv x) := by simp [joinedIso]

private theorem joinedIso_fixes {S : SortedSubstructure M₀} {k : ℕ} {I J I' J' : Type}
    [Finite I] [Finite J] [Finite I'] [Finite J']
    {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A : MixedCarrier X k I} {B : MixedCarrier X k J}
    {A' : MixedCarrier X k I'} {B' : MixedCarrier X k J'}
    (f : MixedGraphIso M₀ S A A') (g : MixedGraphIso M₀ S B B') {q : Finset (Fin k)}
    (hf : FixesOutside f q) (hg : FixesOutside g q) : FixesOutside (joinedIso hab f g) q := by
  intro x j hj
  obtain ⟨x, rfl⟩ := (joinedEquiv hab A B).surjective x
  rw [joinedIso_apply]
  exact Sum.rec (fun x => hf x j hj) (fun x => hg x j hj) x

private theorem joinedIso_trans {S : SortedSubstructure M₀} {k : ℕ} {I J I' J' I'' J'' : Type}
    [Finite I] [Finite J] [Finite I'] [Finite J'] [Finite I''] [Finite J'']
    {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A : MixedCarrier X k I} {B : MixedCarrier X k J}
    {A' : MixedCarrier X k I'} {B' : MixedCarrier X k J'}
    {A'' : MixedCarrier X k I''} {B'' : MixedCarrier X k J''}
    (f : MixedGraphIso M₀ S A A') (g : MixedGraphIso M₀ S B B')
    (f' : MixedGraphIso M₀ S A' A'') (g' : MixedGraphIso M₀ S B' B'') :
    (joinedIso hab f g).trans (joinedIso hab f' g') =
      joinedIso hab (f.trans f') (g.trans g') := by
  refine MixedGraphIso.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (joinedEquiv hab A B).surjective x
  cases x <;> simp only [MixedGraphIso.trans_apply, joinedIso_apply, Sum.map_inl, Sum.map_inr]

private theorem joinedChain_left {S : SortedSubstructure M₀} {k : ℕ} {I I' J : Type}
    [Finite I] [Finite I'] [Finite J] {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A : MixedCarrier X k I} {A' : MixedCarrier X k I'} {B : MixedCarrier X k J}
    {f : MixedGraphIso M₀ S A A'} (h : VFGraphChainAux f)
    (hB : SortedDefinableOver M₀ S.carrier B) :
    VFGraphChainAux (joinedIso hab f (vfGraphRefl hB)) := by
  have idem : (vfGraphRefl hB).trans (vfGraphRefl hB) = vfGraphRefl hB :=
    MixedGraphIso.ext fun _ => rfl
  revert ‹Finite I› ‹Finite I'›
  induction h with
  | step f hf =>
    intro _ _
    have fix {q} (h : FixesOutside f q) :=
      joinedIso_fixes hab f (vfGraphRefl hB) h (fun _ _ _ => rfl)
    exact .step _ (hf.imp (fun ⟨i, hi⟩ => ⟨i, fix hi⟩) fix)
  | trans _ _ ihf ihg =>
    intro _ _
    simpa only [joinedIso_trans, idem] using VFGraphChainAux.trans ihf ihg

private theorem joinedChain_right {S : SortedSubstructure M₀} {k : ℕ} {I J J' : Type}
    [Finite I] [Finite J] [Finite J'] {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A : MixedCarrier X k I} {B : MixedCarrier X k J} {B' : MixedCarrier X k J'}
    {g : MixedGraphIso M₀ S B B'} (h : VFGraphChainAux g)
    (hA : SortedDefinableOver M₀ S.carrier A) :
    VFGraphChainAux (joinedIso hab (vfGraphRefl hA) g) := by
  have idem : (vfGraphRefl hA).trans (vfGraphRefl hA) = vfGraphRefl hA :=
    MixedGraphIso.ext fun _ => rfl
  revert ‹Finite J› ‹Finite J'›
  induction h with
  | step g hg =>
    intro _ _
    have fix {q} (h : FixesOutside g q) :=
      joinedIso_fixes hab (vfGraphRefl hA) g (fun _ _ _ => rfl) h
    exact .step _ (hg.imp (fun ⟨i, hi⟩ => ⟨i, fix hi⟩) fix)
  | trans _ _ ihf ihg =>
    intro _ _
    simpa only [joinedIso_trans, idem] using VFGraphChainAux.trans ihf ihg

/-- Apply the two branch chains one at a time on the tagged union. -/
private theorem joinedChain {S : SortedSubstructure M₀} {k : ℕ} {I J I' J' : Type}
    [Finite I] [Finite J] [Finite I'] [Finite J'] {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A : MixedCarrier X k I} {B : MixedCarrier X k J}
    {A' : MixedCarrier X k I'} {B' : MixedCarrier X k J'}
    {f : MixedGraphIso M₀ S A A'} {g : MixedGraphIso M₀ S B B'}
    (hB : SortedDefinableOver M₀ S.carrier B) (hA' : SortedDefinableOver M₀ S.carrier A')
    (hf : VFGraphChainAux f) (hg : VFGraphChainAux g) : VFGraphChainAux (joinedIso hab f g) := by
  have h := VFGraphChainAux.trans (joinedChain_left hab hf hB) (joinedChain_right hab hg hA')
  rw [joinedIso_trans] at h
  convert h using 2 <;> exact MixedGraphIso.ext fun _ => rfl

private noncomputable def splitEquiv {k : ℕ} {I : Type} {A D C : MixedCarrier X k I}
    (hdc : Disjoint D C) (cover : D ∪ C = A) : D ⊕ C ≃ A :=
  open Classical in (Equiv.Set.union hdc).symm.trans (Set.equivOfEq cover)

/-- Attach a branch tag to a point according to a definable two-piece partition. -/
private def splitIso {S : SortedSubstructure M₀} {k : ℕ} {I : Type} [Finite I]
    {a b : S.carrier .rv} (hab : a.val ≠ b.val) {A D C : MixedCarrier X k I}
    (hD : SortedDefinableOver M₀ S.carrier D) (hC : SortedDefinableOver M₀ S.carrier C)
    (hdc : Disjoint D C) (cover : D ∪ C = A) :
    MixedGraphIso M₀ S A (joinedCarrier a.val b.val D C) := by
  let split := splitEquiv hdc cover
  let join := joinedEquiv hab D C
  let e := split.symm.trans join
  refine ⟨e, ?_⟩
  refine (((padRV_graph a b).inter_left hD).union
    ((padRVRight_graph a b).inter_left hC)).congr fun x y => ?_
  constructor
  · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · refine ⟨(split (.inl ⟨x, hx⟩)).property, ?_⟩
      change (e (split (.inl ⟨x, hx⟩))).val = _
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    · refine ⟨(split (.inr ⟨x, hx⟩)).property, ?_⟩
      change (e (split (.inr ⟨x, hx⟩))).val = _
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
  · rintro ⟨hx, rfl⟩
    have he := split.apply_symm_apply ⟨x, hx⟩
    rcases h : split.symm ⟨x, hx⟩ with v | v <;> rw [h] at he
    · have hx' : v.val = x := congrArg Subtype.val he
      refine Or.inl ⟨?_, hx' ▸ v.property⟩
      simp only [e, Equiv.trans_apply, h]
      exact congrArg _ hx'.symm
    · have hx' : v.val = x := congrArg Subtype.val he
      refine Or.inr ⟨?_, hx' ▸ v.property⟩
      simp only [e, Equiv.trans_apply, h]
      exact congrArg _ hx'.symm

private theorem splitIso_fixes {S : SortedSubstructure M₀} {k : ℕ} {I : Type} [Finite I]
    {a b : S.carrier .rv} (hab : a.val ≠ b.val) {A D C : MixedCarrier X k I}
    (hD : SortedDefinableOver M₀ S.carrier D) (hC : SortedDefinableOver M₀ S.carrier C)
    (hdc : Disjoint D C) (cover : D ∪ C = A) :
    FixesOutside (splitIso hab hD hC hdc cover) ∅ := by
  intro x i _
  obtain ⟨x, rfl⟩ := (splitEquiv hdc cover).surjective x
  simp only [splitIso, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases x <;> rfl

/-- Factor a mixed bijection by tagging the two pieces, applying their chains and removing tags. -/
private theorem restrictedChain_union {S : SortedSubstructure M₀} {k : ℕ} {I J : Type}
    [Finite I] [Finite J] {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A D C : MixedCarrier X k I} {B : MixedCarrier X k J} (f : MixedGraphIso M₀ S A B)
    (hD : SortedDefinableOver M₀ S.carrier D) (hC : SortedDefinableOver M₀ S.carrier C)
    (subD : D ⊆ A) (subC : C ⊆ A) (hdc : Disjoint D C) (cover : D ∪ C = A)
    (hfD : VFGraphChainAux (f.restrict subD hD)) (hfC : VFGraphChainAux (f.restrict subC hC)) :
    VFGraphChainAux f := by
  let fD := f.restrict subD hD
  let fC := f.restrict subC hC
  let s := splitIso hab hD hC hdc cover
  let joined := joinedIso hab fD fC
  let h := s.trans joined
  let erase := h.symm.trans f
  have hh : VFGraphChainAux h := .trans (.step _ (.inr (splitIso_fixes hab hD hC hdc cover)))
    (joinedChain hab hC (fD.target_definable hD) hfD hfC)
  have same (x : A) : (h.equiv x).val .vf = (f.equiv x).val .vf := by
    obtain ⟨x, rfl⟩ := (splitEquiv hdc cover).surjective x
    simp only [h, s, joined, MixedGraphIso.trans_apply, splitIso, Equiv.trans_apply,
      Equiv.symm_apply_apply, joinedIso_apply]
    cases x <;> rfl
  have he : FixesOutside erase ∅ := by
    intro y j _
    obtain ⟨x, rfl⟩ := h.equiv.surjective y
    simp only [erase, MixedGraphIso.trans_apply, MixedGraphIso.symm_apply, Equiv.symm_apply_apply]
    exact (congrFun (same x) j).symm
  have e : h.trans erase = f := MixedGraphIso.ext fun x => by
    simp only [erase, MixedGraphIso.trans_apply, MixedGraphIso.symm_apply, Equiv.symm_apply_apply]
  exact e ▸ .trans hh (.step _ (.inr he))

/-- Combine chains on the pieces of a finite definable partition. -/
private theorem restrictedChain_finset {S : SortedSubstructure M₀} {k : ℕ} {I J T : Type}
    [Finite I] [Finite J] {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    (pieces : T → MixedCarrier X k I) (hD : ∀ q, SortedDefinableOver M₀ S.carrier (pieces q))
    (disj : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (s : Finset T) {A : MixedCarrier X k I} {B : MixedCarrier X k J}
    (f : MixedGraphIso M₀ S A B)
    (sub : ∀ i ∈ s, pieces i ⊆ A)
    (cover : ∀ x ∈ A, ∃ i ∈ s, x ∈ pieces i)
    (chain : ∀ i (hi : i ∈ s), VFGraphChainAux (f.restrict (sub i hi) (hD i))) :
    VFGraphChainAux f := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    exact .step _ (.inr fun x =>
      let ⟨i, hi, _⟩ := cover x.val x.property
      (Finset.notMem_empty i hi).elim)
  | @insert q s hq ih =>
    let D := pieces q
    let C := ⋃ i : s, pieces i.val
    let subD : D ⊆ A := sub _ (Finset.mem_insert_self _ _)
    let subC : C ⊆ A := iUnion_subset fun i => sub i (Finset.mem_insert_of_mem i.property)
    have hC : SortedDefinableOver M₀ S.carrier C := .iUnion fun i : s => hD i
    have disjDC : Disjoint D C := disjoint_iUnion_right.mpr fun i =>
      disj (fun h : q = i.val => hq (h.symm ▸ i.property))
    have coverDC : D ∪ C = A := by
      apply Set.Subset.antisymm (Set.union_subset subD subC)
      intro x hx
      obtain ⟨i, hi, hxi⟩ := cover x hx
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl hxi
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
    have subE (i : T) (hi : i ∈ s) : pieces i ⊆ C :=
      fun _ hx => Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
    exact restrictedChain_union hab f (hD q) hC subD subC disjDC coverDC
      (chain _ (Finset.mem_insert_self _ _)) (ih _ subE
        (fun x hx => let ⟨i, hi⟩ := Set.mem_iUnion.mp hx; ⟨i.val, i.property, hi⟩)
        (fun i hi => chain i (Finset.mem_insert_of_mem hi)))

/-- Assemble a single chain from the first paper's piecewise unary factorization. -/
private theorem unaryPiecewise_vfGraphChainAux {S : SortedSubstructure M₀} {k : ℕ} {I J : Type}
    [Finite I] [Finite J] {a b : S.carrier .rv} (hab : a.val ≠ b.val)
    {A : MixedCarrier X k I} {B : MixedCarrier X k J} {f : MixedGraphIso M₀ S A B}
    {moving : Finset (Fin k)} (h : UnaryPiecewise M₀ S k moving f) : VFGraphChainAux f := by
  revert ‹Finite I› ‹Finite J›
  induction h with
  | fixed f hf => intro _ _; exact .step f (.inr hf)
  | unary f i _ hf => intro _ _; exact .step f (.inl ⟨i, hf⟩)
  | trans _ _ hf hg => intro _ _; exact .trans hf hg
  | symm _ hf => intro _ _; exact hf.symm
  | widen _ _ hf => exact hf
  | partition D hD sub disj cover _ ih =>
    intro _ _
    classical
    exact restrictedChain_finset hab D hD disj Finset.univ _ (fun i _ => sub i)
      (fun x hx => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover.symm ▸ hx)
        exact ⟨i, Finset.mem_univ i, hi⟩)
      (fun i _ => ih i)

private def takeMixedRV {k : ℕ} {I J : Type} (p : J → I) (x : Point[k, I]) : Point[k, J] :=
  mixedAssignment (x .vf) (x .rv ∘ p)

private def reindexGraphCarrier {k : ℕ} {I J : Type} (p : J ≃ I) (A : MixedCarrier X k I) :
    MixedCarrier X k J :=
  {x | takeMixedRV p.symm x ∈ A}

private def vfGraphReindex {S : SortedSubstructure M₀} {k : ℕ} {I J : Type} [Finite J]
    {A : MixedCarrier X k I} (hA : SortedDefinableOver M₀ S.carrier A) (p : J ≃ I) :
    MixedGraphIso M₀ S A (reindexGraphCarrier p A) := by
  let e : Point[k, I] ≃ Point[k, J] :=
    ⟨takeMixedRV p, takeMixedRV p.symm,
      fun x => mixed_assignment_ext rfl (funext fun j => congrArg (x .rv) (p.apply_symm_apply j)),
      fun x => mixed_assignment_ext rfl (funext fun j => congrArg (x .rv) (p.symm_apply_apply j))⟩
  refine ⟨(e.symm.subtypeEquivOfSubtype (p := (· ∈ A))).symm, ?_⟩
  let rename : ∀ s, MixedVariables k J s → MixedVariables k I s
    | .vf => id
    | .rv => p
  refine ((mixed_projection_graph rename).inter_left hA).congr fun x y => ?_
  rw [show (fun s => x s ∘ rename s) = takeMixedRV p x from mixed_assignment_ext rfl rfl]
  exact ⟨fun ⟨h, hx⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨h, hx⟩⟩

/-- Reindex each tuple of RV coordinates by a finite ordinal without changing the field map. -/
private theorem vfGraphChain_reindex {S : SortedSubstructure M₀} {k : ℕ} {I J : Type}
    [Finite I] [Finite J] {A : MixedCarrier X k I} {B : MixedCarrier X k J}
    {f : MixedGraphIso M₀ S A B} (h : VFGraphChainAux f)
    (hA : SortedDefinableOver M₀ S.carrier A)
    {r r' : ℕ} {A' : MixedCarrier X k (Fin r)} {B' : MixedCarrier X k (Fin r')}
    (p : MixedGraphIso M₀ S A A') (q : MixedGraphIso M₀ S B B')
    (hp : FixesOutside p ∅) (hq : FixesOutside q ∅) :
    VFGraphChain (p.symm.trans (f.trans q)) := by
  classical
  revert ‹Finite I› ‹Finite J› hA r r'
  induction h with
  | step f h =>
    intro _ _ hA r r' A' B' p q hp hq
    have stepFix (T : Finset (Fin k)) (hf : FixesOutside f T) :
        FixesOutside (p.symm.trans (f.trans q)) T := by
      intro x j hj
      let z := p.equiv.symm x
      have z_eq : z.val .vf j = x.val .vf j := by
        simpa only [z, Equiv.apply_symm_apply] using (hp z j (Finset.notMem_empty j)).symm
      exact (hq (f.equiv z) j (Finset.notMem_empty j)).trans ((hf z j hj).trans z_eq)
    exact .step _ (h.elim (fun ⟨i, hi⟩ => Or.inl ⟨i, stepFix _ hi⟩)
      (fun hi => Or.inr (stepFix _ hi)))
  | @trans I J R _ _ _ A B C f g _ _ ihf ihg =>
    intro _ _ hA r r' A' C' p q hp hq
    let := Fintype.ofFinite J
    let pJ := (Fintype.equivFin J).symm
    let hB := f.target_definable hA
    let b := vfGraphReindex hB pJ
    have hb : FixesOutside b ∅ := fun _ _ _ => rfl
    convert VFGraphChain.trans (ihf hA p b hp hb) (ihg hB b q hb hq) using 1
    refine MixedGraphIso.ext fun x => ?_
    simp only [MixedGraphIso.trans_apply, MixedGraphIso.symm_apply, Equiv.symm_apply_apply]

private theorem vfGraphChain_of_aux {S : SortedSubstructure M₀} {k r r' : ℕ}
    {A : MixedCarrier X k (Fin r)} {B : MixedCarrier X k (Fin r')}
    {f : MixedGraphIso M₀ S A B} (h : VFGraphChainAux f)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B) :
    VFGraphChain f := by
  convert vfGraphChain_reindex h hA (vfGraphRefl hA) (vfGraphRefl hB)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) using 1
  exact MixedGraphIso.ext fun _ => rfl

/-- Factor a mixed definable bijection into total relatively unary steps. -/
private theorem mixedGraphIso_vfGraphChain {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (I : MuVFInputs S)
    (Pin : PreparationInputs S) {k r r' : ℕ} {A : MixedCarrier X k (Fin r)}
    {B : MixedCarrier X k (Fin r')} (f : MixedGraphIso M₀ S A B)
    (hA : SortedDefinableOver M₀ S.carrier A) : VFGraphChain f := by
  obtain ⟨minusOne, hm⟩ := Pin.minusOne
  have terms :
      letI := convexStructure O L
      InterpretsFieldTerms (K := K) F.valued.toFieldTerms := by
    let _ := convexStructure O L
    exact (hF.valued O).toInterpretsFieldTerms
  have hp := unary_piecewise_factorization O hO.out P S F.valued.toFieldTerms minusOne hm
    terms (I.recovery.saturated k) I.recovery.exchange
    (I.recovery.move k) Finset.univ f hA
    (fun _ j h => (h (Finset.mem_univ j)).elim)
  let z : S.carrier .rv := ⟨0, zero_mem_base⟩
  let o : S.carrier .rv := ⟨1, one_mem_base⟩
  exact vfGraphChain_of_aux (unaryPiecewise_vfGraphChainAux
    (a := z) (b := o) rv_one_ne_zero.symm hp) hA (f.target_definable hA)

end VFGraphFactorization

/-- A mixed graph isomorphism defines a total essential bijection. -/
private def totalEssentialOfMixedGraphIso {S : SortedSubstructure M₀} {k r r' : ℕ}
    {A : MixedCarrier (CanonicalSort O) k (Fin r)}
    {B : MixedCarrier (CanonicalSort O) k (Fin r')}
    (f : MixedGraphIso M₀ S A B) (hA : SortedDefinableOver M₀ S.carrier A) :
    EssentialBijection (M := M₀) (S := S) k A B :=
  EssentialBijection.ofEquiv hA (f.target_definable hA) f.equiv f.definable

/-- The total essential bijection of a composite is the composite of the total bijections. -/
private theorem totalEssentialOfMixedGraphIso_trans {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S) {k r r' r'' : ℕ}
    {A : MixedCarrier (CanonicalSort O) k (Fin r)}
    {B : MixedCarrier (CanonicalSort O) k (Fin r')}
    {C : MixedCarrier (CanonicalSort O) k (Fin r'')}
    (f : MixedGraphIso M₀ S A B) (g : MixedGraphIso M₀ S B C)
    (hA : SortedDefinableOver M₀ S.carrier A) :
    totalEssentialOfMixedGraphIso (f.trans g) hA =
      EssentialBijection.comp I hA (f.target_definable hA)
        (g.target_definable (f.target_definable hA)) (totalEssentialOfMixedGraphIso f hA)
        (totalEssentialOfMixedGraphIso g (f.target_definable hA)) := by
  refine EssentialBijection.ext' (Set.ext fun x => ?_) (Set.ext fun x => ?_) (fun _ _ _ => rfl)
  · exact ⟨fun hx => ⟨hx, (f.equiv ⟨x, hx⟩).property⟩, fun h => h.1⟩
  · exact ⟨fun hx => ⟨hx, (g.equiv.symm ⟨x, hx⟩).property⟩, fun h => h.1⟩

/-- Field-fixed or relatively unary mixed isomorphisms give relatively unary essential maps. -/
private theorem totalEssentialOfMixedGraphIso_unary {S : SortedSubstructure M₀} {k r r' : ℕ}
    {A : MixedCarrier (CanonicalSort O) k (Fin r)}
    {B : MixedCarrier (CanonicalSort O) k (Fin r')}
    (f : MixedGraphIso M₀ S A B) (hA : SortedDefinableOver M₀ S.carrier A)
    (h : (∃ i : Fin k, FixesOutside f {i}) ∨ FixesOutside f ∅) :
    EssentialBijection.IsRelativelyUnary (totalEssentialOfMixedGraphIso f hA) :=
  h.imp (fun ⟨i, hi⟩ => ⟨i, fun x j hj => hi x j (by simpa using hj)⟩)
    (fun hf x => funext fun j => hf x j (Finset.notMem_empty j))

omit [IsStrictOrderedRing K] hO in
/-- An essential bijection is a mixed isomorphism between its domain and range. -/
private def essentialMixedGraphIso {S : SortedSubstructure M₀} {k r r' : ℕ}
    {A : MixedCarrier (CanonicalSort O) k (Fin r)}
    {B : MixedCarrier (CanonicalSort O) k (Fin r')}
    (f : EssentialBijection (M := M₀) (S := S) k A B) :
    MixedGraphIso M₀ S f.domain f.range := ⟨f.equiv, f.definable⟩

/-- The restriction, total bijection on the domain, and range inclusion compose to the given map. -/
private theorem essentialRestrict_comp_total_comp {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S) {k r r' : ℕ}
    {A : MixedCarrier (CanonicalSort O) k (Fin r)}
    {B : MixedCarrier (CanonicalSort O) k (Fin r')}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (f : EssentialBijection (M := M₀) (S := S) k A B) :
    let d := restrictionEssentialBijection f.domain_definable f.domain_subset f.domain_small
    let r := restrictionEssentialBijection f.range_definable f.range_subset f.range_small
    let g := totalEssentialOfMixedGraphIso (essentialMixedGraphIso f) f.domain_definable
    EssentialBijection.comp I hA f.range_definable hB
      (EssentialBijection.comp I hA f.domain_definable f.range_definable d g) r.symm = f := by
  refine EssentialBijection.ext' (Set.ext fun x => ?_) (Set.ext fun y => ?_) (fun _ _ _ => rfl)
  · exact ⟨fun h => h.1.1, fun hx => ⟨⟨hx, hx⟩, (f.equiv ⟨x, hx⟩).property⟩⟩
  · exact ⟨fun h => h.1, fun hy => ⟨hy, hy, (f.equiv.symm ⟨y, hy⟩).property⟩⟩

/-- A chain of mixed graph isomorphisms induces a chain of total essential bijections. -/
private theorem VFGraphChain.toEssential {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    {k r r' : ℕ} {A : MixedCarrier (CanonicalSort O) k (Fin r)}
    {B : MixedCarrier (CanonicalSort O) k (Fin r')} {f : MixedGraphIso M₀ S A B}
    (hf : VFGraphChain f) (hA : SortedDefinableOver M₀ S.carrier A) :
    EssentialBijection.UnaryChain I A B hA (f.target_definable hA)
      (totalEssentialOfMixedGraphIso f hA) := by
  induction hf with
  | step f h =>
      exact .step hA (f.target_definable hA) _ (totalEssentialOfMixedGraphIso_unary f hA h)
  | @trans _ _ _ _ _ _ f g _ _ hf hg =>
      rw [totalEssentialOfMixedGraphIso_trans I f g hA]
      exact .comp (hf hA) (hg (f.target_definable hA))

/-- A factorization on the actual domain and range gives an essential unary chain. -/
private theorem essentialUnaryChain_of_vfGraphChain {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S) {k r r' : ℕ}
    {A : MixedCarrier (CanonicalSort O) k (Fin r)}
    {B : MixedCarrier (CanonicalSort O) k (Fin r')}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (f : EssentialBijection (M := M₀) (S := S) k A B)
    (hf : VFGraphChain (essentialMixedGraphIso f)) :
    EssentialBijection.UnaryChain I A B hA hB f := by
  rw [← essentialRestrict_comp_total_comp I hA hB f]
  exact .comp (.comp (.step _ _ _ (.inr fun _ => rfl))
    (hf.toEssential I f.domain_definable)) (.step _ _ _ (.inr fun _ => rfl))

/-- When a total mixed bijection and its first factor preserve the forms, so does the second. -/
private theorem totalEssential_preserves_tail {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {k r r' r'' : ℕ} {A : MixedCarrier (CanonicalSort O) k (Fin r)}
    {B : MixedCarrier (CanonicalSort O) k (Fin r')}
    {C : MixedCarrier (CanonicalSort O) k (Fin r'')}
    (f : MixedGraphIso M₀ S A B) (g : MixedGraphIso M₀ S B C)
    (hA : SortedDefinableOver M₀ S.carrier A)
    {α : A → RV0 O} {β : B → RV0 O} {γ : C → RV0 O}
    (hf : (totalEssentialOfMixedGraphIso f hA).Preserves (rv O) α β)
    (hfg : (totalEssentialOfMixedGraphIso (f.trans g) hA).Preserves (rv O) α γ) :
    (totalEssentialOfMixedGraphIso g (f.target_definable hA)).Preserves (rv O) β γ := by
  let hB := f.target_definable hA
  have hf' : (totalEssentialOfMixedGraphIso f.symm hB).Preserves (rv O) β α :=
    hf.symm (rv O) (map_inv₀ _) (fun _ h => (map_ne_zero _).mpr h)
      I.toVFDimensionInputs I.reg
  have h := EssentialBijection.Preserves.comp (rv O) (rv O).map_mul
    I.toVFDimensionInputs I.reg hB hA (g.target_definable hB) hf' hfg
  rw [← totalEssentialOfMixedGraphIso_trans I.toVFDimensionInputs f.symm (f.trans g) hB] at h
  have e : f.symm.trans (f.trans g) = g := MixedGraphIso.ext fun y => by
    simp only [MixedGraphIso.trans_apply, MixedGraphIso.symm_apply, Equiv.apply_symm_apply]
  rwa [e] at h

section VFTransport

attribute [local instance] Preorder.topology

local notation "VFSet" => MixedSet O

variable {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T)
include hT

/-- The matrix of strict partial derivatives of a mixed graph is definable. -/
private theorem mixedPred_strictMatrix {S : SortedSubstructure M₀} {k r r' : ℕ}
    {A : VFSet k r} {B : VFSet k r'}
    (H : EssentialBijection (M := M₀) (S := S) k A B) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ (Fin k × Fin k)) (R := Fin r)
      (fun w t => HasStrictPartialsAt (H.vfPart t) (w ∘ Sum.inl)
        (Matrix.of fun i j => w (.inr (i, j)))) := by
  classical
  have increment (ε d e : K) (hε : 0 < ε) :
      ¬ (ε * d) * (ε * d) < e * e ↔ |e| ≤ ε * |d| := by
    rw [not_lt, ← abs_le_iff_mul_self_le, abs_mul, abs_of_pos hε]
  let I₃ := ((Fin k ⊕ (Fin k × Fin k)) ⊕ Unit) ⊕ Unit
  let I₄ := I₃ ⊕ (Fin k ⊕ (Unit ⊕ (Unit ⊕ Unit)))
  let a (c : Fin k) : I₄ := .inl (.inl (.inl (.inl c)))
  let D (j i : Fin k) : I₄ := .inl (.inl (.inl (.inr (j, i))))
  let ε : I₄ := .inl (.inl (.inr ()))
  let δ : I₄ := .inl (.inr ())
  let p (c : Fin k) : I₄ := .inr (.inl c)
  let u : I₄ := .inr (.inr (.inl ()))
  let y₁ : I₄ := .inr (.inr (.inr (.inl ())))
  let y₂ : I₄ := .inr (.inr (.inr (.inr ())))
  have val₁ (i j : Fin k) : MixedPred S (fun (v : I₄ → K) t =>
      v y₁ = H.vfPart t (Function.update (fun c => v (p c)) i (v u)) j) :=
    ((H.mixedPred_vfPart hT j).comap
      (Sum.elim (fun c => if c = i then u else p c) (fun _ => y₁)) id).congr fun v t => by
      change v y₁ = H.vfPart t (fun c => v (if c = i then u else p c)) j ↔ _
      have eq : (fun c => v (if c = i then u else p c)) = Function.update (v ∘ p) i (v u) := by
        funext c
        by_cases hc : c = i <;> simp [hc]
      rw [eq]
      rfl
  have val₂ (j : Fin k) : MixedPred S (fun (v : I₄ → K) t =>
      v y₂ = H.vfPart t (fun c => v (p c)) j) :=
    (H.mixedPred_vfPart hT j).comap (Sum.elim p (fun _ => y₂)) id
  have h₄ := (MixedPred.iInter fun c => MixedPred.abs_sub_lt hT (p c) (a c) δ).imp
    (MixedPred.iInter fun i => (MixedPred.abs_sub_lt hT u (p i) δ).imp
      (MixedPred.iInter fun j => (val₁ i j).imp ((val₂ j).imp
        (MixedPred.not_increment_lt hT ε u (p i) y₁ y₂ (D j i)))))
  have h₃ := (MixedPred.pos hT (.inr () : I₃)).and h₄.forall_vf
  have h₂ := (MixedPred.pos hT (.inr () : (Fin k ⊕ (Fin k × Fin k)) ⊕ Unit)).imp
    (h₃.exists_vf (Y := Unit))
  have h₀ := h₂.forall_vf (Y := Unit)
  refine h₀.congr fun b t => ?_
  constructor
  · intro h e he
    obtain ⟨d, hd, hall⟩ := h (fun _ => e) he
    refine ⟨d (), hd, fun q hq i x hx j => ?_⟩
    have h := hall (Sum.elim q (Sum.elim (fun _ => x) (Sum.elim
        (fun _ => H.vfPart t (Function.update q i x) j) (fun _ => H.vfPart t q j))))
      (fun c => abs_sub_lt_iff.mp (hq c)) i (abs_sub_lt_iff.mp hx) j rfl rfl
    simp only [D, ε, p, u, y₁, y₂, Sum.elim_inl, Sum.elim_inr, increment _ _ _ he] at h
    exact h
  · intro hD e he
    obtain ⟨d, hd, hall⟩ := hD (e ()) he
    refine ⟨fun _ => d, hd, fun w hw i hi j h₁ h₂ => ?_⟩
    simp only [D, ε, p, u, y₁, y₂, Sum.elim_inl, Sum.elim_inr] at h₁ h₂ ⊢
    rw [increment (e ()) _ _ he, h₁, h₂]
    exact hall (fun c => w (.inl c)) (fun c => abs_sub_lt_iff.mpr (hw c)) i _
      (abs_sub_lt_iff.mpr hi) j

/-- The leading term of the determinant of the strict partial derivatives is definable. -/
private theorem mixedPred_strictDet {S : SortedSubstructure M₀} {k r r' : ℕ}
    {A : VFSet k r} {B : VFSet k r'} (H : EssentialBijection (M := M₀) (S := S) k A B) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin r ⊕ Unit)
      (fun a t => ∃ D, HasStrictPartialsAt (H.vfPart (t ∘ Sum.inl)) a D ∧
        rv O D.det = t (.inr ())) := by
  let I := (Fin k ⊕ (Fin k × Fin k)) ⊕ Unit
  let R := Fin r ⊕ Unit
  let W := fun s => (S.carrier s : Type u) ⊕ VRVars I R s
  have hD := (mixedPred_strictMatrix hT H).comap (Sum.inl : Fin k ⊕ (Fin k × Fin k) → I)
    (Sum.inl : Fin r → R)
  obtain ⟨τ, hτ⟩ := exists_det_term O hO.out P (W := W) (F := T)
    (fun i j => (.var (.inr (.inl (.inr (i, j)))) : SortedTerm L E W .vf)) hT
  have hdet : MixedPred (O := O) (J := L) (P := P) S (fun (v : I → K) (_ : R → RV0 O) =>
      v (.inr ()) = Matrix.det (fun i j => v (.inl (.inr (i, j))))) := by
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars I R) .vf (.inr ()) τ
    unfold MixedPred
    convert h using 1
    ext x
    simp only [mem_ofPred_eq]
    rw [hτ]
    rfl
  have hr := mixedPred_rv_eq (S := S) (I := I) (R := R) (.inr ()) (.inr ())
  refine (((hD.and (hdet.and hr)).exists_vf (Y := Unit)).exists_vf (Y := Fin k × Fin k)).congr
    fun a t => ?_
  constructor
  · rintro ⟨p, j, hp, hj, hr⟩
    exact ⟨Matrix.of fun i l => p (i, l), hp, (congrArg (rv O) hj).symm.trans hr.symm⟩
  · rintro ⟨D, hp, hj⟩
    exact ⟨fun il => D il.1 il.2, fun _ => D.det, hp, rfl, hj.symm⟩

omit hT in
/-- A definable mixed bijection transports finiteness of the field fibers. -/
private theorem finiteFibers_graphImage {S : SortedSubstructure M₀}
    (I : MuVFInputs S) (Pin : PreparationInputs S) {k r r' : ℕ}
    {A : VFSet k r} {B : VFSet k r'} (f : MixedGraphIso M₀ S A B)
    (hA : ∀ a, {t | (a, t) ∈ mixedTuple '' A}.Finite) :
    ∀ b, {t | (b, t) ∈ mixedTuple '' B}.Finite := by
  obtain ⟨minusOne, hm⟩ := Pin.minusOne
  obtain ⟨Fs, hFs⟩ := Pin.fieldTerms
  obtain ⟨eps, he, hsmall⟩ := Section4.exists_small_of_vfRegularity I.reg
  let head : HeadPreparationHypotheses (L := L) O hO.out P S :=
    ⟨minusOne, hm, Fs, hFs, Pin.sat, Pin.immediate⟩
  have hfin (a : Fin k → K) : {x : A | x.val .vf = a}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x : A => x.val .rv) ((hA a).subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.val, x.property, Prod.ext hx rfl⟩
    · intro x hx y hy eq
      exact Subtype.ext (mixed_assignment_ext (hx.trans hy.symm) eq)
  intro b
  have hbase := Term.realize_mem (S := vfReductOfSortedSubstructure O hO.out P S)
    minusOne (Empty.elim : Empty → K) (fun i => i.elim)
  refine ((f.target_finiteFieldFibers O hO.out P S head he hsmall ⟨_, hbase⟩ hfin b).image
    (fun x : B => x.val .rv)).subset ?_
  rintro _ ⟨x, hx, e⟩
  exact ⟨⟨x, hx⟩, congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- A definable nonzero form on the range satisfies the Jacobian identity off a small set. -/
private theorem exists_vfTransportedForm {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {k r : ℕ} (A : MuVFObject M₀ S k) {B : VFSet k r}
    (H : EssentialBijection (M := M₀) (S := S) k A.carrier B) :
    ∃ (ω : H.range → RV0 O), (∀ x, ω x ≠ 0) ∧
      DefinableRelation M₀ S.carrier
        (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
          (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ H.range, b .rv 0 = ω ⟨a, h⟩) ∧
      (∃ N : VFSet k A.rvArity, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N k ∧
        ∀ x : H.domain, x.val ∉ N → ∃ J : K, H.HasVFJacobian x J ∧
          A.form ⟨x.val, H.domain_subset x.property⟩ = ω (H.equiv x) * rv O J) := by
  classical
  obtain ⟨N₁, hN₁, hk₁, reg₁⟩ := I.reg H
  obtain ⟨N₂, hN₂, hk₂, reg₂⟩ := I.reg H.symm
  let N₃ := {x | ∃ h : x ∈ H.domain, (H.equiv ⟨x,h⟩).val ∈ N₂}
  obtain ⟨hN₃, hk₃⟩ := H.vfDimLT_preimage I.toVFDimensionInputs hN₂ hk₂
  let N := N₁ ∪ N₃
  have hN := hN₁.union hN₃
  have hk := I.toVFDimensionInputs.union hN₁ hN₃ hk₁ hk₃
  have regular (x : H.domain) (hx : x.val ∉ N) : H.IsRegularAt x :=
    reg₁ x fun h => hx (Or.inl h)
  let D (x : H.domain) (hx : x.val ∉ N) := (regular x hx).2.choose
  have hd (x : H.domain) (hx : x.val ∉ N) :
      HasStrictPartialsAt (H.vfPart (x.val .rv)) (x.val .vf) (D x hx) :=
    (regular x hx).2.choose_spec
  have hj (x : H.domain) (hx : x.val ∉ N) : H.HasVFJacobian x (D x hx).det := by
    obtain ⟨U, ho, ha, hU⟩ := (regular x hx).1
    exact ⟨U, H.vfPart (x.val .rv), ho, ha, fun a ha => by
      obtain ⟨h, hrv⟩ := hU a ha
      exact ⟨h, hrv, (H.vfPart_of_mem h).symm⟩,
      D x hx, fun i j => (hd x hx).hasOrderDerivativeAt_partial j i, rfl⟩
  have hnz (x : H.domain) (hx : x.val ∉ N) : rv O (D x hx).det ≠ 0 :=
    (map_ne_zero (rv O)).mpr ((H.hasVFJacobian_symm x (hj x hx)
      (reg₂ (H.equiv x) (fun h => hx (Or.inr ⟨x.property, h⟩)))).2)
  let η (x : H.domain) : RV0 O :=
    if hx : x.val ∉ N then A.form ⟨x.val, H.domain_subset x.property⟩ / rv O (D x hx).det
    else 1
  let ω (y : H.range) := η (H.equiv.symm y)
  have hf (x : H.domain) : η x ≠ 0 := by
    by_cases hx : x.val ∉ N
    · simpa only [η, dite_eq_left hx] using rv_div_ne_zero (A.form_ne_zero _) (hnz x hx)
    · simpa only [η, dite_eq_right hx] using (rv_one_ne_zero (O := O))
  let Q := (Fin A.rvArity ⊕ Fin 1) ⊕ Fin 2
  let lhs (i : Fin A.rvArity) : Q := .inl (.inl i)
  let rhs : Q := .inl (.inr 0)
  let wt : Q := .inr 0
  let jac : Q := .inr 1
  have hω := (MuVFObject.mixedPred_formExt A).comap id (Sum.elim lhs fun _ => wt)
  have hJ := (mixedPred_strictDet hT H).comap id (Sum.elim lhs fun _ => jac)
  have hDiv := mixedPred_of_isRVSet (I := Fin k) (isRVSet_div (S := S) wt jac rhs) id
  have hOut : MixedPred (O := O) (J := L) (P := P) S (I := Fin k)
      (R := Fin A.rvArity ⊕ Fin 1) (fun a t =>
        ∃ h : mixedPoint a (t ∘ Sum.inl) ∈ H.domain, t (.inr 0) = η ⟨_, h⟩) := by
    have hN' := (MixedPred.of_set hN).comap id (Sum.inl : Fin A.rvArity → Fin A.rvArity ⊕ Fin 1)
    have hdom := (MixedPred.of_set H.domain_definable).comap id
      (Sum.inl : Fin A.rvArity → Fin A.rvArity ⊕ Fin 1)
    have hone := mixedPred_rv_eq_param (S := S) (I := Fin k)
      (.inr 0 : Fin A.rvArity ⊕ Fin 1) 1 one_mem_base
    refine (hdom.and (((hN'.not.and ((hω.and (hJ.and hDiv)).comap
      (Sum.inl : Fin k → Fin k ⊕ Empty) id |>.exists_mixed (Y := Empty) (Z := Fin 2)))).or
      (hN'.and hone))).congr fun a t => ?_
    constructor
    · rintro ⟨hdom, ⟨hgood, ⟨_, z, ⟨ha, hwt⟩, ⟨J, hJ, hrvJ⟩, he⟩⟩ | ⟨hbad, he⟩⟩
      · change mixedPoint a (t ∘ Sum.inl) ∈ A.carrier at ha
        change mixedPoint a (t ∘ Sum.inl) ∉ N at hgood
        refine ⟨hdom, ?_⟩
        have heq := H.det_eq_of_regular (x := ⟨_, hdom⟩) (hj ⟨_, hdom⟩ hgood) hJ
        change rv O J.det = z 1 at hrvJ
        change t (.inr 0) = z 0 / z 1 at he
        change z 0 = MuVFObject.formExt A (a, t ∘ Sum.inl) at hwt
        rw [MuVFObject.formExt_of_mem A ha] at hwt
        simp only [η, dite_eq_left hgood]
        rw [he, ← hrvJ, heq, hwt]
      · change mixedPoint a (t ∘ Sum.inl) ∈ N at hbad
        refine ⟨hdom, ?_⟩
        simpa only [η, dite_eq_right (not_not_intro hbad)] using he
    · rintro ⟨hdom, he⟩
      refine ⟨hdom, ?_⟩
      by_cases hgood : mixedPoint a (t ∘ Sum.inl) ∉ N
      · let x : H.domain := ⟨_, hdom⟩
        let wt := A.form ⟨x.val, H.domain_subset hdom⟩
        let q := rv O (D x hgood).det
        simp only [η, dite_eq_left hgood] at he
        exact Or.inl ⟨hgood, Empty.elim, ![wt, q],
          ⟨H.domain_subset hdom, (MuVFObject.formExt_of_mem A (H.domain_subset hdom)).symm⟩,
          ⟨D x hgood, hd x hgood, rfl⟩, he⟩
      · exact Or.inr ⟨not_not.mp hgood, by simpa only [η, dite_eq_right hgood] using he⟩
  let Q a t q := ∃ h : mixedPoint a t ∈ H.domain, q = η ⟨_, h⟩
  have hη := (definableRelation_of_mixedPred_rv (Q := Q) hOut).congr fun a b =>
    show Q (a .vf) (a .rv) (b .rv 0) ↔ ∃ h : a ∈ H.domain, b .rv 0 = η ⟨a, h⟩ from by
      unfold Q
      rw [mixedPoint_eta]
  have hGraph : DefinableRelation M₀ S.carrier
      (fun a (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
        ∃ h : a ∈ H.range, b .rv 0 = ω ⟨a, h⟩) := by
    refine (H.symm.definable.comp hη).congr fun a b => ?_
    constructor
    · rintro ⟨c, ⟨h, hc⟩, hd, hw⟩
      have e : H.equiv.symm ⟨a, h⟩ = ⟨c, hd⟩ := Subtype.ext hc
      exact ⟨h, hw.trans (congrArg η e).symm⟩
    · rintro ⟨h, hw⟩
      exact ⟨_, ⟨h, rfl⟩, (H.equiv.symm ⟨a, h⟩).property, hw⟩
  refine ⟨ω, fun x => hf (H.equiv.symm x), hGraph, N, hN, hk, fun x hx =>
    ⟨(D x hx).det, hj x hx, ?_⟩⟩
  simp only [ω, Equiv.symm_apply_apply]
  rw [show η x = _ from dite_eq_left hx, rv_div_mul_aux (A.form_ne_zero _) (hnz x hx)]

omit hT in
/-- Finite fibers and a definable nonzero volume form on a prescribed mixed carrier. -/
private structure VFVolumeData {S : SortedSubstructure M₀} {k r : ℕ} (A : VFSet k r) where
  finiteFibers : ∀ a, {t | (a, t) ∈ mixedTuple '' A}.Finite
  form : A → RV0 O
  form_ne_zero : ∀ a, form a ≠ 0
  form_graph : DefinableRelation M₀ S.carrier
    (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
      (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
        ∃ h : a ∈ A, b .rv 0 = form ⟨a, h⟩)

omit hT in
/-- The object on a prescribed mixed carrier and volume form. -/
private def VFVolumeData.toObject {S : SortedSubstructure M₀} {k r : ℕ} {A : VFSet k r}
    (ω : VFVolumeData (S := S) A) (hA : SortedDefinableOver M₀ S.carrier A) : MuVFObject M₀ S k :=
  ⟨r, A, hA, vfDimension_le_arity _, ω.finiteFibers, ω.form, ω.form_ne_zero, ω.form_graph⟩

omit hT in
/-- The volume data supplied by a measured field object. -/
private def MuVFObject.volumeData {S : SortedSubstructure M₀} {k : ℕ} (A : MuVFObject M₀ S k) :
    VFVolumeData (S := S) A.carrier :=
  ⟨A.finiteFibers, A.form, A.form_ne_zero, A.form_graph⟩

/-- A mixed graph chain lifts to a measured chain when the total map preserves the forms. -/
private theorem VFGraphChain.toMuVF {S : SortedSubstructure M₀} (I : MuVFInputs S)
    (Pin : PreparationInputs S) {k r r' : ℕ} {A : VFSet k r} {B : VFSet k r'}
    {f : MixedGraphIso M₀ S A B} (hf : VFGraphChain f) :
    ∀ (hA : SortedDefinableOver M₀ S.carrier A)
      (ω : VFVolumeData (S := S) A) (σ : VFVolumeData (S := S) B)
      (hp : (totalEssentialOfMixedGraphIso f hA).Preserves (rv O) ω.form σ.form),
      MuVFObject.UnaryChain I (ω.toObject hA) (σ.toObject (f.target_definable hA))
        ⟨totalEssentialOfMixedGraphIso f hA, hp⟩ := by
  induction hf with
  | step f h =>
    intro hA ω σ hp
    exact .step _ (totalEssentialOfMixedGraphIso_unary f hA h)
  | @trans _ _ _ _ _ _ f g _ _ hf hg =>
    intro hA ω σ hp
    have hB := f.target_definable hA
    let H := totalEssentialOfMixedGraphIso f hA
    obtain ⟨τ, hτ, hdτ, hP⟩ := exists_vfTransportedForm hT I (ω.toObject hA) H
    let μ : VFVolumeData (S := S) _ :=
      ⟨finiteFibers_graphImage I Pin f ω.finiteFibers, τ, hτ, hdτ⟩
    have hfP : H.Preserves (rv O) ω.form μ.form := hP
    have hgP := totalEssential_preserves_tail I f g hA hfP hp
    convert MuVFObject.UnaryChain.comp (hf hA ω μ hfP) (hg hB μ σ hgP) using 1
    exact MuVFObject.Hom.ext' (totalEssentialOfMixedGraphIso_trans I.toVFDimensionInputs f g hA)

/-- A measured essential bijection lifts the chain on its actual domain and range. -/
private theorem muVFUnaryChain_of_vfGraphChain {S : SortedSubstructure M₀} (I : MuVFInputs S)
    (Pin : PreparationInputs S) {k : ℕ} {A B : MuVFObject M₀ S k} (f : A.Hom B)
    (hf : VFGraphChain (essentialMixedGraphIso f.toEssential)) :
    MuVFObject.UnaryChain I A B f := by
  let F := f.toEssential
  let d := MuVFObject.restrictHom I.reg A F.domain F.domain_definable
    F.domain_subset F.domain_small
  let r := MuVFObject.restrictHom I.reg B F.range F.range_definable
    F.range_subset F.range_small
  let A' := MuVFObject.restrict A F.domain F.domain_definable F.domain_subset
  let B' := MuVFObject.restrict B F.range F.range_definable F.range_subset
  let g : A'.Hom B' :=
    ⟨totalEssentialOfMixedGraphIso (essentialMixedGraphIso F) F.domain_definable, f.generic⟩
  have hmid : MuVFObject.UnaryChain I A' B' g :=
    hf.toMuVF hT I Pin F.domain_definable
      (MuVFObject.volumeData A') (MuVFObject.volumeData B') f.generic
  have hd : MuVFObject.UnaryChain I A A' d := .step d (.inr fun _ => rfl)
  have hr : MuVFObject.UnaryChain I B' B (MuVFObject.Hom.symm I r) :=
    .step _ (.inr fun _ => rfl)
  have e : MuVFObject.Hom.comp I (MuVFObject.Hom.comp I d g) (MuVFObject.Hom.symm I r) = f :=
    MuVFObject.Hom.ext'
      (essentialRestrict_comp_total_comp I.toVFDimensionInputs A.definable B.definable F)
  exact e ▸ .comp (.comp hd hmid) hr

end VFTransport

/-! ### Lemma 4.22 -/

section Lemma422

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- **Lemma 4.22 for `μRV[k]`**. -/
theorem lemma_4_22_muRV {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀)
    (pure : ResidueUnaryCalculus (L := L) O) {k : ℕ}
    {U V : MuRVObject M₀ S k} (f : U.Hom V) :
    MuRVObject.UnaryChain (fun _ => True) U V f.toEquiv :=
  RVLabelChain.inductionOnForms (MuRVObject.UnaryChain (fun _ => True))
    (fun h₁ h₂ g hg => .step h₁ h₂ g hg) (fun h₁ h₂ => .comp h₁ h₂)
    (exists_rvFactorizationHom laws sat tsmooth T separate rdi pure hF)
    f (rvLabelChain sat weakRV f.toEquiv f.definable)

/-- **Lemma 4.22 for `μRV^db[k]`**: the intermediate objects can be taken doubly bounded. -/
theorem lemma_4_22_muRVdb {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀)
    (pure : ResidueUnaryCalculus (L := L) O) {k : ℕ}
    {U V : MuRVObject M₀ S k} (hU : MuRVObject.IsDoublyBounded U)
    (hV : MuRVObject.IsDoublyBounded V) (f : U.Hom V) :
    MuRVObject.UnaryChain MuRVObject.IsDoublyBounded U V f.toEquiv :=
  RVLabelChain.inductionOnForms (MuRVObject.UnaryChain MuRVObject.IsDoublyBounded)
    (fun h₁ h₂ g hg => .step h₁ h₂ g hg) (fun h₁ h₂ => .comp h₁ h₂)
    (exists_rvFactorizationHom laws sat tsmooth T separate rdi pure hF)
    f (rvLabelChain_db sat weakRV hU hV f.toEquiv f.definable)

omit hF in
/-- A chain of RV label steps gives a chain of relatively unary RV maps. -/
private theorem RVLabelChain.toUnaryChain {S : SortedSubstructure M₀} {k : ℕ}
    {Q : RVObject M₀ S k → Prop} {U V : RVObject M₀ S k} {e : U.carrier ≃ V.carrier}
    (h : RVLabelChain Q (U := U) (V := V) e) : RVObject.UnaryChain Q U V e := by
  induction h with
  | step hU hV e he hu => exact .step hU hV e he hu
  | @comp U W V e d _ _ hp hq => exact .comp (Φ := e) (Ψ := d) hp hq

omit hF in
/-- **Lemma 4.22 for `RV[k]`**. -/
theorem lemma_4_22_rv {S : SortedSubstructure M₀} (sat : RVCountableSaturation S)
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀) {k : ℕ}
    {U V : RVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val)) :
    RVObject.UnaryChain (fun _ => True) U V e :=
  (rvLabelChain sat weakRV e he).toUnaryChain

omit hF in
/-- **Lemma 4.22 for `RV^db[k]`**: the intermediate objects can be taken doubly bounded. -/
theorem lemma_4_22_rvdb {S : SortedSubstructure M₀} (sat : RVCountableSaturation S)
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀) {k : ℕ}
    {U V : RVObject M₀ S k} (hU : RVObject.IsDoublyBounded U) (hV : RVObject.IsDoublyBounded V)
    (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val)) :
    RVObject.UnaryChain RVObject.IsDoublyBounded U V e :=
  (rvLabelChain_db sat weakRV hU hV e he).toUnaryChain

/-- **Lemma 4.22 for `μVF[k]`**. -/
theorem lemma_4_22_muVF {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {k : ℕ} {𝒜 ℬ : MuVFObject M₀ S k}
    (f : 𝒜.Hom ℬ) : MuVFObject.UnaryChain Idim 𝒜 ℬ f :=
  muVFUnaryChain_of_vfGraphChain hF Idim Pin f
    (mixedGraphIso_vfGraphChain hF Idim Pin (essentialMixedGraphIso f.toEssential)
      f.toEssential.domain_definable)

/-- **Lemma 4.22 for essential bijections.** An essential bijection between definable sets
with `k` field coordinates is a composite of relatively unary essential bijections up to
agreement off definable sets of `VF`-dimension less than `k` (Remark 3.5). -/
theorem lemma_4_22_vf {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {k r r' : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {D' : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    (hD : SortedDefinableOver M₀ S.carrier D) (hD' : SortedDefinableOver M₀ S.carrier D')
    (f : EssentialBijection (M := M₀) (S := S) k D D') :
    EssentialBijection.UnaryChain Idim.toVFDimensionInputs D D' hD hD' f :=
  essentialUnaryChain_of_vfGraphChain Idim.toVFDimensionInputs hD hD' f
    (mixedGraphIso_vfGraphChain hF Idim Pin (essentialMixedGraphIso f) f.domain_definable)

end Lemma422

section GluingUnaryChains

local notation "Point[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

local notation "TagCoords[" r ", " s "]" => Unit ⊕ (Fin r ⊕ Fin s)

local notation "tagIndex[" r ", " s "]" => Equiv.symm (Fintype.equivFin (TagCoords[r, s]))

private noncomputable def tagLeft {S : SortedSubstructure M₀} {k r s : ℕ} (x : Point[k, r]) :
    Point[k, Fintype.card (TagCoords[r, s])] :=
  let z : S.carrier .rv := ⟨0, zero_mem_base⟩
  let o : S.carrier .rv := ⟨1, one_mem_base⟩
  IntegrationTCVF.Section4.takeMixedRV tagIndex[r, s]
    (IntegrationTCVF.Section4.padRV z.val o.val x)

private noncomputable def tagRight {S : SortedSubstructure M₀} {k r s : ℕ} (x : Point[k, s]) :
    Point[k, Fintype.card (TagCoords[r, s])] :=
  let z : S.carrier .rv := ⟨0, zero_mem_base⟩
  let o : S.carrier .rv := ⟨1, one_mem_base⟩
  IntegrationTCVF.Section4.takeMixedRV tagIndex[r, s]
    (IntegrationTCVF.Section4.padRVRight z.val o.val x)

private theorem tagLeft_inj {S : SortedSubstructure M₀} {k r s : ℕ} :
    Function.Injective (IntegrationTCVF.Section4.tagLeft (S := S) (O := O)
      (k := k) (r := r) (s := s)) := by
  intro x y h
  apply IntegrationTCVF.Section4.padRV_injective (J := Fin s) 0 1
  refine IntegrationTCVF.Section4.mixed_assignment_ext (congrFun h .vf) (funext fun j => ?_)
  let p := tagIndex[r, s]
  have he := congrFun (congrFun h .rv) (p.symm j)
  change IntegrationTCVF.Section4.padRV 0 1 x .rv (p (p.symm j)) =
    IntegrationTCVF.Section4.padRV 0 1 y .rv (p (p.symm j)) at he
  simpa only [Equiv.apply_symm_apply] using he

private theorem tagRight_inj {S : SortedSubstructure M₀} {k r s : ℕ} :
    Function.Injective (IntegrationTCVF.Section4.tagRight (S := S) (O := O)
      (k := k) (r := r) (s := s)) := by
  intro x y h
  apply IntegrationTCVF.Section4.padRVRight_injective (I := Fin r) 0 1
  refine IntegrationTCVF.Section4.mixed_assignment_ext (congrFun h .vf) (funext fun j => ?_)
  let p := tagIndex[r, s]
  have he := congrFun (congrFun h .rv) (p.symm j)
  change IntegrationTCVF.Section4.padRVRight 0 1 x .rv (p (p.symm j)) =
    IntegrationTCVF.Section4.padRVRight 0 1 y .rv (p (p.symm j)) at he
  simpa only [Equiv.apply_symm_apply] using he

private theorem tagLeft_ne_tagRight {S : SortedSubstructure M₀}
    {k r s : ℕ} (x : Point[k, r]) (y : Point[k, s]) :
    IntegrationTCVF.Section4.tagLeft (S := S) x ≠
      IntegrationTCVF.Section4.tagRight (S := S) y := by
  intro h
  let p := tagIndex[r, s]
  have hh := congrFun (congrFun h .rv) (p.symm (.inl ()))
  change IntegrationTCVF.Section4.padRV 0 1 x .rv (p (p.symm (.inl ()))) =
    IntegrationTCVF.Section4.padRVRight 0 1 y .rv (p (p.symm (.inl ()))) at hh
  rw [Equiv.apply_symm_apply] at hh
  exact rv_one_ne_zero hh.symm

private theorem tagLeft_graph {S : SortedSubstructure M₀} {k r s : ℕ} :
    DefinableRelation M₀ S.carrier fun (x : Point[k, r]) y =>
      (IntegrationTCVF.Section4.tagLeft (S := S) (s := s)) x = y := by
  let p := tagIndex[r, s]
  refine ((IntegrationTCVF.Section4.padRV_graph (J := Fin s) ⟨0, zero_mem_base⟩
    ⟨1, one_mem_base⟩).comp
    (IntegrationTCVF.Section4.rvCoordinateGraph fun j => .inl (p j))).congr ?_
  aesop

private theorem tagRight_graph {S : SortedSubstructure M₀} {k r s : ℕ} :
    DefinableRelation M₀ S.carrier fun (x : Point[k, s]) y =>
      (IntegrationTCVF.Section4.tagRight (S := S) (r := r)) x = y := by
  let p := tagIndex[r, s]
  refine ((IntegrationTCVF.Section4.padRVRight_graph (I := Fin r) ⟨0, zero_mem_base⟩
    ⟨1, one_mem_base⟩).comp
    (IntegrationTCVF.Section4.rvCoordinateGraph fun j => .inl (p j))).congr ?_
  aesop

private theorem definable_tagImage {S : SortedSubstructure M₀} {k r s : ℕ} {A : Set Point[k, r]}
    {f : Point[k, r] → Point[k, s]}
    (hf : DefinableRelation M₀ S.carrier fun x y => f x = y)
    (hA : SortedDefinableOver M₀ S.carrier A) : SortedDefinableOver M₀ S.carrier (f '' A) :=
  hf.image hA

private def tagPairCarrier {S : SortedSubstructure M₀}
    {k r s : ℕ} (A : Set Point[k, r]) (B : Set Point[k, s]) :
    Set Point[k, Fintype.card (TagCoords[r, s])] :=
  IntegrationTCVF.Section4.tagLeft (S := S) '' A ∪
    IntegrationTCVF.Section4.tagRight (S := S) '' B

private theorem tagPair_disjoint {S : SortedSubstructure M₀}
    {k r s : ℕ} (A : Set Point[k, r]) (B : Set Point[k, s]) :
    Disjoint (IntegrationTCVF.Section4.tagLeft (S := S) '' A)
      (IntegrationTCVF.Section4.tagRight (S := S) '' B) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, _, rfl⟩ ⟨b, _, h⟩
  exact IntegrationTCVF.Section4.tagLeft_ne_tagRight (S := S) a b h.symm

private noncomputable def tagPairEquiv {S : SortedSubstructure M₀}
    {k r s : ℕ} (A : Set Point[k, r]) (B : Set Point[k, s]) :
    A ⊕ B ≃ IntegrationTCVF.Section4.tagPairCarrier (S := S) A B := by
  classical
  exact (Equiv.sumCongr (Equiv.Set.image _ _ (IntegrationTCVF.Section4.tagLeft_inj (S := S)))
    (Equiv.Set.image _ _ (IntegrationTCVF.Section4.tagRight_inj (S := S)))).trans
    (Equiv.Set.union (IntegrationTCVF.Section4.tagPair_disjoint (S := S) A B)).symm

private theorem tagPair_finiteFiber {S : SortedSubstructure M₀} {k : ℕ}
    (A B : MuVFObject M₀ S k) (a : Fin k → K) :
    {t | (a, t) ∈ mixedTuple ''
      IntegrationTCVF.Section4.tagPairCarrier (S := S) A.carrier B.carrier}.Finite :=
  ((A.finiteFibers a).image
    (fun t =>
      IntegrationTCVF.Section4.tagLeft (S := S) (s := B.rvArity) (mixedPoint a t) .rv)).union
    ((B.finiteFibers a).image
      (fun t =>
        IntegrationTCVF.Section4.tagRight (S := S) (r := A.rvArity) (mixedPoint a t) .rv))
    |>.subset (by
      rintro t ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩), h⟩
      · have e : x .vf = a := congrArg Prod.fst h
        subst a
        refine Or.inl ⟨x .rv, ⟨x, hx, rfl⟩, ?_⟩
        change (IntegrationTCVF.Section4.tagLeft (S := S)) (mixedPoint (x .vf) (x .rv)) .rv = t
        rw [mixedPoint_eta]
        exact congrArg Prod.snd h
      · have e : x .vf = a := congrArg Prod.fst h
        subst a
        refine Or.inr ⟨x .rv, ⟨x, hx, rfl⟩, ?_⟩
        change (IntegrationTCVF.Section4.tagRight (S := S)) (mixedPoint (x .vf) (x .rv)) .rv = t
        rw [mixedPoint_eta]
        exact congrArg Prod.snd h)

private def tagPairObject {S : SortedSubstructure M₀} {k : ℕ} (A B : MuVFObject M₀ S k) :
    MuVFObject M₀ S k := by
  let e := IntegrationTCVF.Section4.tagPairEquiv (S := S) A.carrier B.carrier
  let ω := Sum.elim A.form B.form ∘ e.symm
  refine ⟨_, _, ?_, vfDimension_le_arity _, IntegrationTCVF.Section4.tagPair_finiteFiber A B, ω,
    ?_, ?_⟩
  · exact (IntegrationTCVF.Section4.definable_tagImage IntegrationTCVF.Section4.tagLeft_graph
      A.definable).union
      (IntegrationTCVF.Section4.definable_tagImage IntegrationTCVF.Section4.tagRight_graph
        B.definable)
  · intro x
    unfold ω Function.comp
    cases e.symm x with
    | inl v => exact A.form_ne_zero v
    | inr v => exact B.form_ne_zero v
  · refine ((IntegrationTCVF.Section4.tagLeft_graph.transpose.comp A.form_graph).union
      (IntegrationTCVF.Section4.tagRight_graph.transpose.comp B.form_graph)).congr fun x t => ?_
    constructor
    · rintro (⟨a, rfl, ha, h⟩ | ⟨b, rfl, hb, h⟩)
      · refine ⟨(e (.inl ⟨a, ha⟩)).property, ?_⟩
        show t .rv 0 = ω (e (.inl ⟨a, ha⟩))
        simpa only [ω, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using h
      · refine ⟨(e (.inr ⟨b, hb⟩)).property, ?_⟩
        show t .rv 0 = ω (e (.inr ⟨b, hb⟩))
        simpa only [ω, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using h
    · rintro ⟨hx, h⟩
      have he := e.apply_symm_apply ⟨x, hx⟩
      rcases hv : e.symm ⟨x, hx⟩ with a | b <;> rw [hv] at he
      · exact Or.inl ⟨a.val, congrArg Subtype.val he, a.property, by
          simpa only [ω, Function.comp_apply, hv, Sum.elim_inl] using h⟩
      · exact Or.inr ⟨b.val, congrArg Subtype.val he, b.property, by
          simpa only [ω, Function.comp_apply, hv, Sum.elim_inr] using h⟩

private abbrev tagLeftPart {S : SortedSubstructure M₀} {k : ℕ} (A B : MuVFObject M₀ S k) :=
  IntegrationTCVF.Section4.MuVFObject.restrict (IntegrationTCVF.Section4.tagPairObject A B)
    ((IntegrationTCVF.Section4.tagLeft (S := S)) '' A.carrier)
    (IntegrationTCVF.Section4.definable_tagImage IntegrationTCVF.Section4.tagLeft_graph A.definable)
    subset_union_left

private abbrev tagRightPart {S : SortedSubstructure M₀} {k : ℕ} (A B : MuVFObject M₀ S k) :=
  IntegrationTCVF.Section4.MuVFObject.restrict (IntegrationTCVF.Section4.tagPairObject A B)
    ((IntegrationTCVF.Section4.tagRight (S := S)) '' B.carrier)
    (IntegrationTCVF.Section4.definable_tagImage
      IntegrationTCVF.Section4.tagRight_graph B.definable)
    subset_union_right

private def tagBranchHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A B : MuVFObject M₀ S k} (tag : Point[k, A.rvArity] → Point[k, B.rvArity])
    (hinj : Function.Injective tag)
    (hgraph : DefinableRelation M₀ S.carrier fun x y => tag x = y)
    (himg : tag '' A.carrier = B.carrier) (hfix : ∀ x, tag x .vf = x .vf)
    (hform : ∀ x : A.carrier, ∀ hy : tag x.val ∈ B.carrier,
      A.form x = B.form ⟨tag x.val, hy⟩) : A.Hom B := by
  let e := (Equiv.Set.image tag A.carrier hinj).trans (Set.equivOfEq himg)
  have he : DefinableRelation M₀ S.carrier
      (fun x y => ∃ hx : x ∈ A.carrier, (e ⟨x, hx⟩).val = y) :=
    (hgraph.inter_left A.definable).congr fun _ _ => and_comm.trans exists_prop.symm
  let H := EssentialBijection.ofEquiv A.definable B.definable e he
  exact IntegrationTCVF.Section4.MuVFObject.Hom.of_fieldFixed I H (fun x => hfix x.val)
    (fun x => hform x _)

private def tagLeftHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    (A B : MuVFObject M₀ S k) : A.Hom (IntegrationTCVF.Section4.tagLeftPart A B) := by
  refine IntegrationTCVF.Section4.tagBranchHom I (IntegrationTCVF.Section4.tagLeft (S := S))
    (IntegrationTCVF.Section4.tagLeft_inj (S := S)) IntegrationTCVF.Section4.tagLeft_graph rfl
    (fun _ => rfl) ?_
  intro x _
  change A.form x = (Sum.elim A.form B.form)
    ((IntegrationTCVF.Section4.tagPairEquiv (S := S) A.carrier B.carrier).symm
      (IntegrationTCVF.Section4.tagPairEquiv (S := S) A.carrier B.carrier (.inl x)))
  rw [Equiv.symm_apply_apply]
  rfl

private def tagRightHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    (A B : MuVFObject M₀ S k) : B.Hom (IntegrationTCVF.Section4.tagRightPart A B) := by
  refine IntegrationTCVF.Section4.tagBranchHom I (IntegrationTCVF.Section4.tagRight (S := S))
    (IntegrationTCVF.Section4.tagRight_inj (S := S)) IntegrationTCVF.Section4.tagRight_graph rfl
    (fun _ => rfl) ?_
  intro x _
  change B.form x = (Sum.elim A.form B.form)
    ((IntegrationTCVF.Section4.tagPairEquiv (S := S) A.carrier B.carrier).symm
      (IntegrationTCVF.Section4.tagPairEquiv (S := S) A.carrier B.carrier (.inr x)))
  rw [Equiv.symm_apply_apply]
  rfl

private theorem exists_tagPartitionHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    (A : MuVFObject M₀ S k) {D C : Set Point[k, A.rvArity]}
    (hD : SortedDefinableOver M₀ S.carrier D) (hC : SortedDefinableOver M₀ S.carrier C)
    (hDA : D ⊆ A.carrier) (hCA : C ⊆ A.carrier) (hdisj : Disjoint D C)
    (hcover : D ∪ C = A.carrier) :
    let A₁ := IntegrationTCVF.Section4.MuVFObject.restrict A D hD hDA
    let A₂ := IntegrationTCVF.Section4.MuVFObject.restrict A C hC hCA
    ∃ G : A.Hom (IntegrationTCVF.Section4.tagPairObject A₁ A₂),
      ∀ x : G.toEssential.domain,
        (x.val ∈ D ∧
          (G.toEssential.equiv x).val = (IntegrationTCVF.Section4.tagLeft (S := S)) x.val) ∨
        (x.val ∈ C ∧
          (G.toEssential.equiv x).val = (IntegrationTCVF.Section4.tagRight (S := S)) x.val) := by
  let A₁ := IntegrationTCVF.Section4.MuVFObject.restrict A D hD hDA
  let A₂ := IntegrationTCVF.Section4.MuVFObject.restrict A C hC hCA
  let T := IntegrationTCVF.Section4.tagPairObject A₁ A₂
  let D₁ := (IntegrationTCVF.Section4.tagLeft (S := S) (s := A.rvArity)) '' D
  let C₁ := (IntegrationTCVF.Section4.tagRight (S := S) (r := A.rvArity)) '' C
  let pieces (i : Bool) := cond i D C
  let tagged (i : Bool) := cond i D₁ C₁
  have hpieces (i : Bool) : SortedDefinableOver M₀ S.carrier (pieces i) := by
    cases i
    · exact hC
    · exact hD
  have htagged (i : Bool) : SortedDefinableOver M₀ S.carrier (tagged i) := by
    cases i
    · exact IntegrationTCVF.Section4.definable_tagImage IntegrationTCVF.Section4.tagRight_graph hC
    · exact IntegrationTCVF.Section4.definable_tagImage IntegrationTCVF.Section4.tagLeft_graph hD
  have hpiecesA (i : Bool) : pieces i ⊆ A.carrier := by
    cases i
    · exact hCA
    · exact hDA
  have htaggedT (i : Bool) : tagged i ⊆ T.carrier := by
    cases i
    · exact subset_union_right
    · exact subset_union_left
  have hpiecesDisj : Pairwise fun i j => Disjoint (pieces i) (pieces j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdisj.symm
    · exact hdisj
    · exact (hij rfl).elim
  have htaggedDisj : Pairwise fun i j => Disjoint (tagged i) (tagged j) := by
    have h := IntegrationTCVF.Section4.tagPair_disjoint (S := S) D C
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact h.symm
    · exact h
    · exact (hij rfl).elim
  have hpiecesCov : (⋃ i, pieces i) = A.carrier := (Set.union_eq_iUnion).symm.trans hcover
  have htaggedCov : (⋃ i, tagged i) = T.carrier := (Set.union_eq_iUnion).symm
  let H (i : Bool) : (IntegrationTCVF.Section4.MuVFObject.restrict A (pieces i)
      (hpieces i) (hpiecesA i)).Hom
        (IntegrationTCVF.Section4.MuVFObject.restrict T (tagged i) (htagged i) (htaggedT i)) := by
    cases i
    · exact IntegrationTCVF.Section4.tagRightHom I A₁ A₂
    · exact IntegrationTCVF.Section4.tagLeftHom I A₁ A₂
  obtain ⟨G, hG⟩ := IntegrationTCVF.Section4.MuVFObject.exists_gluedHom I hpieces htagged
    hpiecesA htaggedT hpiecesDisj htaggedDisj hpiecesCov htaggedCov H
  refine ⟨G, fun x => ?_⟩
  obtain ⟨i, hx, he⟩ := hG x
  cases i
  · exact Or.inr ⟨hx, he⟩
  · exact Or.inl ⟨hx, he⟩

/-- An injective definable map takes a definable set of small VF dimension to a small set. -/
private theorem vfDimLT_definableImage {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    {k r s : ℕ} {N : MixedSet O k r}
    {f : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)) →
      SortedAssignment (CanonicalSort O) (MixedVariables k (Fin s))}
    (hinj : Function.Injective f) (hf : DefinableRelation M₀ S.carrier fun x y => f x = y)
    (hN : SortedDefinableOver M₀ S.carrier N) (hNk : VFDimLT N k) :
    VFDimLT (f '' N) k := by
  let e : N ≃ f '' N := Equiv.Set.image f N hinj
  have he : MixedDefinablyEquivalent M₀ S N (f '' N) :=
    ⟨e, (hf.inter_left hN).congr fun x y =>
      ⟨fun ⟨he, hx⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨he, hx⟩⟩⟩
  exact I.vfDimLT_of_equivalent (hf.image hN) hN he.symm hNk

private def TagPairActs {S : SortedSubstructure M₀} {k : ℕ} {A B C D : MuVFObject M₀ S k}
    (f : A.Hom C) (g : B.Hom D)
    (F : (IntegrationTCVF.Section4.tagPairObject A B).Hom
      (IntegrationTCVF.Section4.tagPairObject C D)) : Prop :=
  ∀ x : F.toEssential.domain,
    (∃ a : f.toEssential.domain, x.val = (IntegrationTCVF.Section4.tagLeft (S := S)) a.val ∧
      (F.toEssential.equiv x).val =
        IntegrationTCVF.Section4.tagLeft (S := S) (f.toEssential.equiv a).val) ∨
    (∃ b : g.toEssential.domain, x.val = (IntegrationTCVF.Section4.tagRight (S := S)) b.val ∧
      (F.toEssential.equiv x).val =
        IntegrationTCVF.Section4.tagRight (S := S) (g.toEssential.equiv b).val)

private theorem TagPairActs.fixed {S : SortedSubstructure M₀} {k : ℕ}
    {A B C D : MuVFObject M₀ S k} {f : A.Hom C} {g : B.Hom D}
    {F : (IntegrationTCVF.Section4.tagPairObject A B).Hom
      (IntegrationTCVF.Section4.tagPairObject C D)}
    (hF : IntegrationTCVF.Section4.TagPairActs f g F) {i : Fin k}
    (hf : ∀ a : f.toEssential.domain, (f.toEssential.equiv a).val .vf i = a.val .vf i)
    (hg : ∀ b : g.toEssential.domain, (g.toEssential.equiv b).val .vf i = b.val .vf i) :
    ∀ x : F.toEssential.domain, (F.toEssential.equiv x).val .vf i = x.val .vf i := by
  intro x
  obtain ⟨a, ha, he⟩ | ⟨b, hb, he⟩ := hF x
  · rw [he, ha]
    exact hf a
  · rw [he, hb]
    exact hg b

private theorem TagPairActs.comp {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A B C D E H : MuVFObject M₀ S k} {f : A.Hom C} {g : B.Hom D}
    {f' : C.Hom E} {g' : D.Hom H}
    {F : (IntegrationTCVF.Section4.tagPairObject A B).Hom
      (IntegrationTCVF.Section4.tagPairObject C D)}
    {G : (IntegrationTCVF.Section4.tagPairObject C D).Hom
      (IntegrationTCVF.Section4.tagPairObject E H)}
    (hF : IntegrationTCVF.Section4.TagPairActs f g F)
    (hG : IntegrationTCVF.Section4.TagPairActs f' g' G) :
    IntegrationTCVF.Section4.TagPairActs (MuVFObject.Hom.comp I f f') (MuVFObject.Hom.comp I g g')
      (MuVFObject.Hom.comp I F G) := by
  intro x
  let x₁ : F.toEssential.domain := ⟨x.val, x.property.1⟩
  let x₂ : G.toEssential.domain := ⟨(F.toEssential.equiv x₁).val, x.property.2⟩
  obtain ⟨a, hxa, ha⟩ | ⟨b, hxb, hb⟩ := hF x₁ <;>
    obtain ⟨c, hxc, hc⟩ | ⟨d, hxd, hd⟩ := hG x₂
  · have e : (f.toEssential.equiv a).val = c.val :=
      (IntegrationTCVF.Section4.tagLeft_inj (S := S)) (ha.symm.trans hxc)
    have he : (f.toEssential.equiv a).val ∈ f'.toEssential.domain := e.symm ▸ c.property
    refine Or.inl ⟨⟨a.val, a.property, he⟩, hxa, ?_⟩
    have eh : (⟨(f.toEssential.equiv a).val, he⟩ : f'.toEssential.domain) = c := Subtype.ext e
    change (G.toEssential.equiv x₂).val =
      (IntegrationTCVF.Section4.tagLeft (S := S))
        (f'.toEssential.equiv ⟨(f.toEssential.equiv a).val, he⟩).val
    rw [eh]
    exact hc
  · exact (IntegrationTCVF.Section4.tagLeft_ne_tagRight (S := S) _ _ (ha.symm.trans hxd)).elim
  · exact (IntegrationTCVF.Section4.tagLeft_ne_tagRight (S := S) _ _ (hxc.symm.trans hb)).elim
  · have e : (g.toEssential.equiv b).val = d.val :=
      (IntegrationTCVF.Section4.tagRight_inj (S := S)) (hb.symm.trans hxd)
    have he : (g.toEssential.equiv b).val ∈ g'.toEssential.domain := e.symm ▸ d.property
    refine Or.inr ⟨⟨b.val, b.property, he⟩, hxb, ?_⟩
    have eh : (⟨(g.toEssential.equiv b).val, he⟩ : g'.toEssential.domain) = d := Subtype.ext e
    change (G.toEssential.equiv x₂).val =
      (IntegrationTCVF.Section4.tagRight (S := S))
        (g'.toEssential.equiv ⟨(g.toEssential.equiv b).val, he⟩).val
    rw [eh]
    exact hd

private theorem TagPairActs.congruent {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A B C D : MuVFObject M₀ S k} {f f' : A.Hom C} {g g' : B.Hom D}
    {F G : (IntegrationTCVF.Section4.tagPairObject A B).Hom
      (IntegrationTCVF.Section4.tagPairObject C D)}
    (hF : IntegrationTCVF.Section4.TagPairActs f g F)
    (hG : IntegrationTCVF.Section4.TagPairActs f' g' G)
    (hf : f.toEssential.Congruent f'.toEssential)
    (hg : g.toEssential.Congruent g'.toEssential) : F.toEssential.Congruent G.toEssential := by
  obtain ⟨N, hN, hNk, hfn⟩ := hf
  obtain ⟨Q, hQ, hQk, hgq⟩ := hg
  have hNl := IntegrationTCVF.Section4.definable_tagImage
    (IntegrationTCVF.Section4.tagLeft_graph (s := B.rvArity)) hN
  have hQr := IntegrationTCVF.Section4.definable_tagImage
    (IntegrationTCVF.Section4.tagRight_graph (r := A.rvArity)) hQ
  have hNlk := IntegrationTCVF.Section4.vfDimLT_definableImage I.toVFDimensionInputs
    (IntegrationTCVF.Section4.tagLeft_inj (S := S))
    (IntegrationTCVF.Section4.tagLeft_graph (s := B.rvArity)) hN hNk
  have hQrk := IntegrationTCVF.Section4.vfDimLT_definableImage I.toVFDimensionInputs
    (IntegrationTCVF.Section4.tagRight_inj (S := S))
    (IntegrationTCVF.Section4.tagRight_graph (r := A.rvArity)) hQ hQk
  refine ⟨_, hNl.union hQr, I.union hNl hQr hNlk hQrk, fun x y e hx => ?_⟩
  obtain ⟨a, ha, hfa⟩ | ⟨b, hb, hgb⟩ := hF x <;>
    obtain ⟨c, hc, hfc⟩ | ⟨d, hd, hgd⟩ := hG y
  · have ee := (IntegrationTCVF.Section4.tagLeft_inj (S := S)) (ha.symm.trans (e.trans hc))
    rw [hfa, hfc, hfn a c ee]
    exact fun hn => hx (Or.inl ⟨a.val, hn, ha.symm⟩)
  · exact (IntegrationTCVF.Section4.tagLeft_ne_tagRight (S := S) _ _
      (ha.symm.trans (e.trans hd))).elim
  · exact (IntegrationTCVF.Section4.tagLeft_ne_tagRight (S := S) _ _
      (hc.symm.trans (e.symm.trans hb))).elim
  · have ee := (IntegrationTCVF.Section4.tagRight_inj (S := S)) (hb.symm.trans (e.trans hd))
    rw [hgb, hgd, hgq b d ee]
    exact fun hq => hx (Or.inr ⟨b.val, hq, hb.symm⟩)

private theorem exists_tagPairHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A B C D : MuVFObject M₀ S k} (f : A.Hom C) (g : B.Hom D) :
    ∃ F : (IntegrationTCVF.Section4.tagPairObject A B).Hom
      (IntegrationTCVF.Section4.tagPairObject C D),
      IntegrationTCVF.Section4.TagPairActs f g F := by
  let AB := IntegrationTCVF.Section4.tagPairObject A B
  let CD := IntegrationTCVF.Section4.tagPairObject C D
  let U : Bool → Set Point[k, AB.rvArity] :=
    fun i => if i then (IntegrationTCVF.Section4.tagRight (S := S)) '' B.carrier
      else (IntegrationTCVF.Section4.tagLeft (S := S)) '' A.carrier
  let V : Bool → Set Point[k, CD.rvArity] :=
    fun i => if i then (IntegrationTCVF.Section4.tagRight (S := S)) '' D.carrier
      else (IntegrationTCVF.Section4.tagLeft (S := S)) '' C.carrier
  have hU (i : Bool) : SortedDefinableOver M₀ S.carrier (U i) := by
    cases i
    · exact (IntegrationTCVF.Section4.tagLeftPart A B).definable
    · exact (IntegrationTCVF.Section4.tagRightPart A B).definable
  have hV (i : Bool) : SortedDefinableOver M₀ S.carrier (V i) := by
    cases i
    · exact (IntegrationTCVF.Section4.tagLeftPart C D).definable
    · exact (IntegrationTCVF.Section4.tagRightPart C D).definable
  have hUA (i : Bool) : U i ⊆ AB.carrier := by
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have hVB (i : Bool) : V i ⊆ CD.carrier := by
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have hUD : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact IntegrationTCVF.Section4.tagPair_disjoint (S := S) _ _
    · exact (IntegrationTCVF.Section4.tagPair_disjoint (S := S) _ _).symm
    · exact (ne rfl).elim
  have hVD : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact IntegrationTCVF.Section4.tagPair_disjoint (S := S) _ _
    · exact (IntegrationTCVF.Section4.tagPair_disjoint (S := S) _ _).symm
    · exact (ne rfl).elim
  have hUC : (⋃ i, U i) = AB.carrier := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => hUA i hi, fun h => h.elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)⟩
  have hVC : (⋃ i, V i) = CD.carrier := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => hVB i hi, fun h => h.elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)⟩
  let fa := IntegrationTCVF.Section4.tagLeftHom I A B
  let fc := IntegrationTCVF.Section4.tagLeftHom I C D
  let gb := IntegrationTCVF.Section4.tagRightHom I A B
  let gd := IntegrationTCVF.Section4.tagRightHom I C D
  let steps (i : Bool) : (IntegrationTCVF.Section4.MuVFObject.restrict AB (U i) (hU i) (hUA i)).Hom
      (IntegrationTCVF.Section4.MuVFObject.restrict CD (V i) (hV i) (hVB i)) := by
    cases i
    · exact MuVFObject.Hom.comp I (MuVFObject.Hom.comp I (MuVFObject.Hom.symm I fa) f) fc
    · exact MuVFObject.Hom.comp I (MuVFObject.Hom.comp I (MuVFObject.Hom.symm I gb) g) gd
  obtain ⟨F, hF⟩ :=
    IntegrationTCVF.Section4.MuVFObject.exists_gluedHom I hU hV hUA hVB hUD hVD hUC hVC steps
  refine ⟨F, fun x => ?_⟩
  obtain ⟨i, hx, he⟩ := hF x
  cases i
  · have hx' : x.val ∈ fa.toEssential.range := hx.1.1
    let a := fa.toEssential.equiv.symm ⟨x.val, hx'⟩
    have ha : a.val ∈ f.toEssential.domain := hx.1.2
    refine Or.inl ⟨⟨a.val, ha⟩, ?_, he⟩
    exact (congrArg Subtype.val (fa.toEssential.equiv.apply_symm_apply ⟨x.val, hx'⟩)).symm
  · have hx' : x.val ∈ gb.toEssential.range := hx.1.1
    let b := gb.toEssential.equiv.symm ⟨x.val, hx'⟩
    have hb : b.val ∈ g.toEssential.domain := hx.1.2
    refine Or.inr ⟨⟨b.val, hb⟩, ?_, he⟩
    exact (congrArg Subtype.val (gb.toEssential.equiv.apply_symm_apply ⟨x.val, hx'⟩)).symm

private theorem comp_refl_muVF {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A B : MuVFObject M₀ S k} (f : A.Hom B) :
    MuVFObject.Hom.comp I f (MuVFObject.Hom.refl I B) = f :=
  MuVFObject.Hom.ext' (EssentialBijection.comp_refl I.toVFDimensionInputs A.definable B.definable
    f.toEssential)

private theorem refl_comp_muVF {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A B : MuVFObject M₀ S k} (f : A.Hom B) :
    MuVFObject.Hom.comp I (MuVFObject.Hom.refl I A) f = f :=
  MuVFObject.Hom.ext' (EssentialBijection.refl_comp I.toVFDimensionInputs A.definable B.definable
    f.toEssential)

/-- Apply a chain on the left branch, keeping the right branch fixed. -/
private theorem exists_tagPairChain_left {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A C : MuVFObject M₀ S k} {f : A.Hom C}
    (hf : IntegrationTCVF.Section4.MuVFObject.UnaryChain I A C f) (B : MuVFObject M₀ S k) :
    ∃ F : (IntegrationTCVF.Section4.tagPairObject A B).Hom
      (IntegrationTCVF.Section4.tagPairObject C B),
      IntegrationTCVF.Section4.TagPairActs f (MuVFObject.Hom.refl I B) F ∧
        IntegrationTCVF.Section4.MuVFObject.UnaryChain I _ _ F := by
  induction hf with
  | step f hf =>
    obtain ⟨F, hF⟩ :=
      IntegrationTCVF.Section4.exists_tagPairHom I f (MuVFObject.Hom.refl I B)
    refine ⟨F, hF, IntegrationTCVF.Section4.MuVFObject.UnaryChain.step F ?_⟩
    obtain ⟨i, hi⟩ | hi := hf
    · exact Or.inl ⟨i, fun x j hj =>
        IntegrationTCVF.Section4.TagPairActs.fixed hF (fun a => hi a j hj) (fun _ => rfl) x⟩
    · exact Or.inr fun x => funext fun j =>
        IntegrationTCVF.Section4.TagPairActs.fixed hF (fun a => congrFun (hi a) j) (fun _ => rfl) x
  | comp _ _ ihf ihg =>
    obtain ⟨F, hF, cF⟩ := ihf
    obtain ⟨G, hG, cG⟩ := ihg
    exact ⟨_, by simpa only [IntegrationTCVF.Section4.comp_refl_muVF] using
      IntegrationTCVF.Section4.TagPairActs.comp I hF hG,
      IntegrationTCVF.Section4.MuVFObject.UnaryChain.comp cF cG⟩
  | @congr A C f g _ hc ih =>
    obtain ⟨F, hF, cF⟩ := ih
    obtain ⟨G, hG⟩ :=
      IntegrationTCVF.Section4.exists_tagPairHom I g (MuVFObject.Hom.refl I B)
    exact ⟨G, hG, IntegrationTCVF.Section4.MuVFObject.UnaryChain.congr cF
      (IntegrationTCVF.Section4.TagPairActs.congruent I hF hG hc
        (EssentialBijection.Congruent.refl _))⟩

/-- Apply a chain on the right branch, keeping the left branch fixed. -/
private theorem exists_tagPairChain_right {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {B D : MuVFObject M₀ S k} {g : B.Hom D}
    (hg : IntegrationTCVF.Section4.MuVFObject.UnaryChain I B D g) (A : MuVFObject M₀ S k) :
    ∃ G : (IntegrationTCVF.Section4.tagPairObject A B).Hom
      (IntegrationTCVF.Section4.tagPairObject A D),
      IntegrationTCVF.Section4.TagPairActs (MuVFObject.Hom.refl I A) g G ∧
        IntegrationTCVF.Section4.MuVFObject.UnaryChain I _ _ G := by
  induction hg with
  | step g hg =>
    obtain ⟨G, hG⟩ :=
      IntegrationTCVF.Section4.exists_tagPairHom I (MuVFObject.Hom.refl I A) g
    refine ⟨G, hG, IntegrationTCVF.Section4.MuVFObject.UnaryChain.step G ?_⟩
    obtain ⟨i, hi⟩ | hi := hg
    · exact Or.inl ⟨i, fun x j hj =>
        IntegrationTCVF.Section4.TagPairActs.fixed hG (fun _ => rfl) (fun b => hi b j hj) x⟩
    · exact Or.inr fun x => funext fun j =>
        IntegrationTCVF.Section4.TagPairActs.fixed hG (fun _ => rfl) (fun b => congrFun (hi b) j) x
  | comp _ _ ihf ihg =>
    obtain ⟨F, hF, cF⟩ := ihf
    obtain ⟨G, hG, cG⟩ := ihg
    exact ⟨_, by simpa only [IntegrationTCVF.Section4.comp_refl_muVF] using
      IntegrationTCVF.Section4.TagPairActs.comp I hF hG,
      IntegrationTCVF.Section4.MuVFObject.UnaryChain.comp cF cG⟩
  | @congr B D f g _ hc ih =>
    obtain ⟨F, hF, cF⟩ := ih
    obtain ⟨G, hG⟩ :=
      IntegrationTCVF.Section4.exists_tagPairHom I (MuVFObject.Hom.refl I A) g
    exact ⟨G, hG, IntegrationTCVF.Section4.MuVFObject.UnaryChain.congr cF
      (IntegrationTCVF.Section4.TagPairActs.congruent I hF hG
        (EssentialBijection.Congruent.refl _) hc)⟩

private theorem exists_tagPairChain {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A B C D : MuVFObject M₀ S k} {f : A.Hom C} {g : B.Hom D}
    (hf : IntegrationTCVF.Section4.MuVFObject.UnaryChain I A C f)
    (hg : IntegrationTCVF.Section4.MuVFObject.UnaryChain I B D g) :
    ∃ F : (IntegrationTCVF.Section4.tagPairObject A B).Hom
      (IntegrationTCVF.Section4.tagPairObject C D),
      IntegrationTCVF.Section4.TagPairActs f g F ∧
        IntegrationTCVF.Section4.MuVFObject.UnaryChain I _ _ F := by
  obtain ⟨F, hF, cF⟩ := IntegrationTCVF.Section4.exists_tagPairChain_left I hf B
  obtain ⟨G, hG, cG⟩ := IntegrationTCVF.Section4.exists_tagPairChain_right I hg C
  exact ⟨_, by simpa only [IntegrationTCVF.Section4.comp_refl_muVF,
      IntegrationTCVF.Section4.refl_comp_muVF] using
    IntegrationTCVF.Section4.TagPairActs.comp I hF hG,
    IntegrationTCVF.Section4.MuVFObject.UnaryChain.comp cF cG⟩

/-- Carry two measured chains on separate RV tags and run them one branch at a time. -/
theorem MuVFObject.UnaryChain.exists_gluedPair {S : SortedSubstructure M₀}
    (I : MuVFInputs S) {k : ℕ} {A B₁ B₂ : MuVFObject M₀ S k}
    {D₁ D₂ : Set Point[k, A.rvArity]}
    (hD₁ : SortedDefinableOver M₀ S.carrier D₁)
    (hD₂ : SortedDefinableOver M₀ S.carrier D₂)
    (hsub₁ : D₁ ⊆ A.carrier) (hsub₂ : D₂ ⊆ A.carrier)
    (hdisj : Disjoint D₁ D₂) (hcover : D₁ ∪ D₂ = A.carrier)
    (f₁ : (IntegrationTCVF.Section4.MuVFObject.restrict A D₁ hD₁ hsub₁).Hom B₁)
    (f₂ : (IntegrationTCVF.Section4.MuVFObject.restrict A D₂ hD₂ hsub₂).Hom B₂)
    (hf₁ : IntegrationTCVF.Section4.MuVFObject.UnaryChain I _ _ f₁)
    (hf₂ : IntegrationTCVF.Section4.MuVFObject.UnaryChain I _ _ f₂) :
    ∃ W : MuVFObject M₀ S k, ∃ G : A.Hom W,
      IntegrationTCVF.Section4.MuVFObject.UnaryChain I A W G ∧
      ∀ x : G.toEssential.domain,
        (∃ hx : x.val ∈ f₁.toEssential.domain,
          (G.toEssential.equiv x).val .vf = (f₁.toEssential.equiv ⟨x.val, hx⟩).val .vf) ∨
        (∃ hx : x.val ∈ f₂.toEssential.domain,
          (G.toEssential.equiv x).val .vf = (f₂.toEssential.equiv ⟨x.val, hx⟩).val .vf) := by
  obtain ⟨F, hF⟩ := IntegrationTCVF.Section4.exists_tagPartitionHom I A
    hD₁ hD₂ hsub₁ hsub₂ hdisj hcover
  obtain ⟨G, hG, cG⟩ := IntegrationTCVF.Section4.exists_tagPairChain I hf₁ hf₂
  have cF : IntegrationTCVF.Section4.MuVFObject.UnaryChain I _ _ F :=
    IntegrationTCVF.Section4.MuVFObject.UnaryChain.step F
      (.inr fun x => (hF x).elim (fun h => congrFun h.2 .vf) (fun h => congrFun h.2 .vf))
  refine ⟨_, _, IntegrationTCVF.Section4.MuVFObject.UnaryChain.comp cF cG, fun x => ?_⟩
  let x₁ : F.toEssential.domain := ⟨x.val, x.property.1⟩
  let x₂ : G.toEssential.domain := ⟨(F.toEssential.equiv x₁).val, x.property.2⟩
  obtain ⟨_, hxl⟩ | ⟨_, hxr⟩ := hF x₁ <;>
    obtain ⟨a, ha, hya⟩ | ⟨b, hb, hyb⟩ := hG x₂
  · have e := (IntegrationTCVF.Section4.tagLeft_inj (S := S)) (hxl.symm.trans ha)
    have hx : x.val ∈ f₁.toEssential.domain := e.symm ▸ a.property
    have ea : a = (⟨x.val, hx⟩ : f₁.toEssential.domain) := Subtype.ext e.symm
    exact Or.inl ⟨hx, (congrFun hya .vf).trans
      (congrArg (fun z => (f₁.toEssential.equiv z).val .vf) ea)⟩
  · exact (IntegrationTCVF.Section4.tagLeft_ne_tagRight (S := S) _ _ (hxl.symm.trans hb)).elim
  · exact (IntegrationTCVF.Section4.tagLeft_ne_tagRight (S := S) _ _ (ha.symm.trans hxr)).elim
  · have e := (IntegrationTCVF.Section4.tagRight_inj (S := S)) (hxr.symm.trans hb)
    have hx : x.val ∈ f₂.toEssential.domain := e.symm ▸ b.property
    have eb : b = (⟨x.val, hx⟩ : f₂.toEssential.domain) := Subtype.ext e.symm
    exact Or.inr ⟨hx, (congrFun hyb .vf).trans
      (congrArg (fun z => (f₂.toEssential.equiv z).val .vf) eb)⟩

end GluingUnaryChains

end IntegrationTCVF.Section4
