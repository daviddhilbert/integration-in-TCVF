module

public import TCVFSection5.MainTheorems
public import Section5.DefinableTotalFunctions
public import TCVFSection5.IntegralsGammaBaseLifts
public import TCVFSection4.PaperForms
import all TCVFSection5.Lemma515Realization
import all TCVFSection4.RelativelyUnaryChains
import all TCVFSection4.GammaDiamond
import all Section2.TorsorDerivative
import all TCVFSection5.Prop525DiamondClasses
import all TCVFSection5.Lemma515Diamond
import all TCVFSection5.Lemma515DiamondStructure
import all TCVFSection4.FormGraph
import TCVFSection4.ContinuousCovariance

/-!
# Classes of signed VF objects

Ordinary signed classes are represented by essential isomorphisms, and proper signed
classes by chains of relatively unary diamond steps. Definable Jacobian and
totalization lemmas describe the maps used over retained field coordinates.
-/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {k : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "forget" => IntegrationTCVF.Section4.MuVFObject.toGamma
local notation "formExt" => IntegrationTCVF.Section4.MuGammaVFObject.formExt

local instance instPreorderTopologyGammaClass : TopologicalSpace K := Preorder.topology K

private theorem tagPair_toGamma_congr {A B C D : MuVFObject M₀ S k}
    (hAC : forget A = forget C) (hBD : forget B = forget D) :
    forget (tagPairObject A B) = forget (tagPairObject C D) := by
  rcases A with ⟨a, A, hA, hAd, hAf, ω, hω, hωg⟩
  rcases B with ⟨b, B, hB, hBd, hBf, σ, hσ, hσg⟩
  rcases C with ⟨c, C, hC, hCd, hCf, γ, hγ, hγg⟩
  rcases D with ⟨d, D, hD, hDd, hDf, δ, hδ, hδg⟩
  simp only [MuVFObject.toGamma, MuGammaVFObject.mk.injEq] at hAC hBD
  obtain ⟨rfl, hc, hw⟩ := hAC
  obtain ⟨rfl, hd, hs⟩ := hBD
  cases eq_of_heq hc
  cases eq_of_heq hd
  simp only [MuVFObject.toGamma, MuGammaVFObject.mk.injEq]
  refine ⟨rfl, HEq.rfl, heq_of_eq ?_⟩
  funext x
  change signedLabel O hO.out (Sum.elim ω σ ((tagPairEquiv A B).symm x)) =
    signedLabel O hO.out (Sum.elim γ δ ((tagPairEquiv A B).symm x))
  cases (tagPairEquiv A B).symm x with
  | inl a => exact congrFun (eq_of_heq hw) a
  | inr b => exact congrFun (eq_of_heq hs) b

private theorem gammaIsoLift_of_surjective (rv : RVAlgebraInputs S) (I : MuVFInputs S)
    (surj : Function.Surjective (MuVFObject.toGamma (S := S) (k := k)))
    (U : (muVF S).Obj k) {B : (muGammaVF S).Obj k}
    (h : (muGammaVF S).Iso (MuVFObject.toGamma U) B) :
    ∃ V : (muVF S).Obj k, MuVFObject.toGamma V = B ∧ (muVF S).Iso U V := by
  classical
  obtain ⟨B', hB'⟩ := surj B
  subst B
  change MuVFObject M₀ S k at U
  change (MuVFObject.toGamma U).Isomorphic (MuVFObject.toGamma B') at h
  obtain ⟨f⟩ := h
  let H : EssentialBijection (M := M₀) (S := S) k U.carrier B'.carrier := f.toEssential
  let σ := B'.form
  have hσ0 := B'.form_ne_zero
  have hσgraph := B'.form_graph
  obtain ⟨ω, hω0, hωgraph, N₁, hN₁, hsmall₁, hω⟩ :=
    IntegrationTCVF.Section4.exists_vfTransportedForm rv.interpret I U H
  obtain ⟨N₂, hN₂, hsmall₂, hΓ⟩ := f.generic
  obtain ⟨N₃, hN₃, hsmall₃, hreg⟩ := I.reg H
  let N := N₁ ∪ (N₂ ∪ N₃)
  have hN : SortedDefinableOver M₀ S.carrier N := hN₁.union (hN₂.union hN₃)
  have hsmall : VFDimLT N k :=
    I.toVFDimensionInputs.union hN₁ (hN₂.union hN₃) hsmall₁
      (I.toVFDimensionInputs.union hN₂ hN₃ hsmall₂ hsmall₃)
  let D := {y | ∃ hy : y ∈ H.range, (H.equiv.symm ⟨y, hy⟩).val ∉ N}
  have hD : SortedDefinableOver M₀ S.carrier D := by
    convert (H.symm.definable).preimage hN.compl using 1
    ext y
    exact ⟨fun ⟨hy, hx⟩ => ⟨(H.equiv.symm ⟨y, hy⟩).val, hx, hy, rfl⟩,
      fun ⟨x, hx, hy, he⟩ => ⟨hy, he.symm ▸ hx⟩⟩
  have hDsub : D ⊆ H.range := fun _ h => h.choose
  let τ (a : B'.carrier) := if ha : a.val ∈ D then ω ⟨a.val, hDsub ha⟩ else σ a
  have hτ0 (a : B'.carrier) : τ a ≠ 0 := by
    unfold τ
    split
    · exact hω0 _
    · exact hσ0 _
  have hτgraph : DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin B'.rvArity)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ ha : a ∈ B'.carrier, b .rv 0 = τ ⟨a, ha⟩) := by
    refine (((hωgraph.inter_left hD).union (hσgraph.inter_left hD.compl)).congr fun a b => ?_)
    constructor
    · rintro (⟨⟨ha, he⟩, hd⟩ | ⟨⟨ha, he⟩, hd⟩)
      · exact ⟨H.range_subset ha, by simpa [τ, hd] using he⟩
      · exact ⟨ha, by simpa [τ, σ, show a ∉ D from hd] using he⟩
    · rintro ⟨ha, he⟩
      by_cases hd : a ∈ D
      · exact Or.inl ⟨⟨hDsub hd, by simpa [τ, hd] using he⟩, hd⟩
      · exact Or.inr ⟨⟨ha, by simpa [τ, σ, hd] using he⟩, hd⟩
  let V : MuVFObject M₀ S k :=
    ⟨B'.rvArity, B'.carrier, B'.definable, B'.dimension, B'.finiteFibers, τ, hτ0, hτgraph⟩
  have hτ (a : B'.carrier) : signedLabel O hO.out (τ a) = (MuVFObject.toGamma B').form a := by
    by_cases ha : a.val ∈ D
    · let y : H.range := ⟨a.val, hDsub ha⟩
      let x := H.equiv.symm y
      have hx : x.val ∉ N := ha.choose_spec
      obtain ⟨J₁, hJ₁, e₁⟩ := hω x (fun hn => hx (Or.inl hn))
      obtain ⟨J₂, hJ₂, e₂⟩ := hΓ x (fun hn => hx (Or.inr (Or.inl hn)))
      obtain ⟨_, D', hD'⟩ := hreg x (fun hn => hx (Or.inr (Or.inr hn)))
      have hJ : J₁ = J₂ := (H.det_eq_of_regular hJ₁ hD').symm.trans
        (H.det_eq_of_regular hJ₂ hD')
      subst J₂
      have hy : H.equiv x = y := H.equiv.apply_symm_apply y
      change U.form ⟨x.val, H.domain_subset x.property⟩ =
        ω (H.equiv x) * GeneralizedEuler.Section2.rv O J₁ at e₁
      rw [hy] at e₁
      change (signedLabel O hO.out (U.form ⟨x.val, H.domain_subset x.property⟩) :
        WithZero (SignedValueGroup O)) =
        ((MuVFObject.toGamma B').form ⟨(H.equiv x).val, H.range_subset (H.equiv x).property⟩ :
          WithZero (SignedValueGroup O)) *
          signedValuation O hO.out J₁ at e₂
      rw [hy, signedValuation_eq_signedValue_rv, signedLabel_coe O hO.out (U.form_ne_zero _)] at e₂
      have hn : signedValue O hO.out (GeneralizedEuler.Section2.rv O J₁) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at e₂
        exact (map_ne_zero _).mpr (U.form_ne_zero _) e₂
      apply WithZero.coe_injective
      rw [show τ a = ω y from dite_eq_left ha, signedLabel_coe O hO.out (hω0 y)]
      apply mul_right_cancel₀ hn
      rw [← map_mul, ← e₁, e₂]
      rfl
    · simp [τ, ha, σ, MuVFObject.toGamma]
  have hV : MuVFObject.toGamma V = MuVFObject.toGamma B' := by
    change MuGammaVFObject.mk B'.rvArity B'.carrier B'.definable B'.dimension B'.finiteFibers
      (fun a => signedLabel O hO.out (τ a)) _ = MuVFObject.toGamma B'
    exact (MuGammaVFObject.mk.injEq ..).mpr
      ⟨rfl, HEq.rfl, heq_of_eq (funext hτ)⟩
  refine ⟨V, hV, ⟨⟨H, N, hN, hsmall, fun x hx => ?_⟩⟩⟩
  obtain ⟨J, hJ, hωJ⟩ := hω x (fun hn => hx (Or.inl hn))
  have hgood : (H.equiv x).val ∈ D :=
    ⟨(H.equiv x).property, by
      change (H.equiv.symm (H.equiv x)).val ∉ N
      rw [H.equiv.symm_apply_apply]
      exact hx⟩
  refine ⟨J, hJ, ?_⟩
  change _ = τ ⟨(H.equiv x).val, H.range_subset (H.equiv x).property⟩ *
    GeneralizedEuler.Section2.rv O J
  rw [show τ ⟨(H.equiv x).val, H.range_subset (H.equiv x).property⟩ = ω (H.equiv x) from
    dite_eq_left hgood]
  exact hωJ

/-- Equality of positive signed VF classes is realized by an essential isomorphism. -/
theorem muGammaVF_lpcls_eq_iff_of_surjective (H : IntegrationBaseInputs S)
    (surj : Function.Surjective (MuVFObject.toGamma (S := S) (k := k)))
    {A B : MuGammaVFObject M₀ S k} :
    (muGammaVF S).lpcls A = (muGammaVF S).lpcls B ↔ A.Isomorphic B := by
  have hsurj := surj
  choose lift hlift using hsurj
  let sum (U V : MuGammaVFObject M₀ S k) := forget (tagPairObject (lift U) (lift V))
  have sum_forget (U V : MuVFObject M₀ S k) :
      sum (forget U) (forget V) = forget (tagPairObject U V) :=
    tagPair_toGamma_congr (hlift (forget U)) (hlift (forget V))
  have liftIso {U V : (muGammaVF S).Obj k} (h : U.Isomorphic V) :
      ∃ X Y : MuVFObject M₀ S k, forget X = U ∧ forget Y = V ∧ X.Isomorphic Y := by
    obtain ⟨Y, hY, hi⟩ := gammaIsoLift_of_surjective H.rv H.dim surj (lift U)
      ((hlift U).symm ▸ h)
    exact ⟨lift U, Y, hlift U, hY, hi⟩
  have hEquiv := MuGammaVFObject.isomorphic_equivalence H.dim (k := k)
  refine lpcls_eq_iff (C := muGammaVF S) {
    sum := sum
    empty := forget (emptyVF (S := S) k)
    iso_refl := hEquiv.refl
    iso_symm := hEquiv.symm
    iso_trans := hEquiv.trans
    iso_sum := ?_
    sum_comm := ?_
    sum_assoc := ?_
    sum_empty := ?_
    iso_empty := ?_
    iso_cut := ?_ }
  · intro U U' V V' hU hV
    obtain ⟨X, X', rfl, rfl, hiX⟩ := liftIso hU
    obtain ⟨Y, Y', rfl, rfl, hiY⟩ := liftIso hV
    rw [sum_forget, sum_forget]
    exact MuVFObject.Isomorphic.toGamma (pair_iso H.dim hiX hiY)
  · intro U V
    obtain ⟨X, rfl⟩ := surj U
    obtain ⟨Y, rfl⟩ := surj V
    rw [sum_forget, sum_forget]
    exact MuVFObject.Isomorphic.toGamma (pair_comm H.dim X Y)
  · intro U V W
    obtain ⟨X, rfl⟩ := surj U
    obtain ⟨Y, rfl⟩ := surj V
    obtain ⟨Z, rfl⟩ := surj W
    change (sum (sum (forget X) (forget Y)) (forget Z)).Isomorphic
      (sum (forget X) (sum (forget Y) (forget Z)))
    rw [sum_forget X Y, sum_forget Y Z, sum_forget (tagPairObject X Y) Z,
      sum_forget X (tagPairObject Y Z)]
    exact MuVFObject.Isomorphic.toGamma (pair_assoc H.dim X Y Z)
  · intro U
    obtain ⟨X, rfl⟩ := surj U
    rw [sum_forget X (emptyVF (S := S) k)]
    exact MuVFObject.Isomorphic.toGamma (pair_empty H.dim X)
  · intro U hU
    obtain ⟨X, rfl⟩ := surj U
    exact MuVFObject.Isomorphic.toGamma (vf_iso_empty H.dim (A := X) hU)
  · intro U V W h
    obtain ⟨X, rfl⟩ := surj U
    obtain ⟨D₁, D₂, h₁, h₂, h₁X, h₂X, hdisj, hcover, hV, hW⟩ := h
    obtain ⟨Y, rfl, hiY⟩ := gammaIsoLift_of_surjective H.rv H.dim surj
      (IntegrationTCVF.Section3.MuVFObject.restrict X D₁ h₁ h₁X) hV
    obtain ⟨Z, rfl, hiZ⟩ := gammaIsoLift_of_surjective H.rv H.dim surj
      (IntegrationTCVF.Section3.MuVFObject.restrict X D₂ h₂ h₂X) hW
    change (forget X).Isomorphic (sum (forget Y) (forget Z))
    rw [sum_forget Y Z]
    exact MuVFObject.Isomorphic.toGamma (pair_cut H.dim
      ⟨D₁, D₂, h₁, h₂, h₁X, h₂X, hdisj, hcover, hiY, hiZ⟩)

section JacobianFamily

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
  {I R : Type} {d : ℕ} {g : (I → K) → (R → RV0 O) → (Fin d → K) → Fin d → K}

include hF

private theorem mixedPred_hasPartial_family
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := (Fin d ⊕ Fin d) ⊕ I) (R := R)
      (fun v t => v ∘ Sum.inl ∘ Sum.inr = g (v ∘ Sum.inr) t (v ∘ Sum.inl ∘ Sum.inl)))
    (i j : Fin d) :
    MixedPred (O := O) (J := L) (P := P) S (I := (Fin d ⊕ Unit) ⊕ I) (R := R)
      (fun v t => HasOrderDerivativeAt
        (fun r => g (v ∘ Sum.inr) t (Function.update (v ∘ Sum.inl ∘ Sum.inl) j r) i)
        (v (.inl (.inl j))) (v (.inl (.inr ())))) := by
  let A := (Fin d ⊕ Unit) ⊕ I
  let B := A ⊕ Unit
  let C := B ⊕ Unit
  let D := C ⊕ (Unit ⊕ (Fin d ⊕ Fin d))
  let x (c : Fin d) : D := .inl (.inl (.inl (.inl (.inl c))))
  let y (a : I) : D := .inl (.inl (.inl (.inr a)))
  let b : D := .inl (.inl (.inl (.inl (.inr ()))))
  let ε : D := .inl (.inl (.inr ()))
  let δ : D := .inl (.inr ())
  let z : D := .inr (.inl ())
  let u (c : Fin d) : D := .inr (.inr (.inl c))
  let w (c : Fin d) : D := .inr (.inr (.inr c))
  have hg₁ : MixedPred (O := O) (J := L) (P := P) S (fun (v : D → K) t =>
      v ∘ u = g (v ∘ y) t (Function.update (v ∘ x) j (v z))) :=
    (hg.comap (Sum.elim (Sum.elim (fun c => if c = j then z else x c) u) y) id).congr fun v t => by
      change v ∘ u = g (v ∘ y) t (fun c => v (if c = j then z else x c)) ↔ _
      rw [show (fun c => v (if c = j then z else x c)) = Function.update (v ∘ x) j (v z) by
        funext c
        by_cases h : c = j <;> simp [h] ]
  have hg₂ : MixedPred (O := O) (J := L) (P := P) S (fun (v : D → K) t =>
      v ∘ w = g (v ∘ y) t (v ∘ x)) :=
    hg.comap (Sum.elim (Sum.elim x w) y) id
  have hD := ((MixedPred.abs_sub_lt hF z (x j) δ).and (MixedPred.eq_vf (R := R) z (x j)).not).imp
    (hg₁.imp (hg₂.imp (mixedPred_increment_sq_lt hF ε z (x j) (u i) (w i) b)))
  have hC := (MixedPred.pos hF (.inr () : C)).and (hD.forall_vf (Y := Unit ⊕ (Fin d ⊕ Fin d)))
  have hB := (MixedPred.pos hF (.inr () : B)).imp (hC.exists_vf (Y := Unit))
  refine (hB.forall_vf (Y := Unit)).congr fun v t => ?_
  have sq (δ ε h y₁ y₂ : K) (hε : 0 < ε) (hn : h ≠ 0) :
      (y₁ - y₂ - δ * h) * (y₁ - y₂ - δ * h) < (ε * h) * (ε * h) ↔
        |(y₁ - y₂) / h - δ| < ε := by
    have he : (y₁ - y₂) / h - δ = (y₁ - y₂ - δ * h) / h := by field_simp
    rw [he, abs_div, div_lt_iff₀ (abs_pos.mpr hn), ← abs_of_pos hε, ← abs_mul,
      abs_lt_iff_mul_self_lt, abs_of_pos hε]
  let a := v ∘ Sum.inl ∘ Sum.inl
  let f := g (v ∘ Sum.inr) t
  constructor
  · intro H e he
    obtain ⟨r, hr, hall⟩ := H (fun _ => e) he
    simp only [x, y, b, δ, ε, z, u, w, Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hall hr
    refine ⟨r (), hr, fun h hn hlt => ?_⟩
    have hineq := hall (Sum.elim (fun _ => a j + h)
      (Sum.elim (f (Function.update a j (a j + h))) (f a)))
      ⟨⟨by simp [a]; linarith [(abs_lt.mp hlt).2], by simp [a]; linarith [(abs_lt.mp hlt).1]⟩,
        by simpa [a] using hn⟩ rfl rfl
    simp only [Sum.elim_inl, Sum.elim_inr] at hineq
    apply (sq _ _ _ _ _ he hn).mp
    simpa only [a, f, Function.comp_def, Function.update_eq_self, add_sub_cancel_left] using hineq
  · intro H e he
    obtain ⟨r, hr, hall⟩ := H (e ()) he
    refine ⟨fun _ => r, hr, fun v' hv' h₁ h₂ => ?_⟩
    simp only [x, y, b, δ, ε, z, u, w, Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hv' h₁ h₂ ⊢
    obtain ⟨⟨h₁', h₂'⟩, hn⟩ := hv'
    have hh : v' (Sum.inl ()) - v (.inl (.inl j)) ≠ 0 := sub_ne_zero.mpr hn
    have hlt : |v' (Sum.inl ()) - v (.inl (.inl j))| < r := abs_lt.mpr ⟨by linarith, h₁'⟩
    have hs := hall _ hh hlt
    simp only [Function.comp_def, add_sub_cancel, Function.update_eq_self] at hs
    rw [congrFun h₁ i, congrFun h₂ i]
    exact (sq _ _ _ _ _ he hh).mpr hs

/-- The field Jacobian in the fiber coordinates is definable with field and RV parameters. -/
theorem mixedPred_hasVFJacobian_field_family
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := (Fin d ⊕ Fin d) ⊕ I) (R := R)
      (fun v t => v ∘ Sum.inl ∘ Sum.inr = g (v ∘ Sum.inr) t (v ∘ Sum.inl ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := (Fin d ⊕ Unit) ⊕ I) (R := R)
      (fun v t => HasVFJacobianAt (g (v ∘ Sum.inr) t) (v ∘ Sum.inl ∘ Sum.inl) (v (.inl (.inr ())))) := by
  let V := ((Fin d ⊕ Unit) ⊕ I) ⊕ (Fin d × Fin d)
  let W := fun s => (S.carrier s : Type u) ⊕ VRVars V R s
  have hD : MixedPred (O := O) (J := L) (P := P) S (I := V) (R := R)
      (fun v t => ∀ i j : Fin d, HasOrderDerivativeAt
        (fun r => g (v ∘ Sum.inl ∘ Sum.inr) t (Function.update (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) j r) i)
        (v (.inl (.inl (.inl j)))) (v (.inr (i, j)))) :=
    (MixedPred.iInter fun ij : Fin d × Fin d =>
      (mixedPred_hasPartial_family hF hg ij.1 ij.2).comap
        (Sum.elim (Sum.elim (fun c => (.inl (.inl (.inl c)) : V)) (fun _ => .inr ij))
          (fun c => .inl (.inr c))) id).congr fun _ _ => Prod.forall
  obtain ⟨τ, hτ⟩ := exists_det_term O hO.out P (W := W) (F := F)
    (fun i j => (.var (.inr (.inr (i, j))) : SortedTerm L E W .vf)) hF
  have hdet : MixedPred (O := O) (J := L) (P := P) S (I := V) (R := R)
      (fun v _ => v (.inl (.inl (.inr ()))) = Matrix.det (fun i j => v (.inr (i, j)))) := by
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars V R) .vf (.inl (.inl (.inr ()))) τ
    unfold MixedPred
    convert h using 1
    ext x
    simp only [mem_ofPred_eq]
    rw [hτ]
    rfl
  refine ((hD.and hdet).exists_vf (Y := Fin d × Fin d)).congr fun _ _ => ?_
  exact ⟨fun ⟨D, hD, hdet⟩ => ⟨Matrix.of fun i j => D (i, j), hD, hdet.symm⟩,
    fun ⟨D, hD, hdet⟩ => ⟨fun ij => D ij.1 ij.2, hD, hdet.symm⟩⟩

end JacobianFamily

/-- Failure of the signed Jacobian identity on a fiber of a definable total map. -/
theorem mixedPred_signedJacobianBad {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n d : ℕ}
    (A B : MuGammaVFObject M₀ S (n + d))
    {f : ((Fin (n + d) → K) × (Fin A.rvArity → RV0 O)) →
      (Fin (n + d) → K) × (Fin B.rvArity → RV0 O)}
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn univ f)) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t =>
      (v, t) ∈ fromSorted A.carrier ∧ f (v, t) ∈ fromSorted B.carrier ∧
      ∃ J : K, HasVFJacobianAt (fun w => (f (combine (v ∘ Fin.castAdd d) w, t)).1 ∘ Fin.natAdd n)
        (v ∘ Fin.natAdd n) J ∧ formExt A (v, t) ≠ formExt B (f (v, t)) * signedValuation O hO.out J) := by
  let X := Fin (n + d)
  let U := Fin A.rvArity
  let V := Fin B.rvArity
  let W := (Fin d ⊕ Fin d) ⊕ Fin n
  let g (a : Fin n → K) (t : U → RV0 O) (w : Fin d → K) :=
    (f (combine a w, t)).1 ∘ Fin.natAdd n
  have hg : MixedPred (O := O) (J := L) (P := P) S (I := W) (R := U)
      (fun v t => v ∘ Sum.inl ∘ Sum.inr = g (v ∘ Sum.inr) t (v ∘ Sum.inl ∘ Sum.inl)) := by
    let take : X → W ⊕ X := Fin.addCases (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl ∘ Sum.inl)
    have h₁ := hf.comap (I' := W ⊕ X) (R' := U ⊕ V) (Sum.elim take Sum.inr) id
    have h₂ := MixedPred.iInter fun i : Fin d =>
      MixedPred.eq_vf (S := S) (R := U ⊕ V) (.inl (.inl (.inr i)) : W ⊕ X) (.inr (Fin.natAdd n i))
    refine ((h₁.and h₂).exists_mixed).congr fun v t => ?_
    have ht (y : X → K) : Sum.elim v y ∘ take =
        combine (v ∘ Sum.inr) (v ∘ Sum.inl ∘ Sum.inl) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp [take, Function.comp_def, combine_castAdd, combine_natAdd]
    change (∃ (y : X → K) (s : V → RV0 O),
      ((Sum.elim v y ∘ take, t) ∈ (univ : Set ((X → K) × (U → RV0 O))) ∧
        f (Sum.elim v y ∘ take, t) = (y, s)) ∧
      ∀ i : Fin d, v (.inl (.inr i)) = y (Fin.natAdd n i)) ↔ _
    simp only [ht, mem_univ, true_and]
    constructor
    · rintro ⟨y, s, hy, he⟩
      funext i
      exact (he i).trans (congrFun (congrArg Prod.fst hy) (Fin.natAdd n i)).symm
    · intro hy
      exact ⟨_, _, rfl, congrFun hy⟩

  let Y := X ⊕ Unit
  let Z := V ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Unit ⊕ Unit)))
  let J : X ⊕ Y := .inr (.inr ())
  let jA : U ⊕ Z := .inr (.inr (.inl 0))
  let jB : U ⊕ Z := .inr (.inr (.inr (.inl 0)))
  let jJ : U ⊕ Z := .inr (.inr (.inr (.inr (.inl ()))))
  let jP : U ⊕ Z := .inr (.inr (.inr (.inr (.inr ()))))
  let tag : V → U ⊕ Z := Sum.inr ∘ Sum.inl
  let vf : X → X ⊕ Y := Sum.inr ∘ Sum.inl
  let sv := signedValue O hO.out
  have hgraph := hf.comap (I' := X ⊕ Y) (R' := U ⊕ Z) (Sum.elim Sum.inl vf)
    (Sum.elim Sum.inl tag)
  have hJac := (mixedPred_hasVFJacobian_field_family hF hg).comap (I' := X ⊕ Y) (R' := U ⊕ Z)
    (Sum.elim (Sum.elim (Sum.inl ∘ Fin.natAdd n) (fun _ => J)) (Sum.inl ∘ Fin.castAdd d)) Sum.inl
  have hA := (mixedPred_extendFormByZero (fun x => (A.form x : WithZero _)) sv A.form_graph).comap
    (I' := X ⊕ Y) (R' := U ⊕ Z) Sum.inl (Sum.elim Sum.inl (fun _ => jA))
  have hB := (mixedPred_extendFormByZero (fun x => (B.form x : WithZero _)) sv B.form_graph).comap
    (I' := X ⊕ Y) (R' := U ⊕ Z) vf (Sum.elim tag (fun _ => jB))
  have hVal := mixedPred_rv_eq (S := S) J jJ
  have hMul := mixedPred_of_isRVSet (S := S) (I := X ⊕ Y) (isRVSet_mul jB jJ jP) id
  have hNe := (mixedPred_of_isRVSet (S := S) (I := X ⊕ Y) (isRVSet_signedValue_eq jA jP) id).not
  refine ((hgraph.and (hJac.and (hA.and (hB.and (hVal.and (hMul.and hNe)))))).exists_mixed).congr
    fun v t => ?_
  change (∃ (y : Y → K) (s : Z → RV0 O),
    ((v, t) ∈ (univ : Set ((X → K) × (U → RV0 O))) ∧
      f (v, t) = (y ∘ Sum.inl, s ∘ Sum.inl)) ∧
    HasVFJacobianAt (g (v ∘ Fin.castAdd d) t) (v ∘ Fin.natAdd n) (y (.inr ())) ∧
    (mixedPoint v t ∈ A.carrier ∧ sv (Sum.elim t s jA) = formExt A (v, t)) ∧
    (mixedPoint (y ∘ Sum.inl) (s ∘ Sum.inl) ∈ B.carrier ∧
      sv (Sum.elim t s jB) = formExt B (y ∘ Sum.inl, s ∘ Sum.inl)) ∧
    Sum.elim t s jJ = rv O (y (.inr ())) ∧
    Sum.elim t s jP = Sum.elim t s jB * Sum.elim t s jJ ∧
    sv (Sum.elim t s jA) ≠ sv (Sum.elim t s jP)) ↔ _
  constructor
  · rintro ⟨y, s, ⟨_, hf'⟩, hJ, ⟨ha, hω⟩, ⟨hb, hσ⟩, hv, hp, hne⟩
    refine ⟨ha, hf'.symm ▸ hb, y (.inr ()), hJ, ?_⟩
    rw [hp, map_mul, hω, hσ, hv, ← signedValuation_eq_signedValue_rv, ← hf'] at hne
    exact hne
  · rintro ⟨ha, hb, j, hj, hne⟩
    let p := f (v, t)
    obtain ⟨a, ha'⟩ := exists_signedValue_eq (A.form ⟨mixedPoint v t, ha⟩)
    obtain ⟨b, hb'⟩ := exists_signedValue_eq (B.form ⟨mixedPoint p.1 p.2, hb⟩)
    have ha'' : sv a = formExt A (v, t) :=
      ha'.trans (gammaFormExt_eq A (mixedPoint v t) ha).symm
    have hb'' : sv b = formExt B p :=
      hb'.trans (gammaFormExt_eq B (mixedPoint p.1 p.2) hb).symm
    refine ⟨Sum.elim p.1 (fun _ => j), Sum.elim p.2
      (Sum.elim (fun _ => a) (Sum.elim (fun _ => b)
        (Sum.elim (fun _ => rv O j) (fun _ => b * rv O j)))),
      ⟨mem_univ _, rfl⟩, hj, ⟨ha, ha''⟩, ⟨hb, hb''⟩, rfl, rfl, ?_⟩
    change sv a ≠ sv (b * rv O j)
    rw [map_mul, ha'', hb'', ← signedValuation_eq_signedValue_rv]
    exact hne

/-- Complete the single-valued part of a definable relation with a constant output. -/
theorem totalize_definable_functional_part {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n m r s : ℕ}
    {Q : ((Fin n → K) × (Fin r → RV0 O)) → ((Fin m → K) × (Fin s → RV0 O)) → Prop}
    (hQ : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin m) (R := Fin r ⊕ Fin s)
      (fun v t => Q (v ∘ Sum.inl, t ∘ Sum.inl) (v ∘ Sum.inr, t ∘ Sum.inr))) :
    ∃ f : ((Fin n → K) × (Fin r → RV0 O)) → (Fin m → K) × (Fin s → RV0 O),
      MixedPred (O := O) (J := L) (P := P) S (GraphOn univ f) ∧
      ∀ x y, Q x y → (∀ z, Q x z → z = y) → f x = y := by
  classical
  let I := (Fin n ⊕ Fin m) ⊕ Fin m
  let R := (Fin r ⊕ Fin s) ⊕ Fin s
  have hn : MixedPred (O := O) (J := L) (P := P) S (I := I) (R := R) (fun v t =>
      (v ∘ Sum.inr, t ∘ Sum.inr) ≠ (v ∘ Sum.inl ∘ Sum.inr, t ∘ Sum.inl ∘ Sum.inr)) :=
    ((MixedPred.iInter fun i : Fin m => (MixedPred.eq_vf (S := S) (R := R)
        (.inr i : I) (.inl (.inr i)))).and
      (MixedPred.iInter fun i : Fin s => (MixedPred.eq_rv (S := S) (I := I)
        (.inr i : R) (.inl (.inr i))))).not.congr fun _ _ =>
          not_congr ⟨fun ⟨hv, ht⟩ => Prod.ext (funext hv) (funext ht),
            fun he => ⟨congrFun (congrArg Prod.fst he), congrFun (congrArg Prod.snd he)⟩⟩
  have hother := (hQ.comap (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
    (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).and hn
  have hg := hQ.and (hother.exists_mixed.not)
  let U := MixedVariables n (Fin r)
  let V := MixedVariables m (Fin s)
  let G (x : SortedAssignment (CanonicalSort O) U) (y : SortedAssignment (CanonicalSort O) V) :=
    Q (mixedTuple x) (mixedTuple y) ∧ ∀ z, Q (mixedTuple x) z → z = mixedTuple y
  have hd : DefinableRelation M₀ S.carrier G := by
    unfold DefinableRelation
    let rel (c : TCsort) : VRVars (Fin n ⊕ Fin m) (Fin r ⊕ Fin s) c → SumVariables U V c := by
      cases c <;> exact id
    obtain ⟨φ, hφ⟩ := hg.pullback_relabel rel
    refine ⟨φ, fun w => Iff.trans ?_ (hφ w)⟩
    simp only [mem_ofPred_eq, G, mixedTuple, not_exists, not_and, not_not, Prod.forall]
    rfl
  let z : SortedAssignment (CanonicalSort O) V := mixedPoint 0 0
  have hz : DefinableRelation M₀ S.carrier (fun (_ : SortedAssignment (CanonicalSort O) U) y => z = y) := by
    let W := SumVariables U V
    have hv (j : Fin m) : SortedDefinableOver M₀ S.carrier
        {a : SortedAssignment (CanonicalSort O) W | a .vf (.inr j) = 0} := by
      have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
        (Var := W) .vf (.inr j) (vfZeroTerm F)
      convert h using 1
      ext w
      rw [mem_ofPred_eq, mem_ofPred_eq, realize_vfZeroTerm O hO.out P hF]
    have hr (j : Fin s) : SortedDefinableOver M₀ S.carrier
        {a : SortedAssignment (CanonicalSort O) W | a .rv (.inr j) = 0} :=
      SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier) (Var := W)
        .rv (.inr j) ⟨0, zero_mem_base (S := S)⟩
    unfold DefinableRelation
    obtain ⟨φ, hφ⟩ := (SortedDefinableOver.iInter hv).inter (SortedDefinableOver.iInter hr)
    refine ⟨φ, fun w => Iff.trans ?_ (hφ w)⟩
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨fun i => (congrFun (congrFun h .vf) i).symm,
        fun i => (congrFun (congrFun h .rv) i).symm⟩,
      fun h => by
        funext s i
        cases s
        · exact (h.1 i).symm
        · exact (h.2 i).symm⟩
  obtain ⟨g, hg, hgdef⟩ := definable_total_function G hd
    (fun _ y z hy hz => mixedTuple_injective (hy.2 _ hz.1).symm) z hz
  let f (x : (Fin n → K) × (Fin r → RV0 O)) := mixedTuple (g (mixedPoint x.1 x.2))
  refine ⟨f, ?_, fun x y h hu => ?_⟩
  · unfold DefinableRelation at hgdef
    let rel (c : TCsort) : SumVariables U V c → VRVars (Fin n ⊕ Fin m) (Fin r ⊕ Fin s) c := by
      cases c <;> exact id
    obtain ⟨φ, hφ⟩ := hgdef.pullback_relabel rel
    refine ⟨φ, fun w => Iff.trans ?_ (hφ w)⟩
    let x : SortedAssignment (CanonicalSort O) U := fun s => w s ∘ rel s ∘ Sum.inl
    let y : SortedAssignment (CanonicalSort O) V := fun s => w s ∘ rel s ∘ Sum.inr
    change (mixedTuple x ∈ univ ∧ f (mixedTuple x) = mixedTuple y) ↔ g x = y
    have he : f (mixedTuple x) = mixedTuple (g x) := congrArg (mixedTuple ∘ g) (mixedPoint_eta x)
    rw [he]
    exact ⟨fun h => mixedTuple_injective h.2, fun h => ⟨mem_univ _, congrArg mixedTuple h⟩⟩
  · exact congrArg mixedTuple (hg (mixedPoint x.1 x.2) (mixedPoint y.1 y.2) ⟨h, hu⟩)

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L} {k : ℕ}

local instance instPreorderTopologyGammaDiamondClasses : TopologicalSpace K := Preorder.topology K

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "V◇" => muVFDiamondLevels O L P S
local notation "ΓV◇" => muGammaVFDiamondLevels O L P S
local notation "forget" => IntegrationTCVF.Section4.MuVFObject.toGamma
local notation "Point[" k ", " r "]" => SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

private theorem dbPair_toGamma_congr (cov : CovarianceInputs (L := L) O P F)
    {A B C D : MuVFObject M₀ S k} (hAC : forget A = forget C) (hBD : forget B = forget D) :
    forget (dbPair cov A B) = forget (dbPair cov C D) := by
  rcases A with ⟨a, A, hA, hAd, hAf, ω, hω, hωg⟩
  rcases B with ⟨b, B, hB, hBd, hBf, σ, hσ, hσg⟩
  rcases C with ⟨c, C, hC, hCd, hCf, γ, hγ, hγg⟩
  rcases D with ⟨d, D, hD, hDd, hDf, δ, hδ, hδg⟩
  simp only [MuVFObject.toGamma, MuGammaVFObject.mk.injEq] at hAC hBD
  obtain ⟨rfl, hc, hw⟩ := hAC
  obtain ⟨rfl, hd, hs⟩ := hBD
  cases eq_of_heq hc
  cases eq_of_heq hd
  simp only [MuVFObject.toGamma, MuGammaVFObject.mk.injEq]
  refine ⟨rfl, HEq.rfl, heq_of_eq ?_⟩
  funext x
  let X : MuVFObject M₀ S k := ⟨a, A, hA, hAd, hAf, ω, hω, hωg⟩
  let Y : MuVFObject M₀ S k := ⟨b, B, hB, hBd, hBf, σ, hσ, hσg⟩
  change signedLabel O hO.out (Sum.elim ω σ ((dbPairEquiv X Y).symm x)) =
    signedLabel O hO.out (Sum.elim γ δ ((dbPairEquiv X Y).symm x))
  cases (dbPairEquiv X Y).symm x with
  | inl a => exact congrFun (eq_of_heq hw) a
  | inr b => exact congrFun (eq_of_heq hs) b

private def signedDiamondObject (cov : CovarianceInputs (L := L) O P F)
    (A : V◇.Obj k) : ΓV◇.Obj k :=
  ⟨forget A.1, A.2.toGamma cov⟩

private def signedDiamondHom (cov : CovarianceInputs (L := L) O P F)
    {A B : MuVFObject M₀ S k} (f : DiamondHom A B) : GammaDiamondHom (forget A) (forget B) where
  map := f.map
  chain := by
    obtain ⟨_, p⟩ := f
    induction p with
    | refl X hX => exact .refl _ (hX.toGamma cov)
    | cons hX s _ ih => exact .cons (hX.toGamma cov) s.toGamma ih

private theorem signedDiamondHom_of_step
    {X Y : ΓV◇.Obj k} (f : ΓV◇.Iso X Y) : Nonempty (GammaDiamondHom X.1 Y.1) := by
  obtain ⟨s⟩ := f
  exact ⟨s.map, .cons X.2 s (.refl Y.1 Y.2)⟩

private theorem proper_restrict_of_signedDiamondStep (cov : CovarianceInputs (L := L) O P F)
    {A : MuVFObject M₀ S k} {B : MuGammaVFObject M₀ S k}
    (hA : MuVFObject.IsProperInvariantObject A) {D : Set Point[k, A.rvArity]}
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A.carrier)
    (f : GammaDiamondStep (IntegrationTCVF.Section4.MuGammaVFObject.restrict (forget A) D hD hDA) B) :
    MuVFObject.IsProperInvariantObject (IntegrationTCVF.Section3.MuVFObject.restrict A D hD hDA) := by
  let R := IntegrationTCVF.Section3.MuVFObject.restrict A D hD hDA
  obtain ⟨δ, hδ, hδf⟩ := f.covariant.exists_uniform cov
  obtain ⟨γ, hγ, hγf⟩ := form_uniform cov hA
  refine isProperInvariantObject_of_const cov R
    ⟨f.covariant.bounded_dom, f.covariant.doublyBounded_dom, δ, hδ, fun s =>
      (isInvariant_const_iff hδ).mpr ?_⟩ ⟨γ, hγ, fun p hp b hb hbR => ?_⟩
  · intro a ha b hb
    have hd : a ∈ fiberDom (fromSorted R.carrier) f.map s (f.map (a, s)).2 := ⟨ha, rfl⟩
    obtain ⟨_, _, _, hdom, _⟩ := hδf s _ ⟨a, hd⟩
    exact ((isInvariant_const_iff hδ).mp hdom a hd hb).1
  · have he {p} (hp : p ∈ fromSorted R.carrier) :
        MuVFObject.formExt R p = MuVFObject.formExt A p :=
      (dbRestrictionTag hD hDA).form p hp
    rw [he hbR, he hp]
    exact (hγf _ (hDA hp) b hb).2

private def signedDiamondChainLevels (S : SortedSubstructure M₀) : GradedScissors :=
  { muGammaVFDiamondLevels O L P S with Iso := fun X Y => Nonempty (GammaDiamondHom X.1 Y.1) }

private theorem signedDiamondHom_lpcls_eq {X Y : MuGammaVFObject M₀ S k}
    (f : GammaDiamondHom X Y) (hX : MuGammaVFObject.IsProperInvariantObject X)
    (hY : MuGammaVFObject.IsProperInvariantObject Y) :
    ΓV◇.lpcls ⟨X, hX⟩ = ΓV◇.lpcls ⟨Y, hY⟩ := by
  obtain ⟨_, p⟩ := f
  induction p with
  | refl => rfl
  | cons hX s p ih =>
    have hMiddle := by cases p <;> assumption
    exact (GradedScissors.lpcls_eq_of_iso (C := ΓV◇)
      (U := ⟨_, hX⟩) (V := ⟨_, hMiddle⟩) ⟨s⟩).trans (ih hMiddle hY)

/-- Equal positive classes of proper invariant signed VF objects are related by
a composite of signed diamond steps. -/
theorem muGammaVFDiamondLevels_lpcls_eq_iff_hom_of_surjective (H : IntegrationBaseInputs S)
    (cov : CovarianceInputs (L := L) O P H.rv.terms)
    (liftProper : ∀ X : ΓV◇.Obj k, ∃ U : V◇.Obj k, forget U.1 = X.1)
    {A B : ΓV◇.Obj k} :
    ΓV◇.lpcls A = ΓV◇.lpcls B ↔ Nonempty (GammaDiamondHom A.1 B.1) := by
  classical
  let C := signedDiamondChainLevels S
  let toGamma := signedDiamondObject (S := S) (k := k) cov
  have surj : Function.Surjective toGamma := by
    intro X
    obtain ⟨U, he⟩ := liftProper X
    exact ⟨U, Subtype.ext he⟩
  have hsurj := surj
  choose lift hlift using hsurj
  let pair (U V : V◇.Obj k) : V◇.Obj k := ⟨dbPair cov U.1 V.1, dbPair_proper cov U.2 V.2⟩
  let sum (X Y : C.Obj k) : C.Obj k := toGamma (pair (lift X) (lift Y))
  let empty : C.Obj k := toGamma (dbEmptyVF cov k)
  have sum_forget (U V : V◇.Obj k) : sum (toGamma U) (toGamma V) = toGamma (pair U V) :=
    Subtype.ext (dbPair_toGamma_congr cov (congrArg Subtype.val (hlift (toGamma U)))
      (congrArg Subtype.val (hlift (toGamma V))))
  have liftHom {X Y : C.Obj k} (f : GammaDiamondHom X.1 Y.1) :
      ∃ U V : V◇.Obj k, toGamma U = X ∧ toGamma V = Y ∧ Nonempty (DiamondHom U.1 V.1) := by
    obtain ⟨V, hV, hv, hf⟩ := lemma_4_30_hom cov H.dim H.lift.baseVFPoints f (lift X).1 (lift X).2
      (congrArg Subtype.val (hlift X))
    exact ⟨lift X, ⟨V, hV⟩, hlift X, Subtype.ext hv, hf⟩
  let data : SumData C k := by
    refine
      { sum := sum
        empty := empty
        iso_refl := fun X => ⟨GammaDiamondHom.id X.1 X.2⟩
        iso_symm := fun {_ Y} ⟨f⟩ => ⟨f.symm cov H.dim Y.2⟩
        iso_trans := fun ⟨f⟩ ⟨g⟩ => ⟨f.comp g⟩
        iso_sum := ?_
        sum_comm := ?_
        sum_assoc := ?_
        sum_empty := ?_
        iso_empty := ?_
        iso_cut := ?_ }
    · intro X X' Y Y' ⟨f⟩ ⟨g⟩
      obtain ⟨U, U', rfl, rfl, ⟨f'⟩⟩ := liftHom f
      obtain ⟨V, V', rfl, rfl, ⟨g'⟩⟩ := liftHom g
      change Nonempty (GammaDiamondHom (sum (toGamma U) (toGamma V)).1
        (sum (toGamma U') (toGamma V')).1)
      rw [sum_forget, sum_forget]
      exact (dbPair_hom cov H.dim f' g' U'.2).map (signedDiamondHom cov)
    · intro X Y
      obtain ⟨U, rfl⟩ := surj X
      obtain ⟨V, rfl⟩ := surj Y
      change Nonempty (GammaDiamondHom (sum (toGamma U) (toGamma V)).1
        (sum (toGamma V) (toGamma U)).1)
      rw [sum_forget, sum_forget]
      exact signedDiamondHom_of_step (X := toGamma (pair U V)) (Y := toGamma (pair V U))
        ((dbPair_comm cov U.2 V.2).map DiamondStep.toGamma)
    · intro X Y Z
      obtain ⟨U, rfl⟩ := surj X
      obtain ⟨V, rfl⟩ := surj Y
      obtain ⟨W, rfl⟩ := surj Z
      change Nonempty (GammaDiamondHom (sum (sum (toGamma U) (toGamma V)) (toGamma W)).1
        (sum (toGamma U) (sum (toGamma V) (toGamma W))).1)
      rw [sum_forget U V, sum_forget V W, sum_forget, sum_forget]
      exact signedDiamondHom_of_step (X := toGamma (pair (pair U V) W))
        (Y := toGamma (pair U (pair V W))) ((dbPair_assoc cov U.2 V.2 W.2).map DiamondStep.toGamma)
    · intro X
      obtain ⟨U, rfl⟩ := surj X
      change Nonempty (GammaDiamondHom (sum (toGamma U) (toGamma (dbEmptyVF cov k))).1 (toGamma U).1)
      rw [sum_forget]
      exact signedDiamondHom_of_step (X := toGamma (pair U (dbEmptyVF cov k))) (Y := toGamma U)
        ((dbPair_empty cov U.2).map DiamondStep.toGamma)
    · intro X hX
      obtain ⟨U, rfl⟩ := surj X
      exact signedDiamondHom_of_step (X := toGamma U) (Y := empty)
        ((dbIso_empty cov (A := U.1) hX).map DiamondStep.toGamma)
    · intro X Y Z h
      obtain ⟨U, rfl⟩ := surj X
      obtain ⟨D₁, D₂, h₁, h₂, h₁U, h₂U, hd, hc, ⟨f⟩, ⟨g⟩⟩ := h
      let R := IntegrationTCVF.Section3.MuVFObject.restrict U.1 D₁ h₁ h₁U
      let Q := IntegrationTCVF.Section3.MuVFObject.restrict U.1 D₂ h₂ h₂U
      have hR := proper_restrict_of_signedDiamondStep cov U.2 h₁ h₁U f
      have hQ := proper_restrict_of_signedDiamondStep cov U.2 h₂ h₂U g
      obtain ⟨V, hV, hv, hf⟩ := lemma_4_30 cov H.dim H.lift.baseVFPoints
        (hR.toGamma cov) Y.2 f R hR rfl
      obtain ⟨W, hW, hw, hg⟩ := lemma_4_30 cov H.dim H.lift.baseVFPoints
        (hQ.toGamma cov) Z.2 g Q hQ rfl
      have hY : toGamma ⟨V, hV⟩ = Y := Subtype.ext hv
      have hZ : toGamma ⟨W, hW⟩ = Z := Subtype.ext hw
      have hsum : sum Y Z = toGamma (pair ⟨V, hV⟩ ⟨W, hW⟩) :=
        (congrArg₂ sum hY hZ).symm.trans (sum_forget ⟨V, hV⟩ ⟨W, hW⟩)
      refine (congrArg (fun T : C.Obj k => Nonempty (GammaDiamondHom (toGamma U).1 T.1))
        hsum).mpr ?_
      exact (dbPair_cut_hom cov H.dim
        (A := U) (B := ⟨V, hV⟩) (C := ⟨W, hW⟩)
        ⟨D₁, D₂, h₁, h₂, h₁U, h₂U, hd, hc, hf, hg⟩).map (signedDiamondHom cov)
  have hiso (X Y : ΓV◇.Obj k) (h : ΓV◇.Iso X Y) : C.Iso X Y := signedDiamondHom_of_step h
  let toChains := ΓV◇.levelPlusMap C id hiso (fun _ _ _ h => h) (fun _ h => h)
  have hmap (X : ΓV◇.Obj k) : toChains (ΓV◇.lpcls X) = C.lpcls X :=
    GradedScissors.levelPlusMap_lpcls (C := ΓV◇) C id hiso (fun _ _ _ h => h) (fun _ h => h) X
  exact ⟨fun h => (lpcls_eq_iff data (U := A) (V := B)).mp
    ((hmap A).symm.trans ((congrArg toChains h).trans (hmap B))),
    fun ⟨f⟩ => signedDiamondHom_lpcls_eq f A.2 B.2⟩


/-- Equal classes are related by signed diamond morphisms over a base with RV form lifts. -/
theorem muGammaVFDiamondLevels_lpcls_eq_iff_hom (H : IntegrationBaseInputs S)
    (cov : CovarianceInputs (L := L) O P H.rv.terms) (Γ : GammaLiftInputs S)
    {A B : ΓV◇.Obj k} :
    ΓV◇.lpcls A = ΓV◇.lpcls B ↔ Nonempty (GammaDiamondHom A.1 B.1) :=
  muGammaVFDiamondLevels_lpcls_eq_iff_hom_of_surjective H cov (fun X => by
    obtain ⟨U, hU, he⟩ := IntegrationTCVF.Section4.MuGammaVFObject.exists_proper_toGamma
      cov H.prep H.lift.baseVFPoints Γ X.1 X.2
    exact ⟨⟨U, hU⟩, he⟩)

/-- Proper invariant signed objects over a generated field base admit proper RV forms. -/
theorem exists_proper_vf_toGamma_eq_baseAt (H : IntegrationBaseInputs S) (Γ : GammaLiftInputs S)
    {r : ℕ} (a : Fin r → K) (Ha : IntegrationBaseInputs (baseAt S a))
    (cov : CovarianceInputs (L := L) O P Ha.rv.terms)
    (A : MuGammaVFObject M₀ (baseAt S a) k) (hA : MuGammaVFObject.IsProperInvariantObject A) :
    ∃ B : MuVFObject M₀ (baseAt S a) k, MuVFObject.IsProperInvariantObject B ∧ forget B = A := by
  classical
  obtain ⟨q, label, hlabel, hloc, hconst⟩ := gammaDiamond_rvLabel cov Ha.prep Ha.lift.baseVFPoints A hA
  let C := fromSorted A.carrier
  let D := label '' C
  let point (u : D) := Classical.choose u.property
  have hpoint (u : D) : point u ∈ C ∧ label (point u) = u.val :=
    Classical.choose_spec u.property
  let σ (u : D) : SignedValueGroup O :=
    A.form ⟨mixedPoint (point u).1 (point u).2, (hpoint u).1⟩
  have hσ (x : VFPoint O k A.rvArity) (hx : x ∈ C) (u : D) (he : label x = u.val) :
      (σ u : WithZero (SignedValueGroup O)) = MuGammaVFObject.formExt A x :=
    (gammaFormExt_eq A _ (hpoint u).1).symm.trans
      (hconst (point u) (hpoint u).1 x hx ((hpoint u).2.trans he.symm))
  have hΓ := IntegrationTCVF.Section4.mixedPred_extendFormByZero
    (fun x => (A.form x : WithZero (SignedValueGroup O))) (signedValue O hO.out) A.form_graph
  have hσdef : SortedDefinableOver M₀ (baseAt S a).carrier (gammaGraph σ) := by
    rw [IntegrationTCVF.Section3.DegreeZero.gammaGraph_eq]
    have h := (hlabel.comap (I' := Empty ⊕ Fin k) Sum.inr
      (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))).and
      (hΓ.comap Sum.inr (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))
    refine IntegrationTCVF.Section4.isRVSet_of_mixedPred
      (D := {t | ∃ h : t ∘ Sum.inl ∈ D,
        signedValue O hO.out (t (.inr 0)) = (σ ⟨_, h⟩ : WithZero _)})
      (h.exists_mixed.congr fun _ t => ?_)
    constructor
    · rintro ⟨a, s, ⟨hx, he⟩, _, hs⟩
      have h : t ∘ Sum.inl ∈ D := ⟨(a, s), hx, he⟩
      exact ⟨h, hs.trans (hσ (a, s) hx ⟨_, h⟩ he).symm⟩
    · rintro ⟨h, hs⟩
      let u : D := ⟨_, h⟩
      exact ⟨(point u).1, (point u).2, hpoint u, (hpoint u).1,
        hs.trans (hσ (point u) (hpoint u).1 u (hpoint u).2)⟩
  obtain ⟨ω, hωnz, hωform, hωdef⟩ :=
    exists_rvForm_of_gammaForm_baseAt H.dim H.prep Γ a D σ hσdef
  let w (x : VFPoint O k A.rvArity) :=
    if hx : x ∈ C then ω ⟨label x, ⟨x, hx, rfl⟩⟩ else 0
  have hw (x : VFPoint O k A.rvArity) (hx : x ∈ C) : w x = ω ⟨label x, ⟨x, hx, rfl⟩⟩ :=
    dite_eq_left hx
  rw [IntegrationTCVF.Section3.DegreeZero.rvGraph_form_eq] at hωdef
  have hωgraph : isRVSet M₀ (baseAt S a) {t : Fin q ⊕ Fin 1 → RV0 O |
    ∃ h : t ∘ Sum.inl ∈ D, t (.inr 0) = ω ⟨_, h⟩} := hωdef
  have hwdef : RVFormGraph (S := baseAt S a) C w := by
    let R := (Fin A.rvArity ⊕ Fin 1) ⊕ Fin q
    have h := (hlabel.comap (I' := Fin k ⊕ Empty) (R' := R) Sum.inl
      (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).and
      (mixedPred_of_isRVSet (I := Fin k ⊕ Empty) hωgraph
        (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))
    refine h.exists_mixed.congr fun v t => ?_
    change (∃ (_ : Empty → K) (u : Fin q → RV0 O),
      ((v, t ∘ Sum.inl) ∈ C ∧ label (v, t ∘ Sum.inl) = u) ∧
        ∃ hu : u ∈ D, t (.inr 0) = ω ⟨u, hu⟩) ↔
      (v, t ∘ Sum.inl) ∈ C ∧ t (.inr 0) = w (v, t ∘ Sum.inl)
    constructor
    · rintro ⟨_, u, ⟨hx, he⟩, ⟨hu, hr⟩⟩
      exact ⟨hx, hr.trans (by rw [hw _ hx]; exact congrArg ω (Subtype.ext he.symm))⟩
    · rintro ⟨hx, he⟩
      exact ⟨Empty.elim, label (v, t ∘ Sum.inl), ⟨hx, rfl⟩,
        ⟨_, hx, rfl⟩, he.trans (hw _ hx)⟩
  have hnz : ∀ x ∈ C, w x ≠ 0 := fun x hx => hw x hx ▸ hωnz ⟨_, ⟨x, hx, rfl⟩⟩
  let B := gammaObjectWithForm A w hnz hwdef
  refine ⟨B, IntegrationTCVF.Section4.isProperInvariantObject_of_const cov B hA.1 ?_,
    gammaObjectWithForm_toGamma A (fun x hx => ?_)⟩
  · obtain ⟨c, hc0, hc⟩ := cov.section2.nontrivial
    obtain ⟨γ, hγ, h⟩ := gammaDiamond_form_const cov hA.1 hwdef (fun x hx => by
      obtain ⟨δ, hδ, hnear⟩ := IntegrationTCVF.Section4.exists_openPolydisc_subset_of_mem_nhds
        hc0 hc (hloc x hx)
      refine ⟨δ, hδ, fun b hb hbx => (hw _ hbx).trans ?_⟩
      have he : label (b, x.2) = label x := hnear hb
      exact (congrArg ω (Subtype.ext he)).trans (hw _ hx).symm)
    refine ⟨γ, hγ, fun x hx b hb hbx => ?_⟩
    exact (MuVFObject.formExt_of_mem B hbx).trans
      ((h x hx b hb hbx).trans (MuVFObject.formExt_of_mem B hx).symm)
  · let u : D := ⟨label x, ⟨x, hx, rfl⟩⟩
    rw [hw x hx]
    exact (hωform u).trans (hσ x hx u rfl)
end IntegrationTCVF.Section5
