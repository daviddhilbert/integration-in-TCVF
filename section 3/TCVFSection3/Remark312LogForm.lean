module

public import TCVFSection3.LevelSemigroups
public import TCVFSection3.ResidueRays
public import TCVFSection3.GenericContinuity
public import Section4.FixedBaseFiberPartition
public import TCVFSection3.ResidueCurves
public import TCVFSection3.Unfoldings
public import Section4.ResidueBaseValues
public import Mathlib.Data.ENat.Basic

/-!
# Remark 3.12 · The RV-valued volume form `dx/x`

The inclusion of unit-form residue objects fails to be surjective on the Grothendieck
semigroup in degree one. The obstruction records whether an object admits an injective
definable residue curve whose pulled-back volume form is a nonzero multiple of `ds/s`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 FirstOrder FirstOrder.Language Set Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "𝔸" => allParams (J := J) (P := P)

open scoped IntegrationTCVF.Section3

/-- The inclusion of unit-form residue objects on the degree-`k` Grothendieck semigroup. -/
@[expose]
def volRESToMuRESLevelPlus (k : ℕ) : (volRES M₀ S).LevelPlus k →+ (muRES M₀ S).LevelPlus k :=
  GradedScissors.levelPlusMap (muRES M₀ S) (fun U => ⟨U.1, U.2.1⟩)
    (fun _ _ h => h) (fun _ _ _ h => h) (fun _ h => h)

theorem volRESToMuRESLevelPlus_lpcls {k : ℕ} (U : (volRES M₀ S).Obj k) :
    volRESToMuRESLevelPlus k (GradedScissors.lpcls U) =
      GradedScissors.lpcls (C := muRES M₀ S) ⟨U.1, U.2.1⟩ :=
  GradedScissors.levelPlusMap_lpcls _ _ _ _ _ U

/-- On the positive residue ray, the graph of inversion is definable over the base. -/
theorem isRVSet_logFormGraph :
    isRVSet M₀ S {w : Fin 1 ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ Tset O ∧ w (.inr 0) = (w (.inl 0))⁻¹} := by
  let i : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := .inl (.inl 0)
  let j : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := .inl (.inr 0)
  let l : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := .inr 0
  have h := isRVSet_inter
    (isRVSet_precomp (fun n : Fin 1 => Sum.inl (Sum.inl n)) (isRVSet_Tset (S := S)))
    (isRVSet_inter (isRVSet_mul (S := S) i j l)
      (isRVSet_eq_param (S := S) l 1 one_mem_base))
  convert isRVSet_project (M := M₀) (S := S) h using 1
  ext w
  change (_ ∧ _) ↔ ∃ z : Fin 1 → RV0 O, _ ∧ z 0 = w (.inl 0) * w (.inr 0) ∧ z 0 = 1
  constructor
  · rintro ⟨hw, he⟩
    have hne : (w (.inl 0) : RV0 O) ≠ 0 := Tset_ne_zero _ hw 0
    refine ⟨fun _ => 1, hw, ?_, rfl⟩
    rw [he]
    exact (mul_inv_cancel₀ (G₀ := RV0 O) hne).symm
  · rintro ⟨z, hw, hz, hz1⟩
    have hne : w (.inl 0) ≠ 0 := Tset_ne_zero _ hw 0
    exact ⟨hw, (inv_mul_cancel_left₀ hne _).symm.trans
      (by rw [← hz, hz1]; exact mul_one (M := RV0 O) _)⟩

/-- The positive residue ray with the identity label and the form `x ↦ x⁻¹`. -/
@[expose]
def logFormRESObject : (muRES M₀ S).Obj 1 := by
  have hform : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) (fun x : Tset O => fun _ : Fin 1 => (x.val 0)⁻¹)) := by
    have hd := isRVSet_logFormGraph (S := S)
    unfold isRVSet at hd
    convert hd using 1
    apply Set.ext
    intro w
    change (∃ x : Tset O, x.val = w .rv ∘ Sum.inl ∧
      (fun _ : Fin 1 => (x.val 0)⁻¹) = w .rv ∘ Sum.inr) ↔
      w .rv ∘ Sum.inl ∈ Tset O ∧ w .rv (.inr 0) = (w .rv (.inl 0))⁻¹
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨hx ▸ x.property, (congrFun he 0).symm.trans (congrArg Inv.inv (congrFun hx 0))⟩
    · rintro ⟨hw, he⟩
      refine ⟨⟨_, hw⟩, rfl, funext fun i => ?_⟩
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst i
      exact he.symm
  let A := setRVObject (S := S) (Tset O) isRVSet_Tset Tset_ne_zero
  let U : MuRVObject M₀ S 1 :=
    ⟨A, fun x => (x.val (0 : Fin 1))⁻¹,
      fun x => inv_ne_zero (G₀ := RV0 O) (Tset_ne_zero _ x.property 0), hform⟩
  refine ⟨U, ?_⟩
  change U.IsResidue
  apply (rvObject_isResidue_iff M₀ S (signedLabel O hO.out) U.toRVObject).mpr
  refine (finite_singleton (1 : Fin 1 → SignedValueGroup O)).subset ?_
  rintro _ ⟨x, rfl⟩
  apply mem_singleton_iff.mpr
  funext i
  have hx : (show Fin 1 → RV0 O from x.val) ∈ Tset O := x.property
  change signedLabel O hO.out ((show Fin 1 → RV0 O from x.val) (show Fin 1 from i)) = 1
  rw [Fin.fin_one_eq_zero (show Fin 1 from i)]
  exact signedLabel_of_unit hx.1 hx.2

private def logCurveTail (a : Residue O) : Set (Fin 1 → RV0 O) :=
  {x | ∃ s > a, x = fun _ => residueRV O s}

private def logCurvePoint {a : Residue O} {s : Residue O} (hs : a < s) : logCurveTail a :=
  ⟨fun _ => residueRV O s, s, hs, rfl⟩

private def logCurveLabel {U : MuRVObject M₀ S 1} {a : Residue O}
    (γ : logCurveTail a → U.carrier) (s : Residue O) : Fin 1 → RV0 O :=
  if hs : a < s then U.label (γ (logCurvePoint hs)) else 0

private theorem logCurveLabel_of_lt {U : MuRVObject M₀ S 1} {a s : Residue O}
    (γ : logCurveTail a → U.carrier) (hs : a < s) :
    logCurveLabel γ s = U.label (γ (logCurvePoint hs)) := dite_eq_left hs

private def HasLogCurveDerivative {U : MuRVObject M₀ S 1} {a : Residue O}
    (γ : logCurveTail a → U.carrier) (s d : Residue O) : Prop :=
  HasOrderDerivativeAt (fun t => rvResidue O (logCurveLabel γ t 0 / logCurveLabel γ s 0)) s d

private def logCurvePullback {U : MuRVObject M₀ S 1} {a s : Residue O}
    (γ : logCurveTail a → U.carrier) (hs : a < s) (d : Residue O) : RV0 O :=
  U.form (γ (logCurvePoint hs)) * logCurveLabel γ s 0 * residueRV O d

private def HasLogCurve (U : MuRVObject M₀ S 1) : Prop :=
  ∃ (a : Residue O) (γ : logCurveTail a → U.carrier),
    Function.Injective γ ∧
    SortedDefinableOver M₀ (𝔸).carrier (rvGraph (fun x => (γ x).val)) ∧
    ∃ c : Residue O, c ≠ 0 ∧ ∃ (b : Residue O) (hab : a ≤ b), 0 ≤ b ∧
      ∀ s (hs : b < s), ∃ d : Residue O,
        HasLogCurveDerivative γ s d ∧ logCurvePullback γ (hab.trans_lt hs) d = residueRV O (c / s)

private theorem isRVSet_logCurveTail {a : Residue O} (ha : 0 ≤ a) :
    isRVSet M₀ 𝔸 (logCurveTail a) := by
  let _ := rvLinearOrder O hO.out
  have hd := isRVSet_inter (isRVSet_Tset (S := 𝔸))
    (isRVSet_project
      (isRVSet_inter (isRVSet_eq_param (S := 𝔸) (I := Fin 1 ⊕ Fin 1) (.inr 0)
        (residueRV O a) (mem_univ _))
        (isRVSet_lt (S := 𝔸) (.inr 0) (.inl 0))))
  convert hd using 1
  ext w
  change (∃ s > a, w = fun _ => residueRV O s) ↔
    w ∈ Tset O ∧ ∃ y : Fin 1 → RV0 O, y 0 = residueRV O a ∧
      (rvLinearOrder O hO.out).lt (y 0) (w 0)
  rw [Tset_eq_embedded, mem_embedded_fin_one]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, ha.trans_lt hs, rfl⟩, fun _ => residueRV O a, rfl,
      residueRV_strictMono O hO.out hs⟩
  · rintro ⟨⟨s, _, hs⟩, y, hy, hw⟩
    refine ⟨s, (residueRV_strictMono O hO.out).lt_iff_lt.mp ?_, funext fun i => ?_⟩
    · rwa [hy, ← hs] at hw
    · rw [Fin.fin_one_eq_zero i]
      exact hs.symm

private theorem logCurveTail_mono {a b : Residue O} (h : a ≤ b) :
    logCurveTail b ⊆ logCurveTail a := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, h.trans_lt hs, rfl⟩

private def logCurveMap {n : ℕ} {a : Residue O}
    (f : logCurveTail a → Fin n → RV0 O) (s : Residue O) : Fin n → RV0 O :=
  if hs : a < s then f (logCurvePoint hs) else 0

private theorem isRVSet_logCurveMapGraph {n : ℕ} {a : Residue O}
    {f : logCurveTail a → Fin n → RV0 O}
    (hf : SortedDefinableOver M₀ (𝔸).carrier (rvGraph (X := CanonicalSort O) f)) :
    isRVSet M₀ 𝔸 {w : Fin 1 ⊕ Fin n → RV0 O | ∃ s > a,
      w (.inl 0) = residueRV O s ∧ w ∘ Sum.inr = logCurveMap f s} := by
  unfold isRVSet
  convert hf using 1
  apply Set.ext
  intro w
  change (∃ s > a, w .rv (.inl 0) = residueRV O s ∧
    w .rv ∘ Sum.inr = logCurveMap f s) ↔
    ∃ x : logCurveTail a, x.val = w .rv ∘ Sum.inl ∧ f x = w .rv ∘ Sum.inr
  constructor
  · rintro ⟨s, hs, hsrc, htgt⟩
    refine ⟨logCurvePoint hs, funext fun i => ?_, ?_⟩
    · rw [Fin.fin_one_eq_zero i]
      exact hsrc.symm
    · rw [logCurveMap, dite_eq_left hs] at htgt
      exact htgt.symm
  · rintro ⟨⟨x, s, hs, rfl⟩, hsrc, htgt⟩
    exact ⟨s, hs, (congrFun hsrc 0).symm, by
      rw [logCurveMap, dite_eq_left hs]
      exact htgt.symm⟩

private theorem definable_logCurveLabel {U : MuRVObject M₀ S 1} {a : Residue O}
    {γ : logCurveTail a → U.carrier}
    (hγ : SortedDefinableOver M₀ (𝔸).carrier (rvGraph (fun x => (γ x).val))) :
    SortedDefinableOver M₀ (𝔸).carrier (rvGraph (X := CanonicalSort O) (U.label ∘ γ)) := by
  let g (x : U.carrier) : (univ : Set (Fin 1 → RV0 O)) := ⟨U.label x, mem_univ _⟩
  exact definable_rvGraph_comp γ g hγ (U.graph.mono fun _ => subset_univ _)

private theorem isRVSet_logCurveLabelGraph {U : MuRVObject M₀ S 1} {a : Residue O}
    {γ : logCurveTail a → U.carrier}
    (hγ : SortedDefinableOver M₀ (𝔸).carrier (rvGraph (fun x => (γ x).val))) :
    isRVSet M₀ 𝔸 {w : Fin 1 ⊕ Fin 1 → RV0 O | ∃ s > a,
      w (.inl 0) = residueRV O s ∧ w ∘ Sum.inr = fun _ => logCurveLabel γ s 0} := by
  convert isRVSet_logCurveMapGraph (definable_logCurveLabel hγ) using 1
  ext w
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  have he : (fun _ : Fin 1 => logCurveLabel γ s 0) = logCurveMap (U.label ∘ γ) s := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [he]

private theorem logCurveLabel_ne_zero {U : MuRVObject M₀ S 1} {a s : Residue O}
    (γ : logCurveTail a → U.carrier) (hs : a < s) : logCurveLabel γ s 0 ≠ 0 := by
  rw [logCurveLabel_of_lt γ hs]
  exact label_ne_zero U.toRVObject _ _

private theorem not_hasLogCurve_empty {U : MuRVObject M₀ S 1} (hU : U.carrier = ∅) :
    ¬ HasLogCurve U := by
  rintro ⟨a, γ, _⟩
  have h : U.carrier.Nonempty := ⟨_, (γ (logCurvePoint (lt_add_one a))).property⟩
  simp [hU] at h

private theorem logCurveTail_zero : logCurveTail (O := O) 0 = Tset O := by
  ext x
  change (∃ r > 0, x = fun _ => residueRV O r) ↔
    IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) = 1
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨isPositiveRV_residueRV_iff.mpr hr, unsignedValue_residueRV_of_ne_zero O hr.ne'⟩
  · intro hx
    obtain ⟨r, hr⟩ : x 0 ∈ Set.range (residueRV O) := by
      rw [range_residueRV]
      exact Or.inr hx.2
    exact ⟨r, isPositiveRV_residueRV_iff.mp (hr.symm ▸ hx.1), funext fun i => by
      simpa only [Fin.fin_one_eq_zero i] using hr.symm⟩

private theorem logFormRESObject_hasLogCurve : HasLogCurve (logFormRESObject (S := S)).1 := by
  let U : MuRVObject M₀ S 1 := (logFormRESObject (S := S)).1
  let γ (x : logCurveTail (O := O) 0) : U.carrier :=
    ⟨x.val, by
      change x.val ∈ Tset O
      rw [← logCurveTail_zero]
      exact x.property⟩
  refine ⟨0, γ, fun _ _ h => Subtype.ext (congrArg (fun z : U.carrier => z.val) h), ?_, 1, one_ne_zero,
    0, le_rfl, le_rfl, ?_⟩
  · have htail : isRVSet M₀ 𝔸 (logCurveTail (O := O) 0) := by
      rw [logCurveTail_zero]
      exact isRVSet_Tset
    exact definable_identity_label M₀ 𝔸 htail
  · intro s hs
    have coord (t : Residue O) (ht : 0 < t) :
        logCurveLabel γ t 0 = residueRV O t := by
      rw [logCurveLabel_of_lt γ ht]
      rfl
    have hchart : ∀ᶠ t in 𝓝 s, (1 : RV0 O) * residueRV O t = logCurveLabel γ t 0 := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      rw [coord t ht, one_mul (M := RV0 O)]
    refine ⟨1 / s, (hasOrderDerivativeAt_residueCurve (y := id) rv_one_ne_zero hs.ne'
      hchart (hasOrderDerivativeAt_id s)).2, ?_⟩
    change U.form (γ (logCurvePoint hs)) * logCurveLabel γ s 0 * residueRV O (1 / s) = _
    rw [coord _ hs]
    change (residueRV O s)⁻¹ * residueRV O s * residueRV O (1 / s) = _
    rw [inv_mul_cancel₀ (G₀ := RV0 O) (residueRV_ne_zero hs.ne'), one_mul]

section ValueClasses

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include separate in
/-- Orthogonality gives finitely many label values over an object with finitely many
carrier values. -/
private theorem finite_unsignedValue_range_label {k : ℕ} (U : RVObject M₀ S k)
    (hU : U.IsResidue M₀ S (signedLabel O hO.out)) (j : Fin k) :
    (range fun x : U.carrier => unsignedValue O (U.label x j)).Finite := by
  classical
  let ψ (u : Fin U.arity → RV0 O) : Fin k → RV0 O :=
    if hu : u ∈ U.carrier then U.label ⟨u, hu⟩ else fun _ => 0
  have hψ (x : U.carrier) : ψ x.val = U.label x := by
    simp only [ψ, dite_eq_left x.property]
  have hgraph : isRVSet M₀ S
      {w : Fin U.arity ⊕ Fin k → RV0 O |
        w ∘ Sum.inl ∈ U.carrier ∧ w ∘ Sum.inr = ψ (w ∘ Sum.inl)} := by
    have h := U.graph
    unfold rvGraph at h
    unfold isRVSet
    convert h using 1
    ext a
    change (_ ∧ _) ↔ ∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧ U.label x = a .rv ∘ Sum.inr
    constructor
    · rintro ⟨hu, hl⟩
      exact ⟨⟨a .rv ∘ Sum.inl, hu⟩, rfl, (hψ _).symm.trans hl.symm⟩
    · rintro ⟨x, hx, hlabel⟩
      rw [← hx, hψ]
      exact ⟨x.property, hlabel.symm⟩
  have hψnz (u : Fin U.arity → RV0 O) (hu : u ∈ U.carrier) (i : Fin k) : ψ u i ≠ 0 := by
    rw [hψ (⟨u, hu⟩ : U.carrier)]
    exact label_ne_zero U ⟨u, hu⟩ i
  let A := range fun x : U.carrier => fun i => RVValueSection.valueCoordinate (x.val i)
  have hA : A.Finite := by
    have hcarrier : (range fun x : U.carrier => signedLabel O hO.out ∘ x.val).Finite :=
      (rvObject_isResidue_iff M₀ S (signedLabel O hO.out) U).mp hU
    apply (hcarrier.image fun a i => (a i).2).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, funext fun i => (valueCoordinate_eq_signedLabel O hO.out (x.val i)).symm⟩
  let B (α : Fin U.arity → O.ValueGroupˣ) : Set (Fin k → O.ValueGroupˣ) :=
    {β | ∃ u ∈ U.carrier, (∀ i, RVValueSection.valueCoordinate (u i) = α i) ∧
      ∀ i, RVValueSection.valueCoordinate (ψ u i) = β i}
  have hB (α : Fin U.arity → O.ValueGroupˣ) : (B α).Finite :=
    finite_valueClasses T separate ψ hgraph hψnz α
  refine ((hA.biUnion (fun α _ => hB α)).image fun β => (β j : O.ValueGroup)).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨fun i => RVValueSection.valueCoordinate (U.label x i),
    mem_biUnion (x := fun i => RVValueSection.valueCoordinate (x.val i)) ⟨x, rfl⟩
      ⟨x.val, x.property, fun _ => rfl, fun i => congrArg _ (congrFun (hψ x) i)⟩, ?_⟩
  exact RVValueSection.coe_valueCoordinate (label_ne_zero U x j)

end ValueClasses

private theorem logCurve_avoids_small_set
    (induced : HasInducedResidueDefinability O M₀) (hom : IsOMinimal (K := Residue O) J)
    {U : MuRVObject M₀ S 1} (hU : U.IsResidue) {a : Residue O}
    {γ : logCurveTail a → U.carrier} (hinj : Function.Injective γ)
    {B : Set (Fin U.arity → RV0 O)} (hB : isRVSet M₀ S B) (hdim : RVDimLT O B 1) :
    ∃ (b : Residue O) (hab : a ≤ b), ∀ s (hs : b < s),
      (γ (logCurvePoint (hab.trans_lt hs))).val ∉ B := by
  have hvals : ((fun x : Fin U.arity → RV0 O => unsignedValue O ∘ x) '' U.carrier).Finite :=
    residue_unsigned_finite O hO.out U.carrier
      ((rvObject_isResidue_iff M₀ S (signedLabel O hO.out) U.toRVObject).mp hU)
  have hcoord (i : Fin U.arity) :
      ((fun x : Fin U.arity → RV0 O => unsignedValue O (x i)) '' (B ∩ U.carrier)).Finite := by
    refine (hvals.image (fun v : Fin U.arity → O.ValueGroup => v i)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨unsignedValue O ∘ x, ⟨x, hx.2, rfl⟩, rfl⟩
  have hdef : isRVSet M₀ S (B ∩ U.carrier) :=
    isRVSet_inter (M := M₀) (S := S) hB U.definable
  have hsub : B ∩ U.carrier ⊆ B := inter_subset_left
  have hlt : RVDimLT O (B ∩ U.carrier) 1 := RVDimLT.mono O hdim hsub
  have hfin : (B ∩ U.carrier).Finite :=
    finite_of_rvDimLT_one (S := S) (D := B ∩ U.carrier) induced hom hdef hlt hcoord
  let f (x : logCurveTail a) := (γ x).val
  let D := f ⁻¹' (B ∩ U.carrier)
  have hf : Function.Injective f := Subtype.val_injective.comp hinj
  have hD : D.Finite := hfin.preimage hf.injOn
  let res (x : logCurveTail a) := rvResidue O (x.val 0)
  obtain ⟨b, hb⟩ := (hD.image res).bddAbove
  refine ⟨max a b, le_max_left _ _, fun s hs hmem => ?_⟩
  apply ((le_max_right a b).trans_lt hs).not_ge
  apply hb
  exact ⟨logCurvePoint ((le_max_left a b).trans_lt hs), ⟨hmem, (γ _).property⟩,
    rvResidue_residueRV O s⟩

section CurveTransport

variable (induced : HasInducedResidueDefinability O (canonicalStructure (L := J) O hO.out P))
  (hom : IsOMinimal (K := Residue O) J)
  {F : OrderedFieldTerms J} (hF : InterpretsOrderedFieldTerms (A := Residue O) F)
  (pure : ResidueUnaryCalculus (L := J) O)
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include induced hom hF pure separate in
private theorem logCurveLabel_eventually_regular {U : MuRVObject M₀ S 1} (hU : U.IsResidue)
    {a : Residue O} {γ : logCurveTail a → U.carrier}
    (hγ : SortedDefinableOver M₀ (𝔸).carrier (rvGraph (fun x => (γ x).val))) :
    ∃ b ≥ a, ∀ s > b, ContinuousAt (logCurveLabel γ) s ∧
      (∀ᶠ t in 𝓝 s, unsignedValue O (logCurveLabel γ t 0) = unsignedValue O (logCurveLabel γ s 0)) ∧
      ∃ d, HasLogCurveDerivative γ s d := by
  have hv : ((unsignedValue O ∘ fun s => logCurveLabel γ s 0) '' Ioi a).Finite := by
    apply (finite_unsignedValue_range_label T separate U.toRVObject hU 0).subset
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨γ (logCurvePoint hs), by rw [Function.comp_apply, logCurveLabel_of_lt γ hs]⟩
  obtain ⟨b, hab, v, hv0, y, hy, hdy⟩ :=
    residueCurve_eventually_chart induced hom hF pure (isRVSet_logCurveLabelGraph hγ) hv
      (fun _ hs => logCurveLabel_ne_zero γ hs)
  refine ⟨b, hab, fun s hs => ?_⟩
  have hloc : ∀ᶠ t in 𝓝 s, v * residueRV O (y t) = logCurveLabel γ t 0 :=
    Filter.Eventually.mono (Ioi_mem_nhds hs) (fun _ ht => hy _ ht)
  obtain ⟨hy0, d, hd⟩ := hdy s hs
  obtain ⟨hcont, hder⟩ := hasOrderDerivativeAt_residueCurve hv0 hy0 hloc hd
  refine ⟨continuousAt_pi.mpr (fun i => ?_), ?_, d / y s, hder⟩
  · rw [Fin.fin_one_eq_zero i]
    exact hcont
  · have hvalue (t : Residue O) (ht : b < t) :
        unsignedValue O (logCurveLabel γ t 0) = unsignedValue O v := by
      rw [← hy t ht, map_mul, unsignedValue_residueRV_of_ne_zero O (hdy t ht).1, mul_one]
    exact Filter.Eventually.mono (Ioi_mem_nhds hs) fun t ht => (hvalue t ht).trans (hvalue s hs).symm

include induced hom hF pure separate in
private theorem logCurve_transport {U V : MuRVObject M₀ S 1} (hU : U.IsResidue) (hV : V.IsResidue)
    (f : U.Hom V) {a : Residue O} {γ : logCurveTail a → U.carrier}
    (hinj : Function.Injective γ)
    (hγ : SortedDefinableOver M₀ (𝔸).carrier (rvGraph (fun x => (γ x).val))) :
    ∃ (b : Residue O) (hab : a ≤ b), ∀ s (hs : b < s), ∃ d e,
      HasLogCurveDerivative γ s d ∧ HasLogCurveDerivative (f.toEquiv ∘ γ) s e ∧
      logCurvePullback γ (hab.trans_lt hs) d =
        logCurvePullback (f.toEquiv ∘ γ) (hab.trans_lt hs) e := by
  obtain ⟨B, hB, hdim, hgeneric⟩ := f.generic
  obtain ⟨b₀, ha₀, hb₀⟩ := logCurve_avoids_small_set induced hom hU hinj hB hdim
  have hg := definable_rvGraph_comp γ f.toEquiv hγ (f.definable.mono fun _ => subset_univ _)
  obtain ⟨b₁, _, hb₁⟩ := logCurveLabel_eventually_regular induced hom hF pure T separate hU hγ
  obtain ⟨b₂, _, hb₂⟩ := logCurveLabel_eventually_regular induced hom hF pure T separate hV hg
  refine ⟨max b₀ (max b₁ b₂), ha₀.trans (le_max_left _ _), fun s hs => ?_⟩
  have hs₀ : b₀ < s := (le_max_left _ _).trans_lt hs
  have hs₁ : b₁ < s := ((le_max_left b₁ b₂).trans (le_max_right b₀ _)).trans_lt hs
  have hs₂ : b₂ < s := ((le_max_right b₁ b₂).trans (le_max_right b₀ _)).trans_lt hs
  have hsa := ha₀.trans_lt hs₀
  obtain ⟨J₀, hJ₀, hform⟩ := hgeneric (γ (logCurvePoint hsa)) (hb₀ s hs₀)
  obtain ⟨_, hvalue, d, hd⟩ := hb₁ s hs₁
  have hcont := (hb₂ s hs₂).1
  have hpair : ∀ᶠ t in 𝓝 s,
      (logCurveLabel γ t, logCurveLabel (f.toEquiv ∘ γ) t) ∈ U.data.correspondence V.data f.toEquiv :=
    Filter.Eventually.mono (Ioi_mem_nhds hsa) fun t ht => by
      rw [logCurveLabel_of_lt γ ht, logCurveLabel_of_lt (f.toEquiv ∘ γ) ht]
      exact ⟨γ (logCurvePoint ht), rfl⟩
  have hJ : HasNormalizedJacobian O (U.data.correspondence V.data f.toEquiv)
      (logCurveLabel γ s) (logCurveLabel (f.toEquiv ∘ γ) s) J₀ := by
    rw [logCurveLabel_of_lt γ hsa, logCurveLabel_of_lt (f.toEquiv ∘ γ) hsa]
    exact hJ₀
  refine ⟨d, J₀ * d, hd, ?_, ?_⟩
  · exact hasOrderDerivativeAt_normalizedCurve (logCurveLabel_ne_zero γ hsa) hcont hvalue hpair hJ hd
  · change U.form (γ (logCurvePoint hsa)) * logCurveLabel γ s 0 * residueRV O d =
      V.form (f.toEquiv (γ (logCurvePoint hsa))) * logCurveLabel (f.toEquiv ∘ γ) s 0 *
        residueRV O (J₀ * d)
    rw [logCurveLabel_of_lt γ hsa, logCurveLabel_of_lt (f.toEquiv ∘ γ) hsa]
    exact normalizedCurve_form_eq (label_ne_zero U.toRVObject _ 0) hform

include induced hom hF pure separate in
set_option backward.isDefEq.respectTransparency false in
private theorem hasLogCurve_iff_of_iso {U V : MuRVObject M₀ S 1} (hU : U.IsResidue) (hV : V.IsResidue)
    (f : U.Hom V) : HasLogCurve U ↔ HasLogCurve V := by
  constructor
  · rintro ⟨a, γ, hinj, hγ, c, hc, b, hab, hb, hQ⟩
    let η := f.toEquiv ∘ γ
    have hη := definable_rvGraph_comp γ f.toEquiv hγ (f.definable.mono fun _ => subset_univ _)
    obtain ⟨p, hap, hp⟩ := logCurve_transport induced hom hF pure T separate hU hV f hinj hγ
    refine ⟨a, η, f.toEquiv.injective.comp hinj, hη, c, hc, max b p,
      hab.trans (le_max_left _ _), hb.trans (le_max_left _ _), fun s hs => ?_⟩
    obtain ⟨d, e, hd, he, hEq⟩ := hp s ((le_max_right _ _).trans_lt hs)
    obtain ⟨d', hd', hval⟩ := hQ s ((le_max_left _ _).trans_lt hs)
    have heq : d = d' := HasOrderDerivativeAt.unique hd hd'
    exact ⟨e, he, hEq.symm.trans (heq.symm ▸ hval)⟩
  · rintro ⟨a, η, hinj, hη, c, hc, b, hab, hb, hQ⟩
    let γ : logCurveTail a → U.carrier := f.toEquiv.symm ∘ η
    have hγ := definable_rvGraph_comp η f.toEquiv.symm hη
      ((definable_rvGraph_inverse f.toEquiv f.definable).mono fun _ => subset_univ _)
    have hγinj := f.toEquiv.symm.injective.comp hinj
    have hηeq : f.toEquiv ∘ γ = η := funext fun t => f.toEquiv.apply_symm_apply (η t)
    obtain ⟨p, hap, hp⟩ := logCurve_transport induced hom hF pure T separate hU hV f hγinj hγ
    change ∀ s (hs : p < s), ∃ d e,
      HasLogCurveDerivative γ s d ∧ HasLogCurveDerivative (f.toEquiv ∘ γ) s e ∧
      logCurvePullback γ (hap.trans_lt hs) d =
        logCurvePullback (f.toEquiv ∘ γ) (hap.trans_lt hs) e at hp
    rw [hηeq] at hp
    refine ⟨a, γ, hγinj, hγ, c, hc, max b p,
      hab.trans (le_max_left _ _), hb.trans (le_max_left _ _), fun s hs => ?_⟩
    obtain ⟨d, e, hd, he, hEq⟩ := hp s ((le_max_right _ _).trans_lt hs)
    obtain ⟨e', he', hval⟩ := hQ s ((le_max_left _ _).trans_lt hs)
    have heq : e = e' := HasOrderDerivativeAt.unique he he'
    exact ⟨d, hd, hEq.trans (heq.symm ▸ hval)⟩

end CurveTransport

section UnitForm

local instance : TopologicalSpace (Residue O) := Preorder.topology _
local instance : OrderTopology (Residue O) := ⟨rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem logFormLabel_hasValueOne {u : RV0 O} {d r : Residue O}
    (hr : r ≠ 0) (he : u * residueRV O d = residueRV O r) : unsignedValue O u = 1 := by
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, residueRV_zero, show u * (0 : RV0 O) = 0 from mul_zero u, ← residueRV_zero O] at he
    exact hr (residueRV_injective O he.symm)
  have hv := congrArg (unsignedValue O) he
  simpa only [map_mul, unsignedValue_residueRV_of_ne_zero O hd, mul_one,
    unsignedValue_residueRV_of_ne_zero O hr] using hv

private theorem logFormLabel_primitiveDerivative {l : Residue O → RV0 O}
    {y : Residue O → Residue O} {s d r : Residue O} (hl : l s ≠ 0)
    (hchart : ∀ᶠ t in 𝓝 s, residueRV O (y t) = l t)
    (hd : HasOrderDerivativeAt (fun t => rvResidue O (l t / l s)) s d)
    (he : l s * residueRV O d = residueRV O r) :
    HasOrderDerivativeAt y s r := by
  have hy : y s ≠ 0 := by
    intro hzero
    apply hl
    rw [← hchart.self_of_nhds, hzero, residueRV_zero]
  have hchart' : ∀ᶠ t in 𝓝 s, (1 : RV0 O) * residueRV O (y t) = l t := by
    simpa only [one_mul (M := RV0 O)] using hchart
  have hder := hasOrderDerivativeAt_of_residueCurve (b := 1) rv_one_ne_zero hy hchart' hd
  have hscale : y s * d = r := residueRV_injective O (by
    rw [residueRV_mul, hchart.self_of_nhds, he])
  rwa [hscale] at hder

private theorem not_hasLogCurve_unitForm
    (induced : HasInducedResidueDefinability O M₀)
    (hom : IsOMinimal (K := Residue O) J) (hpb : IsPowerBounded (K := Residue O) J)
    {F : OrderedFieldTerms J} (hF : InterpretsOrderedFieldTerms (A := Residue O) F)
    (pure : HasPureUnaryCalculus (K := Residue O) J)
    {U : MuRVObject M₀ S 1} (hU : U.HasUnitForm) : ¬ HasLogCurve U := by
  rintro ⟨a, γ, -, hγ, c, hc, b, hab, hb, hpull⟩
  let l (s : Residue O) := logCurveLabel γ s 0
  have hl (s : Residue O) (hs : b < s) : ∃ d : Residue O,
      HasOrderDerivativeAt (fun t => rvResidue O (l t / l s)) s d ∧
      l s * residueRV O d = residueRV O (c / s) := by
    obtain ⟨d, hd, hq⟩ := hpull s hs
    change U.form (γ (logCurvePoint (hab.trans_lt hs))) * l s * residueRV O d = _ at hq
    rw [hU _, one_mul (M := RV0 O)] at hq
    exact ⟨d, hd, hq⟩
  have hvalue (s : Residue O) (hs : b < s) : unsignedValue O (l s) = unsignedValue O 1 := by
    obtain ⟨d, -, hq⟩ := hl s hs
    rw [map_one]
    exact logFormLabel_hasValueOne (div_ne_zero hc (hb.trans_lt hs).ne') hq
  obtain ⟨y, hy, hchart⟩ :=
    residueCurve_scaled_coordinate induced hF hab (isRVSet_logCurveLabelGraph hγ)
      rv_one_ne_zero hvalue
  refine no_definable_orderDerivative_div_on_tail hF hom hpb pure hy hc ?_
  intro s hs
  obtain ⟨d, hd, hq⟩ := hl s hs
  refine logFormLabel_primitiveDerivative (logCurveLabel_ne_zero γ (hab.trans_lt hs)) ?_ hd hq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  simpa only [one_mul (M := RV0 O)] using (hchart t ht).symm

end UnitForm

section Cuts

local instance : TopologicalSpace (Residue O) := Preorder.topology _
local instance : OrderTopology (Residue O) := ⟨rfl⟩

private theorem hasLogCurve_of_restrict {U : MuRVObject M₀ S 1}
    {A : Set (Fin U.arity → RV0 O)} {hA : isRVSet M₀ S A} {hAU : A ⊆ U.carrier}
    (h : HasLogCurve (U.restrict A hA hAU)) : HasLogCurve U := by
  obtain ⟨a, γ, hγinj, hγ, c, hc, b, hab, hb, hpull⟩ := h
  let γ' (x : logCurveTail a) : U.carrier := ⟨(γ x).val, hAU (γ x).property⟩
  refine ⟨a, γ', ?_, hγ, c, hc, b, hab, hb, ?_⟩
  · intro x y e
    exact hγinj (Subtype.ext (congrArg (fun w : U.carrier => w.val) e))
  intro s hs
  obtain ⟨d, hd, he⟩ := hpull s hs
  have hl : logCurveLabel γ' = logCurveLabel γ := by
    funext t
    by_cases ht : a < t
    · rw [logCurveLabel_of_lt γ' ht, logCurveLabel_of_lt γ ht]
      rfl
    · simp only [logCurveLabel, dite_eq_right ht]
  refine ⟨d, ?_, ?_⟩
  · unfold HasLogCurveDerivative at hd ⊢
    rw [hl]
    exact hd
  · unfold logCurvePullback at he ⊢
    rw [hl]
    exact he

private theorem hasLogCurve_restrict_of_tail {U : MuRVObject M₀ S 1}
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier)
    {a b B c : Residue O} {γ : logCurveTail a → U.carrier}
    (hγinj : Function.Injective γ)
    (hγ : SortedDefinableOver M₀ (𝔸).carrier (rvGraph (fun x => (γ x).val)))
    (hc : c ≠ 0) (hab : a ≤ b) (hB : 0 ≤ B) (hbB : b ≤ B)
    (hpull : ∀ s (hs : b < s), ∃ d, HasLogCurveDerivative γ s d ∧
      logCurvePullback γ (hab.trans_lt hs) d = residueRV O (c / s))
    (hmem : ∀ s (hs : B < s), (γ (logCurvePoint ((hab.trans hbB).trans_lt hs))).val ∈ A) :
    HasLogCurve (U.restrict A hA hAU) := by
  have haB := hab.trans hbB
  let emb (x : logCurveTail B) : logCurveTail a := ⟨x.val, logCurveTail_mono haB x.property⟩
  let γ' (x : logCurveTail B) : (U.restrict A hA hAU).carrier := ⟨(γ (emb x)).val, by
    obtain ⟨x, s, hs, rfl⟩ := x
    exact hmem s hs⟩
  have hg' : SortedDefinableOver M₀ (𝔸).carrier (rvGraph (fun x => (γ' x).val)) :=
    rvGraph_restrict (logCurveTail_mono haB) (fun x => (γ x).val) hγ (isRVSet_logCurveTail hB)
  have hl (s : Residue O) (hs : B < s) : logCurveLabel γ' s = logCurveLabel γ s := by
    rw [logCurveLabel_of_lt γ' hs, logCurveLabel_of_lt γ (haB.trans_lt hs)]
    rfl
  refine ⟨B, γ', ?_, hg', c, hc, B, le_rfl, hB, ?_⟩
  · intro x y he
    have he' : γ (emb x) = γ (emb y) :=
      Subtype.ext (congrArg (fun w : (U.restrict A hA hAU).carrier => w.val) he)
    exact Subtype.ext (congrArg (fun w : logCurveTail a => w.val) (hγinj he'))
  · intro s hs
    obtain ⟨d, hd, he⟩ := hpull s (hbB.trans_lt hs)
    refine ⟨d, ?_, ?_⟩
    · unfold HasLogCurveDerivative at hd ⊢
      refine hasOrderDerivativeAt_congr_nhds hd ?_
      filter_upwards [Ioi_mem_nhds hs] with t ht
      rw [hl t ht, hl s hs]
    · unfold logCurvePullback at he ⊢
      rw [hl s hs]
      exact he

private theorem hasLogCurve_cut_iff
    (induced : HasInducedResidueDefinability O M₀)
    (hom : IsOMinimal (K := Residue O) J) {U : MuRVObject M₀ S 1}
    {A B : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hcover : A ∪ B = U.carrier) :
    HasLogCurve U ↔ HasLogCurve (U.restrict A hA hAU) ∨ HasLogCurve (U.restrict B hB hBU) := by
  constructor
  · rintro ⟨a, γ, hγinj, hγ, c, hc, b, hab, hb, hpull⟩
    have hpre := residueCurve_preimage_definable induced (isRVSet_logCurveMapGraph hγ) (isRVSet_all hA)
    rcases definable_tail_dichotomy hom hpre with ⟨p, hp⟩ | ⟨p, hp⟩
    · refine Or.inl (hasLogCurve_restrict_of_tail hA hAU hγinj hγ hc hab
        (hb.trans (le_max_left b p)) (le_max_left b p) hpull ?_)
      intro s hs
      have h := (hp ((le_max_right b p).trans_lt hs)).2
      simpa only [logCurveMap, dite_eq_left (hab.trans_lt ((le_max_left b p).trans_lt hs))] using h
    · refine Or.inr (hasLogCurve_restrict_of_tail hB hBU hγinj hγ hc hab
        (hb.trans (le_max_left b p)) (le_max_left b p) hpull ?_)
      intro s hs
      have ha : a < s := (hab.trans (le_max_left b p)).trans_lt hs
      have hn : (γ (logCurvePoint ha)).val ∉ A := by
        intro h
        exact hp ((le_max_right b p).trans_lt hs) ⟨ha, by
          rw [logCurveMap, dite_eq_left ha]
          exact h⟩
      have h := (Set.ext_iff.mp hcover _).mpr (γ (logCurvePoint ha)).property
      exact h.resolve_left hn
  · exact fun h => h.elim hasLogCurve_of_restrict hasLogCurve_of_restrict

end Cuts

private def logCurveInvariant {C : GradedScissors} {k : ℕ} (Bad : C.Obj k → Prop)
    (hiso : ∀ {U V : C.Obj k}, C.Iso U V → (Bad U ↔ Bad V))
    (hcut : ∀ {U V W : C.Obj k}, C.IsCut U V W → (Bad U ↔ Bad V ∨ Bad W))
    (hempty : ∀ {U : C.Obj k}, C.IsEmpty U → ¬ Bad U) : C.LevelInvariant k ℕ∞ := by
  classical
  let val (U : C.Obj k) : ℕ∞ := if Bad U then ⊤ else 0
  refine ⟨val, ?_, ?_, ?_⟩
  · intro U V h
    exact if_congr (hiso h) rfl rfl
  · intro U V W h
    show (if Bad U then ⊤ else (0 : ℕ∞)) =
      (if Bad V then ⊤ else 0) + (if Bad W then ⊤ else 0)
    by_cases hv : Bad V <;> by_cases hw : Bad W <;> simp [hcut h, hv, hw]
  · intro U h
    simp [val, hempty h]

private theorem levelPlus_class_not_mem_range_of_invariant {C D : GradedScissors} {k : ℕ}
    (f : D.LevelPlus k →+ C.LevelPlus k) (I : C.LevelInvariant k ℕ∞)
    (hzero : ∀ U : D.Obj k, GradedScissors.LevelPlus.lift I.val
      (fun _ _ h => I.iso h) (fun _ _ _ h => I.cut h) (fun _ h => I.empty h)
      (f (D.lpcls U)) = 0)
    (X : C.Obj k) (hX : I.val X ≠ 0) : C.lpcls X ∉ Set.range f := by
  let inv := GradedScissors.LevelPlus.lift I.val (fun _ _ h => I.iso h)
    (fun _ _ _ h => I.cut h) (fun _ h => I.empty h)
  have hz : inv.comp f = 0 :=
    GradedScissors.LevelPlus.addHom_ext fun U => hzero U
  rintro ⟨U, hU⟩
  apply hX
  have h := DFunLike.congr_fun hz U
  change inv (f U) = 0 at h
  rw [hU] at h
  simpa only [inv, GradedScissors.LevelPlus.lift_lpcls] using h

private theorem logCurve_restrict_isResidue {U : MuRVObject M₀ S 1} (hU : U.IsResidue)
    (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    (U.restrict A hA hAU).IsResidue := by
  apply (rvObject_isResidue_iff M₀ S (signedLabel O hO.out) _).mpr
  apply ((rvObject_isResidue_iff M₀ S (signedLabel O hO.out) U.toRVObject).mp hU).subset
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.val, hAU x.property⟩, rfl⟩

section Counterexample

variable (induced : HasInducedResidueDefinability O (canonicalStructure (L := J) O hO.out P))
  (hom : IsOMinimal (K := Residue O) J) (hpb : IsPowerBounded (K := Residue O) J)
  {F : OrderedFieldTerms J} (hF : InterpretsOrderedFieldTerms (A := Residue O) F)
  (pure : ResidueUnaryCalculus (L := J) O)
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include induced hom hF pure separate in
private def muRESLogCurveInvariant : (muRES M₀ S).LevelInvariant 1 ℕ∞ :=
  logCurveInvariant (fun U => HasLogCurve U.1)
    (fun {U V} h => by
      obtain ⟨f⟩ := h
      exact hasLogCurve_iff_of_iso induced hom hF pure T separate U.2 V.2 f)
    (fun {U V W} h => by
      obtain ⟨A, B, hA, hB, hAU, hBU, _, hcover, ⟨f⟩, ⟨g⟩⟩ := h
      exact (hasLogCurve_cut_iff induced hom hA hB hAU hBU hcover).trans
        (or_congr
          (hasLogCurve_iff_of_iso induced hom hF pure T separate
            (logCurve_restrict_isResidue U.2 A hA hAU) V.2 f)
          (hasLogCurve_iff_of_iso induced hom hF pure T separate
            (logCurve_restrict_isResidue U.2 B hB hBU) W.2 g)))
    (fun h => not_hasLogCurve_empty h)

include induced hom hpb hF pure separate in
set_option backward.isDefEq.respectTransparency false in
/-- The class of the positive residue ray with form `dx/x` has no preimage among unit-form
classes in the degree-one Grothendieck semigroup. -/
theorem logFormRESObject_lpcls_not_mem_range :
    GradedScissors.lpcls (logFormRESObject (S := S)) ∉
      range (volRESToMuRESLevelPlus (S := S) 1) := by
  classical
  refine levelPlus_class_not_mem_range_of_invariant (volRESToMuRESLevelPlus (S := S) 1)
    (muRESLogCurveInvariant induced hom hF pure T separate) ?_ _ ?_
  · intro U
    rw [volRESToMuRESLevelPlus_lpcls, GradedScissors.LevelPlus.lift_lpcls]
    change (if HasLogCurve U.1 then ⊤ else (0 : ℕ∞)) = 0
    exact ite_eq_right (not_hasLogCurve_unitForm induced hom hpb hF pure U.2.2)
  · change (if HasLogCurve (logFormRESObject (S := S)).1 then ⊤ else (0 : ℕ∞)) ≠ 0
    rw [ite_eq_left logFormRESObject_hasLogCurve]
    exact ENat.top_ne_zero

include induced hom hpb hF pure separate in
/-- **Remark 3.12.** The inclusion `volRES[1] → μRES[1]` is not surjective on Grothendieck
semigroups. -/
theorem remark_3_12_res_not_surjective :
    ¬ Function.Surjective (volRESToMuRESLevelPlus (S := S) 1) :=
  fun h => logFormRESObject_lpcls_not_mem_range induced hom hpb hF pure T separate (h _)

include induced hom hpb hF pure separate in
/-- **Remark 3.12.** The inclusion `volRES[1] → μRES[1]` is not bijective on Grothendieck
semigroups. -/
theorem remark_3_12_res_not_bijective :
    ¬ Function.Bijective (volRESToMuRESLevelPlus (S := S) 1) :=
  fun h => remark_3_12_res_not_surjective induced hom hpb hF pure T separate h.2

end Counterexample

end IntegrationTCVF.Section3
