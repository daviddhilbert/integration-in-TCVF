module

public import TCVFSection5.DefinableFunctions
public import TCVFSection5.StandardContractions
public import TCVFSection5.MainTheorems
public import TCVFSection5.Lemma514Heads
public import Section5.NestedGeneratedBases
public import TCVFSection5.IntegralsChangeVariables
import all TCVFSection5.StandardContractions
import all TCVFSection4.FormGraph
import all TCVFSection5.IntegralsChangeVariables

/-!
# Contractions in complementary field coordinates

Prefix contractions leave the projected tuple uncontracted. Naming its
coordinates gives uniform ordinary and proper contractions on the fibers.
-/

public section
noncomputable section

/-! ## Coordinate slices and uniform contraction runs -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ}

attribute [local instance] Preorder.topology

@[expose] def coordProjection (D : Finset (Fin n)) (x : Fin n → K) : Fin D.card → K :=
  x ∘ D.orderEmbOfFin rfl

@[expose] def projectedDomain (D : Finset (Fin n)) (A : Set (Fin n → K)) := coordProjection D '' A

@[expose] def joinCoords (D : Finset (Fin n)) (a : Fin D.card → K) (x : Fin Dᶜ.card → K) : Fin n → K :=
  fun j => if h : j ∈ D then a ((D.orderIsoOfFin rfl).symm ⟨j, h⟩)
    else x ((Dᶜ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_compl.mpr h⟩)

@[expose] def fiberDomain (D : Finset (Fin n)) (A : Set (Fin n → K)) (a : Fin D.card → K) :=
  joinCoords D a ⁻¹' A

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem coordProjection_joinCoords (D : Finset (Fin n))
    (a : Fin D.card → K) (x : Fin Dᶜ.card → K) : coordProjection D (joinCoords D a x) = a := by
  funext j
  let i := D.orderIsoOfFin rfl j
  change (if h : i.val ∈ D then a ((D.orderIsoOfFin rfl).symm ⟨i.val, h⟩)
    else x ((Dᶜ.orderIsoOfFin rfl).symm ⟨i.val, Finset.mem_compl.mpr h⟩)) = a j
  rw [dite_eq_left i.property]
  exact congrArg a ((D.orderIsoOfFin rfl).symm_apply_apply j)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem coordProjection_compl_joinCoords (D : Finset (Fin n))
    (a : Fin D.card → K) (x : Fin Dᶜ.card → K) : coordProjection Dᶜ (joinCoords D a x) = x := by
  funext j
  let i := Dᶜ.orderIsoOfFin rfl j
  change (if h : i.val ∈ D then a ((D.orderIsoOfFin rfl).symm ⟨i.val, h⟩)
    else x ((Dᶜ.orderIsoOfFin rfl).symm ⟨i.val, Finset.mem_compl.mpr h⟩)) = x j
  rw [dite_eq_right (Finset.mem_compl.mp i.property)]
  exact congrArg x ((Dᶜ.orderIsoOfFin rfl).symm_apply_apply j)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem joinCoords_coordProjection (D : Finset (Fin n)) (v : Fin n → K) :
    joinCoords D (coordProjection D v) (coordProjection Dᶜ v) = v := by
  funext j
  by_cases hj : j ∈ D
  · rw [joinCoords, dite_eq_left hj]
    exact congrArg v (congrArg Subtype.val ((D.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩))
  · rw [joinCoords, dite_eq_right hj]
    exact congrArg v (congrArg Subtype.val ((Dᶜ.orderIsoOfFin rfl).apply_symm_apply
      ⟨j, Finset.mem_compl.mpr hj⟩))

theorem coordCard_add_compl (D : Finset (Fin n)) : D.card + Dᶜ.card = n := by
  rw [Finset.card_compl, Fintype.card_fin, Nat.add_sub_of_le (by simpa using D.card_le_univ)]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- For an initial segment the retained and integrated tuples concatenate in their original order. -/
theorem joinCoords_eq_append (D : Finset (Fin n))
    (hD : ∀ i ∈ D, ∀ j ∉ D, i < j) (a : Fin D.card → K) (x : Fin Dᶜ.card → K) :
    joinCoords D a x = Fin.append a x ∘ Fin.cast (coordCard_add_compl D).symm := by
  let f : Fin (D.card + Dᶜ.card) → Fin n :=
    Fin.addCases (D.orderEmbOfFin rfl) (Dᶜ.orderEmbOfFin rfl)
  have hf : StrictMono f := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simpa only [f, Fin.addCases_left] using (D.orderEmbOfFin rfl).strictMono (show i < j from hij)
      | right j =>
        simpa only [f, Fin.addCases_left, Fin.addCases_right] using
          hD _ (D.orderEmbOfFin_mem rfl i) _ (Finset.mem_compl.mp (Dᶜ.orderEmbOfFin_mem rfl j))
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have hj := j.isLt
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right j =>
        simpa only [f, Fin.addCases_right] using (Dᶜ.orderEmbOfFin rfl).strictMono (by simpa using hij)
  have he : f = Fin.cast (coordCard_add_compl D) := by
    let V : Finset (Fin n) := Finset.univ
    have hc : V.card = D.card + Dᶜ.card := by simp [V]
    exact (Finset.orderEmbOfFin_unique (s := V) hc (fun i => Finset.mem_univ (f i)) hf).trans
      (Finset.orderEmbOfFin_unique (s := V) hc (fun i => Finset.mem_univ (Fin.cast (coordCard_add_compl D) i))
        (Fin.cast_strictMono (coordCard_add_compl D))).symm
  have hall (i : Fin (D.card + Dᶜ.card)) : joinCoords D a x (f i) = Fin.append a x i := by
    induction i using Fin.addCases with
    | left i =>
      have hm := D.orderEmbOfFin_mem rfl i
      simp only [f, Fin.addCases_left, joinCoords, dite_eq_left hm, Fin.append_left]
      exact congrArg a ((D.orderIsoOfFin rfl).symm_apply_apply i)
    | right i =>
      have hm := Finset.mem_compl.mp (Dᶜ.orderEmbOfFin_mem rfl i)
      simp only [f, Fin.addCases_right, joinCoords, dite_eq_right hm, Fin.append_right]
      exact congrArg x ((Dᶜ.orderIsoOfFin rfl).symm_apply_apply i)
  funext j
  simpa [he] using hall (Fin.cast (coordCard_add_compl D).symm j)

include S in
private theorem mixedPred_fixNamed {I J R : Type} {r : ℕ} {Q : (I → K) → (R → RV0 O) → Prop}
    (h : MixedPred (O := O) (J := L) (P := P) S Q) (a : Fin r → K) (f : I → Fin r ⊕ J) :
    MixedPred (baseAt S a) (fun x t => Q (Sum.elim a x ∘ f) t) := by
  let U := VRVars J R
  let W := SumVariables (MixedVariables r Empty) U
  let ρ : ∀ s, VRVars I R s → W s
    | .vf => f
    | .rv => Sum.inr
  obtain ⟨φ, hφ⟩ := definable_scheme_at_fiber (M := M₀) (S := S)
    (fieldTupleAssignment a) _ (h.pullback_relabel ρ)
  exact ⟨φ, hφ⟩

include S in
theorem mixedPred_joinCoords {I : Type} {Q : (Fin n → K) → (I → RV0 O) → Prop}
    (h : MixedPred (O := O) (J := L) (P := P) S Q) (D : Finset (Fin n)) (a : Fin D.card → K) :
    MixedPred (O := O) (J := L) (P := P) (baseAt (L := L) (O := O) (P := P) S a)
      (fun x t => Q (joinCoords D a x) t) := by
  let ρ : Fin n → Fin D.card ⊕ Fin Dᶜ.card := fun j =>
    if hj : j ∈ D then .inl ((D.orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else .inr ((Dᶜ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_compl.mpr hj⟩)
  refine (mixedPred_fixNamed h a ρ).congr fun x t => ?_
  have he : Sum.elim a x ∘ ρ = joinCoords D a x := by
    funext j
    by_cases hj : j ∈ D <;> simp [ρ, joinCoords, hj]
  rw [he]

include S in
theorem mixedPred_projectedDomain {A : Set (Fin n → K)}
    (hA : MixedPred (O := O) (J := L) (P := P) S (R := Empty) (fun v _ => v ∈ A))
    (D : Finset (Fin n)) : MixedPred S (R := Empty) (fun v _ => v ∈ projectedDomain D A) := by
  let f : Fin n → Fin D.card ⊕ Fin Dᶜ.card := fun j =>
    if hj : j ∈ D then .inl ((D.orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else .inr ((Dᶜ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_compl.mpr hj⟩)
  apply ((hA.comap f id).exists_vf).congr
  intro a t
  have he (x : Fin Dᶜ.card → K) : Sum.elim a x ∘ f = joinCoords D a x := by
    funext j
    by_cases hj : j ∈ D <;> simp [f, joinCoords, hj]
  change (∃ x, Sum.elim a x ∘ f ∈ A) ↔ _
  simp only [he]
  exact ⟨fun ⟨x, hx⟩ => ⟨joinCoords D a x, hx, coordProjection_joinCoords D a x⟩,
    fun ⟨v, hv, hv'⟩ => ⟨coordProjection Dᶜ v, by simpa only [← hv', joinCoords_coordProjection] using hv⟩⟩

private def fieldTailIndex (r : ℕ) : (d : ℕ) → Fin (r + d) → Fin r ⊕ Fin d
  | 0 => Sum.inl
  | d + 1 => Fin.cases (.inr 0) (Sum.map id Fin.succ ∘ fieldTailIndex r d)

/-- The `d` active coordinates followed by the retained `r` coordinates. -/
private def withFieldTail {r d : ℕ} (a : Fin r → K) (x : Fin d → K) : Fin (r + d) → K :=
  Sum.elim a x ∘ fieldTailIndex r d

private theorem withFieldTail_succ {r d : ℕ} (a : Fin r → K) (x : Fin (d + 1) → K) :
    withFieldTail a x = Fin.cons (x 0) (withFieldTail a (x ∘ Fin.succ)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change Sum.elim a x (Sum.map id Fin.succ (fieldTailIndex r d j)) =
    Sum.elim a (x ∘ Fin.succ) (fieldTailIndex r d j)
  cases fieldTailIndex r d j <;> rfl

private theorem withFieldTail_eq_append {r d : ℕ} (a : Fin r → K) (x : Fin d → K) :
    withFieldTail a x = Fin.append x a ∘ Fin.cast (Nat.add_comm r d) := by
  induction d with
  | zero =>
    rw [Fin.append_left_nil _ _ rfl]
    funext i
    rfl
  | succ d ih =>
    rw [withFieldTail_succ, ih, ← Fin.cons_self_tail x, Fin.append_cons]
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    rfl

private def activeIndex (r d : ℕ) (i : Fin d) : Fin (r + d) :=
  Fin.cast (Nat.add_comm d r) (Fin.castAdd r i)

private def retainedIndex (r d : ℕ) (i : Fin r) : Fin (r + d) :=
  Fin.cast (Nat.add_comm d r) (Fin.natAdd d i)

private theorem withFieldTail_active {r d : ℕ} (a : Fin r → K) (x : Fin d → K) :
    withFieldTail a x ∘ activeIndex r d = x := by
  funext i
  simp [withFieldTail_eq_append, activeIndex]

private theorem withFieldTail_retained {r d : ℕ} (a : Fin r → K) (x : Fin d → K) :
    withFieldTail a x ∘ retainedIndex r d = a := by
  funext i
  simp [withFieldTail_eq_append, retainedIndex]

private theorem withFieldTail_decompose {r d : ℕ} (x : Fin (r + d) → K) :
    withFieldTail (x ∘ retainedIndex r d) (x ∘ activeIndex r d) = x := by
  rw [withFieldTail_eq_append]
  have h : Fin.append (x ∘ activeIndex r d) (x ∘ retainedIndex r d) =
      x ∘ Fin.cast (Nat.add_comm d r) :=
    @Fin.append_castAdd_natAdd d r K (x ∘ Fin.cast (Nat.add_comm d r))
  rw [h]
  funext i
  rfl

private theorem withFieldTail_sameClass {r d : ℕ} (a : Fin r → K) {x y : Fin d → K}
    {γ : O.ValueGroup} (h : ∀ i, SameClass O γ (x i) (y i)) (i : Fin (r + d)) :
    SameClass O γ (withFieldTail a x i) (withFieldTail a y i) := by
  change SameClass O γ (Sum.elim a x (fieldTailIndex r d i)) (Sum.elim a y (fieldTailIndex r d i))
  cases fieldTailIndex r d i with
  | inl j => exact sameClass_refl _ _
  | inr j => exact h j

local notation "Fam" => RetainedFieldFamily M₀
local notation "Pt" => fun (d : ℕ) (I : Type) => PreparationPoint O (Fin d) I

theorem RetainedFieldFamily.mk_eq_of_carrier_eq {d k : ℕ} {I : Type} {hI : Finite I}
    {s : Fin k → I} {U V : Set ((Fin d → K) × (I → RV0 O))}
    {hU : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ U}}
    {hV : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ V}}
    {fU : ∀ a (v : Fin k → RV0 O), {t : I → RV0 O | (a, t) ∈ U ∧ t ∘ s = v}.Finite}
    {fV : ∀ a (v : Fin k → RV0 O), {t : I → RV0 O | (a, t) ∈ V ∧ t ∘ s = v}.Finite}
    (h : U = V) : RetainedFieldFamily.mk I hI s U hU fU = RetainedFieldFamily.mk I hI s V hV fV := by
  subst V
  rfl

private def namedTailFamily {r d k : ℕ} (A : Fam S (r + d) k) (a : Fin r → K) :
    Fam (baseAt S a) d k where
  tags := A.tags
  finiteTags := A.finiteTags
  select := A.select
  carrier := {p | (withFieldTail a p.1, p.2) ∈ A.carrier}
  definable := by
    have hA : MixedPred S (fun (v : Fin (r + d) → K) (t : A.tags → RV0 O) => (v, t) ∈ A.carrier) :=
      A.definable
    exact mixedPred_fixNamed hA a (fieldTailIndex r d)
  finiteFibers b v := A.finiteFibers (withFieldTail a b) v

private theorem properInvariant_comap_field {I : Type} {r d : ℕ}
    {A : Set (Pt d I)} (hA : IsProperInvariant O A) (f : Fin r → Fin d) (g : Fin d → Fin r)
    (he : ∀ i, g (f i) = i) : IsProperInvariant O {p : Pt r I | (p.1 ∘ g, p.2) ∈ A} := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨γ, hγ, hi⟩ := hA.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩,
    isDoublyBoundedRV_mono hA.doublyBounded ?_, γ, hγ, fun t => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ i
    have h := hb (p.1 ∘ g) ⟨(p.1 ∘ g, p.2), hp, rfl⟩ (f i)
    simpa only [Function.comp_apply, he] using h
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1 ∘ g, p.2), hp, rfl⟩
  · exact isInvariant_iff.mpr fun x y h => (isInvariant_iff.mp (hi t)) _ _ (fun i => h (g i))

private theorem namedTailFamily_proper {r d k : ℕ} {A : Fam S (r + d) k} (a : Fin r → K)
    (hA : IsProperInvariant O A.carrier) : IsProperInvariant O (namedTailFamily A a).carrier := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨γ, hγ, hi⟩ := hA.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩,
    isDoublyBoundedRV_mono hA.doublyBounded ?_, γ, hγ, fun t => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ i
    have h := hb (withFieldTail a p.1) ⟨(withFieldTail a p.1, p.2), hp, rfl⟩ (activeIndex r d i)
    exact (congrFun (withFieldTail_active a p.1) i) ▸ h
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(withFieldTail a p.1, p.2), hp, rfl⟩
  · exact isInvariant_iff.mpr fun x y h => (isInvariant_iff.mp (hi t)) _ _ (withFieldTail_sameClass a h)

private def namedTailHead {r d k : ℕ} {A : Fam S (r + d + 1) k}
    (H : TaggedHeadContractionData A) (a : Fin r → K) :
    TaggedHeadContractionData (namedTailFamily (d := d + 1) A a) where
  length := H.length
  preparation b := H.preparation (withFieldTail a b)
  mapGraph := by
    let ρ : (Fin 2 ⊕ Fin (r + d)) → Fin r ⊕ (Fin 2 ⊕ Fin d) :=
      Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr ∘ fieldTailIndex r d)
    have hG : MixedPred S (fun (v : Fin 2 ⊕ Fin (r + d) → K) (t : HistoryIndex H.length ⊕ A.tags → RV0 O) =>
      (H.preparation (v ∘ Sum.inr) (t ∘ Sum.inr)).map (v (.inl 0)) =
        (v (.inl 1), decodeHistory O H.length (t ∘ Sum.inl))) := H.mapGraph
    have hG' : MixedPred (baseAt S a) (fun (v : Fin 2 ⊕ Fin d → K) (t : HistoryIndex H.length ⊕ A.tags → RV0 O) =>
      (H.preparation (withFieldTail a (v ∘ Sum.inr)) (t ∘ Sum.inr)).map (v (.inl 0)) =
        (v (.inl 1), decodeHistory O H.length (t ∘ Sum.inl))) := by
      apply (mixedPred_fixNamed hG a ρ).congr
      intro v t
      have h (i : Fin (r + d)) : Sum.elim a v (ρ (.inr i)) = withFieldTail a (v ∘ Sum.inr) i := by
        change Sum.elim a v (Sum.map id Sum.inr (fieldTailIndex r d i)) =
          Sum.elim a (v ∘ Sum.inr) (fieldTailIndex r d i)
        cases fieldTailIndex r d i <;> rfl
      change (H.preparation (fun i => Sum.elim a v (ρ (.inr i))) (t ∘ Sum.inr)).map (v (.inl 0)) =
        (v (.inl 1), decodeHistory O H.length (t ∘ Sum.inl)) ↔ _
      rw [funext h]
    exact hG'
  constant b t x y e := by
    change (withFieldTail a (Fin.cons x b), t) ∈ A.carrier ↔ (withFieldTail a (Fin.cons y b), t) ∈ A.carrier
    have h (z : K) : withFieldTail a (Fin.cons z b) = Fin.cons z (withFieldTail a b) := by
      rw [withFieldTail_succ, Fin.cons_zero, Fin.cons_comp_succ]
    rw [h x, h y]
    exact H.constant (withFieldTail a b) t x y e
  finiteOffsets b := H.finiteOffsets (withFieldTail a b)
  finalLead b := H.finalLead (withFieldTail a b)

private theorem namedTailHead_target {r d k : ℕ} {A : Fam S (r + d + 1) k}
    (H : TaggedHeadContractionData A) (a : Fin r → K) :
    (namedTailHead (d := d) H a).target = namedTailFamily (d := d) H.target a := by
  have h : (namedTailHead (d := d) H a).target.carrier = (namedTailFamily (d := d) H.target a).carrier := by
    ext p
    change (∃ x, (withFieldTail a (Fin.cons x p.1), p.2 ∘ Sum.inr) ∈ A.carrier ∧ _) ↔ _
    simp only [withFieldTail_succ, Fin.cons_zero, Fin.cons_comp_succ]
    rfl
  unfold TaggedHeadContractionData.target namedTailFamily at h ⊢
  congr

theorem ContractionRun.changeSource {d k l : ℕ} {A A' : Fam S d k} {B : Fam S 0 l}
    {kind : SpecialKind} {f} (run : ContractionRun kind A B f) (he : A = A') :
    ContractionRun kind A' B (fun p => f (p.1, p.2 ∘ cast (congrArg RetainedFieldFamily.tags he))) := by
  subst A'
  exact run

@[expose] def ContractionTagGraph {d k : ℕ} (A : Fam S d k) {T : Type} (f : Pt d A.tags → T → RV0 O) : Prop :=
  MixedPred S (fun (v : Fin d → K) (t : A.tags ⊕ T → RV0 O) =>
    (v, t ∘ Sum.inl) ∈ A.carrier ∧ f (v, t ∘ Sum.inl) = t ∘ Sum.inr)

private theorem pseudoHead_tagGraph {n k : ℕ} {A : Fam S (n + 1) k} (H : TaggedHeadContractionData A) :
    ContractionTagGraph A (fun p => (H.liftPoint p).2) := by
  have hd : MixedPred S (fun (v : Fin (n + 1) → K) (t : A.tags → RV0 O) => (v, t) ∈ A.carrier) :=
    A.definable
  have hF : MixedPred S (fun (v : Fin (n + 1) ⊕ Fin (n + 1) → K)
      (t : A.tags ⊕ H.target.tags → RV0 O) =>
    H.liftPoint (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
    let ρ : ∀ s, SumVariables (MixedVariables (n + 1) A.tags)
        (MixedVariables (n + 1) H.target.tags) s → VRVars (Fin (n + 1) ⊕ Fin (n + 1))
          (A.tags ⊕ H.target.tags) s
      | .vf => id
      | .rv => id
    exact H.liftPoint_definable.pullback_relabel ρ
  apply ((hd.comap Sum.inl Sum.inl).and hF).exists_vf.congr
  intro v t
  exact ⟨fun ⟨w, hd, he⟩ => ⟨hd, congrArg Prod.snd he⟩,
    fun ⟨hd, he⟩ => ⟨(H.liftPoint (v, t ∘ Sum.inl)).1, hd, Prod.ext rfl he⟩⟩

/-- A run that leaves the last `r` field coordinates uncontracted. -/
inductive ContractionPrefix (kind : SpecialKind) (r : ℕ) :
    {d k l : ℕ} → (A : Fam S (r + d) k) → (B : Fam S r l) →
      (Pt (r + d) A.tags → Pt (r + d) B.tags) → Prop
  | done {k : ℕ} (A : Fam S r k) : ContractionPrefix kind r (d := 0) A A id
  | next {d k l : ℕ} {A : Fam S (r + d + 1) k} {B : Fam S (r + d) (k + 1)}
      {C : Fam S r l} {f g}
      (head : ContractionHead kind A B f) (tail : ContractionPrefix kind r (d := d) B C g) :
      ContractionPrefix kind r (d := d + 1) A C (consLift (n := r + d) f g)

namespace ContractionPrefix
open ContractionPair

theorem selected_count {kind : SpecialKind} {r d k l : ℕ} {A : Fam S (r + d) k}
    {B : Fam S r l} {f} (run : ContractionPrefix kind r A B f) : k + d = l := by
  induction run with
  | done => simp
  | next _ _ ih => omega

private theorem packedHead_isomorphic {n k N s t : ℕ} {A : Fam S (n + 1) k} {B : Fam S n (k + 1)}
    {f} {kind : SpecialKind} (H : ContractionHead kind A B f) (I : MuVFInputs S)
    (e : Fin (n + 1) ⊕ Fin k ≃ Fin N) (src : Fin s ≃ A.tags) (dst : Fin t ≃ B.tags)
    (w : A.tags) (w' : B.tags) (hnz : ∀ p ∈ A.carrier, p.2 w ≠ 0)
    (hnz' : ∀ p ∈ B.carrier, p.2 w' ≠ 0)
    (hw : ∀ p ∈ A.carrier, (f p).2 w' = p.2 w) :
    (packObj A e src w hnz).Isomorphic (packObj B (carryHead e) dst w' hnz') := by
  classical
  let U := packObj A e src w hnz
  let V := packObj B (carryHead e) dst w' hnz'
  let G := packHeadMap e src dst f
  have hG := packHeadMap_bij e src dst H
  let E := IntegrationTCVF.Section4.EssentialBijection.ofInjOn mem_fromSorted_iff
    mem_fromSorted_iff U.definable V.definable hG.injOn hG.image_eq (packHeadMap_graph e src dst H)
  obtain ⟨D, hD, hDlt, hreg⟩ := I.reg E
  have hJ : IntegrationTCVF.Section4.EssentialBijection.JacobianOne E := by
    refine ⟨D, hD, hDlt, fun x hx => ?_⟩
    obtain ⟨M, _, hJM⟩ := EssentialBijection.hasVFJacobian_of_isRegularAt E (hreg x hx)
    refine ⟨M.det, hJM, ?_⟩
    suffices h : M.det = 1 by simp [h]
    obtain ⟨W, g, hW, hxW, hv, hJg⟩ := hJM
    let a : Fin N → K := x.val .vf
    let t : Fin s → RV0 O := x.val .rv
    let z := e (.inl 0)
    let q (b : Fin N → K) : Pt (n + 1) A.tags := (b ∘ e ∘ Sum.inl, t ∘ src.symm)
    have hp (b) (hb : b ∈ W) : (b, t) ∈ packCarrier A e src := E.domain_subset (hv b hb).1
    have ht (b) (hb : b ∈ W) : (G (b, t)).2 = (G (a, t)).2 := (hv b hb).2.1
    have hg (b) (hb : b ∈ W) : (G (b, t)).1 = g b := (hv b hb).2.2
    let c (b : Fin N → K) := if ∀ i ≠ z, b i = a i then a z - (G (a, t)).1 z
      else b z - (G (b, t)).1 z
    refine jacobian_eq_one_of_shear hW hxW z c (fun x => ?_) (fun b hb => ?_) hJg
    · have h₁ : ∀ i ≠ z, Function.update a z x i = a i := fun _ hi => Function.update_of_ne hi _ _
      have h₂ : ∀ i ≠ z, a i = a i := fun _ _ => rfl
      change c (Function.update a z x) = c a
      simp only [c, ite_eq_left h₁, ite_eq_left h₂]
    · rw [← hg b hb]
      have hz : (G (b, t)).1 z = b z - c b := by
        by_cases hb' : ∀ i ≠ z, b i = a i
        · have ht' : (q b).1 ∘ Fin.succ = (q a).1 ∘ Fin.succ := funext fun i =>
            hb' (e (.inl i.succ)) fun he => Fin.succ_ne_zero i (Sum.inl.inj (e.injective he))
          have htag : (f (q b)).2 = (f (q a)).2 :=
            (congrArg Prod.snd (packHeadMap_active e src dst H (hp b hb))).symm.trans
              ((congrArg (· ∘ dst.symm) (ht b hb)).trans
                (congrArg Prod.snd (packHeadMap_active e src dst H (hp a hxW))))
          have hs := H.head_sub_eq _ (hp b hb).1 _ (hp a hxW).1 ht' htag
          have he (b : Fin N → K) : (G (b,t)).1 z = (f (q b)).1 0 := Function.update_self _ _ _
          rw [show c b = a z - (G (a,t)).1 z from ite_eq_left hb', he b, he a]
          change (f (q b)).1 0 - (f (q a)).1 0 = b z - a z at hs
          linarith only [hs]
        · change _ = b z - (if _ then _ else _)
          rw [ite_eq_right hb', sub_sub_cancel]
      funext i
      change (G (b, t)).1 i = Function.update b z (b z - c b) i
      by_cases hi : i = z
      · subst i
        rw [Function.update_self]
        exact hz
      · exact (Function.update_of_ne hi _ _).trans (Function.update_of_ne hi _ _).symm
  refine ⟨⟨E, hJ.preserves (rv O) (map_one (rv O)) (fun x => ?_)⟩⟩
  change x.val .rv (src.symm w) = (G (x.val .vf, x.val .rv)).2 (dst.symm w')
  have he := congrFun (congrArg Prod.snd (packHeadMap_active e src dst H
    (p := (x.val .vf, x.val .rv)) (E.domain_subset x.property))) w'
  exact ((hw _ (E.domain_subset x.property).1).symm).trans he.symm

private theorem packedHead_step {n k N s : ℕ} {A : Fam S (n + 1) k} {B : Fam S n (k + 1)}
    {f} {kind : SpecialKind} (H : ContractionHead kind A B f) (I : MuVFInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (e : Fin (n + 1) ⊕ Fin k ≃ Fin N) (src : Fin s ≃ A.tags)
    (w : A.tags) (hnz : ∀ p ∈ A.carrier, p.2 w ≠ 0)
    (hA : kind = .proper → IsProperInvariant O A.carrier) :
    ∃ (s' : ℕ) (dst : Fin s' ≃ B.tags) (w' : B.tags) (hnz' : ∀ p ∈ B.carrier, p.2 w' ≠ 0),
      (kind = .proper → IsProperInvariant O B.carrier) ∧
      (packObj A e src w hnz).Isomorphic (packObj B (carryHead e) dst w' hnz') ∧
      (kind = .proper → Nonempty (DiamondHom (packObj A e src w hnz)
        (packObj B (carryHead e) dst w' hnz'))) ∧
      ∀ p ∈ A.carrier, (f p).2 w' = p.2 w := by
  cases H with
  | pseudo H =>
    letI finiteTargetTags : Finite H.target.tags := H.target.finiteTags
    obtain ⟨s', ⟨dst⟩⟩ := Finite.exists_equiv_fin H.target.tags
    have hkeep p (_ : p ∈ A.carrier) := congrFun (H.liftPoint_tags p) w
    have hnz' (q) (hq : q ∈ H.target.carrier) : q.2 (Sum.inr w) ≠ 0 := by
      obtain ⟨p, hp, he⟩ := (ContractionHead.pseudo H).image_contractHead.2.symm ▸ hq
      exact (congrFun (congrArg Prod.snd he) (Sum.inr w)).symm ▸ (hkeep p hp).symm ▸ hnz p hp
    exact ⟨s', dst.symm, Sum.inr w, hnz', (fun h => by cases h),
      packedHead_isomorphic (.pseudo H) I e src dst.symm w _ hnz hnz' hkeep,
      (fun h => by cases h), hkeep⟩
  | proper H =>
    let Q := packHead_diamondStep Icov e src H.dst H w hnz
    let hnz' := packHead_form_ne_zero H w hnz
    let f' : DiamondHom (packObj A e src w hnz)
        (packObj B (carryHead e) H.dst (H.old w) hnz') :=
      ⟨Q.map, .cons (packObj_proper Icov A e src w hnz (hA rfl)) Q
        (.refl _ (packObj_proper Icov B (carryHead e) H.dst (H.old w) hnz' H.targetProper))⟩
    exact ⟨_, H.dst, H.old w, hnz', (fun _ => H.targetProper), ⟨(f'.exists_hom I).choose⟩,
      (fun _ => ⟨f'⟩), fun p hp => congrFun (H.keep p hp).2 w⟩

private theorem pack_end {r d k l N s : ℕ} {A : Fam S (r + d) k} {B : Fam S r l} {f}
    {kind : SpecialKind} (run : ContractionPrefix kind r A B f) {F : OrderedFieldTerms L}
    (I : MuVFInputs S) (Icov : CovarianceInputs (L := L) O P F) (e : Fin (r + d) ⊕ Fin k ≃ Fin N)
    (src : Fin s ≃ A.tags) (w : A.tags) (hnz : ∀ p ∈ A.carrier, p.2 w ≠ 0)
    (hA : kind = .proper → IsProperInvariant O A.carrier) :
    ∃ (s' : ℕ) (dst : Fin s' ≃ B.tags) (e' : Fin r ⊕ Fin l ≃ Fin N)
      (w' : B.tags) (hnz' : ∀ p ∈ B.carrier, p.2 w' ≠ 0),
      (kind = .proper → IsProperInvariant O B.carrier) ∧
      (packObj A e src w hnz).Isomorphic (packObj B e' dst w' hnz') ∧
      (kind = .proper → Nonempty (DiamondHom (packObj A e src w hnz) (packObj B e' dst w' hnz'))) ∧
      (∀ i : Fin r, e' (.inl i) = e (.inl (retainedIndex r d i))) ∧
      (∀ i : Fin k, e' (.inr (Fin.cast run.selected_count (Fin.castAdd d i))) = e (.inr i)) ∧
      (∀ i : Fin d, e' (.inr (Fin.cast run.selected_count (Fin.natAdd k i))) =
        e (.inl (activeIndex r d i))) ∧
      ∀ p ∈ A.carrier, (f p).2 w' = p.2 w := by
  induction run generalizing s with
  | done A =>
    refine ⟨s, src, e, w, hnz, hA, ⟨MuVFObject.Hom.refl I _⟩,
      (fun h => ⟨DiamondHom.id _ (packObj_proper Icov A e src w hnz (hA h))⟩),
      fun i => congrArg (e ∘ Sum.inl) (Fin.ext (by simp [retainedIndex])),
      fun i => congrArg (e ∘ Sum.inr) (Fin.ext rfl),
      fun i => i.elim0, fun _ _ => rfl⟩
  | @next d k l A A' B f g head tail ih =>
    obtain ⟨r', dst', w', hnz', hA', hIso, hDia, hw⟩ := packedHead_step head I Icov e src w hnz hA
    obtain ⟨r'', dst, e', w'', hnz'', hB, hIso', hDia', hretain, hold, hnew, hw'⟩ :=
      ih (carryHead e) dst' w' hnz' hA'
    refine ⟨r'', dst, e', w'', hnz'', hB,
      (MuVFObject.isomorphic_equivalence I).trans hIso hIso', (fun h => ?_), ?_, ?_, ?_, ?_⟩
    · obtain ⟨f⟩ := hDia h
      obtain ⟨g⟩ := hDia' h
      exact ⟨f.comp g⟩
    · intro i
      rw [hretain, carryHead_left]
      exact congrArg (e ∘ Sum.inl) (Fin.ext (by simp [retainedIndex] <;> omega))
    · intro i
      have he : Fin.cast (ContractionPrefix.next head tail).selected_count (Fin.castAdd (d + 1) i) =
          Fin.cast tail.selected_count (Fin.castAdd d i.castSucc) := Fin.ext rfl
      rw [he, hold, carryHead_right]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have he : Fin.cast (ContractionPrefix.next head tail).selected_count (Fin.natAdd k 0) =
            Fin.cast tail.selected_count (Fin.castAdd d (Fin.last k)) := Fin.ext (by simp)
        rw [he, hold, carryHead_last]
        exact congrArg (e ∘ Sum.inl) (Fin.ext rfl)
      · have he : Fin.cast (ContractionPrefix.next head tail).selected_count (Fin.natAdd k j.succ) =
            Fin.cast tail.selected_count (Fin.natAdd (k + 1) j) :=
          Fin.ext (by simp [Fin.val_natAdd, Fin.val_succ]; omega)
        rw [he, hnew, carryHead_left]
        exact congrArg (e ∘ Sum.inl) (Fin.ext rfl)
    · intro p hp
      have hx := head.image_contractHead.2.subset (mem_image_of_mem (contractHead f) hp)
      exact (hw' _ hx).trans (hw p hp)

end ContractionPrefix

/-- Contract precisely the active prefix, leaving a single uniform tagged family
over the retained tail. Each named fiber carries the actual specialized run. -/
private theorem exists_pseudoPrefix_run (H : HeadPreparationHypotheses (L := L) O hO.out P S)
    {r d k : ℕ} (A : Fam S (r + d) k) :
    ∃ (l : ℕ) (B : Fam S r l) (f : Pt (r + d) A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      (∃ g, ContractionPrefix .pseudo r A B g ∧ ∀ p, (g p).2 = f p) ∧
      ContractionTagGraph A f ∧ (∀ p ∈ A.carrier, f p ∘ old = p.2) ∧ ∀ a : Fin r → K,
        ∃ g, ContractionRun .pseudo (namedTailFamily (d := d) A a) (namedTailFamily (d := 0) B a) g ∧
          ∀ p, (g p).2 = f (withFieldTail a p.1, p.2) := by
  induction d generalizing k with
  | zero =>
    refine ⟨k, A, Prod.snd, id, ⟨id, .done _, fun _ => rfl⟩, ?_, fun _ _ => rfl,
      fun a => ⟨id, .done _, fun _ => rfl⟩⟩
    have hd : MixedPred S (fun (v : Fin r → K) (t : A.tags → RV0 O) => (v, t) ∈ A.carrier) :=
      A.definable
    let := A.finiteTags
    exact ((hd.comap id Sum.inl).and (MixedPred.iInter fun j : A.tags =>
      MixedPred.eq_rv (S := S) (Sum.inl j) (Sum.inr j))).congr fun _ _ =>
        and_congr_right fun _ => ⟨funext, fun e j => congrFun e j⟩
  | succ d ih =>
    obtain ⟨U⟩ := head_contraction_data_exists hO.out P S H.minusOne H.minusOne_realizes
      H.fieldTerms H.fieldTerms_realize A (H.saturated _ A.tags A.finiteTags) (H.immediate _)
    let J := U.toTagged
    obtain ⟨l, B, f, old, ⟨g, hg, hgf⟩, hF, hold, run⟩ := ih J.target
    have hmem {p} (hp : p ∈ A.carrier) : contractHead J.liftPoint p ∈ J.target.carrier :=
      (ContractionHead.pseudo J).image_contractHead.2.subset (mem_image_of_mem _ hp)
    refine ⟨l, B, f ∘ contractHead J.liftPoint, old ∘ Sum.inr,
      ⟨consLift J.liftPoint g, .next (.pseudo J) hg, fun p => hgf (contractHead J.liftPoint p)⟩,
      ?_, ?_, ?_⟩
    · have hJ := pseudoHead_tagGraph J
      unfold ContractionTagGraph at hJ hF ⊢
      let := J.target.finiteTags
      let ρ₁ : A.tags ⊕ J.target.tags → (A.tags ⊕ B.tags) ⊕ J.target.tags :=
        Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
      let ρ₂ : J.target.tags ⊕ B.tags → (A.tags ⊕ B.tags) ⊕ J.target.tags :=
        Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
      apply (DefFnRep.mixedExistsRV ((hJ.comap id ρ₁).and (hF.comap Fin.succ ρ₂))).congr
      intro v t
      let p : Pt (r + d + 1) A.tags := (v, t ∘ Sum.inl)
      change (∃ z : J.target.tags → RV0 O,
        (p ∈ A.carrier ∧ (J.liftPoint p).2 = z) ∧
          ((v ∘ Fin.succ, z) ∈ J.target.carrier ∧ f (v ∘ Fin.succ, z) = t ∘ Sum.inr)) ↔ _
      constructor
      · rintro ⟨z, ⟨hp, he⟩, ⟨_, hz⟩⟩
        refine ⟨hp, ?_⟩
        change f (v ∘ Fin.succ, (J.liftPoint p).2) = t ∘ Sum.inr
        rwa [he]
      · rintro ⟨hp, hz⟩
        exact ⟨(J.liftPoint p).2, ⟨hp, rfl⟩, hmem hp, hz⟩
    · intro p hp
      change (f (contractHead J.liftPoint p) ∘ old) ∘ Sum.inr = p.2
      rw [hold _ (hmem hp)]
      exact J.liftPoint_tags p
    · intro a
      obtain ⟨g, hg, he⟩ := run a
      let J' := namedTailHead (d := d) J a
      have hg' : ContractionRun .pseudo J'.target (namedTailFamily (d := 0) B a) g := by
        exact hg.changeSource (namedTailHead_target (d := d) J a).symm
      refine ⟨consLift J'.liftPoint g, .next (.pseudo J') hg', fun p => ?_⟩
      change (g (contractHead J'.liftPoint p)).2 = f (contractHead J.liftPoint (withFieldTail (d := d + 1) a p.1, p.2))
      rw [he, withFieldTail_succ a p.1]
      rfl

private theorem exists_pseudoPrefix (H : HeadPreparationHypotheses (L := L) O hO.out P S)
    {r d k : ℕ} (A : Fam S (r + d) k) :
    ∃ (l : ℕ) (B : Fam S r l) (f : Pt (r + d) A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      ContractionTagGraph A f ∧ (∀ p ∈ A.carrier, f p ∘ old = p.2) ∧ ∀ a : Fin r → K,
        ∃ g, ContractionRun .pseudo (namedTailFamily (d := d) A a) (namedTailFamily (d := 0) B a) g ∧
          ∀ p, (g p).2 = f (withFieldTail a p.1, p.2) := by
  obtain ⟨l, B, f, old, _, h⟩ := exists_pseudoPrefix_run H A
  exact ⟨l, B, f, old, h⟩

private def splitFieldOrder (D : Finset (Fin n)) (i : Fin n) : Fin (D.card + Dᶜ.card) :=
  Fin.cast (Nat.add_comm _ _) (if hi : i ∈ D then Fin.natAdd Dᶜ.card ((D.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    else Fin.castAdd D.card ((Dᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩))

private theorem withFieldTail_splitFieldOrder (D : Finset (Fin n)) (a : Fin D.card → K)
    (x : Fin Dᶜ.card → K) : withFieldTail a x ∘ splitFieldOrder D = joinCoords D a x := by
  funext i
  rw [Function.comp_apply, withFieldTail_eq_append]
  by_cases hi : i ∈ D <;> simp [splitFieldOrder, joinCoords, hi]

private def splitPrefixFamily {k : ℕ} (D : Finset (Fin n)) (A : Fam S n k) :
    Fam S (D.card + Dᶜ.card) k where
  tags := A.tags
  finiteTags := A.finiteTags
  select := A.select
  carrier := {p | (p.1 ∘ splitFieldOrder D, p.2) ∈ A.carrier}
  definable := by
    have hA : MixedPred S (fun (v : Fin n → K) (t : A.tags → RV0 O) => (v, t) ∈ A.carrier) := A.definable
    exact hA.comap (splitFieldOrder D) id
  finiteFibers x := A.finiteFibers (x ∘ splitFieldOrder D)

/-- Number active and retained coordinates in the order of the lifted outer object. -/
private def prefixPackedOrder (D : Finset (Fin n)) (k : ℕ) :
    Fin (D.card + Dᶜ.card) ⊕ Fin k ≃ Fin (n + k) :=
  (Equiv.sumCongr
    ((finCongr (Nat.add_comm _ _)).trans
      ((@finAddFlip Dᶜ.card D.card).trans (finCongr (coordCard_add_compl D))))
    (Equiv.refl (Fin k))).trans finSumFinEquiv

private theorem prefixPackedOrder_retained (D : Finset (Fin n)) (k : ℕ) (i : Fin D.card) :
    prefixPackedOrder D k (.inl (retainedIndex D.card Dᶜ.card i)) =
      Fin.castAdd k (Fin.cast (coordCard_add_compl D) (Fin.castAdd Dᶜ.card i)) := by
  simp [prefixPackedOrder, retainedIndex, finAddFlip_apply_natAdd]

private theorem prefixPackedOrder_active (D : Finset (Fin n)) (k : ℕ) (i : Fin Dᶜ.card) :
    prefixPackedOrder D k (.inl (activeIndex D.card Dᶜ.card i)) =
      Fin.castAdd k (Fin.cast (coordCard_add_compl D) (Fin.natAdd D.card i)) := by
  simp [prefixPackedOrder, activeIndex, finAddFlip_apply_castAdd]

private theorem prefixPackedOrder_selected (D : Finset (Fin n)) (k : ℕ) (i : Fin k) :
    prefixPackedOrder D k (.inr i) = Fin.natAdd n i := by
  simp [prefixPackedOrder]

private theorem prefixPackedOrder_withFieldTail (D : Finset (Fin n)) (k : ℕ)
    (p : Fin (n + k) → K) :
    p ∘ prefixPackedOrder D k ∘ Sum.inl =
      withFieldTail (p ∘ Fin.castAdd k ∘ Fin.cast (coordCard_add_compl D) ∘ Fin.castAdd Dᶜ.card)
        (p ∘ Fin.castAdd k ∘ Fin.cast (coordCard_add_compl D) ∘ Fin.natAdd D.card) := by
  rw [← withFieldTail_decompose (p ∘ prefixPackedOrder D k ∘ Sum.inl)]
  congr 1 <;> funext i
  · exact congrArg p (prefixPackedOrder_retained D k i)
  · exact congrArg p (prefixPackedOrder_active D k i)

/-- The retained family after fixing a block of coordinates over its generated base. -/
@[expose] def coordSliceFamily {k : ℕ} (D : Finset (Fin n)) (A : Fam S n k) (a : Fin D.card → K) :
    Fam (baseAt S a) Dᶜ.card k where
  tags := A.tags
  finiteTags := A.finiteTags
  select := A.select
  carrier := {p | (joinCoords D a p.1, p.2) ∈ A.carrier}
  definable := by
    have hA : MixedPred S (fun (v : Fin n → K) (t : A.tags → RV0 O) => (v, t) ∈ A.carrier) := A.definable
    exact mixedPred_joinCoords hA D a
  finiteFibers x := A.finiteFibers (joinCoords D a x)

/-- Regard the actual tagged fiber at `a` as a zero-field family over its generated base. -/
@[expose] def terminalFiberFamily {r k : ℕ} (B : Fam S r k) (a : Fin r → K) : Fam (baseAt S a) 0 k :=
  { tags := B.tags
    finiteTags := B.finiteTags
    select := B.select
    carrier := {p | (a, p.2) ∈ B.carrier}
    definable := by
      have hB : MixedPred S (fun (v : Fin r → K) (t : B.tags → RV0 O) => (v, t) ∈ B.carrier) := B.definable
      exact mixedPred_fixNamed hB a (Sum.inl : Fin r → Fin r ⊕ Fin 0)
    finiteFibers _ := B.finiteFibers a }

theorem terminalFiberFamily_mem {r k : ℕ} (B : Fam S r k) (a : Fin r → K)
    (p : Pt 0 B.tags) : p ∈ (terminalFiberFamily B a).carrier ↔ (a, p.2) ∈ B.carrier := Iff.rfl

@[expose] def reindexSelected {r k l : ℕ} (B : Fam S r k) (e : Fin l ≃ Fin k) : Fam S r l where
  tags := B.tags
  finiteTags := B.finiteTags
  select := B.select ∘ e
  carrier := B.carrier
  definable := B.definable
  finiteFibers a v := (B.finiteFibers a (v ∘ e.symm)).subset fun t ht => ⟨ht.1, funext fun j => by
    have h := congrFun ht.2 (e.symm j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h⟩

private theorem uniformContractions_of_prefix_with {kind : SpecialKind} {k : ℕ}
    (D : Finset (Fin n)) (A : Fam S n k)
    (Q : ∀ {l : ℕ} (B : Fam S D.card l), (Pt n A.tags → B.tags → RV0 O) → Prop)
    (hPrefix : ∃ (l : ℕ) (B : Fam S D.card l)
      (f : Pt (D.card + Dᶜ.card) A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      Q B (fun p => f (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)) ∧
      ContractionTagGraph (splitPrefixFamily D A) f ∧
        (kind = .proper → IsProperInvariant O B.carrier) ∧
        (∀ p ∈ (splitPrefixFamily D A).carrier, f p ∘ old = p.2) ∧ ∀ a : Fin D.card → K,
          ∃ g, ContractionRun kind (namedTailFamily (d := Dᶜ.card) (splitPrefixFamily D A) a)
            (terminalFiberFamily B a) g ∧ ∀ p, (kind = .pseudo ∨ p ∈ (namedTailFamily (d := Dᶜ.card)
              (splitPrefixFamily D A) a).carrier) → (g p).2 = f (withFieldTail a p.1, p.2)) :
    ∃ (B : Fam S D.card (k + Dᶜ.card)) (f : Pt n A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      Q B f ∧ ContractionTagGraph A f ∧ (kind = .proper → IsProperInvariant O B.carrier) ∧
        (∀ p ∈ A.carrier, f p ∘ old = p.2) ∧ ∀ a : Fin D.card → K,
          ∃ g, ContractionRun kind (coordSliceFamily D A a) (terminalFiberFamily B a) g ∧
            ∀ p, (kind = .pseudo ∨ p ∈ (coordSliceFamily D A a).carrier) →
              (g p).2 = f (joinCoords D a p.1, p.2) := by
  let R := splitPrefixFamily D A
  obtain ⟨l, B, F, old, hQ, hF, hProper, hold, hrun⟩ := hPrefix
  obtain ⟨_, h0, _⟩ := hrun (fun _ => 0)
  have hsize : k + Dᶜ.card = l := h0.selected_count
  subst l
  let lift (v : Fin n → K) := withFieldTail (coordProjection D v) (coordProjection Dᶜ v)
  have hrestore (v : Fin n → K) : lift v ∘ splitFieldOrder D = v :=
    (withFieldTail_splitFieldOrder D _ _).trans (joinCoords_coordProjection D v)
  refine ⟨B, fun p => F (lift p.1, p.2), old, hQ, ?_, hProper,
    fun p hp => hold (lift p.1, p.2) ?_, ?_⟩
  · let ρ : Fin (D.card + Dᶜ.card) → Fin n :=
      Sum.elim (D.orderEmbOfFin rfl) (Dᶜ.orderEmbOfFin rfl) ∘ fieldTailIndex D.card Dᶜ.card
    have he (v : Fin n → K) : v ∘ ρ = lift v := by
      funext j
      change v (Sum.elim (D.orderEmbOfFin rfl) (Dᶜ.orderEmbOfFin rfl) (fieldTailIndex D.card Dᶜ.card j)) =
        Sum.elim (coordProjection D v) (coordProjection Dᶜ v) (fieldTailIndex D.card Dᶜ.card j)
      cases fieldTailIndex D.card Dᶜ.card j <;> rfl
    exact (hF.comap ρ id).congr fun v t => by
      change ((v ∘ ρ ∘ splitFieldOrder D, t ∘ Sum.inl) ∈ A.carrier ∧
        F (v ∘ ρ, t ∘ Sum.inl) = t ∘ Sum.inr) ↔ _
      change (((v ∘ ρ) ∘ splitFieldOrder D, t ∘ Sum.inl) ∈ A.carrier ∧
        F (v ∘ ρ, t ∘ Sum.inl) = t ∘ Sum.inr) ↔ _
      rw [he, hrestore]
      rfl
  · change (lift p.1 ∘ splitFieldOrder D, p.2) ∈ A.carrier
    rwa [hrestore]
  · intro a
    obtain ⟨g, hg, he⟩ := hrun a
    have hC : (namedTailFamily (d := Dᶜ.card) R a).carrier = (coordSliceFamily D A a).carrier := by
      ext p
      change (withFieldTail a p.1 ∘ splitFieldOrder D, p.2) ∈ A.carrier ↔
        (joinCoords D a p.1, p.2) ∈ A.carrier
      rw [withFieldTail_splitFieldOrder]
    have hE : namedTailFamily (d := Dᶜ.card) R a = coordSliceFamily D A a := by
      unfold namedTailFamily coordSliceFamily at hC ⊢
      congr
    refine ⟨g, hg.changeSource hE, fun p hp => ?_⟩
    change (g (p.1, p.2)).2 = F (lift (joinCoords D a p.1), p.2)
    have hh : lift (joinCoords D a p.1) = withFieldTail a p.1 := by
      dsimp only [lift]
      rw [coordProjection_joinCoords, coordProjection_compl_joinCoords]
    rw [he _ (hp.imp_right fun h => hC.symm ▸ h), hh]

private theorem uniformContractions_of_prefix {kind : SpecialKind} {k : ℕ}
    (D : Finset (Fin n)) (A : Fam S n k)
    (hPrefix : ∃ (l : ℕ) (B : Fam S D.card l)
      (f : Pt (D.card + Dᶜ.card) A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      ContractionTagGraph (splitPrefixFamily D A) f ∧
        (kind = .proper → IsProperInvariant O B.carrier) ∧
        (∀ p ∈ (splitPrefixFamily D A).carrier, f p ∘ old = p.2) ∧ ∀ a : Fin D.card → K,
          ∃ g, ContractionRun kind (namedTailFamily (d := Dᶜ.card) (splitPrefixFamily D A) a)
            (terminalFiberFamily B a) g ∧ ∀ p, (kind = .pseudo ∨ p ∈ (namedTailFamily (d := Dᶜ.card)
              (splitPrefixFamily D A) a).carrier) → (g p).2 = f (withFieldTail a p.1, p.2)) :
    ∃ (B : Fam S D.card (k + Dᶜ.card)) (f : Pt n A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      ContractionTagGraph A f ∧ (kind = .proper → IsProperInvariant O B.carrier) ∧
        (∀ p ∈ A.carrier, f p ∘ old = p.2) ∧ ∀ a : Fin D.card → K,
          ∃ g, ContractionRun kind (coordSliceFamily D A a) (terminalFiberFamily B a) g ∧
            ∀ p, (kind = .pseudo ∨ p ∈ (coordSliceFamily D A a).carrier) →
              (g p).2 = f (joinCoords D a p.1, p.2) := by
  obtain ⟨l, B, f, old, h⟩ := hPrefix
  obtain ⟨B, f, old, _, h⟩ := uniformContractions_of_prefix_with (kind := kind) D A
    (fun _ _ => True) ⟨l, B, f, old, trivial, h⟩
  exact ⟨B, f, old, h⟩

private theorem exists_uniformPseudoContractions_run
    (H : HeadPreparationHypotheses (L := L) O hO.out P S)
    {k : ℕ} (D : Finset (Fin n)) (A : Fam S n k) :
    ∃ (B : Fam S D.card (k + Dᶜ.card)) (f : Pt n A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      (∃ g, ContractionPrefix .pseudo D.card (d := Dᶜ.card) (splitPrefixFamily D A) B g ∧
        ∀ p, (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p) ∧
      ContractionTagGraph A f ∧ (∀ p ∈ A.carrier, f p ∘ old = p.2) ∧ ∀ a : Fin D.card → K,
        ∃ g, ContractionRun .pseudo (coordSliceFamily D A a) (terminalFiberFamily B a) g ∧
          ∀ p, (g p).2 = f (joinCoords D a p.1, p.2) := by
  obtain ⟨l, B, f, old, ⟨g, hg, hgf⟩, hF, hold, hrun⟩ :=
    exists_pseudoPrefix_run (d := Dᶜ.card) H (splitPrefixFamily D A)
  obtain ⟨B, f, old, hg, hF, _, hold, run⟩ := uniformContractions_of_prefix_with (kind := .pseudo) D A
    (fun B f => ∃ g, ContractionPrefix .pseudo D.card (d := Dᶜ.card) (splitPrefixFamily D A) B g ∧
      ∀ p, (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p)
    ⟨l, B, f, old, ⟨g, hg, fun _ => hgf _⟩, hF, (fun h => by cases h), hold, fun a => by
      obtain ⟨g, hg, he⟩ := hrun a
      exact ⟨g, hg, fun p _ => he p⟩⟩
  exact ⟨B, f, old, hg, hF, hold, fun a => by
    obtain ⟨g, hg, he⟩ := run a
    exact ⟨g, hg, fun p => he p (Or.inl rfl)⟩⟩

/-- Ordinary fiber contractions can be taken with one terminal family and one graph
over the original base, compatible with every individual named-base contraction. -/
theorem exists_uniformPseudoContractions (H : HeadPreparationHypotheses (L := L) O hO.out P S)
    {k : ℕ} (D : Finset (Fin n)) (A : Fam S n k) :
    ∃ (B : Fam S D.card (k + Dᶜ.card)) (f : Pt n A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      ContractionTagGraph A f ∧ (∀ p ∈ A.carrier, f p ∘ old = p.2) ∧ ∀ a : Fin D.card → K,
        ∃ g, ContractionRun .pseudo (coordSliceFamily D A a) (terminalFiberFamily B a) g ∧
          ∀ p, (g p).2 = f (joinCoords D a p.1, p.2) := by
  obtain ⟨l, B, f, old, hF, hold, hrun⟩ := exists_pseudoPrefix (d := Dᶜ.card) H (splitPrefixFamily D A)
  obtain ⟨B, f, old, hF, _, hold, run⟩ := uniformContractions_of_prefix (kind := .pseudo) D A
    ⟨l, B, f, old, hF, (fun h => by cases h), hold, fun a => by
      obtain ⟨g, hg, he⟩ := hrun a
      exact ⟨g, hg, fun p _ => he p⟩⟩
  refine ⟨B, f, old, hF, hold, fun a => ?_⟩
  obtain ⟨g, hg, he⟩ := run a
  exact ⟨g, hg, fun p => he p (Or.inl rfl)⟩

include S in
theorem baseAt_append {k l : ℕ} (a : Fin k → K) (x : Fin l → K) :
    baseAt (L := L) (O := O) (P := P) (baseAt (L := L) (O := O) (P := P) S a) x =
      baseAt (L := L) (O := O) (P := P) S (Fin.append a x) := by
  unfold baseAt
  rw [generated_base_append]
  let U := WithBase S.carrier (SumVariables (MixedVariables k Empty) (MixedVariables l Empty))
  let V := WithBase S.carrier (MixedVariables (k + l) Empty)
  let f : ∀ s, U s → V s
    | .vf => Sum.map id (Sum.elim (Fin.castAdd l) (Fin.natAdd k))
    | .rv => Sum.elim Sum.inl (Sum.elim Empty.elim Empty.elim)
  let g : ∀ s, V s → U s
    | .vf => Sum.map id (Fin.addCases Sum.inl Sum.inr)
    | .rv => Sum.elim Sum.inl Empty.elim
  apply termGenerated_eq_of_generator_relabel _ _ f g
  · intro s i
    cases s with
    | vf =>
      rcases i with c | (j | j)
      · rfl
      · exact (Fin.append_left _ _ j).symm
      · exact (Fin.append_right _ _ j).symm
    | rv => rcases i with c | (j | j) <;> first | rfl | exact j.elim
  · intro s i
    cases s with
    | vf =>
      rcases i with c | j
      · rfl
      · refine Fin.addCases (motive := fun j => Fin.append a x j = namedTuple S
          (appendAssignments (fieldTupleAssignment a) (fieldTupleAssignment x)) .vf (g .vf (.inr j)))
          ?_ ?_ j
        · intro i
          simp [g, namedTuple, appendAssignments, fieldTupleAssignment]
        · intro i
          simp [g, namedTuple, appendAssignments, fieldTupleAssignment]
    | rv => rcases i with c | j <;> first | rfl | exact j.elim

private def namedTailMap {r d : ℕ} {I J : Type} (a : Fin r → K)
    (f : Pt (r + d) I → Pt (r + d) J) (p : Pt d I) : Pt d J :=
  let q := f (withFieldTail a p.1, p.2)
  (q.1 ∘ activeIndex r d, q.2)

private theorem namedTailMap_extend {r d : ℕ} {I J : Type} (a : Fin r → K)
    {f : Pt (r + d) I → Pt (r + d) J} {p : Pt d I}
    (h : (f (withFieldTail a p.1, p.2)).1 ∘ retainedIndex r d = a) :
    (withFieldTail a (namedTailMap a f p).1, (namedTailMap a f p).2) =
      f (withFieldTail a p.1, p.2) :=
  Prod.ext ((congrArg (fun b => withFieldTail b _) h).symm.trans (withFieldTail_decompose _)) rfl

private theorem namedTailMap_covariant {r d s t : ℕ} (a : Fin r → K)
    {X : Set (Pt (r + d) (Fin s))} {f : Pt (r + d) (Fin s) → Pt (r + d) (Fin t)}
    (hf : IsProperCovariant (L := L) O P X f)
    (hkeep : ∀ p ∈ X, (f p).1 ∘ retainedIndex r d = p.1 ∘ retainedIndex r d)
    (hg : MixedPred (O := O) (J := L) (P := P) (baseAt S a)
      (GraphOn {p : Pt d (Fin s) | (withFieldTail a p.1, p.2) ∈ X} (namedTailMap a f))) :
    IsProperCovariant (L := L) O P
      {p : Pt d (Fin s) | (withFieldTail a p.1, p.2) ∈ X} (namedTailMap a f) := by
  let Y : Set (Pt d (Fin s)) := {p | (withFieldTail a p.1, p.2) ∈ X}
  let g := namedTailMap a f
  have hIdx : fiberIndex Y g ⊆ fiberIndex X f := fun _ ⟨x, hx⟩ => ⟨withFieldTail a x, hx⟩
  have hIdxDef : MixedPred (baseAt S a) (I := Empty) (fun _ u => u ∈ fiberIndex Y g) := by
    let ρ : Fin d ⊕ Fin d → Empty ⊕ (Fin d ⊕ Fin d) := Sum.inr
    let σ : Fin s ⊕ Fin t → Fin (s + t) := Sum.elim (Fin.castAdd t) (Fin.natAdd s)
    refine ((hg.comap ρ σ).exists_vf).congr fun v u => ?_
    change (∃ x : Fin d ⊕ Fin d → K,
        (x ∘ Sum.inl, u ∘ Fin.castAdd t) ∈ Y ∧
          g (x ∘ Sum.inl, u ∘ Fin.castAdd t) = (x ∘ Sum.inr, u ∘ Fin.natAdd s)) ↔ _
    change _ ↔ ∃ x : Fin d → K, (x, leftPart u) ∈ Y ∧ (g (x, leftPart u)).2 = rightPart u
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x ∘ Sum.inl, hx, congrArg Prod.snd e⟩,
      fun ⟨x, hx, e⟩ => ⟨Sum.elim x (g (x, leftPart u)).1, hx, Prod.ext rfl e⟩⟩
  have hIdxDefTop := IntegrationTCVF.Section4.MixedPred.toTop hIdxDef
  have restrictGraph {α : (Fin (s + t) → RV0 O) → O.ValueGroup}
      (hα : ValueGraphDefinable (L := L) O P (fiberIndex X f) α) :
      ValueGraphDefinable (L := L) O P (fiberIndex Y g) α := by
    have he := isRVSet_precomp (Fin.castSucc : Fin (s + t) → Fin (s + t + 1))
      (isRVSet_of_mixedPred hIdxDefTop)
    unfold ValueGraphDefinable at hα ⊢
    convert hα.inter he using 1
    ext u
    exact ⟨fun h => ⟨⟨hIdx h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hDom (u v) (x : Fin d → K) :
      x ∈ fiberDom Y g u v ↔ withFieldTail a x ∈ fiberDom X f u v := Iff.rfl
  have hRan (u v) (x : Fin d → K) :
      x ∈ fiberRan Y g u v ↔ withFieldTail a x ∈ fiberRan X f u v := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨withFieldTail a y, (hDom _ _ _).mp hy,
        (congrArg Prod.fst (namedTailMap_extend a ((hkeep _ hy.1).trans (withFieldTail_retained a y)))).symm⟩
    · rintro ⟨y, hy, he⟩
      change (f (y, u)).1 = withFieldTail a x at he
      have hx : y ∘ retainedIndex r d = a := (hkeep _ hy.1).symm.trans
        ((congrArg (· ∘ retainedIndex r d) he).trans (withFieldTail_retained a x))
      have hy' : withFieldTail a (y ∘ activeIndex r d) = y :=
        hx ▸ withFieldTail_decompose y
      exact ⟨y ∘ activeIndex r d, (hDom _ _ _).mpr (hy'.symm ▸ hy), by
        change (f (withFieldTail a (y ∘ activeIndex r d), u)).1 ∘ activeIndex r d = x
        rw [hy', he, withFieldTail_active]⟩
  obtain ⟨β, hβ, hbounded⟩ := (isBoundedVF_iff _).mp hf.bounded_dom
  obtain ⟨δ, hδ, hbounded'⟩ := (isBoundedVF_iff _).mp hf.bounded_ran
  obtain ⟨α, ω, hα, hω, hrad⟩ := hf.radii
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, (isBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩,
    isDoublyBoundedRV_mono hf.doublyBounded_dom ?_, isDoublyBoundedRV_mono hf.doublyBounded_ran ?_,
    α, ω, restrictGraph hα, restrictGraph hω, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ i
    have h := hbounded (withFieldTail a p.1) ⟨(withFieldTail a p.1, p.2), hp, rfl⟩ (activeIndex r d i)
    exact (congrFun (withFieldTail_active a p.1) i) ▸ h
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
    exact hbounded' _ ⟨_, ⟨(withFieldTail a p.1, p.2), hp, rfl⟩, rfl⟩ (activeIndex r d i)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(withFieldTail a p.1, p.2), hp, rfl⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, ⟨(withFieldTail a p.1, p.2), hp, rfl⟩, rfl⟩
  · intro u hu
    obtain ⟨hα0, hω0, hc, hd, hr⟩ := hrad u (hIdx hu)
    exact ⟨hα0, hω0, fun x hx y hy hxy i =>
      hc _ ((hDom _ _ _).mp hx) _ ((hDom _ _ _).mp hy) (withFieldTail_sameClass a hxy) (activeIndex r d i),
      isInvariant_iff.mpr fun x y hxy => (hDom _ _ _).trans
        (((isInvariant_iff.mp hd) _ _ (withFieldTail_sameClass a hxy)).trans (hDom _ _ _).symm),
      isInvariant_iff.mpr fun x y hxy => (hRan _ _ _).trans
        (((isInvariant_iff.mp hr) _ _ (withFieldTail_sameClass a hxy)).trans (hRan _ _ _).symm)⟩

private theorem baseAt_withFieldTail {r d : ℕ} (a : Fin r → K) (x : Fin d → K) :
    baseAt (baseAt S a) x = baseAt S (withFieldTail a x) := by
  rw [baseAt_append]
  let p : Equiv.Perm (Fin (r + d)) := (finCongr (Nat.add_comm r d)).trans (@finAddFlip d r)
  have he : withFieldTail a x = Fin.append a x ∘ p := by
    rw [withFieldTail_eq_append]
    funext i
    change Fin.append x a (Fin.cast (Nat.add_comm r d) i) =
      Fin.append a x (finAddFlip (Fin.cast (Nat.add_comm r d) i))
    generalize Fin.cast (Nat.add_comm r d) i = j
    exact Fin.addCases (fun j => by simp) (fun j => by simp) j
  rw [he]
  exact (generated_base_field_perm S (fieldTupleAssignment (Fin.append a x)) p).symm

private def namedTailProperHead {r d k : ℕ} {A : Fam S (r + d + 1) k} {B : Fam S (r + d) (k + 1)}
    {f} (H : ProperContractionHead A B f) (a : Fin r → K) :
    ProperContractionHead (namedTailFamily (d := d + 1) A a) (namedTailFamily B a) (namedTailMap (d := d + 1) a f) := by
  have hkeep p hp := (H.keep p hp).1
  have hret (p : Pt (r + d + 1) A.tags) (hp : p ∈ A.carrier) :
      (f p).1 ∘ retainedIndex r (d + 1) = p.1 ∘ retainedIndex r (d + 1) :=
    funext fun i => by
      have he : retainedIndex r (d + 1) i = (retainedIndex r d i).succ := Fin.ext (by
        change d + 1 + i.val = d + i.val + 1
        omega)
      simpa only [Function.comp_apply, he] using congrFun (hkeep p hp) (retainedIndex r d i)
  have hhead (x : Fin (d + 1) → K) : withFieldTail a x 0 = x 0 := by
    rw [withFieldTail_succ, Fin.cons_zero]
  have htail (x : Fin (d + 1) → K) : withFieldTail a x ∘ Fin.succ = withFieldTail a (x ∘ Fin.succ) := by
    rw [withFieldTail_succ, Fin.cons_comp_succ]
  have hg : MixedPred (baseAt S a) (GraphOn
      (numberedFamily (namedTailFamily (d := d + 1) A a) H.src)
      (numberedMap H.src H.dst (namedTailMap (d := d + 1) a f))) := by
    let map : Fin (r + d + 1) → Fin r ⊕ Fin (d + 1) := fieldTailIndex r (d + 1)
    let ix : Fin (r + d + 1) ⊕ Fin (r + d + 1) → Fin r ⊕ (Fin (d + 1) ⊕ Fin (d + 1)) :=
      Sum.elim (Sum.map id Sum.inl ∘ map) (Sum.map id Sum.inr ∘ map)
    refine (mixedPred_fixNamed H.graph a ix).congr fun v t => ?_
    have h₁ (i : Fin (r + d + 1)) : Sum.elim a v (ix (Sum.inl i)) = withFieldTail (d := d + 1) a (v ∘ Sum.inl) i := by
      change Sum.elim a v (Sum.map id Sum.inl (map i)) = Sum.elim a (v ∘ Sum.inl) (map i)
      cases map i <;> rfl
    have h₂ (i : Fin (r + d + 1)) : Sum.elim a v (ix (Sum.inr i)) = withFieldTail (d := d + 1) a (v ∘ Sum.inr) i := by
      change Sum.elim a v (Sum.map id Sum.inr (map i)) = Sum.elim a (v ∘ Sum.inr) (map i)
      cases map i <;> rfl
    let p : Pt (d + 1) A.tags := (v ∘ Sum.inl, t ∘ Sum.inl ∘ H.src.symm)
    let q := f (withFieldTail (d := d + 1) a p.1, p.2)
    change ((fun i => Sum.elim a v (ix (.inl i)), p.2) ∈ A.carrier ∧
      numberedMap H.src H.dst f ((fun i => Sum.elim a v (ix (.inl i))), t ∘ Sum.inl) =
        ((fun i => Sum.elim a v (ix (.inr i))), t ∘ Sum.inr)) ↔ _
    rw [funext h₁, funext h₂]
    change ((withFieldTail (d := d + 1) a p.1, p.2) ∈ A.carrier ∧
      (q.1, q.2 ∘ H.dst) = (withFieldTail (d := d + 1) a (v ∘ Sum.inr), t ∘ Sum.inr)) ↔
      (withFieldTail (d := d + 1) a p.1, p.2) ∈ A.carrier ∧
        (q.1 ∘ activeIndex r (d + 1), q.2 ∘ H.dst) = (v ∘ Sum.inr, t ∘ Sum.inr)
    refine and_congr_right fun hp => ?_
    rw [Prod.ext_iff, Prod.ext_iff]
    refine and_congr_left fun _ => ⟨fun e => (congrArg (· ∘ activeIndex r (d + 1)) e).trans
      (withFieldTail_active a _), fun e => ?_⟩
    have hr := (hret _ hp).trans (withFieldTail_retained a p.1)
    exact (withFieldTail_decompose (d := d + 1) q.1).symm.trans
      (congrArg₂ (withFieldTail (d := d + 1)) hr e)
  refine { srcArity := H.srcArity, dstArity := H.dstArity, src := H.src, dst := H.dst, old := H.old
           keep := ?_, selected := H.selected, image := ?_, sourceProper := namedTailFamily_proper a H.sourceProper
           targetProper := namedTailFamily_proper a H.targetProper, graph := hg, continuous := ?_
           covariant := ?_, special := ?_ }
  · intro p hp
    refine ⟨?_, (H.keep (withFieldTail (d := d + 1) a p.1, p.2) hp).2⟩
    funext i
    change (f (withFieldTail (d := d + 1) a p.1, p.2)).1 (activeIndex r (d + 1) i.succ) = p.1 i.succ
    exact (congrFun (hkeep (withFieldTail (d := d + 1) a p.1, p.2) hp) (activeIndex r d i)).trans
      (congrFun (withFieldTail_active a p.1) i.succ)
  · ext q
    have hmem {p : Pt (d + 1) A.tags} (hp : p ∈ (namedTailFamily (d := d + 1) A a).carrier) :=
      namedTailMap_extend a ((hret _ hp).trans (withFieldTail_retained a p.1))
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hi := mem_image_of_mem f (show (withFieldTail (d := d + 1) a p.1, p.2) ∈ A.carrier from hp)
      have hi' := hmem hp ▸ hi
      rw [H.image] at hi'
      let q := namedTailMap (d := d + 1) a f p
      change (withFieldTail (d := d + 1) a q.1 ∘ Fin.succ, q.2) ∈ B.carrier ∧
        rv O (withFieldTail (d := d + 1) a q.1 0) = q.2 (B.select (Fin.last k)) at hi'
      rw [htail, hhead] at hi'
      exact hi' 
    · intro hq
      have hq' : (withFieldTail (d := d + 1) a q.1, q.2) ∈ f '' A.carrier := by
        rw [H.image]
        change (withFieldTail (d := d + 1) a q.1 ∘ Fin.succ, q.2) ∈ B.carrier ∧
          rv O (withFieldTail (d := d + 1) a q.1 0) = q.2 (B.select (Fin.last k))
        rw [htail, hhead]
        exact hq
      obtain ⟨p, hp, he⟩ := hq'
      have hr : p.1 ∘ retainedIndex r (d + 1) = a := (hret _ hp).symm.trans
        ((congrArg (fun y => y.1 ∘ retainedIndex r (d + 1)) he).trans (withFieldTail_retained a q.1))
      have hp' : withFieldTail (d := d + 1) a (p.1 ∘ activeIndex r (d + 1)) = p.1 :=
        hr ▸ withFieldTail_decompose (d := d + 1) p.1
      refine ⟨(p.1 ∘ activeIndex r (d + 1), p.2), ?_, ?_⟩
      · change (withFieldTail (d := d + 1) a (p.1 ∘ activeIndex r (d + 1)), p.2) ∈ A.carrier
        rwa [hp']
      · change ((f (withFieldTail (d := d + 1) a (p.1 ∘ activeIndex r (d + 1)), p.2)).1 ∘ activeIndex r (d + 1),
          (f (withFieldTail (d := d + 1) a (p.1 ∘ activeIndex r (d + 1)), p.2)).2) = q
        rw [hp', Prod.mk.eta, he, withFieldTail_active]
        exact Prod.ext rfl rfl
  · intro u v
    have hin : Continuous (withFieldTail (d := d + 1) a) := by
      refine continuous_pi fun i => ?_
      change Continuous (fun x : Fin (d + 1) → K => Sum.elim a x (fieldTailIndex r (d + 1) i))
      cases fieldTailIndex r (d + 1) i with
      | inl j => exact continuous_const
      | inr j => exact continuous_apply j
    have hout : Continuous (fun x : Fin (r + d + 1) → K => x ∘ activeIndex r (d + 1)) :=
      continuous_pi fun i => continuous_apply (activeIndex r (d + 1) i)
    exact hout.comp_continuousOn ((H.continuous u v).comp hin.continuousOn (fun _ hp => hp))
  · exact namedTailMap_covariant (S := S) (d := d + 1) a
      (X := numberedFamily A H.src) (f := numberedMap H.src H.dst f) H.covariant
      (fun p hp => hret _ hp) hg
  · intro x
    have hbase {q : ℕ} (T : SortedSubstructure M₀) (b : Fin q → K) :
        SortedStructure.termGenerated M₀ (centerAssignment O hO.out P T b) = baseAt T b := by
      unfold baseAt
      congr 1
      funext s i
      cases s <;> cases i <;> rfl
    have he : SortedStructure.termGenerated M₀ (centerAssignment O hO.out P (baseAt S a) x) =
        SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S (withFieldTail a x)) :=
      (hbase _ _).trans ((baseAt_withFieldTail (S := S) a x).trans (hbase _ _).symm)
    rw [he]
    have hc : headFiber (numberedFamily (namedTailFamily (d := d + 1) A a) H.src) x =
        headFiber (numberedFamily A H.src) (withFieldTail a x) := by
      ext p
      change (withFieldTail (d := d + 1) a (Fin.cons (p.1 0) x), p.2 ∘ H.src.symm) ∈ A.carrier ↔
        (Fin.cons (p.1 0) (withFieldTail a x), p.2 ∘ H.src.symm) ∈ A.carrier
      rw [withFieldTail_succ, Fin.cons_zero, Fin.cons_comp_succ]
    rw [hc]
    let g := numberedMap H.src H.dst f
    have hmap (p : Pt 1 (Fin H.srcArity)) :
        numberedMap H.src H.dst (namedTailMap (d := d + 1) a f) (Fin.cons (p.1 0) x, p.2) =
          ((g (Fin.cons (p.1 0) (withFieldTail a x), p.2)).1 ∘ activeIndex r (d + 1),
            (g (Fin.cons (p.1 0) (withFieldTail a x), p.2)).2) := by
      have he' : withFieldTail (d := d + 1) a (Fin.cons (p.1 0) x) =
          Fin.cons (p.1 0) (withFieldTail a x) := by rw [withFieldTail_succ, Fin.cons_zero, Fin.cons_comp_succ]
      simp only [g, numberedMap, namedTailMap, he']
    let g' := numberedMap H.src H.dst (namedTailMap (d := d + 1) a f)
    change IsProperSpecialCovariant _ _ (fun p : Pt 1 (Fin H.srcArity) =>
      let q := g' (Fin.cons (p.1 0) x, p.2); (fun _ => q.1 0, q.2))
    have hf : (fun p : Pt 1 (Fin H.srcArity) =>
        let q := g' (Fin.cons (p.1 0) x, p.2); (fun _ : Fin 1 => q.1 0, q.2)) =
      (fun p => let q := g (Fin.cons (p.1 0) (withFieldTail a x), p.2); (fun _ => q.1 0, q.2)) := by
      funext p
      dsimp only [g']
      rw [hmap p]
      rfl
    rw [hf]
    exact H.special (withFieldTail a x)

private theorem exists_properPrefix {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) {r d k : ℕ} (A : Fam S (r + d) k)
    (hA : IsProperInvariant O A.carrier) :
    ∃ (l : ℕ) (B : Fam S r l) (f : Pt (r + d) A.tags → Pt (r + d) B.tags) (old : A.tags → B.tags),
      ContractionPrefix .proper r A B f ∧ ContractionTagGraph A (fun p => (f p).2) ∧
        IsProperInvariant O B.carrier ∧ (∀ p ∈ A.carrier, (f p).2 ∘ old = p.2) ∧
        ∀ a : Fin r → K, ∃ g, ContractionRun .proper (namedTailFamily (d := d) A a)
          (namedTailFamily (d := 0) B a) g ∧
          ∀ p ∈ (namedTailFamily (d := d) A a).carrier, (g p).2 = (f (withFieldTail a p.1, p.2)).2 := by
  induction d generalizing k with
  | zero =>
    refine ⟨k, A, id, id, .done A, ?_, hA, fun _ _ => rfl, fun a => ⟨id, .done _, fun _ _ => rfl⟩⟩
    have hd : MixedPred S (fun (v : Fin r → K) (t : A.tags → RV0 O) => (v, t) ∈ A.carrier) :=
      A.definable
    letI finiteTags := A.finiteTags
    exact ((hd.comap id Sum.inl).and (MixedPred.iInter fun j : A.tags =>
      MixedPred.eq_rv (S := S) (Sum.inl j) (Sum.inr j))).congr fun _ _ =>
        and_congr_right fun _ => ⟨funext, fun e j => congrFun e j⟩
  | succ d ih =>
    obtain ⟨C, f, ⟨J⟩⟩ := exists_properContractionHead I Pin pts A hA
    obtain ⟨l, B, g, old, hpref, hG, hB, hold, run⟩ := ih C J.targetProper
    have hmem {p} (hp : p ∈ A.carrier) : contractHead f p ∈ C.carrier :=
      (ContractionHead.proper J).image_contractHead.2.subset (mem_image_of_mem _ hp)
    refine ⟨l, B, consLift f g, old ∘ J.old, .next (.proper J) hpref, ?_, hB, ?_, ?_⟩
    · have hJ : ContractionTagGraph A (fun p => (f p).2) := by
        refine (ContractionPair.head_graph (.proper J)).exists_vf.congr fun v t => ?_
        exact ⟨fun ⟨w, hp, he⟩ => ⟨hp, congrArg Prod.snd he⟩,
          fun ⟨hp, he⟩ => ⟨(f (v, t ∘ Sum.inl)).1, hp, Prod.ext rfl he⟩⟩
      unfold ContractionTagGraph at hJ hG ⊢
      letI finiteTags := C.finiteTags
      let ρ₁ : A.tags ⊕ C.tags → (A.tags ⊕ B.tags) ⊕ C.tags := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
      let ρ₂ : C.tags ⊕ B.tags → (A.tags ⊕ B.tags) ⊕ C.tags := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
      apply (DefFnRep.mixedExistsRV ((hJ.comap id ρ₁).and (hG.comap Fin.succ ρ₂))).congr
      intro v t
      let p : Pt (r + d + 1) A.tags := (v, t ∘ Sum.inl)
      change (∃ z : C.tags → RV0 O,
        (p ∈ A.carrier ∧ (f p).2 = z) ∧
          ((v ∘ Fin.succ, z) ∈ C.carrier ∧ (g (v ∘ Fin.succ, z)).2 = t ∘ Sum.inr)) ↔ _
      constructor
      · rintro ⟨z, ⟨hp, he⟩, ⟨_, hz⟩⟩
        refine ⟨hp, ?_⟩
        change (g ((f p).1 ∘ Fin.succ, (f p).2)).2 = t ∘ Sum.inr
        rw [(J.keep p hp).1, he]
        exact hz
      · rintro ⟨hp, hz⟩
        exact ⟨(f p).2, ⟨hp, rfl⟩,
          (J.keep _ hp).1 ▸ hmem hp,
          by simpa only [consLift, contractHead, (J.keep _ hp).1] using hz⟩
    · intro p hp
      change ((g (contractHead f p)).2 ∘ old) ∘ J.old = p.2
      rw [hold _ (hmem hp)]
      exact (J.keep _ hp).2
    · intro a
      obtain ⟨z, hz, he⟩ := run a
      let J' := namedTailProperHead J a
      refine ⟨consLift (namedTailMap (d := d + 1) a f) z, .next (.proper J') hz, fun p hp => ?_⟩
      have hmp : contractHead (namedTailMap (d := d + 1) a f) p ∈ (namedTailFamily (d := d) C a).carrier :=
        (ContractionHead.proper J').image_contractHead.2.subset (mem_image_of_mem _ hp)
      refine (he _ hmp).trans (congrArg (fun q => (g q).2) ?_)
      refine Prod.ext ?_ rfl
      change withFieldTail (d := d) a ((namedTailMap (d := d + 1) a f p).1 ∘ Fin.succ) =
        (f (withFieldTail (d := d + 1) a p.1, p.2)).1 ∘ Fin.succ
      have hkeep := (J'.keep p hp).1
      change (namedTailMap (d := d + 1) a f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ at hkeep
      rw [hkeep, (J.keep _ hp).1, withFieldTail_succ, Fin.cons_comp_succ]

private theorem exists_uniformProperContractions_run {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) {k : ℕ} (D : Finset (Fin n)) (A : Fam S n k)
    (hA : IsProperInvariant O A.carrier) :
    ∃ (B : Fam S D.card (k + Dᶜ.card)) (f : Pt n A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      (∃ g, ContractionPrefix .proper D.card (d := Dᶜ.card) (splitPrefixFamily D A) B g ∧
        ∀ p ∈ A.carrier, (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p) ∧
      IsProperInvariant O (splitPrefixFamily D A).carrier ∧ ContractionTagGraph A f ∧ IsProperInvariant O B.carrier ∧
        (∀ p ∈ A.carrier, f p ∘ old = p.2) ∧ ∀ a : Fin D.card → K,
          ∃ g, ContractionRun .proper (coordSliceFamily D A a) (terminalFiberFamily B a) g ∧
            ∀ p ∈ (coordSliceFamily D A a).carrier, (g p).2 = f (joinCoords D a p.1, p.2) := by
  have hsplit : IsProperInvariant O (splitPrefixFamily D A).carrier := by
    let e := fun (i : Fin (D.card + Dᶜ.card)) =>
      Sum.elim (D.orderEmbOfFin rfl) (Dᶜ.orderEmbOfFin rfl) (fieldTailIndex D.card Dᶜ.card i)
    apply properInvariant_comap_field hA e (splitFieldOrder D)
    have hleft : Function.LeftInverse e (splitFieldOrder D) := by
      intro j
      by_contra hn
      let v : Fin n → K := fun i => if i = j then 1 else 0
      have h' (i : Fin (D.card + Dᶜ.card)) : v (e i) = withFieldTail (coordProjection D v) (coordProjection Dᶜ v) i := by
        change v (Sum.elim (D.orderEmbOfFin rfl) (Dᶜ.orderEmbOfFin rfl) (fieldTailIndex D.card Dᶜ.card i)) =
          Sum.elim (coordProjection D v) (coordProjection Dᶜ v) (fieldTailIndex D.card Dᶜ.card i)
        cases fieldTailIndex D.card Dᶜ.card i <;> rfl
      have h : v (e (splitFieldOrder D j)) = v j := (h' _).trans (congrFun ((withFieldTail_splitFieldOrder D (coordProjection D v) (coordProjection Dᶜ v)).trans
          (joinCoords_coordProjection D v)) j)
      exact (zero_ne_one (α := K)) (by simpa [v, hn] using h)
    have hsurj : Function.Surjective (splitFieldOrder D) := by
      let castEq := finCongr (coordCard_add_compl D).symm
      have h := (Finite.injective_iff_surjective (f := splitFieldOrder D ∘ castEq.symm)).mp
        (hleft.injective.comp castEq.symm.injective)
      intro i
      obtain ⟨j, hj⟩ := h i
      exact ⟨castEq.symm j, hj⟩
    rintro i
    obtain ⟨j, rfl⟩ := hsurj i
    rw [hleft j]
  obtain ⟨l, B, f, old, hpref, hF, hB, hold, hrun⟩ := exists_properPrefix I Pin pts _ hsplit
  obtain ⟨B, f, old, hg, hF, hB, hold, run⟩ := uniformContractions_of_prefix_with (kind := .proper) D A
    (fun B f => ∃ g, ContractionPrefix .proper D.card (d := Dᶜ.card) (splitPrefixFamily D A) B g ∧
      ∀ p ∈ A.carrier, (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p)
    ⟨l, B, _, old, ⟨f, hpref, fun _ _ => rfl⟩, hF, (fun _ => hB), hold, fun a => by
      obtain ⟨g, hg, he⟩ := hrun a
      exact ⟨g, hg, fun p hp => he p (hp.resolve_left (fun h => by cases h))⟩⟩
  refine ⟨B, f, old, hg, hsplit, hF, hB rfl, hold, fun a => ?_⟩
  obtain ⟨g, hg, he⟩ := run a
  exact ⟨g, hg, fun p hp => he p (Or.inr hp)⟩

theorem exists_uniformProperContractions {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S) {k : ℕ} (D : Finset (Fin n)) (A : Fam S n k)
    (hA : IsProperInvariant O A.carrier) :
    ∃ (B : Fam S D.card (k + Dᶜ.card)) (f : Pt n A.tags → B.tags → RV0 O) (old : A.tags → B.tags),
      ContractionTagGraph A f ∧ IsProperInvariant O B.carrier ∧
        (∀ p ∈ A.carrier, f p ∘ old = p.2) ∧ ∀ a : Fin D.card → K,
          ∃ g, ContractionRun .proper (coordSliceFamily D A a) (terminalFiberFamily B a) g ∧
            ∀ p ∈ (coordSliceFamily D A a).carrier, (g p).2 = f (joinCoords D a p.1, p.2) := by
  obtain ⟨B, f, old, _, _, h⟩ := exists_uniformProperContractions_run I Pin pts D A hA
  exact ⟨B, f, old, h⟩

end IntegrationTCVF.Section5

end

/-! ## Recoding terminal labels and prefixes -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set ContractionPair

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n m k : ℕ}

attribute [local instance] Preorder.topology

private theorem prefixPacked_mem (D : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hl : ∀ i : Fin D.card, σ (Fin.cast (coordCard_add_compl D) (Fin.castAdd Dᶜ.card i)) =
      D.orderEmbOfFin rfl i)
    (hr : ∀ i : Fin Dᶜ.card, σ (Fin.cast (coordCard_add_compl D) (Fin.natAdd D.card i)) =
      Dᶜ.orderEmbOfFin rfl i)
    (Q : ContractionPair S n m k) (a : Fin (n + k) → K) (t : Fin (m + 1) → RV0 O) :
    (a ∘ blockPerm σ k, t) ∈ fromSorted
        (ContractionPair.packObj (L := L) (P := P) (S := S) (splitPrefixFamily D Q.graphFamily) (prefixPackedOrder D k)
          (Equiv.refl _) (Fin.last m) (fun _ h => Q.graphFamily_form_ne_zero h)).carrier ↔
      (a, t) ∈ fromSorted Q.sharp.carrier := by
  have hl' : (a ∘ blockPerm σ k) ∘ Fin.castAdd k ∘ Fin.cast (coordCard_add_compl D)
      ∘ Fin.castAdd Dᶜ.card = coordProjection D (a ∘ Fin.castAdd k) := by
    funext i
    simp only [Function.comp_apply, blockPerm_castAdd, hl, coordProjection]
  have hr' : (a ∘ blockPerm σ k) ∘ Fin.castAdd k ∘ Fin.cast (coordCard_add_compl D)
      ∘ Fin.natAdd D.card = coordProjection Dᶜ (a ∘ Fin.castAdd k) := by
    funext i
    simp only [Function.comp_apply, blockPerm_castAdd, hr, coordProjection]
  have hbase : (a ∘ blockPerm σ k) ∘ prefixPackedOrder D k ∘ Sum.inl ∘ splitFieldOrder D =
      a ∘ Fin.castAdd k := by
    have h := congrArg (fun f => f ∘ splitFieldOrder D)
      (prefixPackedOrder_withFieldTail D k (a ∘ blockPerm σ k))
    rw [hl', hr', withFieldTail_splitFieldOrder, joinCoords_coordProjection] at h
    exact h
  change (((a ∘ blockPerm σ k) ∘ prefixPackedOrder D k ∘ Sum.inl ∘ splitFieldOrder D,
      t ∘ (Equiv.refl _).symm) ∈ Q.graphFamily.carrier ∧
      ∀ i : Fin k, rv O ((a ∘ blockPerm σ k) (prefixPackedOrder D k (.inr i))) =
        (t ∘ (Equiv.refl _).symm) (Q.graphFamily.select i)) ↔
      (a ∘ Fin.castAdd k, t) ∈ Q.graphFamily.carrier ∧
        rv O ∘ a ∘ Fin.natAdd n = t ∘ Q.graphFamily.select
  rw [hbase, show t ∘ (Equiv.refl _).symm = t from rfl]
  exact and_congr_right fun _ => by
    simp only [prefixPackedOrder_selected, Function.comp_apply, blockPerm_natAdd]
    exact funext_iff.symm

private theorem signedPrefix_recoding
    (D : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hl : ∀ i : Fin D.card, σ (Fin.cast (coordCard_add_compl D) (Fin.castAdd Dᶜ.card i)) =
      D.orderEmbOfFin rfl i)
    (hr : ∀ i : Fin Dᶜ.card, σ (Fin.cast (coordCard_add_compl D) (Fin.natAdd D.card i)) =
      Dᶜ.orderEmbOfFin rfl i)
    (Q T : ContractionPair S n m k) (hc : T.carrier = Q.carrier)
    (htwist : ∀ x ∈ Q.carrier, T.form x = Q.form x * rv O ((Equiv.Perm.sign σ : ℤ) : K))
    (hmul : MixedPred S (I := Fin (n + k) ⊕ Fin (n + k)) (R := Fin (m + 1) ⊕ Fin (m + 1))
      (fun _ t => t (.inl (Fin.last m)) * rv O ((Equiv.Perm.sign σ : ℤ) : K) = t (.inr (Fin.last m)))) :
    let V := ContractionPair.packObj (L := L) (P := P) (S := S) (splitPrefixFamily D T.graphFamily) (prefixPackedOrder D k)
      (Equiv.refl _) (Fin.last m) (fun _ h => T.graphFamily_form_ne_zero h)
    let p := blockPerm σ k
    let f := fun (t : Fin (m + 1) → RV0 O) =>
      Fin.snoc (Fin.init t) (t (Fin.last m) * rv O ((Equiv.Perm.sign σ : ℤ) : K))
    let g := fun (x : (Fin (n + k) → K) × (Fin (m + 1) → RV0 O)) => (x.1 ∘ p, f x.2)
    BijOn g (fromSorted Q.sharp.carrier) (fromSorted V.carrier) ∧
      MixedPred S (GraphOn (fromSorted Q.sharp.carrier) g) ∧
      (∀ x ∈ fromSorted Q.sharp.carrier, MuVFObject.formExt Q.sharp x =
        MuVFObject.formExt V (g x) * rv O ((Equiv.Perm.sign p : ℤ) : K)) := by
  intro V p f g
  let c := rv O ((Equiv.Perm.sign σ : ℤ) : K)
  have hcc : c * c = 1 := by
    have hc' (ε : ℤˣ) : rv O ((ε : ℤ) : K) * rv O ((ε : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [← map_mul, one_mul (1 : RV0 O)]
    exact hc' _
  have hinit (t : Fin (m + 1) → RV0 O) : Fin.init (f t) = Fin.init t :=
    Fin.init_snoc _ _
  have hlast (t : Fin (m + 1) → RV0 O) : f t (Fin.last m) = t (Fin.last m) * c :=
    Fin.snoc_last (α := fun _ => RV0 O) _ _
  have hcancel (b : RV0 O) : (b * c) * c = b :=
    (mul_assoc b c c).trans ((congrArg (b * ·) hcc).trans (mul_one (M := RV0 O) b))
  have hff (t : Fin (m + 1) → RV0 O) : f (f t) = t := by
    change Fin.snoc (Fin.init (f t)) (f t (Fin.last m) * c) = t
    rw [hinit, hlast, hcancel]
    exact Fin.snoc_init_self t
  have hm (a : Fin (n + k) → K) (t : Fin (m + 1) → RV0 O) :
      (a, t) ∈ fromSorted Q.sharp.carrier ↔ g (a,t) ∈ fromSorted V.carrier := by
    change (a,t) ∈ fromSorted Q.sharp.carrier ↔ (a ∘ p, f t) ∈ fromSorted V.carrier
    rw [prefixPacked_mem D σ hl hr T, ContractionPair.mem_sharp_change Q,
      ContractionPair.mem_sharp_change T, hinit, hlast]
    constructor
    · rintro ⟨hx, hh, he⟩
      exact ⟨hc.symm ▸ hx, hh, (congrArg (· * c) he).trans (htwist _ hx).symm⟩
    · rintro ⟨hx, hh, he⟩
      have hx' : (a ∘ Fin.castAdd k, Fin.init t) ∈ Q.carrier := hc ▸ hx
      exact ⟨hx', hh, (hcancel _).symm.trans
        ((congrArg (· * c) (he.trans (htwist _ hx'))).trans (hcancel _))⟩
  have hb : BijOn g (fromSorted Q.sharp.carrier) (fromSorted V.carrier) := by
    refine ⟨fun x => (hm x.1 x.2).mp, ?_, ?_⟩
    · intro x _ y _ he
      have h₁ : x.1 ∘ p = y.1 ∘ p := congrArg Prod.fst he
      have h₂ : f x.2 = f y.2 := congrArg Prod.snd he
      exact Prod.ext (funext fun i => by
        simpa only [Function.comp_apply, p.apply_symm_apply] using congrFun h₁ (p.symm i))
        ((hff x.2).symm.trans ((congrArg f h₂).trans (hff y.2)))
    · rintro ⟨a,t⟩ ht
      have he : g (a ∘ p.symm, f t) = (a,t) := Prod.ext
        (funext fun i => congrArg a (p.symm_apply_apply i)) (hff t)
      exact ⟨_, (hm _ _).mpr (he.symm ▸ ht), he⟩
  refine ⟨hb, ?_, ?_⟩
  · have hv : MixedPred S (R := Fin (m + 1) ⊕ Fin (m + 1))
        (fun (a : Fin (n + k) ⊕ Fin (n + k) → K) _ => a ∘ Sum.inl ∘ p = a ∘ Sum.inr) :=
      (MixedPred.iInter fun i : Fin (n + k) => MixedPred.eq_vf (Sum.inl (p i)) (Sum.inr i)).congr
        fun _ _ => funext_iff.symm
    have ht : MixedPred S (I := Fin (n + k) ⊕ Fin (n + k))
        (fun _ (t : Fin (m + 1) ⊕ Fin (m + 1) → RV0 O) =>
          Fin.init (t ∘ Sum.inl) = Fin.init (t ∘ Sum.inr)) :=
      (MixedPred.iInter fun i : Fin m => MixedPred.eq_rv (Sum.inl i.castSucc) (Sum.inr i.castSucc)).congr
        fun _ _ => funext_iff.symm
    refine (((MixedPred.of_set Q.sharp.definable).comap Sum.inl Sum.inl).and
      (hv.and (ht.and hmul))).congr fun a t => ?_
    change ((a ∘ Sum.inl, t ∘ Sum.inl) ∈ fromSorted Q.sharp.carrier ∧
      a ∘ Sum.inl ∘ p = a ∘ Sum.inr ∧
        Fin.init (t ∘ Sum.inl) = Fin.init (t ∘ Sum.inr) ∧
        t (.inl (Fin.last m)) * c = t (.inr (Fin.last m))) ↔ _
    refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · rintro ⟨ha, he, hl⟩
      refine Prod.ext ha ?_
      change f (t ∘ Sum.inl) = t ∘ Sum.inr
      change Fin.snoc (Fin.init (t ∘ Sum.inl)) (t (.inl (Fin.last m)) * c) = t ∘ Sum.inr
      rw [he, hl]
      exact Fin.snoc_init_self _
    · intro he
      exact ⟨congrArg Prod.fst he, (hinit _).symm.trans (congrArg Fin.init (congrArg Prod.snd he)),
        (hlast _).symm.trans (congrFun (congrArg Prod.snd he) (Fin.last m))⟩
  · intro x hx
    have hu : MuVFObject.formExt Q.sharp x = x.2 (Fin.last m) :=
      MuVFObject.formExt_of_mem Q.sharp hx
    have hv : MuVFObject.formExt V (g x) = f x.2 (Fin.last m) :=
      MuVFObject.formExt_of_mem V (hb.mapsTo hx)
    let b : RV0 O := x.2 (Fin.last m)
    have hsign : rv O ((Equiv.Perm.sign p : ℤ) : K) = c := by
      change rv O ((Equiv.Perm.sign (blockPerm σ k) : ℤ) : K) = _
      rw [sign_blockPerm]
    calc
      _ = b := hu
      _ = (b * c) * c := (hcancel b).symm
      _ = _ := congrArg₂ (· * ·) ((hlast x.2).symm.trans hv.symm) hsign.symm

private theorem ContractionPair.signedPrefix_class (I : MuVFInputs S)
    (D : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hl : ∀ i : Fin D.card, σ (Fin.cast (coordCard_add_compl D) (Fin.castAdd Dᶜ.card i)) =
      D.orderEmbOfFin rfl i)
    (hr : ∀ i : Fin Dᶜ.card, σ (Fin.cast (coordCard_add_compl D) (Fin.natAdd D.card i)) =
      Dᶜ.orderEmbOfFin rfl i)
    (Q T : ContractionPair S n m k) (hc : T.carrier = Q.carrier)
    (htwist : ∀ x ∈ Q.carrier, T.form x = Q.form x * rv O ((Equiv.Perm.sign σ : ℤ) : K))
    (hmul : MixedPred S (I := Fin (n + k) ⊕ Fin (n + k)) (R := Fin (m + 1) ⊕ Fin (m + 1))
      (fun _ t => t (.inl (Fin.last m)) * rv O ((Equiv.Perm.sign σ : ℤ) : K) = t (.inr (Fin.last m)))) :
    (muVF S).cls Q.sharp = (muVF S).cls
      (ContractionPair.packObj (L := L) (P := P) (S := S) (splitPrefixFamily D T.graphFamily) (prefixPackedOrder D k)
        (Equiv.refl _) (Fin.last m) (fun _ h => T.graphFamily_form_ne_zero h)) := by
  obtain ⟨hb, hg, hf⟩ := signedPrefix_recoding D σ hl hr Q T hc htwist hmul
  let ψ (t : Fin (m + 1) → RV0 O) := Fin.snoc (Fin.init t) (t (Fin.last m) * rv O ((Equiv.Perm.sign σ : ℤ) : K))
  exact permutation_liftClass_eq Q.sharp _ (blockPerm σ k) ψ I hb hg hf

private theorem ContractionPair.signedPrefix_class_diamond {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
    (D : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hl : ∀ i : Fin D.card, σ (Fin.cast (coordCard_add_compl D) (Fin.castAdd Dᶜ.card i)) =
      D.orderEmbOfFin rfl i)
    (hr : ∀ i : Fin Dᶜ.card, σ (Fin.cast (coordCard_add_compl D) (Fin.natAdd D.card i)) =
      Dᶜ.orderEmbOfFin rfl i)
    (Q T : ContractionPair S n m k) (hc : T.carrier = Q.carrier)
    (htwist : ∀ x ∈ Q.carrier, T.form x = Q.form x * rv O ((Equiv.Perm.sign σ : ℤ) : K))
    (hmul : MixedPred S (I := Fin (n + k) ⊕ Fin (n + k)) (R := Fin (m + 1) ⊕ Fin (m + 1))
      (fun _ t => t (.inl (Fin.last m)) * rv O ((Equiv.Perm.sign σ : ℤ) : K) = t (.inr (Fin.last m))))
    (hQ : MuVFObject.IsProperInvariantObject Q.sharp)
    (hT : MuVFObject.IsProperInvariantObject T.sharp) :
    ∃ hp, (muVFDiamond S).cls ⟨Q.sharp, hQ⟩ = (muVFDiamond S).cls
      ⟨ContractionPair.packObj (L := L) (P := P) (S := S) (splitPrefixFamily D T.graphFamily) (prefixPackedOrder D k)
        (Equiv.refl _) (Fin.last m) (fun _ h => T.graphFamily_form_ne_zero h), hp⟩ := by
  let V := ContractionPair.packObj (L := L) (P := P) (S := S) (splitPrefixFamily D T.graphFamily) (prefixPackedOrder D k)
    (Equiv.refl _) (Fin.last m) (fun _ h => T.graphFamily_form_ne_zero h)
  let p := blockPerm σ k
  have hcar : fromSorted V.carrier =
      {x | (x.1 ∘ p.symm, x.2) ∈ fromSorted T.sharp.carrier} := by
    ext x
    have he : x.1 ∘ p.symm ∘ p = x.1 :=
      funext fun i => congrArg x.1 (p.symm_apply_apply i)
    have hm : (x.1 ∘ p.symm ∘ p, x.2) ∈ fromSorted V.carrier ↔
        (x.1 ∘ p.symm, x.2) ∈ fromSorted T.sharp.carrier :=
      prefixPacked_mem D σ hl hr T (x.1 ∘ p.symm) x.2
    rw [he] at hm
    exact hm
  have hp : MuVFObject.IsProperInvariantObject V := by
    apply isProperInvariantObject_of_const I V
    · rw [hcar]
      exact properInvariant_comap_field hT.1 p p.symm p.symm_apply_apply
    · refine ⟨1, one_ne_zero, ?_⟩
      rintro ⟨a,t⟩ ha b - hb
      rw [MuVFObject.formExt_of_mem V ha, MuVFObject.formExt_of_mem V hb]
      rfl
  obtain ⟨hb, hg, hf⟩ := signedPrefix_recoding D σ hl hr Q T hc htwist hmul
  let ψ (t : Fin (m + 1) → RV0 O) := Fin.snoc (Fin.init t) (t (Fin.last m) * rv O ((Equiv.Perm.sign σ : ℤ) : K))
  exact ⟨hp, permutation_liftClass_eq_diamond Q.sharp V p ψ I Pin hQ hp hb hg hf⟩

end IntegrationTCVF.Section5

end
