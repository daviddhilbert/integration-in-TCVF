module

public import TCVFSection5.Lemma516ProperSlice
public import Section5.FirstTwoFieldSlices
public import TCVFSection5.Lemma516Terminals
public import TCVFSection5.Lemma516Slices
public import TCVFSection5.Lemma521Pseudo
public import Section5.FirstTwoOrderReduction
public import TCVFSection5.Lemma516Bookends
public import TCVFSection5.Lemma516FieldwiseComparison
import all TCVFSection5.Lemma514Preparation
import all TCVFSection4.FormGraph
import all TCVFSection5.Lemma516Bookends
import all TCVFSection5.Lemma516PathSchemes

/-!
# Field slices and retained tags

Restrict contraction heads to field slices, permute or trim their selected RV labels, and recode
their tags as formed pairs. The terminal comparisons are read in the resulting label orders.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ## Proper field slices -/

section

local notation "Fam" => RetainedFieldFamily M₀
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

local instance contractionProperSliceTopology : TopologicalSpace K := Preorder.topology K

/-- The bounded blowup comparison is an equivalence on representatives. -/
theorem lemma524IspDb_equivalence (I : RVAlgebraInputs S) (k : ℕ) :
    Equivalence (IspDb (S := S) (k := k)) :=
  ispDb_equivalence I k

/-- Restricting the fiber index preserves definability of the radius graph. -/
private theorem valueGraphDefinable_restrict
    {r : ℕ} {V W : Set (Fin r → RV0 O)} {δ : (Fin r → RV0 O) → O.ValueGroup}
    (hδ : ValueGraphDefinable (L := L) O P V δ)
    (hW : isRVSet M₀ (topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)) W)
    (hWV : W ⊆ V) : ValueGraphDefinable (L := L) O P W δ := by
  have hpre := isRVSet_precomp Fin.castSucc hW
  unfold ValueGraphDefinable at hδ ⊢
  convert hδ.inter hpre using 1
  ext x
  exact ⟨fun h => ⟨⟨hWV h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Proper invariance is preserved by a field slice. -/
theorem properInvariant_of_fieldSlice {n d : ℕ} {J : Type}
    {A : Set ((Fin n → K) × (J → RV0 O))}
    (hA : IsProperInvariant O A)
    (put : (Fin d → K) → Fin n → K) (get : Fin d → Fin n)
    (hget : ∀ x i, put x (get i) = x i)
    (same : ∀ (δ : O.ValueGroup) (x y : Fin d → K),
      (∀ i, SameClass O δ (x i) (y i)) → ∀ j, SameClass O δ (put x j) (put y j)) :
    IsProperInvariant O {p : (Fin d → K) × (J → RV0 O) | (put p.1, p.2) ∈ A} := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨γ, hγ, hinv⟩ := hA.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, isDoublyBoundedRV_mono hA.doublyBounded ?_,
    γ, hγ, fun t => isInvariant_iff.mpr fun x y hxy =>
      (isInvariant_iff.mp (hinv t)) _ _ (same γ x y hxy)⟩
  · rintro _ ⟨⟨x, t⟩, hx, rfl⟩ i
    change O.valuation (x i) ≤ β
    rw [← hget x i]
    exact hb _ ⟨(put x, t), hx, rfl⟩ (get i)
  · rintro _ ⟨⟨x, t⟩, hx, rfl⟩
    exact ⟨(put x, t), hx, rfl⟩

/-- Properness of the domain and form survives naming fixed field coordinates. -/
theorem properInvariantPair_of_fieldSlice {n d m : ℕ}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {w : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (hA : IsProperInvariantPair (L := L) (P := P) A w)
    (put : (Fin d → K) → Fin n → K) (get : Fin d → Fin n)
    (hget : ∀ x i, put x (get i) = x i)
    (same : ∀ (δ : O.ValueGroup) (x y : Fin d → K),
      (∀ i, SameClass O δ (x i) (y i)) → ∀ j, SameClass O δ (put x j) (put y j))
    (hgraph : MixedPred S (fun x t => (put x, t) ∈ formGraph w '' A)) :
    IsProperInvariantPair (L := L) (P := P)
      {p : (Fin d → K) × (Fin m → RV0 O) | (put p.1, p.2) ∈ A}
      (fun p => w (put p.1, p.2)) := by
  let B := {p : (Fin d → K) × (Fin m → RV0 O) | (put p.1, p.2) ∈ A}
  let z (p : (Fin d → K) × (Fin m → RV0 O)) := w (put p.1, p.2)
  have hB : IsProperInvariant O B := properInvariant_of_fieldSlice hA.1 put get hget same
  have hr : formValue z '' B ⊆ formValue w '' A := by
    rintro _ ⟨⟨x, t⟩, hx, rfl⟩
    exact ⟨(put x, t), hx, rfl⟩
  have hidx : fiberIndex B (formValue z) ⊆ fiberIndex A (formValue w) := by
    rintro t ⟨x, hx⟩
    exact ⟨put x, hx⟩
  have hdef : MixedPred S (I := Fin d) (R := Fin (m + 1))
      (fun x t => x ∈ fiberDom B (formValue z) (leftPart t) (rightPart t)) := by
    refine hgraph.congr fun x t => ?_
    have ht : Fin.append (leftPart t) (rightPart t) = t :=
      (Fin.appendEquiv m 1).apply_symm_apply t
    nth_rw 1 [← ht]
    rw [Fin.append_right_eq_snoc]
    change put x ∈ vfFiber (formGraph w '' A) (Fin.snoc (leftPart t) (rightPart t 0)) ↔ _
    rw [vfFiber_formGraph_image]
    simp only [Fin.init_snoc, Fin.snoc_last]
    have hr' : (fun _ : Fin 1 => rightPart t 0) = rightPart t :=
      funext fun i => congrArg (rightPart t) (Fin.eq_zero i).symm
    rw [hr']
    rfl
  have hdefidx : isRVSet M₀ (topSubstructure (L := L) (O := O) (hO := hO.out) (power := P))
      (fiberIndex B (formValue z)) :=
    isRVSet_of_mixedPred (MixedPred.toTop ((hdef.comap
      (Sum.inr : Fin d → Empty ⊕ Fin d) id).exists_vf))
  obtain ⟨α, β, hα, hβ, hrad⟩ := hA.2.radii
  exact ⟨hB, hB.bounded, (isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩,
    hB.doublyBounded,
    isDoublyBoundedRV_mono hA.2.doublyBounded_ran (image_mono hr), α, β,
    valueGraphDefinable_restrict hα hdefidx hidx, valueGraphDefinable_restrict hβ hdefidx hidx,
    fun t ht => by
      obtain ⟨ha, hb, _, hd, _⟩ := hrad t (hidx ht)
      exact ⟨ha, hb, fun _ _ _ _ _ i => i.elim0,
        isInvariant_iff.mpr fun x y hxy => (isInvariant_iff.mp hd) _ _ (same _ x y hxy),
        isInvariant_iff.mpr fun x y _ => Subsingleton.elim x y ▸ Iff.rfl⟩⟩

variable {n k m r s : ℕ}

@[expose] def contractionPlanePoint (a : Fin n → K) (x : Fin 2 → K) : Fin (n + 2) → K :=
  Fin.cons (x 0) (Fin.cons (x 1) a)

private def getPlane (x : Fin (n + 2) → K) : Fin 2 → K := ![x 0, x 1]

private theorem getPlane_contractionPlanePoint (a : Fin n → K) (x : Fin 2 → K) : getPlane (contractionPlanePoint a x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem putPlane_sameClass (a : Fin n → K) (δ : O.ValueGroup) (x y : Fin 2 → K)
    (h : ∀ i, SameClass O δ (x i) (y i)) :
    ∀ j, SameClass O δ (contractionPlanePoint a x j) (contractionPlanePoint a y j) :=
  Fin.cases (h 0) (Fin.cases (h 1) fun i => sameClass_refl _ (a i))

private theorem putLine_sameClass (a : Fin n → K) (δ : O.ValueGroup) (x y : Fin 1 → K)
    (h : ∀ i, SameClass O δ (x i) (y i)) :
    ∀ j, SameClass O δ (Fin.cons (α := fun _ => K) (x 0) a j)
      (Fin.cons (α := fun _ => K) (y 0) a j) :=
  Fin.cases (h 0) fun i => sameClass_refl _ (a i)

/-- A proper pair has proper fibers in the first two coordinates. -/
theorem ContractionPair.firstTwoCarrier_proper (A : ContractionPair S (n + 2) m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form) (a : Fin n → K) :
    IsProperInvariantPair (L := L) (P := P)
      ((A.head.family A.definable).firstTwoCarrier (fieldTupleAssignment a))
      (fun p => A.form (contractionPlanePoint a p.1, p.2)) := by
  refine properInvariantPair_of_fieldSlice (S := baseAt S a) hA (contractionPlanePoint a) (Fin.castLE (by omega))
    (fun x i => ?_) (putPlane_sameClass a) ?_
  · fin_cases i <;> rfl
  · exact MixedPred.of_set (A.graphFamily.firstTwoSlice (fieldTupleAssignment a)).definable

private def planeHeadMap {I J : Type} (a : Fin n → K)
    (f : Pt (n + 2) I → Pt (n + 2) J) (p : Pt 2 I) : Pt 2 J :=
  (getPlane (f (contractionPlanePoint a p.1, p.2)).1, (f (contractionPlanePoint a p.1, p.2)).2)

private theorem lift_getPlane {I J : Type} {A : Set (Pt (n + 2) I)}
    {f : Pt (n + 2) I → Pt (n + 2) J}
    (keep : ∀ p ∈ A, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ)
    (a : Fin n → K) (p : Pt 2 I) (hp : (contractionPlanePoint a p.1, p.2) ∈ A) :
    contractionPlanePoint a (planeHeadMap a f p).1 = (f (contractionPlanePoint a p.1, p.2)).1 := by
  funext j
  refine Fin.cases rfl (Fin.cases rfl fun i => ?_) j
  exact (congrFun (keep _ hp) i.succ).symm

private theorem generated_centerAssignment (T : SortedSubstructure M₀) {j : ℕ} (x : Fin j → K) :
    (M₀).termGenerated (centerAssignment O hO.out P T x) = baseAt T x := by
  rw [show centerAssignment O hO.out P T x = namedTuple T (fieldTupleAssignment x) by
    funext t
    cases t <;> rfl]

private theorem planeHead_graph {D : Set (Pt (n + 2) (Fin r))}
    {f : Pt (n + 2) (Fin r) → Pt (n + 2) (Fin s)}
    (hg : MixedPred S (GraphOn D f))
    (keep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ) (a : Fin n → K) :
    MixedPred (baseAt S a)
      (GraphOn {p : Pt 2 (Fin r) | (contractionPlanePoint a p.1, p.2) ∈ D} (planeHeadMap a f)) := by
  let ι : Fin (n + 2) → Fin 2 ⊕ Fin n :=
    Fin.cases (.inl 0) (Fin.cases (.inl 1) Sum.inr)
  let ρ : Fin (n + 2) ⊕ Fin (n + 2) → (Fin 2 ⊕ Fin 2) ⊕ Fin n :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∘ ι)
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr ∘ ι)
  have h : MixedPred (baseAt S a) (fun v t => GraphOn D f (Sum.elim v a ∘ ρ) t) :=
    generated_centerAssignment S a ▸ mixedPred_fixTail (hg.comap ρ id) a
  refine h.congr fun v t => ?_
  have hL : (Sum.elim v a ∘ ρ) ∘ Sum.inl = contractionPlanePoint a (v ∘ Sum.inl) :=
    funext fun i => Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  have hR : (Sum.elim v a ∘ ρ) ∘ Sum.inr = contractionPlanePoint a (v ∘ Sum.inr) :=
    funext fun i => Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  unfold GraphOn
  rw [hL, hR]
  refine and_congr_right fun hp => ?_
  constructor
  · intro he
    exact Prod.ext ((congrArg (getPlane ∘ Prod.fst) he).trans (getPlane_contractionPlanePoint a _))
      (congrArg (fun p : Pt (n + 2) (Fin s) => p.2) he)
  · intro he
    exact Prod.ext ((lift_getPlane keep a _ hp).symm.trans (congrArg (contractionPlanePoint a ∘ Prod.fst) he))
      (congrArg (fun p : Pt 2 (Fin s) => p.2) he)

private theorem planeHead_image {I J : Type} {D : Set (Pt (n + 2) I)}
    {f : Pt (n + 2) I → Pt (n + 2) J}
    (keep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ) (a : Fin n → K) :
    planeHeadMap a f '' {p : Pt 2 I | (contractionPlanePoint a p.1, p.2) ∈ D} =
      {p : Pt 2 J | (contractionPlanePoint a p.1, p.2) ∈ f '' D} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(contractionPlanePoint a x.1, x.2), hx, Prod.ext (lift_getPlane keep a x hx).symm rfl⟩
  · rintro ⟨x, hx, he⟩
    have hx' : contractionPlanePoint a (getPlane x.1) = x.1 := by
      funext i
      refine Fin.cases rfl (Fin.cases rfl fun j => ?_) i
      calc
        a j = (f x).1 j.succ.succ := (congrFun (congrArg Prod.fst he) j.succ.succ).symm
        _ = x.1 j.succ.succ := congrFun (keep x hx) j.succ
    refine ⟨(getPlane x.1, x.2), ?_, ?_⟩
    · change (contractionPlanePoint a (getPlane x.1), x.2) ∈ D
      rwa [hx', Prod.eta]
    · change (getPlane (f (contractionPlanePoint a (getPlane x.1), x.2)).1,
        (f (contractionPlanePoint a (getPlane x.1), x.2)).2) = p
      rw [hx', Prod.eta, he, getPlane_contractionPlanePoint, Prod.eta]

private theorem planeHead_covariant {D : Set (Pt (n + 2) (Fin r))}
    {f : Pt (n + 2) (Fin r) → Pt (n + 2) (Fin s)}
    (hf : IsProperCovariant (L := L) O P D f)
    (keep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ)
    (a : Fin n → K)
    (hg : MixedPred (baseAt S a)
      (GraphOn {p : Pt 2 (Fin r) | (contractionPlanePoint a p.1, p.2) ∈ D} (planeHeadMap a f))) :
    IsProperCovariant (L := L) O P {p : Pt 2 (Fin r) | (contractionPlanePoint a p.1, p.2) ∈ D}
      (planeHeadMap a f) := by
  let B := {p : Pt 2 (Fin r) | (contractionPlanePoint a p.1, p.2) ∈ D}
  let g := planeHeadMap a f
  have eRan : g '' B = {p : Pt 2 (Fin s) | (contractionPlanePoint a p.1, p.2) ∈ f '' D} :=
    planeHead_image keep a
  have hRan (u : Fin r → RV0 O) (v : Fin s → RV0 O) (y : Fin 2 → K) :
      y ∈ fiberRan B g u v ↔ contractionPlanePoint a y ∈ fiberRan D f u v := by
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨contractionPlanePoint a x, hx,
        (lift_getPlane keep a (x, u) hx.1).symm.trans (congrArg (contractionPlanePoint a) he)⟩
    · rintro ⟨x, hx, he⟩
      have hx' : contractionPlanePoint a (getPlane x) = x := by
        funext i
        refine Fin.cases rfl (Fin.cases rfl fun j => ?_) i
        calc
          a j = (f (x, u)).1 j.succ.succ := (congrFun he j.succ.succ).symm
          _ = x j.succ.succ := congrFun (keep (x, u) hx.1) j.succ
      refine ⟨getPlane x, ?_, ?_⟩
      · change contractionPlanePoint a (getPlane x) ∈ fiberDom D f u v
        rwa [hx']
      · change getPlane (f (contractionPlanePoint a (getPlane x), u)).1 = y
        rw [hx', show (f (x, u)).1 = contractionPlanePoint a y from he, getPlane_contractionPlanePoint]
  have hidx : fiberIndex B g ⊆ fiberIndex D f := fun _ ⟨x, hx⟩ => ⟨contractionPlanePoint a x, hx⟩
  have hdefidx : isRVSet M₀ ⊤ₛ (fiberIndex B g) := by
    have h := (hg.comap (Sum.inr : Fin 2 ⊕ Fin 2 → Empty ⊕ (Fin 2 ⊕ Fin 2))
      (Sum.elim (Fin.castAdd s) (Fin.natAdd r))).exists_vf
    refine isRVSet_of_mixedPred ((MixedPred.toTop h).congr fun _ t => ?_)
    change (∃ x : Fin 2 ⊕ Fin 2 → K, (x ∘ Sum.inl, leftPart t) ∈ B ∧
      g (x ∘ Sum.inl, leftPart t) = (x ∘ Sum.inr, rightPart t)) ↔ t ∈ fiberIndex B g
    exact ⟨fun ⟨x, hx, hfx⟩ => ⟨x ∘ Sum.inl, hx, congrArg Prod.snd hfx⟩,
      fun ⟨x, hx, hfx⟩ => ⟨Sum.elim x (g (x, leftPart t)).1, hx, Prod.ext rfl hfx⟩⟩
  have bounded {J : Type} {A : Set (Pt (n + 2) J)} (h : IsBoundedVF O (Prod.fst '' A)) :
      IsBoundedVF O (Prod.fst '' {p : Pt 2 J | (contractionPlanePoint a p.1, p.2) ∈ A}) := by
    obtain ⟨δ, hδ, hA⟩ := (isBoundedVF_iff _).mp h
    refine (isBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    fin_cases i
    · exact hA _ ⟨(contractionPlanePoint a p.1, p.2), hp, rfl⟩ 0
    · exact hA _ ⟨(contractionPlanePoint a p.1, p.2), hp, rfl⟩ 1
  have db {J : Type} {A : Set (Pt (n + 2) J)} (h : IsDoublyBoundedRV O (Prod.snd '' A)) :
      IsDoublyBoundedRV O (Prod.snd '' {p : Pt 2 J | (contractionPlanePoint a p.1, p.2) ∈ A}) := by
    refine isDoublyBoundedRV_mono h ?_
    rintro t ⟨p, hp, rfl⟩
    exact ⟨(contractionPlanePoint a p.1, p.2), hp, rfl⟩
  obtain ⟨α, β, hα, hβ, hrad⟩ := hf.radii
  refine ⟨bounded hf.bounded_dom, eRan ▸ bounded hf.bounded_ran, db hf.doublyBounded_dom,
    eRan ▸ db hf.doublyBounded_ran, α, β, valueGraphDefinable_restrict hα hdefidx hidx,
    valueGraphDefinable_restrict hβ hdefidx hidx, fun u hu => ?_⟩
  obtain ⟨ha, hb, hc, hd, hr⟩ := hrad u (hidx hu)
  refine ⟨ha, hb, ?_, ?_, ?_⟩
  · intro x hx y hy hxy i
    fin_cases i
    · exact hc _ hx _ hy (putPlane_sameClass a _ x y hxy) 0
    · exact hc _ hx _ hy (putPlane_sameClass a _ x y hxy) 1
  · exact isInvariant_iff.mpr fun x y hxy =>
      (isInvariant_iff.mp hd) _ _ (putPlane_sameClass a _ x y hxy)
  · exact isInvariant_iff.mpr fun x y hxy => (hRan _ _ _).trans
      (((isInvariant_iff.mp hr) _ _ (putPlane_sameClass a _ x y hxy)).trans (hRan _ _ _).symm)

/-- A head over a plane has the target obtained by slicing its original contracted family. -/
theorem ContractionHead.proper_firstTwoSlice
    {A : Fam S (n + 2) k} {U : Fam S (n + 1) (k + 1)} {f}
    (H : ContractionHead .proper A U f) (a : Fin n → K) :
    ∃ g, ContractionHead .proper (A.firstTwoSlice (fieldTupleAssignment a))
      (U.fieldTailSlice (fieldTupleAssignment a)) g ∧
      ∀ p ∈ (A.firstTwoSlice (fieldTupleAssignment a)).carrier,
        (g p).2 = (f (contractionPlanePoint a p.1, p.2)).2 := by
  cases H with
  | proper H =>
    let D := numberedFamily A H.src
    let F := numberedMap H.src H.dst f
    have keep (p : Pt (n + 2) (Fin H.srcArity)) (hp : p ∈ D) :
        (F p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := (H.keep (p.1, p.2 ∘ H.src.symm) hp).1
    have hproper : IsProperInvariant O (A.firstTwoSlice (fieldTupleAssignment a)).carrier :=
      properInvariant_of_fieldSlice H.sourceProper (contractionPlanePoint a) (Fin.castLE (by omega))
        (fun x i => by fin_cases i <;> rfl) (putPlane_sameClass a)
    have htarget : IsProperInvariant O (U.fieldTailSlice (fieldTupleAssignment a)).carrier :=
      properInvariant_of_fieldSlice H.targetProper (fun x : Fin 1 → K => Fin.cons (x 0) a)
        (fun _ => 0) (fun x i => congrArg x (Fin.eq_zero i).symm) (putLine_sameClass a)
    have hgraph := planeHead_graph H.graph keep a
    have hput : Continuous (contractionPlanePoint a) := by
      refine continuous_pi fun i => ?_
      exact Fin.cases (continuous_apply 0) (Fin.cases (continuous_apply 1) fun _ => continuous_const) i
    have hget : Continuous (getPlane (K := K) (n := n)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1
    refine ⟨planeHeadMap a f, .proper
      { srcArity := H.srcArity
        dstArity := H.dstArity
        src := H.src
        dst := H.dst
        old := H.old
        keep := fun p hp => ⟨funext fun j => by
          rw [Fin.eq_zero j]
          exact congrFun (H.keep (contractionPlanePoint a p.1, p.2) hp).1 0,
          (H.keep (contractionPlanePoint a p.1, p.2) hp).2⟩
        selected := H.selected
        image := ?_
        sourceProper := hproper
        targetProper := htarget
        graph := hgraph
        continuous := fun s t => hget.comp_continuousOn ((H.continuous s t).comp hput.continuousOn
          (fun _ h => h))
        covariant := planeHead_covariant H.covariant keep a hgraph
        special := ?_ }, fun _ _ => rfl⟩
    · change planeHeadMap a f '' {p : Pt 2 A.tags | (contractionPlanePoint a p.1, p.2) ∈ A.carrier} = _
      rw [planeHead_image (fun p hp => (H.keep p hp).1), H.image]
      rfl
    · intro b
      rw [generated_centerAssignment, baseAt_cons, ← generated_centerAssignment]
      exact H.special (Fin.cons (b 0) a)

/-- The first two proper heads restrict to a run ending in the original terminal fiber. -/
theorem ContractionHead.twoFieldSlice_proper {A : Fam S (n + 2) k} {U : Fam S (n + 1) (k + 1)}
    {V : Fam S n (k + 2)} {f g} (H : ContractionHead .proper A U f)
    (J : ContractionHead .proper U V g) (a : Fin n → K) :
    let X := A.firstTwoSlice (fieldTupleAssignment a)
    let Y := U.fieldTailSlice (fieldTupleAssignment a)
    let Z := V.atFieldTuple (fieldTupleAssignment a)
    ∃ (f' : Pt 2 X.tags → Pt 2 Y.tags) (g' : Pt 1 Y.tags → Pt 1 Z.tags),
      ContractionHead .proper X Y f' ∧ ContractionHead .proper Y Z g' ∧
      (∀ p ∈ X.carrier, (f' p).2 = (f (contractionPlanePoint a p.1, p.2)).2) ∧
      ∀ p ∈ Y.carrier, (g' p).2 = (g (Fin.cons (p.1 0) a, p.2)).2 := by
  obtain ⟨f', H', hf⟩ := H.proper_firstTwoSlice a
  obtain ⟨g', J', hg⟩ := J.hasHeadTailSlice_proper a
  exact ⟨f', g', H', J', hf, hg⟩

end

/-! ## Permuting selected RV labels -/

section

local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

variable {n k d : ℕ}

/-- Permute the existing labels and leave the newly appended label fixed. -/
@[expose] def extendHeadPermutation (e : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases (Fin.last k) (Fin.castSucc ∘ e)
  invFun := Fin.lastCases (Fin.last k) (Fin.castSucc ∘ e.symm)
  left_inv i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  right_inv i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp

@[simp] theorem extendHeadPermutation_last (e : Equiv.Perm (Fin k)) :
    extendHeadPermutation e (Fin.last k) = Fin.last k := by
  change Fin.lastCases (motive := fun _ => Fin (k + 1)) (Fin.last k) (Fin.castSucc ∘ e) (Fin.last k) = _
  exact Fin.lastCases_last

@[simp] theorem extendHeadPermutation_castSucc (e : Equiv.Perm (Fin k)) (i : Fin k) :
    extendHeadPermutation e (Fin.castSucc i) = Fin.castSucc (e i) := by
  change Fin.lastCases (motive := fun _ => Fin (k + 1)) (Fin.last k) (Fin.castSucc ∘ e) i.castSucc = _
  exact Fin.lastCases_castSucc i

@[expose] def retainedReselect (A : Fam n k) (e : Equiv.Perm (Fin k)) : Fam n k where
  tags := A.tags
  finiteTags := A.finiteTags
  carrier := A.carrier
  definable := A.definable
  select := A.select ∘ e
  finiteFibers a v := (A.finiteFibers a (v ∘ e.symm)).subset fun t ht =>
    ⟨ht.1, funext fun i => by
      have hi := congrFun ht.2 (e.symm i)
      simpa [Function.comp_def] using hi⟩

@[expose] def taggedHeadReselect {A : Fam (n + 1) k} (H : TaggedHeadContractionData A)
    (e : Equiv.Perm (Fin k)) : TaggedHeadContractionData (retainedReselect A e) where
  length := H.length
  preparation := H.preparation
  mapGraph := H.mapGraph
  constant := H.constant
  finiteOffsets := H.finiteOffsets
  finalLead := H.finalLead

theorem taggedHeadReselect_target {A : Fam (n + 1) k} (H : TaggedHeadContractionData A)
    (e : Equiv.Perm (Fin k)) :
    (taggedHeadReselect H e).target = retainedReselect H.target (extendHeadPermutation e) := by
  have h : (taggedHeadReselect H e).target.select =
      (retainedReselect H.target (extendHeadPermutation e)).select := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [retainedReselect, Function.comp_apply, extendHeadPermutation_last,
        TaggedHeadContractionData.target_select_last]
      exact (taggedHeadReselect H e).target_select_last
    | cast i =>
      simp only [retainedReselect, Function.comp_apply, extendHeadPermutation_castSucc,
        TaggedHeadContractionData.target_select_castSucc, taggedHeadReselect]
      rfl
  unfold TaggedHeadContractionData.target retainedReselect at h ⊢
  congr

private theorem head_congr_target {kind : SpecialKind} {A : Fam (n + 1) k} {B B' : Fam n (k + 1)}
    (h : B = B') {f} (H : ContractionHead kind A B f) :
    ContractionHead kind A B' (cast (congrArg (fun X => Pt (n + 1) A.tags → Pt (n + 1) X.tags) h) f) := by
  subst B'
  exact H

theorem ContractionHead.reselect {kind : SpecialKind} {A : Fam (n + 1) k} {B : Fam n (k + 1)} {f}
    (H : ContractionHead kind A B f) (e : Equiv.Perm (Fin k)) :
    ContractionHead kind (retainedReselect A e) (retainedReselect B (extendHeadPermutation e)) f := by
  cases H with
  | pseudo H =>
    exact head_congr_target (taggedHeadReselect_target H e) (.pseudo (taggedHeadReselect H e))
  | proper H =>
    exact .proper
      { srcArity := H.srcArity
        dstArity := H.dstArity
        src := H.src
        dst := H.dst
        old := H.old
        keep := H.keep
        selected := fun i => by
          change B.select (extendHeadPermutation e (Fin.castSucc i)) = H.old (A.select (e i))
          rw [extendHeadPermutation_castSucc, H.selected]
        image := by
          change f '' A.carrier = {q : Pt (n + 1) B.tags | (q.1 ∘ Fin.succ, q.2) ∈ B.carrier ∧
            rv O (q.1 0) = q.2 (B.select (extendHeadPermutation e (Fin.last k)))}
          rw [extendHeadPermutation_last]
          exact H.image
        sourceProper := H.sourceProper
        targetProper := H.targetProper
        graph := H.graph
        continuous := H.continuous
        covariant := H.covariant
        special := H.special }

/-- Extend a permutation of a head start across all succeeding heads. -/
@[expose] def extendRunPermutation : (n : ℕ) → {k : ℕ} → Equiv.Perm (Fin k) → Equiv.Perm (Fin (k + n))
  | 0, _, e => e
  | n + 1, k, e => (finCongr (by omega : k + (n + 1) = (k + 1) + n)).trans <|
      (extendRunPermutation n (extendHeadPermutation e)).trans (finCongr (by omega))

theorem extendRunPermutation_castAdd (n : ℕ) (e : Equiv.Perm (Fin k)) (i : Fin k) :
    extendRunPermutation n e (Fin.castAdd n i) = Fin.castAdd n (e i) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h : k + (n + 1) = (k + 1) + n := by omega
    change Fin.cast h.symm (extendRunPermutation n (extendHeadPermutation e)
      (Fin.cast h (Fin.castAdd (n + 1) i))) = _
    have he : Fin.cast h (Fin.castAdd (n + 1) i) =
        Fin.castAdd n (Fin.castSucc i) := Fin.ext rfl
    rw [he, ih, extendHeadPermutation_castSucc]
    rfl

theorem extendRunPermutation_natAdd (n : ℕ) (e : Equiv.Perm (Fin k)) (i : Fin n) :
    extendRunPermutation n e (Fin.natAdd k i) = Fin.natAdd k i := by
  induction n generalizing k with
  | zero => exact i.elim0
  | succ n ih =>
    have h : k + (n + 1) = (k + 1) + n := by omega
    change Fin.cast h.symm (extendRunPermutation n (extendHeadPermutation e)
      (Fin.cast h (Fin.natAdd k i))) = _
    induction i using Fin.cases with
    | zero =>
      have he : Fin.cast h (Fin.natAdd k 0) =
          Fin.castAdd n (Fin.last k) := Fin.ext (Nat.add_zero _)
      rw [he, extendRunPermutation_castAdd, extendHeadPermutation_last]
      exact Fin.ext (Nat.add_zero _).symm
    | succ i =>
      have he : Fin.cast h (Fin.natAdd k i.succ) =
          Fin.natAdd (k + 1) i := Fin.ext (by simp; omega)
      rw [he, ih]
      exact Fin.ext (by simp; omega)

/-- Carry a permutation of the retained labels through a contraction run. -/
theorem ContractionRun.reselect {kind : SpecialKind} {A : Fam n k} {B : Fam 0 d} {f}
    (H : ContractionRun kind A B f) (e : Equiv.Perm (Fin k)) :
    ContractionRun kind (retainedReselect A e)
      (retainedReselect B ((finCongr H.selected_count.symm).trans
        ((extendRunPermutation n e).trans (finCongr H.selected_count)))) f := by
  induction H with
  | done A => exact .done _
  | @next n k d A B C f g H J ih =>
    have h : (finCongr (ContractionRun.selected_count (.next H J)).symm).trans
        ((extendRunPermutation (n + 1) e).trans (finCongr (ContractionRun.selected_count (.next H J)))) =
        (finCongr J.selected_count.symm).trans
        ((extendRunPermutation n (extendHeadPermutation e)).trans (finCongr J.selected_count)) := by
      ext i
      rfl
    rw [h]
    exact .next (B := retainedReselect B (extendHeadPermutation e))
      (H.reselect e) (ih (extendHeadPermutation e))

end

/-! ## Restriction to nonzero selected labels -/

section

local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

variable {n k d : ℕ}

theorem ContractionRun.restrict_pseudo {A : Fam n k} {B : Fam 0 d} {f}
    (H : ContractionRun .pseudo A B f) :
    ∃ (old : A.tags → B.tags), (∀ p ∈ A.carrier, (f p).2 ∘ old = p.2) ∧
      ∀ (D : Set (A.tags → RV0 O)) (hD : isRVSet M₀ S D),
      ContractionRun .pseudo (A.restrictTags D hD)
        (B.restrictTags {t | t ∘ old ∈ D} (isRVSet_precomp old hD)) f := by
  induction H with
  | done A => exact ⟨id, fun _ _ => rfl, fun D hD => .done _⟩
  | @next n k d A U B f g head tail ih =>
    cases head with
    | pseudo H =>
      obtain ⟨old, hOld, hRestrict⟩ := ih
      refine ⟨old ∘ Sum.inr, ?_, fun D hD => ?_⟩
      · intro p hp
        have h := hOld (contractHead H.liftPoint p)
          (by rw [← (ContractionHead.pseudo H).image_contractHead.2]; exact mem_image_of_mem _ hp)
        change ((g (contractHead H.liftPoint p)).2 ∘ old) ∘ Sum.inr = p.2
        rw [h]
        exact H.liftPoint_tags p
      · let D' : Set (H.target.tags → RV0 O) := {t | t ∘ Sum.inr ∈ D}
        let hD' : isRVSet M₀ S D' := isRVSet_precomp Sum.inr hD
        have move (X : Fam n (k + 1)) (e : H.target.restrictTags D' hD' = X) :
            ContractionRun .pseudo X (B.restrictTags {t | t ∘ old ∈ D'} (isRVSet_precomp old hD'))
              (fun p => g ((cast (congrArg (fun Y : Fam n (k + 1) => Pt n Y.tags) e.symm) p :
                Pt n (H.target.restrictTags D' hD').tags))) := by
          subst X
          exact hRestrict D' hD'
        have htail := move _ (H.restrictTags_target D hD).symm
        exact .next (B := (H.restrictTags D hD).target) (.pseudo (H.restrictTags D hD)) htail

/-- All preselected labels that can occur in a top component are nonzero. -/
@[expose] def nonzeroSelected (A : Fam n k) : Set (A.tags → RV0 O) :=
  {t | ∀ i, t (A.select i) ≠ 0}

theorem nonzeroSelected_definable (A : Fam n k) : isRVSet M₀ S (nonzeroSelected A) := by
  have h := isRVSet_iInter (S := S) fun i : Fin k =>
    isRVSet_compl (isRVSet_eq_param (S := S) (A.select i) 0 zero_mem_base)
  simpa only [nonzeroSelected, Set.compl_ofPred, Set.iInter_ofPred] using h

@[expose] def retainNonzeroSelected (A : Fam n k) : Fam n k :=
  A.restrictTags (nonzeroSelected A) (nonzeroSelected_definable A)

theorem retainedFiberComponent_retainNonzeroSelected_iso {r : ℕ} (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) (A : Fam n k) (tags : Fin r ≃ A.tags) (j : A.tags)
    (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    (retainedFiberComponent A a tags j nz k).Isomorphic
      (retainedFiberComponent (retainNonzeroSelected A) a tags j (fun p hp => nz p hp.1) k) := by
  let U := retainedFiberLe A a tags
  let V := retainedFiberLe (retainNonzeroSelected A) a tags
  have hmem (t : Fin r → RV0 O) : t ∈ U.degreeSet k ↔ t ∈ V.degreeSet k := by
    refine (mem_top_degree_iff U (t := t)).trans (Iff.trans ?_ (mem_top_degree_iff V (t := t)).symm)
    change (∃ _ : (a, t ∘ tags.symm) ∈ A.carrier, ∀ i, t (tags.symm (A.select i)) ≠ 0) ↔
      ∃ _ : (a, t ∘ tags.symm) ∈ A.carrier ∧ ∀ i, t (tags.symm (A.select i)) ≠ 0,
        ∀ i, t (tags.symm (A.select i)) ≠ 0
    exact ⟨fun ⟨h, hn⟩ => ⟨⟨h, hn⟩, hn⟩, fun ⟨⟨h, _⟩, hn⟩ => ⟨h, hn⟩⟩
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) hmem 1
    (fun x => ?_) (fun x => ?_)
  · funext i
    let y : (V.component k).carrier := ⟨x.val, (hmem _).1 x.property⟩
    exact (congrFun (top_label_eq V y) i).trans (congrFun (top_label_eq U x) i).symm
  · rw [residueRV_sign_one]
    exact (mul_one (x.val (tags.symm j))).symm

end

/-! ## Field permutations and pseudo plane slices -/

section

local notation "Fam" => RetainedFieldFamily M₀
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

variable {n k m : ℕ}

namespace ContractionPair

private theorem permuteField_formGraph (A : ContractionPair S n m k) (σ : Equiv.Perm (Fin n)) :
    formGraph (fun p : Pt n (Fin m) => A.form (p.1 ∘ σ.symm, p.2)) ''
      ((A.head.family A.definable).permuteVF σ).carrier = (A.graphFamily.permuteVF σ).carrier := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1 ∘ σ.symm, q.2), hq, rfl⟩
  · rintro ⟨q, hq, he⟩
    have hq₁ : q.1 = p.1 ∘ σ.symm := congrArg Prod.fst he
    have hq₂ : Fin.snoc q.2 (A.form q) = p.2 := congrArg Prod.snd he
    refine ⟨(p.1, q.2), ?_, Prod.ext rfl ?_⟩
    · change (p.1 ∘ σ.symm, q.2) ∈ A.carrier
      rwa [← hq₁, Prod.eta]
    · change Fin.snoc q.2 (A.form (p.1 ∘ σ.symm, q.2)) = p.2
      simpa only [← hq₁, Prod.eta] using hq₂

/-- Give the field coordinates the numbering used by a contraction order. -/
@[expose] def permuteField (A : ContractionPair S n m k) (σ : Equiv.Perm (Fin n)) :
    ContractionPair S n m k where
  carrier := ((A.head.family A.definable).permuteVF σ).carrier
  definable := ((A.head.family A.definable).permuteVF σ).definable
  head :=
    { le := A.head.le
      nonzero := fun p hp i => A.head.nonzero (p.1 ∘ σ.symm, p.2) hp i
      finite := fun b v => A.head.finite (b ∘ σ.symm) v }
  form p := A.form (p.1 ∘ σ.symm, p.2)
  nonzero p hp := A.nonzero (p.1 ∘ σ.symm, p.2) hp
  graph := by
    rw [A.permuteField_formGraph σ]
    exact (A.graphFamily.permuteVF σ).definable

theorem permuteField_graphFamily (A : ContractionPair S n m k) (σ : Equiv.Perm (Fin n)) :
    (A.permuteField σ).graphFamily = A.graphFamily.permuteVF σ := by
  have h := A.permuteField_formGraph σ
  unfold graphFamily RetainedFieldFamily.permuteVF
  congr

private theorem firstTwoSlice_formGraph (A : ContractionPair S (n + 2) m k) (a : Fin n → K) :
    formGraph (fun p : Pt 2 (Fin m) => A.form (Fin.cons (p.1 0) (Fin.cons (p.1 1) a), p.2)) ''
      (A.head.family A.definable).firstTwoCarrier (fieldTupleAssignment a) =
        A.graphFamily.firstTwoCarrier (fieldTupleAssignment a) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(Fin.cons (q.1 0) (Fin.cons (q.1 1) a), q.2), hq, rfl⟩
  · rintro ⟨q, hq, he⟩
    have hq₁ : q.1 = Fin.cons (p.1 0) (Fin.cons (p.1 1) a) := congrArg Prod.fst he
    have hq₂ : Fin.snoc q.2 (A.form q) = p.2 := congrArg Prod.snd he
    refine ⟨(p.1, q.2), ?_, Prod.ext rfl ?_⟩
    · change (Fin.cons (p.1 0) (Fin.cons (p.1 1) a), q.2) ∈ A.carrier
      rwa [← hq₁, Prod.eta]
    · change Fin.snoc q.2 (A.form (Fin.cons (p.1 0) (Fin.cons (p.1 1) a), q.2)) = p.2
      simpa only [← hq₁, Prod.eta] using hq₂

/-- Fix the complementary field coordinates of a pair. -/
@[expose] def firstTwoSlice (A : ContractionPair S (n + 2) m k) (a : Fin n → K) :
    ContractionPair (baseAt S a) 2 m k where
  carrier := (A.head.family A.definable).firstTwoCarrier (fieldTupleAssignment a)
  definable := ((A.head.family A.definable).firstTwoSlice (fieldTupleAssignment a)).definable
  head :=
    { le := A.head.le
      nonzero := fun p hp i => A.head.nonzero (Fin.cons (p.1 0) (Fin.cons (p.1 1) a), p.2) hp i
      finite := fun b v => A.head.finite (Fin.cons (b 0) (Fin.cons (b 1) a)) v }
  form p := A.form (Fin.cons (p.1 0) (Fin.cons (p.1 1) a), p.2)
  nonzero p hp := A.nonzero (Fin.cons (p.1 0) (Fin.cons (p.1 1) a), p.2) hp
  graph := by
    rw [A.firstTwoSlice_formGraph a]
    exact (A.graphFamily.firstTwoSlice (fieldTupleAssignment a)).definable

theorem firstTwoSlice_graphFamily (A : ContractionPair S (n + 2) m k) (a : Fin n → K) :
    (A.firstTwoSlice a).graphFamily = A.graphFamily.firstTwoSlice (fieldTupleAssignment a) := by
  have h := A.firstTwoSlice_formGraph a
  unfold graphFamily RetainedFieldFamily.firstTwoSlice
  congr

end ContractionPair

/-- The first pseudo head restricts to the plane obtained by naming its field tail. -/
@[expose] def taggedHeadFirstTwoSlice {A : Fam S (n + 2) k} (H : TaggedHeadContractionData A)
    (a : Fin n → K) : TaggedHeadContractionData (A.firstTwoSlice (fieldTupleAssignment a)) where
  length := H.length
  preparation b := H.preparation (Fin.cons (b 0) a)
  mapGraph := by
    let U := TaggedHistoryGraphVariables 1 H.length A.tags
    let W := SumVariables (MixedVariables n Empty) U
    let take : (s : TCsort) → TaggedHistoryGraphVariables (n + 1) H.length A.tags s → W s
      | .vf => Sum.elim (Sum.inr ∘ Sum.inl) (Fin.cases (.inr (.inr 0)) Sum.inl)
      | .rv => Sum.inr
    change SortedDefinableOver M₀ (baseAt S a).carrier
      {b : SortedAssignment (CanonicalSort O) U |
        (H.preparation (Fin.cons (b .vf (.inr 0)) a) (b .rv ∘ Sum.inr)).map (b .vf (.inl 0)) =
          (b .vf (.inl 1), decodeHistory O H.length (b .rv ∘ Sum.inl))}
    convert definable_scheme_at_fiber (fieldTupleAssignment a) _ (H.mapGraph.pullback_relabel take) using 1
    apply Set.ext
    intro b
    let tail : Fin (n + 1) → K := fun i =>
      appendAssignments (X := CanonicalSort O) (fieldTupleAssignment a) b .vf (take .vf (.inr i))
    have ht : tail = Fin.cons (b .vf (.inr 0)) a := funext fun i => Fin.cases rfl (fun _ => rfl) i
    change (H.preparation (Fin.cons (b .vf (.inr 0)) a) (b .rv ∘ Sum.inr)).map (b .vf (.inl 0)) = _ ↔
      (H.preparation tail (b .rv ∘ Sum.inr)).map (b .vf (.inl 0)) = _
    rw [ht]
    rfl
  constant b t x y e := by
    have h := H.constant (Fin.cons (b 0) a) t x y e
    exact h
  finiteOffsets b := H.finiteOffsets (Fin.cons (b 0) a)
  finalLead b := H.finalLead (Fin.cons (b 0) a)

theorem ContractionHead.twoFieldSlice_pseudo {A : Fam S (n + 2) k} {U : Fam S (n + 1) (k + 1)}
    {V : Fam S n (k + 2)} {f g} (H : ContractionHead .pseudo A U f)
    (J : ContractionHead .pseudo U V g) (a : Fin n → K) :
    let X := A.firstTwoSlice (fieldTupleAssignment a)
    let Y := U.fieldTailSlice (fieldTupleAssignment a)
    let Z := V.atFieldTuple (fieldTupleAssignment a)
    ∃ (f' : Pt 2 X.tags → Pt 2 Y.tags) (g' : Pt 1 Y.tags → Pt 1 Z.tags),
      ContractionHead .pseudo X Y f' ∧ ContractionHead .pseudo Y Z g' ∧
      (∀ p, (f' p).2 = (f (Fin.cons (p.1 0) (Fin.cons (p.1 1) a), p.2)).2) ∧
      ∀ p, (g' p).2 = (g (Fin.cons (p.1 0) a, p.2)).2 := by
  cases H with
  | pseudo H =>
    cases J with
    | pseudo J =>
      let X := taggedHeadFirstTwoSlice H a
      let Y := taggedHeadSliceFieldTail J a
      exact ⟨X.liftPoint, Y.liftPoint, .pseudo X, .pseudo Y, fun _ => rfl, fun _ => rfl⟩

theorem ContractionHead.keepTail {kind : SpecialKind} {A : Fam S (n + 1) k}
    {B : Fam S n (k + 1)} {f} (H : ContractionHead kind A B f) (p : Pt (n + 1) A.tags)
    (hp : p ∈ A.carrier) : (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := by
  cases H with
  | pseudo H => exact Fin.cons_comp_succ _ _
  | proper H => exact (H.keep p hp).1

theorem ContractionHead.oldFormTag {kind : SpecialKind} {A : Fam S (n + 1) k}
    {B : Fam S n (k + 1)} {f} (H : ContractionHead kind A B f) (j : A.tags)
    (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    ∃ (j' : B.tags), (∀ p ∈ B.carrier, p.2 j' ≠ 0) ∧ ∀ p ∈ A.carrier, (f p).2 j' = p.2 j := by
  obtain ⟨old, keep, _⟩ := H.oldTags
  refine ⟨old j, ?_, fun p hp => congrFun (keep p hp) j⟩
  intro p hp
  rw [← H.image_contractHead.2] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  change (f q).2 (old j) ≠ 0
  rw [show (f q).2 (old j) = q.2 j from congrFun (keep q hq) j]
  exact nz q hq

theorem ContractionHead.changeSource {kind : SpecialKind} {A A' : Fam S (n + 1) k}
    {B : Fam S n (k + 1)} {f} (H : ContractionHead kind A B f) (h : A' = A) :
    ContractionHead kind A' B
      (f ∘ cast (congrArg (fun X : Fam S (n + 1) k => Pt (n + 1) X.tags) h)) := by
  subst A'
  exact H

theorem terminalRelabelPermutation_zero (σ : Equiv.Perm (Fin 2)) :
    terminalRelabelPermutation (k := 0) σ = σ := by
  suffices hh : terminalReadingOrder (k := 0) σ = σ.symm by
    simp only [terminalRelabelPermutation, hh, Equiv.symm_trans, Equiv.symm_symm]
    rfl
  apply Equiv.ext
  intro i
  change terminalReadingOrder (k := 0) σ (Fin.castAdd 0 i) = σ.symm i
  rw [terminalReadingOrder_apply, Fin.addCases_left]
  exact Fin.ext (Nat.zero_add _)

namespace ContractionPair

theorem cast_retained_mem {T : SortedSubstructure M₀} {X Y : Fam T 2 k}
    (e : X = Y) {p : Pt 2 X.tags} (hp : p ∈ X.carrier) :
    cast (congrArg (fun Q : Fam T 2 k => Pt 2 Q.tags) e) p ∈ Y.carrier := by
  subst Y
  exact hp

theorem twoFieldSlice_form {kind : SpecialKind} {X : Fam S (n + 2) k} {U : Fam S (n + 1) (k + 1)}
    {V : Fam S n (k + 2)} {f} {g : Pt (n + 1) U.tags → Pt (n + 1) V.tags}
    (H : ContractionHead kind X U f) (a : Fin n → K) {Z : Fam (baseAt S a) 2 k} (e : Z = X.firstTwoSlice (fieldTupleAssignment a))
    (slices : let X' := X.firstTwoSlice (fieldTupleAssignment a)
      let U' := U.fieldTailSlice (fieldTupleAssignment a)
      let V' := V.atFieldTuple (fieldTupleAssignment a)
      ∃ (f' : Pt 2 X'.tags → Pt 2 U'.tags) (g' : Pt 1 U'.tags → Pt 1 V'.tags),
        ContractionHead kind X' U' f' ∧ ContractionHead kind U' V' g' ∧
        (∀ p ∈ X'.carrier, (f' p).2 = (f (Fin.cons (p.1 0) (Fin.cons (p.1 1) a), p.2)).2) ∧
        ∀ p ∈ U'.carrier, (g' p).2 = (g (Fin.cons (p.1 0) a, p.2)).2)
    (j : X.tags) (jV : V.tags) (jZ : Z.tags)
    (keep : ∀ p ∈ X.carrier, (g (contractHead f p)).2 jV = p.2 j)
    (sourceForm : ∀ p : Pt 2 Z.tags, p ∈ Z.carrier →
      (cast (congrArg (fun Q : Fam (baseAt S a) 2 k => Pt 2 Q.tags) e) p).2 j = p.2 jZ) :
    let U' := U.fieldTailSlice (fieldTupleAssignment a)
    let V' := V.atFieldTuple (fieldTupleAssignment a)
    ∃ (F : Pt 2 Z.tags → Pt 2 U'.tags) (G : Pt 1 U'.tags → Pt 1 V'.tags),
      ContractionHead kind Z U' F ∧ ContractionHead kind U' V' G ∧
        ∀ p ∈ Z.carrier, (G (contractHead F p)).2 jV = p.2 jZ := by
  obtain ⟨f', g', hF, hG, hf, hg⟩ := slices
  refine ⟨_, g', hF.changeSource e, hG, fun p hp => ?_⟩
  let q := cast (congrArg (fun Q : Fam (baseAt S a) 2 k => Pt 2 Q.tags) e) p
  have hq : q ∈ (X.firstTwoSlice (fieldTupleAssignment a)).carrier := cast_retained_mem e hp
  let Q : Pt (n + 2) X.tags := (Fin.cons (q.1 0) (Fin.cons (q.1 1) a), q.2)
  have hhead : (f' q).1 1 = q.1 1 := congrFun (hF.keepTail q hq) 0
  have hmid := hF.image_contractHead.2.subset (mem_image_of_mem _ hq)
  have keepTail : (f Q).1 ∘ Fin.succ = (Fin.cons (q.1 1) a) :=
    (H.keepTail Q hq).trans (Fin.cons_comp_succ _ _)
  have hz : (Fin.cons ((f' q).1 1) a, (f' q).2) = contractHead f Q := by
    refine Prod.ext ?_ (hf q hq)
    change Fin.cons (α := fun _ => K) ((f' q).1 1) a = (f Q).1 ∘ Fin.succ
    rw [hhead]
    exact keepTail.symm
  calc
    (g' (contractHead f' q)).2 jV = (g (Fin.cons ((f' q).1 1) a, (f' q).2)).2 jV :=
      congrFun (hg _ hmid) jV
    _ = (g (contractHead f Q)).2 jV := congrArg (fun z => (g z).2 jV) hz
    _ = p.2 jZ := (keep Q hq).trans (sourceForm p hp)

end ContractionPair

end

/-! ## Properness under field permutations -/

section

namespace ContractionPair

/-- Changing the order of the field tuple preserves a proper invariant pair. -/
theorem permuteField_proper {n m k : ℕ} (A : ContractionPair S n m k)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form) (σ : Equiv.Perm (Fin n)) :
    IsProperInvariantPair (L := L) (P := P)
      (A.permuteField σ).carrier (A.permuteField σ).form := by
  refine properInvariantPair_of_fieldSlice (S := S) hA (fun p => p ∘ σ.symm) σ
    (fun x i => congrArg x (σ.symm_apply_apply i))
    (fun _ _ _ h i => h (σ.symm i)) ?_
  exact MixedPred.of_set (A.graphFamily.permuteVF σ).definable

end ContractionPair

end

/-! ## Numbering and recoding retained tags -/

section

local notation "Fam" => RetainedFieldFamily M₀ S

variable {n k m : ℕ}

namespace RetainedFieldFamily

/-- Numbering all tags can start with the already selected labels. -/
theorem exists_numbering_with_select (A : Fam n k) (hinj : Function.Injective A.select) :
    ∃ r, ∃ e : Fin (k + r) ≃ A.tags, ∀ i, e (Fin.castAdd r i) = A.select i := by
  classical
  let hTags : Finite A.tags := A.finiteTags
  obtain ⟨r, ⟨b⟩⟩ := Finite.exists_equiv_fin ↥((range A.select)ᶜ)
  let e := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective _ hinj) b.symm).trans (Equiv.Set.sumCompl (range A.select)))
  exact ⟨r, e, fun i => by simp [e]⟩

/-- Recode a family by retaining its old coordinates, possibly in a new order,
and repeating any of them. -/
@[expose] def recodeTags (A : Fam n k) {J : Type} [Finite J]
    (read : A.tags → J) (copy : J → A.tags) (_h : Function.LeftInverse copy read) : Fam n k where
  tags := J
  finiteTags := inferInstance
  select := read ∘ A.select
  carrier := {p | (p.1, p.2 ∘ read) ∈ A.carrier ∧ ∀ j, p.2 (read (copy j)) = p.2 j}
  definable := by
    let D (j : J) := {t : J → RV0 O | t (read (copy j)) = t j}
    have hD : isRVSet M₀ S (⋂ j, D j) :=
      isRVSet_iInter (fun j => isRVSet_eq (read (copy j)) j)
    have hA : MixedPred S (fun (a : Fin n → K) (t : A.tags → RV0 O) =>
        (a, t) ∈ A.carrier) := A.definable
    have he : MixedPred S (fun (_ : Fin n → K) (t : J → RV0 O) =>
        ∀ j, t (read (copy j)) = t j) :=
      (mixedPred_of_isRVSet hD id).congr fun _ t => by
        change t ∈ (⋂ j, D j) ↔ _
        simp only [Set.mem_iInter, D, Set.mem_ofPred_eq]
    exact (hA.comap id read).and he
  finiteFibers a v := by
    refine ((A.finiteFibers a v).image (fun t => t ∘ copy)).subset ?_
    rintro t ⟨⟨ht, hcopy⟩, hv⟩
    exact ⟨t ∘ read, ⟨ht, hv⟩, funext hcopy⟩

theorem mem_recodeTags (A : Fam n k) {J : Type} [Finite J]
    (read : A.tags → J) (copy : J → A.tags) (h : Function.LeftInverse copy read)
    (a : Fin n → K) (t : A.tags → RV0 O) :
    (a, t ∘ copy) ∈ (RetainedFieldFamily.recodeTags A read copy h).carrier ↔ (a, t) ∈ A.carrier := by
  have ht : (t ∘ copy) ∘ read = t := funext fun i => congrArg t (h i)
  change ((a, (t ∘ copy) ∘ read) ∈ A.carrier ∧ ∀ j, t (copy (read (copy j))) = t (copy j)) ↔ _
  rw [ht]
  exact ⟨And.left, fun hx => ⟨hx, fun j => congrArg t (h (copy j))⟩⟩

/-- Copied tag coordinates preserve the top measured fiber. -/
theorem retainedFiberComponent_recodeTags (A : Fam n k) {J : Type} [Finite J]
    (read : A.tags → J) (copy : J → A.tags) (h : Function.LeftInverse copy read)
    (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a))
    (e : Fin m ≃ A.tags) {s : ℕ} (e' : Fin s ≃ J)
    (j : A.tags) (j' : J) (hj : copy j' = j)
    (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0)
    (nz' : ∀ p ∈ (recodeTags A read copy h).carrier, p.2 j' ≠ 0) :
    (retainedFiberComponent A a e j nz k).Isomorphic
      (retainedFiberComponent (recodeTags A read copy h) a e' j' nz' k) := by
  let B := recodeTags A read copy h
  let Q := retainedFiberLe A a e
  let R := retainedFiberLe B a e'
  let U := retainedFiberComponent A a e j nz k
  let V := retainedFiberComponent B a e' j' nz' k
  let F : Fin s → Fin m := e.symm ∘ copy ∘ e'
  let G : Fin m → Fin s := e'.symm ∘ read ∘ e
  have left (t : Fin m → RV0 O) : (t ∘ F) ∘ G = t := by
    funext i
    simp [F, G, h (e i)]
  have readKey (t : Fin s → RV0 O) : (t ∘ G) ∘ e.symm = t ∘ e'.symm ∘ read := by
    funext i
    simp [G]
  have copyKey (t : Fin m → RV0 O) : (t ∘ F) ∘ e'.symm = t ∘ e.symm ∘ copy := by
    funext i
    simp [F]
  have labels (t : Fin s → RV0 O) (i : Fin k) :
      (t ∘ G) (e.symm (A.select i)) = t (e'.symm (B.select i)) := by
    change t (e'.symm (read (e (e.symm (A.select i))))) = _
    rw [e.apply_symm_apply]
    rfl
  have right (x : V.carrier) : (x.val ∘ G) ∘ F = x.val := by
    have hx : (a, x.val ∘ e'.symm) ∈ B.carrier := x.property.1
    funext i
    change ((x.val ∘ G) ∘ e.symm) (copy (e' i)) = x.val i
    exact (congrFun (readKey x.val) (copy (e' i))).trans
      ((hx.2 (e' i)).trans (congrArg x.val (e'.symm_apply_apply i)))
  have hf (x : U.carrier) : x.val ∘ F ∈ V.carrier := by
    obtain ⟨hx, hn⟩ := (mem_top_degree_iff Q).mp x.property
    apply (mem_top_degree_iff R).mpr
    refine ⟨?_, fun i => ?_⟩
    · change (a, (x.val ∘ F) ∘ e'.symm) ∈ B.carrier
      erw [copyKey x.val]
      exact (mem_recodeTags A read copy h a _).mpr hx
    · change ((x.val ∘ F) ∘ e'.symm) (read (A.select i)) ≠ 0
      erw [copyKey x.val]
      intro hz
      exact hn i ((congrArg (x.val ∘ e.symm) (h (A.select i))).symm.trans hz)
  have hg (x : V.carrier) : x.val ∘ G ∈ U.carrier := by
    obtain ⟨hx, hn⟩ := (mem_top_degree_iff R).mp x.property
    apply (mem_top_degree_iff Q).mpr
    refine ⟨?_, fun i => ?_⟩
    · change (a, (x.val ∘ G) ∘ e.symm) ∈ A.carrier
      erw [readKey x.val]
      exact hx.1
    · change (x.val ∘ G) (e.symm (A.select i)) ≠ 0
      erw [labels x.val i]
      exact hn i
  let f : U.carrier ≃ V.carrier :=
    ⟨fun x => ⟨x.val ∘ F, hf x⟩, fun y => ⟨y.val ∘ G, hg y⟩,
      fun x => Subtype.ext (left x.val), fun y => Subtype.ext (right y)⟩
  have hF : SortedDefinableOver M₀ (baseAt S a).carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (f x).val) := by
    have he := isRVSet_iInter fun i : Fin s =>
      isRVSet_eq (S := baseAt S a) (Sum.inr i : Fin m ⊕ Fin s) (Sum.inl (F i))
    let D : Set (Fin m ⊕ Fin s → RV0 O) :=
      {t | ∃ x : U.carrier, x.val = t ∘ Sum.inl ∧ x.val ∘ F = t ∘ Sum.inr}
    change isRVSet M₀ (baseAt S a) D
    have hD : D =
        {t | t ∘ Sum.inl ∈ U.carrier} ∩ ⋂ i : Fin s, {t | t (.inr i) = t (.inl (F i))} := by
      ext t
      have ht : (t ∈ ⋂ i : Fin s, {t' : Fin m ⊕ Fin s → RV0 O |
          t' (.inr i) = t' (.inl (F i))}) ↔ ∀ i, t (.inr i) = t (.inl (F i)) :=
        Set.mem_iInter
      change (∃ x : U.carrier, x.val = t ∘ Sum.inl ∧ x.val ∘ F = t ∘ Sum.inr) ↔
        (t ∘ Sum.inl ∈ U.carrier ∧ t ∈ ⋂ i : Fin s, {t' : Fin m ⊕ Fin s → RV0 O |
          t' (.inr i) = t' (.inl (F i))})
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨hx ▸ x.property, ht.mpr fun i => (congrFun he i).symm.trans (congrFun hx (F i))⟩
      · rintro ⟨hx, he⟩
        exact ⟨⟨_, hx⟩, rfl, funext fun i => (ht.mp he i).symm⟩
    rw [hD]
    exact isRVSet_inter (isRVSet_precomp Sum.inl U.definable) he
  refine rvHom_of_perm I.laws I.sat U V f hF 1 (fun x => ?_) (fun x => ?_)
  · rw [show V.label (f x) = R.label ⟨(f x).val, (f x).property.1⟩ from top_label_eq R (f x),
        show U.label x = Q.label ⟨x.val, x.property.1⟩ from top_label_eq Q x]
    funext i
    change ((x.val ∘ F) ∘ e'.symm) (read (A.select i)) = x.val (e.symm (A.select i))
    erw [copyKey x.val]
    exact congrArg (x.val ∘ e.symm) (h (A.select i))
  · rw [residueRV_sign_one]
    change x.val (e.symm j) = ((x.val ∘ F) ∘ e'.symm) j' * (1 : RV0 O)
    erw [copyKey x.val]
    exact (congrArg (x.val ∘ e.symm) hj.symm).trans
      (mul_one (x.val (e.symm (copy j')) : RV0 O)).symm

end RetainedFieldFamily

namespace ContractionPair

theorem graphTagLeftInverse {A : Fam n k} (e : Fin m ≃ A.tags) (j : A.tags) :
    Function.LeftInverse (Fin.lastCases j e) (Fin.castSucc ∘ e.symm) := by
  intro i
  simp

private theorem carrier_recodeTags_eq_formGraph (A : Fam n k) (e : Fin m ≃ A.tags) (j : A.tags) :
    (RetainedFieldFamily.recodeTags A (Fin.castSucc ∘ e.symm) (Fin.lastCases j e) (graphTagLeftInverse e j)).carrier =
      formGraph (fun p : PreparationPoint O (Fin n) (Fin m) => p.2 (e.symm j)) ''
        numberedFamily A e := by
  ext p
  constructor
  · intro hp
    refine ⟨(p.1, Fin.init p.2), hp.1, Prod.ext rfl ?_⟩
    funext i
    induction i using Fin.lastCases with
    | cast i =>
      change Fin.snoc (Fin.init p.2) (Fin.init p.2 (e.symm j)) i.castSucc = p.2 i.castSucc
      rw [Fin.snoc_castSucc]
      rfl
    | last =>
      change Fin.snoc (Fin.init p.2) (Fin.init p.2 (e.symm j)) (Fin.last m) = _
      rw [Fin.snoc_last]
      simpa only [Fin.init, Fin.lastCases_last, Function.comp_apply] using hp.2 (Fin.last m)
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [IntegrationTCVF.Section4.formGraph, numberedFamily, Function.comp_def] using hq
    · intro i
      induction i using Fin.lastCases with
      | cast i => simp [IntegrationTCVF.Section4.formGraph]
      | last => simp [IntegrationTCVF.Section4.formGraph]

/-- Present a retained family with a nonzero form tag as a contraction pair. -/
@[expose] def ofRetainedFamily {r : ℕ} (A : Fam n k) (e : Fin (k + r) ≃ A.tags)
    (hs : ∀ i, e (Fin.castAdd r i) = A.select i) (hn : IsRVHeadStart A)
    (j : A.tags) (hz : ∀ p ∈ A.carrier, p.2 j ≠ 0) : ContractionPair S n (k + r) k where
  carrier := numberedFamily A e
  definable := by
    have hA : MixedPred S (fun (v : Fin n → K) (t : A.tags → RV0 O) => (v, t) ∈ A.carrier) :=
      A.definable
    exact hA.comap id e.symm
  head :=
    { le := Nat.le_add_right k r
      nonzero := fun p hp i => by
        have h := hn.2 (p.1, p.2 ∘ e.symm) hp i
        change p.2 (Fin.castAdd r i) ≠ 0
        simpa only [Function.comp_apply, ← hs, Equiv.symm_apply_apply] using h
      finite := fun a v => by
        refine ((A.finiteFibers a v).image (fun t => t ∘ e)).subset ?_
        rintro t ⟨ht, hv⟩
        refine ⟨t ∘ e.symm, ⟨ht, ?_⟩, funext fun i => congrArg t (e.symm_apply_apply i)⟩
        funext i
        have h := congrFun hv i
        change t (Fin.castAdd r i) = v i at h
        simpa only [Function.comp_apply, ← hs, Equiv.symm_apply_apply] using h }
  form p := p.2 (e.symm j)
  nonzero p hp := hz (p.1, p.2 ∘ e.symm) hp
  graph := by
    rw [← carrier_recodeTags_eq_formGraph]
    exact (RetainedFieldFamily.recodeTags A (Fin.castSucc ∘ e.symm) (Fin.lastCases j e) (graphTagLeftInverse e j)).definable

theorem ofRetainedFamily_graphFamily {r : ℕ} (A : Fam n k) (e : Fin (k + r) ≃ A.tags)
    (hs : ∀ i, e (Fin.castAdd r i) = A.select i) (hn : IsRVHeadStart A)
    (j : A.tags) (hz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    (ofRetainedFamily A e hs hn j hz).graphFamily =
      RetainedFieldFamily.recodeTags A (Fin.castSucc ∘ e.symm) (Fin.lastCases j e) (graphTagLeftInverse e j) := by
  have h := carrier_recodeTags_eq_formGraph A e j
  have he : Fin.castSucc ∘ Fin.castAdd r = (Fin.castSucc ∘ e.symm) ∘ A.select := by
    funext i
    simp [← hs]
  unfold graphFamily RetainedFieldFamily.recodeTags
  congr 1
  exact h.symm

end ContractionPair

end

/-! ## Formed presentations of the top fibers -/

section

local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Top" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

variable {n k m r s : ℕ}

namespace RetainedFieldFamily

private def copySelectedTags (A : Fam n k) : Fam n k :=
  letI lemma524CopyTagsFinite : Finite A.tags := A.finiteTags
  recodeTags A Sum.inr (Sum.elim A.select id) (fun _ => rfl)

/-- Give each selected tag its own coordinate, allowing two selections to have the same value. -/
private def withIndependentSelectedTags (A : Fam n k) : Fam n k :=
  { (copySelectedTags A) with
    select := Sum.inl
    finiteFibers := fun a v => (((copySelectedTags A)).finiteFibers a v).subset fun t ht =>
      ⟨ht.1, funext fun i => (ht.1.2 (.inl i)).trans (congrFun ht.2 i)⟩ }

private theorem selectedTags_read (A : Fam n k) (p : PreparationPoint O (Fin n) (Fin k ⊕ A.tags))
    (hp : p ∈ (withIndependentSelectedTags A).carrier) (i : Fin k) :
    p.2 ((withIndependentSelectedTags A).select i) = (p.2 ∘ Sum.inr) (A.select i) :=
  (hp.2 (.inl i)).symm

private theorem bounded_projection_mono {D F : Set (Fin n → K)} (hD : IsBoundedVF O D) (hF : F ⊆ D) :
    IsBoundedVF O F := by
  obtain ⟨δ, hδ, hb⟩ := (isBoundedVF_iff _).mp hD
  exact (isBoundedVF_iff _).mpr ⟨δ, hδ, fun x hx => hb x (hF hx)⟩

private theorem copySelectedTags_proper (A : Fam n k) (hA : IsProperInvariant O A.carrier) :
    IsProperInvariant O (withIndependentSelectedTags A).carrier := by
  obtain ⟨δ, hδ, hBound⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
  obtain ⟨γ, hγ, hInv⟩ := hA.radius
  refine ⟨bounded_projection_mono hA.bounded ?_, (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩,
    γ, hγ, fun t => ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2 ∘ Sum.inr), hp.1, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ j
    have he : p.2 (.inr (Sum.elim A.select id j)) = p.2 j := hp.2 j
    rw [← he]
    exact hBound _ ⟨(p.1, p.2 ∘ Sum.inr), hp.1, rfl⟩ (Sum.elim A.select id j)
  · exact isInvariant_iff.mpr fun u v e =>
      and_congr ((isInvariant_iff.mp (hInv (t ∘ Sum.inr))) _ _ e) Iff.rfl

private theorem selectedFiber_iso (A : Fam n k) (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a))
    (e : Fin r ≃ A.tags) (e' : Fin s ≃ (withIndependentSelectedTags A).tags) (j : A.tags)
    (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    (retainedFiberComponent A a e j nz k).Isomorphic
      (retainedFiberComponent (withIndependentSelectedTags A) a e' (.inr j)
        (fun p hp => nz (p.1, p.2 ∘ Sum.inr) hp.1) k) := by
  letI lemma524SelectedTagsFinite : Finite A.tags := A.finiteTags
  let B := (copySelectedTags A)
  let C := (withIndependentSelectedTags A)
  let nzB : ∀ p ∈ B.carrier, p.2 (.inr j) ≠ 0 := fun p hp => nz (p.1, p.2 ∘ Sum.inr) hp.1
  let Q := retainedFiberLe B a e'
  let R := retainedFiberLe C a e'
  have hOld := retainedFiberComponent_recodeTags A Sum.inr (Sum.elim A.select id) (fun _ => rfl)
    a I e e' j (.inr j) rfl nz nzB
  have hSel (t : Fin s → RV0 O) (ht : t ∈ Q.carrier) (i : Fin k) :
      t (e'.symm (C.select i)) = t (e'.symm (B.select i)) :=
    selectedTags_read A (a, t ∘ e'.symm) ht i
  have hm (t : Fin s → RV0 O) : t ∈ Q.degreeSet k ↔ t ∈ R.degreeSet k := by
    refine (mem_top_degree_iff Q).trans (Iff.trans ?_ (mem_top_degree_iff R).symm)
    change (∃ h : t ∈ Q.carrier, ∀ i, t (e'.symm (B.select i)) ≠ 0) ↔
      ∃ h : t ∈ Q.carrier, ∀ i, t (e'.symm (C.select i)) ≠ 0
    exact exists_congr fun ht => forall_congr' fun i => (hSel t ht i).symm ▸ Iff.rfl
  refine MuRVObject.isomorphic_trans' I hOld
    (MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) hm 1 (fun x => ?_) (fun x => ?_))
  · let y : (R.component k).carrier := ⟨x.val, (hm _).mp x.property⟩
    exact (top_label_eq R y).trans ((funext (hSel x.val x.property.1)).trans (top_label_eq Q x).symm)
  · rw [residueRV_sign_one]
    exact (mul_one (x.val (e'.symm (.inr j)) : RV0 O)).symm

private theorem numberedFamily_proper (A : Fam n k) (e : Fin m ≃ A.tags) (hA : IsProperInvariant O A.carrier) :
    IsProperInvariant O (numberedFamily A e) := by
  obtain ⟨δ, hδ, hBound⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
  obtain ⟨γ, hγ, hInv⟩ := hA.radius
  refine ⟨bounded_projection_mono hA.bounded ?_, (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩, γ, hγ,
    fun t => hInv (t ∘ e.symm)⟩
  · rintro x ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2 ∘ e.symm), hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ j
    have h := hBound _ ⟨(p.1, p.2 ∘ e.symm), hp, rfl⟩ (e j)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h

private theorem properPair_tag {D : Set ((Fin n → K) × (Fin m → RV0 O))}
    (dD : MixedPred S (fun a t => (a, t) ∈ D)) (hD : IsProperInvariant O D) (j : Fin m) :
    IsProperInvariantPair (L := L) (P := P) D (fun p => p.2 j) := by
  let w := formValue (O := O) (fun p : (Fin n → K) × (Fin m → RV0 O) => p.2 j)
  have hW : MapDefinable (L := L) (P := P) w := by
    refine (MixedPred.eq_rv (S := Top) (I := Fin n ⊕ Fin 0)
      (Sum.inl j : Fin m ⊕ Fin 1) (.inr 0)).congr fun a t => ?_
    change t (.inl j) = t (.inr 0) ↔ w (a ∘ Sum.inl, t ∘ Sum.inl) = (a ∘ Sum.inr, t ∘ Sum.inr)
    exact ⟨fun h => Prod.ext (Subsingleton.elim _ _) (funext fun i => h.trans (congrArg t (congrArg Sum.inr (Fin.eq_zero i).symm))),
      fun h => congrFun (congrArg Prod.snd h) 0⟩
  obtain ⟨γ, hγ, hInv⟩ := hD.radius
  obtain ⟨δ, hδ, hBound⟩ := (isDoublyBoundedRV_iff _).mp hD.doublyBounded
  refine ⟨hD, hD.bounded, (isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩,
    hD.doublyBounded, (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩,
    fun _ => γ, fun _ => 1, valueGraphDefinable_const (MixedPred.toTop dD) hW _,
    valueGraphDefinable_const (MixedPred.toTop dD) hW _, ?_⟩
  · rintro _ ⟨p, ⟨q, hq, rfl⟩, rfl⟩ i
    exact hBound _ ⟨q, hq, rfl⟩ j
  · intro t _
    refine ⟨hγ, one_ne_zero, (fun _ _ _ _ _ i => i.elim0), ?_, ?_⟩
    · exact isInvariant_iff.mpr fun a b e => and_congr ((isInvariant_iff.mp (hInv (leftPart t))) _ _ e) Iff.rfl
    · exact isInvariant_iff.mpr fun a b _ => (Subsingleton.elim a b) ▸ Iff.rfl

/-- A retained source and its formed presentation have the same top fibers. The properness
condition transfers to the pair. -/
theorem exists_retainedPair_fieldwise (I : ContractionComparisonInputs S)
    (Ia : ∀ a : Fin n → K, ContractionComparisonInputs (baseAt S a))
    (kind : SpecialKind) (A : Fam n k) (hA : kind = .proper → IsProperInvariant O A.carrier)
    (start : ∀ p ∈ A.carrier, ∀ j : Fin k, p.2 (A.select j) ≠ 0)
    (i : A.tags) (nz : ∀ p ∈ A.carrier, p.2 i ≠ 0) :
    ∃ (m : ℕ) (Q : ContractionPair S n m k)
      (_ : kind = .proper → IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form),
      retainedFieldwiseComparison kind A Q.graphFamily i (Fin.last m) nz
        (fun _ hp => Q.graphFamily_form_ne_zero hp) := by
  let B := (withIndependentSelectedTags A)
  have hb : IsRVHeadStart B := ⟨Sum.inl_injective, fun p hp j =>
    (selectedTags_read A p hp j).trans_ne (start (p.1, p.2 ∘ Sum.inr) hp.1 j)⟩
  obtain ⟨m, e, he⟩ := exists_numbering_with_select B hb.1
  let form : B.tags := .inr i
  let nzB : ∀ p ∈ B.carrier, p.2 form ≠ 0 := fun p hp => nz (p.1, p.2 ∘ Sum.inr) hp.1
  let Q := ContractionPair.ofRetainedFamily B e he hb form nzB
  have hQ (h : kind = .proper) : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form :=
    properPair_tag ((MixedPred.of_set Q.definable).congr fun _ _ => Iff.rfl)
      (numberedFamily_proper B e (copySelectedTags_proper A (hA h))) (e.symm form)
  refine ⟨k + m, Q, hQ, ?_⟩
  intro a r s eA eQ
  have iso : (retainedFiberComponent A a eA i nz k).Isomorphic
      (retainedFiberComponent Q.graphFamily a eQ (Fin.last (k + m))
        (fun _ hp => Q.graphFamily_form_ne_zero hp) k) := by
    have h₁ := selectedFiber_iso A a (Ia a).algebra eA e i nz
    refine MuRVObject.isomorphic_trans' (Ia a).algebra h₁ ?_
    have eq := ContractionPair.ofRetainedFamily_graphFamily B e he hb form nzB
    let Z := recodeTags B (Fin.castSucc ∘ e.symm) (Fin.lastCases form e) (ContractionPair.graphTagLeftInverse e form)
    have aux {W : Fam n k} (q : Z = W) (idx : Fin s ≃ W.tags) (j : W.tags)
        (nzW : ∀ p ∈ W.carrier, p.2 j ≠ 0)
        (hJ : HEq j (Fin.last (k + m))) :
        (retainedFiberComponent B a e form nzB k).Isomorphic (retainedFiberComponent W a idx j nzW k) := by
      subst W
      have hj : j = Fin.last (k + m) := eq_of_heq hJ
      subst j
      exact retainedFiberComponent_recodeTags B (Fin.castSucc ∘ e.symm) (Fin.lastCases form e)
        (ContractionPair.graphTagLeftInverse e form) a (Ia a).algebra e idx
        form (Fin.last (k + m)) (Fin.lastCases_last ..) nzB nzW
    exact aux eq.symm eQ (Fin.last (k + m)) (fun _ hp => Q.graphFamily_form_ne_zero hp) HEq.rfl
  cases kind with
  | pseudo => exact ⟨_, _, 0, 0, rfl, rfl, iso⟩
  | proper =>
    refine ⟨retainedFiberComponent_doublyBounded A a eA i nz k (hA rfl).doublyBounded,
      retainedFiberComponent_doublyBounded Q.graphFamily a eQ (Fin.last (k + m))
        (fun _ hp => Q.graphFamily_form_ne_zero hp) k ((hQ rfl).isProperInvariant_formGraph I.covariance).doublyBounded,
      ?_⟩
    exact ⟨_, _, 0, 0, rfl, rfl, iso⟩

/-- Every retained family has a formed presentation for its top fibers. Zero selected values are
removed in the pseudo case, where they do not enter a top component. -/
theorem exists_topPair_fieldwise (I : ContractionComparisonInputs S)
    (Ia : ∀ a : Fin n → K, ContractionComparisonInputs (baseAt S a))
    (kind : SpecialKind) (A : Fam n k) (hA : kind = .proper → IsProperInvariant O A.carrier)
    (i : A.tags) (nz : ∀ p ∈ A.carrier, p.2 i ≠ 0) :
    ∃ (m : ℕ) (Q : ContractionPair S n m k)
      (_ : kind = .proper → IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form),
      retainedFieldwiseComparison kind A Q.graphFamily i (Fin.last m) nz
        (fun _ hp => Q.graphFamily_form_ne_zero hp) := by
  cases kind with
  | pseudo =>
    let B := retainNonzeroSelected A
    let nzB : ∀ p ∈ B.carrier, p.2 i ≠ 0 := fun p hp => nz p hp.1
    obtain ⟨m, Q, hQ, cmp⟩ := exists_retainedPair_fieldwise I Ia .pseudo B
      (fun h => by cases h) (fun _ hp => hp.2) i nzB
    refine ⟨m, Q, hQ, ?_⟩
    intro a r s eA eQ
    let I' := (Ia a).algebra
    have h := retainedFiberComponent_retainNonzeroSelected_iso a I' A eA i nz
    exact corollary_5_7 I' (GradedScissors.lpcls_eq_of_iso h).symm rfl (cmp a r s eA eQ)
  | proper =>
    obtain ⟨δ, hδ, bound⟩ := (isDoublyBoundedRV_iff _).mp (hA rfl).doublyBounded
    refine exists_retainedPair_fieldwise I Ia .proper A hA ?_ i nz
    intro p hp j he
    have hj := (bound _ ⟨p, hp, rfl⟩ (A.select j)).1
    rw [he, map_zero] at hj
    exact hδ (le_antisymm hj zero_le)

end RetainedFieldFamily

end

/-! ## Reading terminal labels in different orders -/

section

variable {n k m l d d' : ℕ} {kind : SpecialKind}

/-- A simultaneous relabeling preserves the measured comparison. -/
theorem retainedRVComparison_relabel (I : RVAlgebraInputs S)
    (neg : rv O (-1) ∈ S.carrier .rv) (e : Fin d ≃ Fin d')
    {U V : MuRVObject M₀ S d} (h : retainedRVComparison kind U V) :
    retainedRVComparison kind (U.relabel e) (V.relabel e) := by
  have hd : d = d' := by simpa using Fintype.card_congr e
  subst d'
  cases kind with
  | pseudo => exact isp_relabel_perm I neg e h
  | proper =>
    obtain ⟨hU, hV, h⟩ := h
    have bound (W : MuRVObject M₀ S d) (hW : W.IsDoublyBounded) :
        (W.relabel e).IsDoublyBounded := by
      obtain ⟨δ, hδ⟩ := hW
      exact ⟨δ, fun x i => hδ x (e.symm i)⟩
    exact ⟨bound U hU, bound V hV, ispDb_relabel_perm I neg e (bound U hU) (bound V hV) h⟩

theorem retainedRVComparison_of_isomorphic (I : RVAlgebraInputs S)
    {U U' V V' : MuRVObject M₀ S d} (hU : U.Isomorphic U') (hV : V.Isomorphic V')
    (boundU : kind = .proper → U'.IsDoublyBounded) (boundV : kind = .proper → V'.IsDoublyBounded)
    (h : retainedRVComparison kind U V) : retainedRVComparison kind U' V' := by
  cases kind with
  | pseudo =>
    exact corollary_5_7 I (GradedScissors.lpcls_eq_of_iso hU) (GradedScissors.lpcls_eq_of_iso hV) h
  | proper =>
    obtain ⟨_, _, h⟩ := h
    exact ⟨boundU rfl, boundV rfl, corollary_5_7_db I
      ((muRVdb_lpcls_eq_iff I).mpr hU) ((muRVdb_lpcls_eq_iff I).mpr hV) h⟩

theorem MuRVObject.relabel_relabel_eq (U : MuRVObject M₀ S d)
    {c c' : ℕ} (e : Fin d ≃ Fin c) (f : Fin c ≃ Fin c') :
    (U.relabel e).relabel f = U.relabel (e.trans f) := by
  rfl

theorem MuRVObject.relabel_refl_eq (U : MuRVObject M₀ S d) :
    U.relabel (Equiv.refl _) = U := by
  cases U
  congr

theorem retainedTerminalComponent_reselect_eq
    (U : RetainedFieldFamily M₀ S 0 d) {s : ℕ} (idx : Fin s ≃ U.tags)
    (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (e : Equiv.Perm (Fin d)) :
    retainedTerminalComponent (retainedReselect U e) idx j nz =
      (retainedTerminalComponent U idx j nz).relabel e.symm := by
  let X := retainedTerminalLe U idx
  let Y := retainedTerminalLe (retainedReselect U e) idx
  let Xo := (retainedTerminalComponent U idx j nz).relabel e.symm
  let Yo := retainedTerminalComponent (retainedReselect U e) idx j nz
  have hm (t : Fin s → RV0 O) : t ∈ Y.degreeSet d ↔ t ∈ X.degreeSet d := by
    refine (mem_top_degree_iff Y).trans (Iff.trans ?_ (mem_top_degree_iff X).symm)
    change (∃ _ : t ∈ X.carrier, ∀ i, t (idx.symm (U.select (e i))) ≠ 0) ↔
      ∃ _ : t ∈ X.carrier, ∀ i, t (idx.symm (U.select i)) ≠ 0
    refine exists_congr fun _ => ⟨fun h i => ?_, fun h i => h (e i)⟩
    exact fun hz => h (e.symm i) (by rwa [e.apply_symm_apply])
  change Yo = Xo
  refine muRVObject_eq_of_data (U := Xo) (V := Yo) rfl (by ext t; exact hm t) ?_
  intro x
  refine ⟨?_, rfl⟩
  funext i
  let y : (X.component d).carrier := ⟨x.val, (hm _).mp x.property⟩
  exact (congrFun (top_label_eq Y x) i).trans (congrFun (top_label_eq X y) (e i)).symm

theorem retainedTerminalComponent_reselect_iso (I : RVAlgebraInputs S)
    (U : RetainedFieldFamily M₀ S 0 d) {s : ℕ} (idx : Fin s ≃ U.tags)
    (j : U.tags) (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (e : Equiv.Perm (Fin d)) :
    ((retainedTerminalComponent U idx j nz).relabel e.symm).Isomorphic
      (retainedTerminalComponent (retainedReselect U e) idx j nz) := by
  rw [retainedTerminalComponent_reselect_eq]
  exact muRV_isomorphic_refl I.laws I.sat _

namespace ContractionPair

/-- Read a contraction endpoint in the original field order. -/
theorem measured_isomorphic_relabel_readingOrder (I : RVAlgebraInputs S)
    (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}
    (C : StandardContraction kind A.graphFamily σ) (j : C.terminal.tags)
    (nz : ∀ p ∈ C.terminal.carrier, p.2 j ≠ 0)
    (keep : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (C.lift p).2 j = p.2 (Fin.last m)) :
    ((retainedTerminalComponent C.terminal C.tags j nz).relabel
      (terminalReadingOrder (k := k) σ).symm).Isomorphic (A.measured C) := by
  have h := A.measured_isomorphic_relabel_terminalComponent C I j nz keep
  rw [MuRVObject.relabel_relabel_eq] at h
  exact h

/-- A reselection on the right compensates for a change in contraction order. -/
theorem compareContractions_of_reselectedTerminal (I : ContractionComparisonInputs S)
    (A : ContractionPair S n m k) (B : ContractionPair S n l k) {σ τ : Equiv.Perm (Fin n)}
    (C : StandardContraction kind A.graphFamily σ) (D : StandardContraction kind B.graphFamily τ)
    (j : C.terminal.tags) (j' : D.terminal.tags)
    (nz : ∀ p ∈ C.terminal.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ D.terminal.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (C.lift p).2 j = p.2 (Fin.last m))
    (keep' : ∀ p ∈ (B.graphFamily.permuteVF τ).carrier, (D.lift p).2 j' = p.2 (Fin.last l))
    (e : Equiv.Perm (Fin (k + n)))
    (he : (terminalReadingOrder (k := k) σ).trans e = terminalReadingOrder τ)
    (h : retainedRVComparison kind (retainedTerminalComponent C.terminal C.tags j nz)
      (retainedTerminalComponent (retainedReselect D.terminal e) D.tags j' nz')) :
    retainedRVComparison kind (A.measured C) (B.measured D) := by
  rw [retainedTerminalComponent_reselect_eq] at h
  have hh := retainedRVComparison_relabel I.algebra I.rv_neg_one_mem
    (terminalReadingOrder (k := k) σ).symm h
  rw [MuRVObject.relabel_relabel_eq, ← Equiv.symm_trans, he] at hh
  refine retainedRVComparison_of_isomorphic I.algebra
    (A.measured_isomorphic_relabel_readingOrder I.algebra C j nz keep)
    (B.measured_isomorphic_relabel_readingOrder I.algebra D j' nz' keep') ?_ ?_ hh
  · rintro rfl
    exact A.proper_measured_doublyBounded C
  · rintro rfl
    exact B.proper_measured_doublyBounded D

end ContractionPair

end

end IntegrationTCVF.Section5
