module

public import TCVFSection5.Lemma516Terminals

/-!
# Unary slices of contraction heads

Reduces a head comparison to unary comparisons over generated bases and
shows that properness and covariance pass to the required slices.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### Reduction of a head with free field coordinates to its unary slices -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S

variable {n k : ℕ}

/-- A head restricts to its actual unary map and terminal fiber after naming the field tail. -/
@[expose] def HasHeadTailSlice {kind : SpecialKind} {A : Fam (n + 1) k}
    {U : Fam n (k + 1)} {f} (_ : ContractionHead kind A U f) (a : Fin n → K) : Prop :=
  let B := A.fieldTailSlice (fieldTupleAssignment a)
  let V := U.atFieldTuple (fieldTupleAssignment a)
  ∃ g, ContractionHead kind B V g ∧
    ∀ p ∈ B.carrier, (g p).2 = (f (Fin.cons (p.1 0) a, p.2)).2

theorem ContractionHead.hasHeadTailSlice_pseudo {A : Fam (n + 1) k}
    {U : Fam n (k + 1)} {f} (H : ContractionHead .pseudo A U f) (a : Fin n → K) :
    HasHeadTailSlice H a := by
  cases H with
  | pseudo H =>
    let J := taggedHeadSliceFieldTail H a
    refine ⟨J.liftPoint, .pseudo J, ?_⟩
    intro p _
    rfl

/-- Comparison of a pair of unary heads over a fixed base. -/
@[expose] def UnaryRetainedHeadComparison (kind : SpecialKind) (S : SortedSubstructure M₀) : Prop :=
  ∀ {k : ℕ}
    {A B : RetainedFieldFamily M₀ S 1 k} {U V : RetainedFieldFamily M₀ S 0 (k + 1)} {f g},
    ContractionHead kind A U f → ContractionHead kind B V g →
    ∀ (jA : A.tags) (jB : B.tags) (jU : U.tags) (jV : V.tags)
      (hA : ∀ p ∈ A.carrier, p.2 jA ≠ 0) (hB : ∀ p ∈ B.carrier, p.2 jB ≠ 0)
      (hU : ∀ p ∈ U.carrier, p.2 jU ≠ 0) (hV : ∀ p ∈ V.carrier, p.2 jV ≠ 0),
    (∀ p ∈ A.carrier, (f p).2 jU = p.2 jA) → (∀ p ∈ B.carrier, (g p).2 jV = p.2 jB) →
    retainedFieldwiseComparison kind A B jA jB hA hB →
    ∀ {r s : ℕ} (eU : Fin r ≃ U.tags) (eV : Fin s ≃ V.tags),
    retainedRVComparison kind (retainedTerminalComponent U eU jU hU) (retainedTerminalComponent V eV jV hV)

/-- Apply the unary comparison after naming each remaining field tuple. -/
theorem retainedHeadComparison_of_unary {kind : SpecialKind}
    (slice : ∀ {n k : ℕ} {A : Fam (n + 1) k} {U : Fam n (k + 1)} {f}
      (H : ContractionHead kind A U f) (a : Fin n → K), HasHeadTailSlice H a)
    (unary : ∀ {n : ℕ} (a : Fin n → K), UnaryRetainedHeadComparison kind (baseAt S a)) :
    RetainedHeadComparison kind S := by
  intro n k A B U V f g H J jA jB hA hB common
  obtain ⟨jU, keepH, hU⟩ := H.form_ne_zero jA hA
  obtain ⟨jV, keepJ, hV⟩ := J.form_ne_zero jB hB
  refine ⟨jU, jV, hU, hV, keepH, keepJ, ?_⟩
  intro a r s eU eV
  obtain ⟨_, H', eH⟩ := slice H a
  obtain ⟨_, J', eJ⟩ := slice J a
  exact unary a H' J' jA jB jU jV
    (fun p hp => hA (Fin.cons (p.1 0) a, p.2) hp)
    (fun p hp => hB (Fin.cons (p.1 0) a, p.2) hp)
    (fun p hp => hU (a, p.2) hp) (fun p hp => hV (a, p.2) hp)
    (fun p hp => (congrFun (eH p hp) jU).trans (keepH (Fin.cons (p.1 0) a, p.2) hp))
    (fun p hp => (congrFun (eJ p hp) jV).trans (keepJ (Fin.cons (p.1 0) a, p.2) hp))
    (retainedFieldwiseComparison_fieldTailSlice common a) eU eV

theorem retainedHeadComparison_pseudo_of_unary
    (unary : ∀ {n : ℕ} (a : Fin n → K), UnaryRetainedHeadComparison .pseudo (baseAt S a)) :
    RetainedHeadComparison .pseudo S :=
  retainedHeadComparison_of_unary (fun H a => H.hasHeadTailSlice_pseudo a) unary

end

/-! ### Restricting a proper contraction head to one field coordinate -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

variable {n k r s : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem isBoundedVF_headSlice {I : Type} {D : Set (Pt (n + 1) I)}
    (h : IsBoundedVF O (Prod.fst '' D)) (a : Fin n → K) :
    IsBoundedVF O (Prod.fst '' {p : Pt 1 I | (Fin.cons (p.1 0) a, p.2) ∈ D}) := by
  obtain ⟨δ, hδ, hb⟩ := (isBoundedVF_iff _).mp h
  refine (isBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨⟨x, t⟩, hx, rfl⟩ i
  simpa only [Fin.eq_zero i, Fin.cons_zero] using hb _ ⟨(Fin.cons (x 0) a, t), hx, rfl⟩ 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem sameClass_cons (a : Fin n → K) {x y : Fin 1 → K} {γ : O.ValueGroup}
    (h : ∀ i, SameClass O γ (x i) (y i)) :
    ∀ i : Fin (n + 1), SameClass O γ (Fin.cons (α := fun _ => K) (x 0) a i)
      (Fin.cons (α := fun _ => K) (y 0) a i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h 0
  · exact sameClass_refl γ (a j)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem headSlice_proper {I : Type} {D : Set (Pt (n + 1) I)}
    (h : IsProperInvariant O D) (a : Fin n → K) :
    IsProperInvariant O {p : Pt 1 I | (Fin.cons (p.1 0) a, p.2) ∈ D} := by
  obtain ⟨γ, hγ, hInv⟩ := h.radius
  refine ⟨isBoundedVF_headSlice h.bounded a, isDoublyBoundedRV_mono h.doublyBounded ?_,
    γ, hγ, fun t => isInvariant_iff.mpr fun x y he => ?_⟩
  · rintro t ⟨⟨x, t⟩, hx, rfl⟩
    exact ⟨(Fin.cons (x 0) a, t), hx, rfl⟩
  · exact isInvariant_iff.mp (hInv t) _ _ (sameClass_cons a he)

private theorem atFieldTuple_proper (U : Fam n k) (h : IsProperInvariant O U.carrier) (a : Fin n → K) :
    IsProperInvariant O (U.atFieldTuple (fieldTupleAssignment a)).carrier := by
  refine ⟨(isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ i => i.elim0⟩,
    isDoublyBoundedRV_mono h.doublyBounded ?_, 1, one_ne_zero, fun t => ?_⟩
  · rintro t ⟨p, hp, rfl⟩
    exact ⟨(a, p.2), hp, rfl⟩
  · exact isInvariant_iff.mpr fun x y _ => (Subsingleton.elim x y) ▸ Iff.rfl

private theorem isRVSet_fiberIndex_graph {D : Set (Pt 1 (Fin r))} {f : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (hGraph : MixedPred S (GraphOn D f)) : isRVSet M₀ S (fiberIndex D f) := by
  have h := (hGraph.comap (Sum.inr : Fin 1 ⊕ Fin 1 → Empty ⊕ (Fin 1 ⊕ Fin 1))
    (Sum.elim (Fin.castAdd s) (Fin.natAdd r))).exists_vf (I := Empty) (Y := Fin 1 ⊕ Fin 1)
  apply isRVSet_of_mixedPred
  refine h.congr fun _ t => ?_
  change (∃ v : (Fin 1 ⊕ Fin 1 → K), (v ∘ Sum.inl, leftPart t) ∈ D ∧
    f (v ∘ Sum.inl, leftPart t) = (v ∘ Sum.inr, rightPart t)) ↔ _
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨v ∘ Sum.inl, hv, congrArg Prod.snd he⟩
  · rintro ⟨x, hx, hfx⟩
    exact ⟨Sum.elim x (f (x, leftPart t)).1, hx, Prod.ext rfl hfx⟩

private theorem restrict_valueGraph {D U : Set (Fin r → RV0 O)} {g : (Fin r → RV0 O) → O.ValueGroup}
    (h : ValueGraphDefinable (L := L) O P U g) (hD : isRVSet M₀ S D) (sub : D ⊆ U) :
    ValueGraphDefinable (L := L) O P D g := by
  have defD : isRVSet M₀ S {t : Fin (r + 1) → RV0 O | Fin.init t ∈ D} :=
    isRVSet_precomp Fin.castSucc hD
  have hd := defD.mono (fun _ => subset_univ _)
  unfold ValueGraphDefinable at h ⊢
  convert h.inter hd using 1
  ext x
  exact ⟨fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

private theorem headFiberMap_properCovariant {D : Set (Pt (n + 1) (Fin r))}
    {f : Pt (n + 1) (Fin r) → Pt (n + 1) (Fin s)}
    (h : IsProperCovariant (L := L) O P D f)
    (keep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ) (a : Fin n → K)
    (graph : MixedPred S (GraphOn (headFiber D a) (headFiberMap f a))) :
    IsProperCovariant (L := L) O P (headFiber D a) (headFiberMap f a) := by
  let B := headFiber D a
  let g := headFiberMap f a
  let emb (v : Fin 1 → K) : Fin (n + 1) → K := Fin.cons (v 0) a
  have hRan (u : Fin r → RV0 O) (v : Fin s → RV0 O) (y : Fin 1 → K) :
      y ∈ fiberRan B g u v ↔ emb y ∈ fiberRan D f u v := by
    constructor
    · rintro ⟨x, hx, he⟩
      refine ⟨emb x, hx, ?_⟩
      apply funext
      refine Fin.cases ?_ (fun j => ?_)
      · exact congrFun he 0
      · exact congrFun (keep _ hx.1) j
    · rintro ⟨x, hx, he⟩
      have ht : x ∘ Fin.succ = a := (keep _ hx.1).symm.trans
        ((congrArg (· ∘ Fin.succ) he).trans (Fin.cons_comp_succ _ _))
      have hx' : emb (fun _ => x 0) = x := by
        change Fin.cons (x 0) a = x
        rw [← ht]
        exact Fin.cons_self_tail x
      refine ⟨fun _ => x 0, ?_, ?_⟩
      · change emb (fun _ => x 0) ∈ fiberDom D f u v
        rw [hx']
        exact hx
      · funext i
        change (f (emb (fun _ => x 0), u)).1 0 = y i
        rw [hx', Fin.eq_zero i]
        exact congrFun he 0
  have index : fiberIndex B g ⊆ fiberIndex D f := fun _ ⟨x, hx⟩ => ⟨emb x, hx⟩
  have defIdx := isRVSet_fiberIndex_graph graph
  obtain ⟨α, β, hα, hβ, hrad⟩ := h.radii
  refine ⟨isBoundedVF_headSlice h.bounded_dom a, ?_, isDoublyBoundedRV_mono h.doublyBounded_dom ?_,
    ?_, α, β, restrict_valueGraph hα defIdx index, restrict_valueGraph hβ defIdx index, ?_⟩
  · rw [← headFiber_image_of_keep keep a]
    exact isBoundedVF_headSlice h.bounded_ran a
  · rintro t ⟨⟨x, t⟩, hx, rfl⟩
    exact ⟨(emb x, t), hx, rfl⟩
  · rw [← headFiber_image_of_keep keep a]
    refine isDoublyBoundedRV_mono h.doublyBounded_ran ?_
    rintro t ⟨⟨x, t⟩, hx, rfl⟩
    exact ⟨(emb x, t), hx, rfl⟩
  · intro t ht
    obtain ⟨ha, hb, hc, hd, hr⟩ := hrad t (index ht)
    refine ⟨ha, hb, ?_, ?_, ?_⟩
    · intro x hx y hy hxy i
      exact hc (emb x) hx (emb y) hy (sameClass_cons a hxy) 0
    · exact isInvariant_iff.mpr fun x y hxy => isInvariant_iff.mp hd _ _ (sameClass_cons a hxy)
    · exact isInvariant_iff.mpr fun x y hxy => (hRan _ _ _).trans
        ((isInvariant_iff.mp hr _ _ (sameClass_cons a hxy)).trans (hRan _ _ _).symm)

/-- A proper head restricts to a proper unary head over each exact field tail. -/
theorem ContractionHead.hasHeadTailSlice_proper {A : Fam (n + 1) k}
    {U : Fam n (k + 1)} {f} (H : ContractionHead .proper A U f) (a : Fin n → K) :
    HasHeadTailSlice H a := by
  cases H with
  | proper H =>
    let B := A.fieldTailSlice (fieldTupleAssignment a)
    let V := U.atFieldTuple (fieldTupleAssignment a)
    let g (p : Pt 1 B.tags) : Pt 1 V.tags :=
      let q := f (Fin.cons (p.1 0) a, p.2)
      (fun _ => q.1 0, q.2)
    let D := numberedFamily A H.src
    let F := numberedMap H.src H.dst f
    have keep (p : Pt (n + 1) (Fin H.srcArity)) (hp : p ∈ D) :
        (F p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := (H.keep (p.1, p.2 ∘ H.src.symm) hp).1
    have generated (T : SortedSubstructure M₀) {j : ℕ} (b : Fin j → K) :
        (M₀).termGenerated (centerAssignment O hO.out P T b) = baseAt T b := by
      rw [show centerAssignment O hO.out P T b = namedTuple T (fieldTupleAssignment b) by
        funext t
        cases t <;> rfl]
    have spec : IsProperSpecialCovariant (baseAt S a) (headFiber D a) (headFiberMap F a) :=
      generated S a ▸ H.special a
    have gGraph : MixedPred (baseAt S a) (GraphOn (headFiber D a) (headFiberMap F a)) := by
      let ρ : Fin (n + 1) ⊕ Fin (n + 1) → (Fin 1 ⊕ Fin 1) ⊕ Fin n :=
        Sum.elim (Fin.cases (.inl (.inl 0)) Sum.inr) (Fin.cases (.inl (.inr 0)) Sum.inr)
      have hR : MixedPred (baseAt S a) (fun v t => GraphOn D F (Sum.elim v a ∘ ρ) t) :=
        generated S a ▸ mixedPred_fixTail (H.graph.comap ρ id) a
      refine hR.congr fun v t => ?_
      have eL : (Sum.elim v a ∘ ρ) ∘ Sum.inl = Fin.cons (v (.inl 0)) a :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      have eR : (Sum.elim v a ∘ ρ) ∘ Sum.inr = Fin.cons (v (.inr 0)) a :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      unfold GraphOn
      rw [eL, eR]
      refine and_congr_right fun hp => ?_
      constructor
      · intro he
        have hs := congrArg (fun p : Pt (n + 1) (Fin H.dstArity) => p.2) he
        exact Prod.ext (funext fun i => (congrFun (congrArg Prod.fst he) 0).trans
          (congrArg (v ∘ Sum.inr) (Fin.eq_zero i).symm)) hs
      · intro he
        have hs := congrArg (fun p : Pt 1 (Fin H.dstArity) => p.2) he
        refine Prod.ext (funext fun i => Fin.cases ?_ (fun j => ?_) i) hs
        · exact congrFun (congrArg Prod.fst he) 0
        · exact congrFun (keep _ hp) j
    have continuousCons : Continuous (fun v : Fin 1 → K => Fin.cons (α := fun _ => K) (v 0) a) := by
      apply continuous_pi
      intro i
      refine Fin.cases (continuous_apply 0) (fun _ => continuous_const) i
    have continuousSlice (u : Fin H.srcArity → RV0 O) (v : Fin H.dstArity → RV0 O) :
        ContinuousOn (fiberMap (headFiberMap F a) u) (fiberDom (headFiber D a) (headFiberMap F a) u v) :=
      (continuous_pi fun _ : Fin 1 => continuous_apply (0 : Fin (n + 1))).comp_continuousOn
        ((H.continuous u v).comp continuousCons.continuousOn (fun _ h => h))
    have headId (b : Fin 0 → K) (x : Fin 1 → K) : Fin.cons (x 0) b = x := by
      funext i
      rw [Fin.eq_zero i, Fin.cons_zero]
    refine ⟨g, .proper
      { srcArity := H.srcArity
        dstArity := H.dstArity
        src := H.src
        dst := H.dst
        old := H.old
        keep := fun p hp => ⟨Subsingleton.elim _ _, (H.keep (Fin.cons (p.1 0) a, p.2) hp).2⟩
        selected := H.selected
        image := ?_
        sourceProper := headSlice_proper H.sourceProper a
        targetProper := atFieldTuple_proper U H.targetProper a
        graph := gGraph
        continuous := continuousSlice
        covariant := headFiberMap_properCovariant H.covariant keep a gGraph
        special := ?_ }, fun _ _ => rfl⟩
    · ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        let x : Pt (n + 1) A.tags := (Fin.cons (p.1 0) a, p.2)
        have hImage : f x ∈ f '' A.carrier := mem_image_of_mem f hp
        rw [H.image] at hImage
        have ht : (f x).1 ∘ Fin.succ = a := (H.keep x hp).1.trans (Fin.cons_comp_succ _ _)
        change (a, (f x).2) ∈ U.carrier ∧ rv O ((f x).1 0) = (f x).2 (U.select (Fin.last k))
        exact ⟨ht ▸ hImage.1, hImage.2⟩
      · intro hq
        have hImage : (Fin.cons (q.1 0) a, q.2) ∈ f '' A.carrier := by
          rw [H.image]
          exact hq
        obtain ⟨p, hp, he⟩ := hImage
        have ht : p.1 ∘ Fin.succ = a := (H.keep p hp).1.symm.trans
          ((congrArg (fun x : Pt (n + 1) U.tags => x.1 ∘ Fin.succ) he).trans (Fin.cons_comp_succ _ _))
        have hemb : Fin.cons (p.1 0) a = p.1 := ht ▸ Fin.cons_self_tail p.1
        refine ⟨(fun _ => p.1 0, p.2), ?_, ?_⟩
        · change (Fin.cons (p.1 0) a, p.2) ∈ A.carrier
          rwa [hemb]
        · change (fun _ : Fin 1 => (f (Fin.cons (p.1 0) a, p.2)).1 0,
            (f (Fin.cons (p.1 0) a, p.2)).2) = q
          rw [hemb, he]
          refine Prod.ext (funext fun i => ?_) rfl
          change q.1 0 = q.1 i
          exact congrArg q.1 (Fin.eq_zero i).symm
    · intro b
      have eBase : baseAt (baseAt S a) b = baseAt S a :=
        generated_base_emptyField (baseAt S a) (fieldTupleAssignment (X := CanonicalSort O) b)
      rw [generated (baseAt S a) b, eBase]
      change IsProperSpecialCovariant (baseAt S a) (headFiber (headFiber D a) b)
        (headFiberMap (headFiberMap F a) b)
      have domain : headFiber (headFiber D a) b = headFiber D a := by
        ext p
        change (Fin.cons (p.1 0) b, p.2) ∈ headFiber D a ↔ p ∈ headFiber D a
        rw [headId]
      rw [domain]
      have he : headFiberMap (headFiberMap F a) b = headFiberMap F a := by
        funext p
        unfold headFiberMap
        rw [headId]
      rw [he]
      exact spec

theorem retainedHeadComparison_proper_of_unary
    (unary : ∀ {n : ℕ} (a : Fin n → K), UnaryRetainedHeadComparison .proper (baseAt S a)) :
    RetainedHeadComparison .proper S :=
  retainedHeadComparison_of_unary (fun H a => H.hasHeadTailSlice_proper a) unary

end

end IntegrationTCVF.Section5
