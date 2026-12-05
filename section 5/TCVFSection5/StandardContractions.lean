module

public import TCVFSection5.ContractionRuns

/-!
# Measured standard contractions

Proper heads are proper special covariant bijections on the unary fibers over the remaining
field coordinates, with continuity of the head map recorded separately. Contraction pairs
carry a volume form and the original RV labels through these runs. Their lifts induce
measured VF isomorphisms and, in the proper category, compositions of diamond steps.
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
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

variable {n m k d : ℕ}

/-- A definable pair with the prescribed head start. The ambient extension of the form
is used only on the carrier. -/
structure ContractionPair (S : SortedSubstructure M₀) (n m k : ℕ) where
  carrier : Set (Pt n (Fin m))
  definable : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ carrier}
  head : HeadStart carrier k
  form : Pt n (Fin m) → RV0 O
  nonzero : ∀ p ∈ carrier, form p ≠ 0
  graph : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ formGraph form '' carrier}

namespace ContractionPair

variable (A : ContractionPair S n m k)

/-- The retained family of the form graph, with the original first k coordinates selected. -/
@[expose] def graphFamily : Fam n k where
  tags := Fin (m + 1)
  finiteTags := inferInstance
  select := Fin.castSucc ∘ Fin.castLE A.head.le
  carrier := formGraph A.form '' A.carrier
  definable := A.graph
  finiteFibers a v := by
    refine ((A.head.finite a v).image fun t => Fin.snoc t (A.form (a, t))).subset ?_
    rintro t ⟨⟨p, hs, e⟩, hv⟩
    rcases p with ⟨b, s⟩
    have hb : b = a := congrArg Prod.fst e
    have ht : Fin.snoc s (A.form (b, s)) = t := congrArg Prod.snd e
    subst b t
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    exact funext fun i => by
      have hi := congrFun hv i
      change Fin.snoc (α := fun _ => RV0 O) s (A.form (a, s))
        (Fin.castSucc (Fin.castLE A.head.le i)) = v i at hi
      rwa [Fin.snoc_castSucc] at hi

theorem graphFamily_headStart : IsRVHeadStart A.graphFamily := by
  refine ⟨(Fin.castSucc_injective _).comp (Fin.castLE_injective _), ?_⟩
  rintro p ⟨q, hq, rfl⟩ i
  change Fin.snoc (α := fun _ => RV0 O) q.2 (A.form q)
    (Fin.castSucc (Fin.castLE A.head.le i)) ≠ 0
  rw [Fin.snoc_castSucc]
  exact A.head.nonzero q hq i

theorem graphFamily_form_ne_zero {p : Pt n (Fin (m + 1))}
    (hp : p ∈ A.graphFamily.carrier) : p.2 (Fin.last m) ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := hp
  simpa [IntegrationTCVF.Section4.formGraph] using A.nonzero q hq

/-- The pseudo contraction of a pair is the pseudo contraction of its graph. -/
theorem exists_pseudo (H : HeadPreparationHypotheses (L := L) O hO.out P S)
    (σ : Equiv.Perm (Fin n)) : Nonempty (StandardContraction .pseudo A.graphFamily σ) := by
  obtain ⟨D⟩ := tagged_standard_head_output_exists H A.graphFamily σ
  exact ⟨ofTaggedOutput D A.graphFamily_headStart⟩

theorem sharp_pred :
    MixedPred (O := O) (J := L) (P := P) S
      (fun (v : Fin (n + k) → K) (t : Fin (m + 1) → RV0 O) =>
        (v ∘ Fin.castAdd k, t) ∈ A.graphFamily.carrier ∧
          rv O ∘ v ∘ Fin.natAdd n = t ∘ A.graphFamily.select) := by
  have h := (MixedPred.of_set A.graph).comap (Fin.castAdd k) id
  refine (h.and (MixedPred.iInter fun i : Fin k =>
    mixedPred_rv_eq (S := S) (Fin.natAdd n i) (A.graphFamily.select i))).congr fun _ _ =>
      and_congr_right fun _ => ⟨fun h => funext fun i => (h i).symm,
        fun h i => (congrFun h i).symm⟩

/-- The source A♯ with its form recorded as the last RV tag. The last k VF coordinates
range over the leading-term fibers selected by the head start. -/
@[expose] def sharp : MuVFObject M₀ S (n + k) where
  rvArity := m + 1
  carrier := {a | (a .vf ∘ Fin.castAdd k, a .rv) ∈ A.graphFamily.carrier ∧
    rv O ∘ a .vf ∘ Fin.natAdd n = a .rv ∘ A.graphFamily.select}
  definable := (sharp_pred A).to_set
  dimension := vfDimension_le_arity _
  finiteFibers b := by
    refine (A.graphFamily.finiteFibers (b ∘ Fin.castAdd k) (rv O ∘ b ∘ Fin.natAdd n)).subset ?_
    intro t ht
    have h := (IntegrationTCVF.Section4.mem_mixedTuple_image_iff b t).mp ht
    exact ⟨h.1, h.2.symm⟩
  form x := x.val .rv (Fin.last m)
  form_ne_zero x := graphFamily_form_ne_zero A x.property.1
  form_graph := (definableRelation_of_mixedPred_rv
    (Q := fun v t s => ((v ∘ Fin.castAdd k, t) ∈ A.graphFamily.carrier ∧
      rv O ∘ v ∘ Fin.natAdd n = t ∘ A.graphFamily.select) ∧ s = t (Fin.last m))
    (((sharp_pred A).comap id Sum.inl).and
      (MixedPred.eq_rv (Sum.inr 0) (Sum.inl (Fin.last m))))).congr fun _ _ =>
    ⟨fun ⟨h, he⟩ => ⟨h, he⟩, fun ⟨h, he⟩ => ⟨h, he⟩⟩

theorem sharp_isProperInvariantObject {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (h : IsProperInvariant O A.graphFamily.carrier) :
    MuVFObject.IsProperInvariantObject A.sharp := by
  refine isProperInvariantObject_of_const I A.sharp (isProperInvariant_pad h _) ⟨1, one_ne_zero, ?_⟩
  rintro ⟨a, t⟩ ha b - hb
  rw [MuVFObject.formExt_of_mem _ hb, MuVFObject.formExt_of_mem _ ha]
  rfl

variable {kind : SpecialKind} {σ : Equiv.Perm (Fin n)} (C : StandardContraction kind A.graphFamily σ)

/-- The induced form reads the retained graph coordinate on the top-degree component. -/
@[expose] def measured : MuRVObject M₀ S (n + k) where
  toRVObject := C.terminalObject.component (n + k)
  form t := t.val (C.exists_oldTags.choose (Fin.last m))
  form_ne_zero t := by
    have ht : t.val ∈ C.terminalObject.carrier := t.property.1
    rw [← C.contract_image] at ht
    obtain ⟨p, hp, he⟩ := ht
    rw [← he, show C.contract p (C.exists_oldTags.choose (Fin.last m)) = p.2 (Fin.last m)
      from congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)]
    exact graphFamily_form_ne_zero A hp
  form_graph := by
    let U := C.terminalObject.component (n + k)
    let i := C.exists_oldTags.choose (Fin.last m)
    have h := isRVSet_inter (isRVSet_precomp Sum.inl U.definable)
      (isRVSet_eq (S := S) (Sum.inr (0 : Fin 1)) (Sum.inl i))
    change isRVSet M₀ S {a : Fin C.arity ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val = a ∘ Sum.inl ∧ (fun _ : Fin 1 => x.val i) = a ∘ Sum.inr}
    obtain ⟨φ, hφ⟩ := h
    refine ⟨φ, fun a => Iff.trans ?_ (hφ a)⟩
    change (∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧
      (fun _ : Fin 1 => x.val i) = a .rv ∘ Sum.inr) ↔
        a .rv ∘ Sum.inl ∈ U.carrier ∧ a .rv (Sum.inr 0) = a .rv (Sum.inl i)
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨hx ▸ x.property, (congrFun he 0).symm.trans (congrFun hx i)⟩
    · rintro ⟨hx, he⟩
      exact ⟨⟨_, hx⟩, rfl, funext fun j => (Fin.fin_one_eq_zero j ▸ he).symm⟩

/-- The composite on the sharp source changes the original VF coordinates in the given
order, restores their positions, and carries the k head-start lifts unchanged. -/
@[expose] def sharpLift (p : Pt (n + k) (Fin (m + 1))) : Pt (n + k) (Fin C.arity) :=
  let x := (p.1 ∘ Fin.castAdd k, p.2)
  let q := C.lift (x.1 ∘ σ, x.2)
  (Fin.append (q.1 ∘ σ.symm) (p.1 ∘ Fin.natAdd n), q.2 ∘ C.tags)

theorem measured_form (p : Pt n (Fin (m + 1))) (hp : p ∈ A.graphFamily.carrier)
    (t : (A.measured C).carrier) (ht : C.contract p = t.val) :
    (A.measured C).form t = p.2 (Fin.last m) := by
  change t.val (C.exists_oldTags.choose (Fin.last m)) = _
  rw [← ht]
  exact congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)

theorem ContractionRun.terminal_doublyBounded {X : Fam n k} {Y : Fam 0 d} {f}
    (r : ContractionRun .proper X Y f) :
    IsDoublyBoundedRV O (Prod.snd '' X.carrier) →
      IsDoublyBoundedRV O (Prod.snd '' Y.carrier) := by
  induction r with
  | done _ => exact id
  | next h _ ih =>
    intro _
    cases h with
    | proper H => exact ih H.targetProper.doublyBounded

theorem proper_terminal_doublyBounded (D : StandardContraction .proper A.graphFamily σ) :
    IsDoublyBoundedRV O D.terminalObject.carrier := by
  have hsrc := (D.properDomain rfl).doublyBounded
  have hperm : IsDoublyBoundedRV O (Prod.snd '' (A.graphFamily.permuteVF σ).carrier) := by
    refine isDoublyBoundedRV_mono hsrc ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1 ∘ σ.symm, p.2), hp, rfl⟩
  obtain ⟨γ, hγ, hB⟩ := (isDoublyBoundedRV_iff _).mp
    (ContractionRun.terminal_doublyBounded D.run hperm)
  refine (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, fun t ht j => ?_⟩
  change Fin D.arity → RV0 O at t
  change Fin D.arity at j
  have ht' : (Fin.elim0, t ∘ D.tags.symm) ∈ D.terminal.carrier := ht
  have hj := hB _ ⟨_, ht', rfl⟩ (D.tags j)
  change γ ≤ unsignedValue O (t (D.tags.symm (D.tags j))) ∧
    unsignedValue O (t (D.tags.symm (D.tags j))) ≤ γ⁻¹ at hj
  rwa [D.tags.symm_apply_apply] at hj

theorem proper_terminal_label_ne_zero (D : StandardContraction .proper A.graphFamily σ)
    {t : Fin D.arity → RV0 O} (ht : t ∈ D.terminalObject.carrier) (i : Fin D.arity) :
    t i ≠ 0 := by
  obtain ⟨γ, hγ, hB⟩ := (isDoublyBoundedRV_iff _).mp (proper_terminal_doublyBounded A D)
  intro hi
  have h := (hB t ht i).1
  rw [hi, map_zero] at h
  exact hγ (le_antisymm h zero_le)

private theorem measured_doublyBounded (D : StandardContraction .proper A.graphFamily σ) :
    MuRVObject.IsDoublyBounded (A.measured D) ∧ IsDoublyBoundedRV O (A.measured D).carrier := by
  let U := A.measured D
  obtain ⟨δ, hδ, hD⟩ := (isDoublyBoundedRV_iff _).mp (A.proper_terminal_doublyBounded D)
  refine ⟨?_, (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, fun t ht j => hD t ht.1 j⟩⟩
  refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x j => abs_le.mpr ?_⟩
  let y : D.terminalObject.carrier := ⟨x.val, x.property.1⟩
  have hlabel : U.label x j =
      x.val (D.labelIndex ((RVLeObject.support (D.terminalObject.label y)).orderEmbOfFin
        x.property.2 j)) := rfl
  have h := hD x.val x.property.1
    (D.labelIndex ((RVLeObject.support (D.terminalObject.label y)).orderEmbOfFin x.property.2 j))
  constructor
  · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd (U.nonzero x j), hlabel, Units.val_mk0]
    exact h.1
  · rw [Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd (U.nonzero x j), hlabel, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact h.2

theorem measured_lift_isProperInvariantObject {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (D : StandardContraction .proper A.graphFamily σ) :
    MuVFObject.IsProperInvariantObject (MuRVObject.lift (A.measured D)) :=
  MuRVObject.isProperInvariantObject_lift I _ (A.measured_doublyBounded D).1
    (A.measured_doublyBounded D).2

private abbrev taggedGraph {N : ℕ} {I J : Type} (X : Set (Pt N I))
    (f : Pt N I → Pt N J) (v : Fin N ⊕ Fin N → K) (t : I ⊕ J → RV0 O) : Prop :=
  (v ∘ Sum.inl, t ∘ Sum.inl) ∈ X ∧
    f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)

private theorem head_graph {N j : ℕ} {X : Fam (N + 1) j} {Y : Fam N (j + 1)} {f}
    (h : ContractionHead kind X Y f) : MixedPred S (taggedGraph X.carrier f) := by
  cases h with
  | pseudo H =>
    let ρ : ∀ s, SumVariables (MixedVariables (N + 1) X.tags)
        (MixedVariables (N + 1) H.target.tags) s →
        VRVars (Fin (N + 1) ⊕ Fin (N + 1)) (X.tags ⊕ H.target.tags) s
      | .vf => id
      | .rv => id
    exact (X.definable.pullback_relabel (fun
      | .vf => Sum.inl | .rv => Sum.inl)).inter
      (H.liftPoint_definable.pullback_relabel ρ)
  | proper H =>
    refine (H.graph.comap id (Sum.map H.src H.dst)).congr fun v t => ?_
    have ef (q : Y.tags → RV0 O) (r : Y.tags → RV0 O) :
        q ∘ H.dst = r ∘ H.dst ↔ q = r :=
      ⟨fun h => funext fun i => by simpa using congrFun h (H.dst.symm i), fun h => h ▸ rfl⟩
    change ((v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm) ∈ X.carrier ∧
      ((f (v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm)).1,
        (f (v ∘ Sum.inl, (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst) =
        (v ∘ Sum.inr, t ∘ Sum.inr ∘ H.dst)) ↔ _
    have e : (t ∘ Sum.inl ∘ H.src) ∘ H.src.symm = t ∘ Sum.inl := by
      funext i
      exact congrArg (t ∘ Sum.inl) (H.src.apply_symm_apply i)
    rw [e]
    simp only [taggedGraph, Prod.ext_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ef (f (v ∘ Sum.inl, t ∘ Sum.inl)).2 (t ∘ Sum.inr)

private theorem run_graph {N j l : ℕ} {X : Fam N j} {Y : Fam 0 l} {f}
    (h : ContractionRun kind X Y f) : MixedPred S (taggedGraph X.carrier f) := by
  induction h with
  | done X =>
    let := X.finiteTags
    have hv := MixedPred.iInter (S := S) (R := X.tags ⊕ X.tags) fun i : Fin 0 =>
      MixedPred.eq_vf (Sum.inl i) (Sum.inr i)
    have ht := MixedPred.iInter (S := S) (I := Fin 0 ⊕ Fin 0) fun i : X.tags =>
      MixedPred.eq_rv (Sum.inl i) (Sum.inr i)
    let ρ : ∀ s, MixedVariables 0 X.tags s → VRVars (Fin 0 ⊕ Fin 0) (X.tags ⊕ X.tags) s
      | .vf => Sum.inl
      | .rv => Sum.inl
    have hX : MixedPred S (fun (v : Fin 0 ⊕ Fin 0 → K) (t : X.tags ⊕ X.tags → RV0 O) =>
        (v ∘ Sum.inl, t ∘ Sum.inl) ∈ X.carrier) := X.definable.pullback_relabel ρ
    refine (hX.and (hv.and ht)).congr fun v t => ?_
    simp only [taggedGraph, id_eq, Prod.mk.injEq, funext_iff, Function.comp_apply]
  | @next N j l X B Y f g head tail ih =>
    let := B.finiteTags
    let I₀ := Fin (N + 1) ⊕ Fin (N + 1)
    let R₀ := X.tags ⊕ Y.tags
    let vfHead : Fin (N + 1) ⊕ Fin (N + 1) → I₀ :=
      Sum.elim Sum.inl (Fin.cases (Sum.inr 0) (Sum.inl ∘ Fin.succ))
    let rvHead : X.tags ⊕ B.tags → R₀ ⊕ B.tags := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    let vfTail : Fin N ⊕ Fin N → I₀ :=
      Sum.elim (Sum.inl ∘ Fin.succ) (Sum.inr ∘ Fin.succ)
    let rvTail : B.tags ⊕ Y.tags → R₀ ⊕ B.tags := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    have h := ((head_graph head).comap vfHead rvHead).and (ih.comap vfTail rvTail)
    refine ((h.comap (Sum.inl : I₀ → I₀ ⊕ Empty) id).exists_mixed
      (Y := Empty) (Z := B.tags)).congr fun v t => ?_
    let p : Pt (N + 1) X.tags := (v ∘ Sum.inl, t ∘ Sum.inl)
    let q : Pt (N + 1) Y.tags := (v ∘ Sum.inr, t ∘ Sum.inr)
    have e : v ∘ vfHead ∘ Sum.inr = Fin.cons (q.1 0) (p.1 ∘ Fin.succ) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [vfHead, p, q]
    change (∃ _ : Empty → K, ∃ z : B.tags → RV0 O,
      (p ∈ X.carrier ∧ f p = (v ∘ vfHead ∘ Sum.inr, z)) ∧
      ((p.1 ∘ Fin.succ, z) ∈ B.carrier ∧
        g (p.1 ∘ Fin.succ, z) = (q.1 ∘ Fin.succ, q.2))) ↔
      p ∈ X.carrier ∧ consLift f g p = q
    rw [e]
    have keep : ∀ p ∈ X.carrier, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := by
      cases head with
      | pseudo H => exact fun p _ => H.liftPoint_tail p
      | proper H => exact fun p hp => (H.keep p hp).1
    constructor
    · rintro ⟨_, z, ⟨hp, hf⟩, _, hg⟩
      exact ⟨hp, by
        simp only [consLift, contractHead, hf, Fin.cons_zero, Fin.cons_comp_succ, hg]
        exact Prod.ext (Fin.cons_self_tail q.1) rfl⟩
    · rintro ⟨hp, he⟩
      have eh : (f p).1 0 = q.1 0 := congrFun (congrArg Prod.fst he) 0
      have eg : g (contractHead f p) = (q.1 ∘ Fin.succ, q.2) := by
        refine Prod.ext (funext fun i => ?_) ?_
        · exact congrFun (congrArg Prod.fst he) i.succ
        · exact congrArg (fun z : Pt (N + 1) Y.tags => z.2) he
      have hz : contractHead f p ∈ B.carrier :=
        head.image_contractHead.2.subset (mem_image_of_mem _ hp)
      rw [contractHead, keep _ hp] at hz eg
      refine ⟨Empty.elim, (f p).2, ⟨hp, Prod.ext ?_ rfl⟩, hz, eg⟩
      rw [← keep _ hp, ← eh]
      exact (Fin.cons_self_tail (f p).1).symm

private theorem sharpLift_graph : MixedPred S (GraphOn (fromSorted A.sharp.carrier) (A.sharpLift C)) := by
  let N := n + k
  let vf : Fin n ⊕ Fin n → Fin N ⊕ Fin N :=
    Sum.map (Fin.castAdd k ∘ σ) (Fin.castAdd k ∘ σ)
  let rv : A.graphFamily.tags ⊕ C.terminal.tags → Fin (m + 1) ⊕ Fin C.arity :=
    Sum.map id C.tags.symm
  have hg := (run_graph C.run).comap vf rv
  have hD := (MixedPred.of_set A.sharp.definable).comap
    (Sum.inl : Fin N → Fin N ⊕ Fin N) (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin C.arity)
  have hk : MixedPred S (I := Fin N ⊕ Fin N) (R := Fin (m + 1) ⊕ Fin C.arity)
      (fun v _ => ∀ i : Fin k, v (.inl (Fin.natAdd n i)) = v (.inr (Fin.natAdd n i))) :=
    MixedPred.iInter fun _ => MixedPred.eq_vf _ _
  refine (hD.and (hg.and hk)).congr fun v t => ?_
  let p : Pt N (Fin (m + 1)) := (v ∘ Sum.inl, t ∘ Sum.inl)
  let q : Pt N (Fin C.arity) := (v ∘ Sum.inr, t ∘ Sum.inr)
  let x : Pt n A.graphFamily.tags := (p.1 ∘ Fin.castAdd k ∘ σ, p.2)
  let y := C.lift x
  change (p ∈ fromSorted A.sharp.carrier ∧
    (x ∈ (A.graphFamily.permuteVF σ).carrier ∧
      y = (q.1 ∘ Fin.castAdd k ∘ σ, q.2 ∘ C.tags.symm)) ∧
    (∀ i : Fin k, p.1 (Fin.natAdd n i) = q.1 (Fin.natAdd n i))) ↔
    p ∈ fromSorted A.sharp.carrier ∧ A.sharpLift C p = q
  constructor
  · rintro ⟨hp, ⟨_, he⟩, hk⟩
    refine ⟨hp, Prod.ext ?_ ?_⟩
    · change Fin.append (y.1 ∘ σ.symm) (p.1 ∘ Fin.natAdd n) = q.1
      rw [he]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [Function.comp_def]
      · simpa only [Fin.append_right, Function.comp_apply] using hk i
    · change y.2 ∘ C.tags = q.2
      rw [he]
      funext i
      simp
  · rintro ⟨hp, he⟩
    refine ⟨hp, ⟨?_, Prod.ext ?_ ?_⟩, fun i => ?_⟩
    · have h := hp.1
      change ((p.1 ∘ Fin.castAdd k ∘ σ) ∘ σ.symm, p.2) ∈ A.graphFamily.carrier
      simpa [Function.comp_def] using h
    · funext i
      simpa [sharpLift, Function.comp_def, y, x] using
        congrFun (congrArg Prod.fst he) (Fin.castAdd k (σ i))
    · funext i
      simpa [sharpLift, Function.comp_def, y, x] using
        congrFun (congrArg Prod.snd he) (C.tags.symm i)
    · simpa only [sharpLift, Fin.append_right, Function.comp_apply] using
        congrFun (congrArg Prod.fst he) (Fin.natAdd n i)

private theorem sharpLift_injOn : InjOn (A.sharpLift C) (fromSorted A.sharp.carrier) := by
  intro p hp q hq h
  let xp : Pt n A.graphFamily.tags := (p.1 ∘ Fin.castAdd k ∘ σ, p.2)
  let xq : Pt n A.graphFamily.tags := (q.1 ∘ Fin.castAdd k ∘ σ, q.2)
  have hxp : xp ∈ (A.graphFamily.permuteVF σ).carrier := by
    change (p.1 ∘ Fin.castAdd k ∘ σ ∘ σ.symm, p.2) ∈ A.graphFamily.carrier
    simpa [Function.comp_def] using hp.1
  have hxq : xq ∈ (A.graphFamily.permuteVF σ).carrier := by
    change (q.1 ∘ Fin.castAdd k ∘ σ ∘ σ.symm, q.2) ∈ A.graphFamily.carrier
    simpa [Function.comp_def] using hq.1
  have hL : C.lift xp = C.lift xq := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simpa [sharpLift, xp, xq, Function.comp_def] using
        congrFun (congrArg Prod.fst h) (Fin.castAdd k (σ i))
    · simpa [sharpLift, xp, xq, Function.comp_def] using
        congrFun (congrArg Prod.snd h) (C.tags.symm j)
  have hX := C.run.injOn hxp hxq hL
  refine Prod.ext (funext fun i => ?_) (show xp.2 = xq.2 from congrArg Prod.snd hX)
  refine Fin.addCases (motive := fun i => p.1 i = q.1 i) (fun i => ?_) (fun j => ?_) i
  · simpa [xp, xq, Function.comp_def] using
      congrFun (congrArg Prod.fst hX) (σ.symm i)
  · simpa only [sharpLift, Fin.append_right, Function.comp_apply] using
      congrFun (congrArg Prod.fst h) (Fin.natAdd n j)

theorem sharpLift_image :
    A.sharpLift C '' fromSorted A.sharp.carrier =
      {q | q.2 ∈ C.terminalObject.carrier ∧ q.2 ∘ C.labelIndex = rv O ∘ q.1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    let x : Pt n A.graphFamily.tags := (p.1 ∘ Fin.castAdd k ∘ σ, p.2)
    have hx : x ∈ (A.graphFamily.permuteVF σ).carrier := by
      change (p.1 ∘ Fin.castAdd k ∘ σ ∘ σ.symm, p.2) ∈ A.graphFamily.carrier
      simpa [Function.comp_def] using hp.1
    have h := (Set.ext_iff.mp C.run.lift_image (C.lift x)).mp (mem_image_of_mem _ hx)
    refine ⟨C.contract_image.subset (mem_image_of_mem _ hp.1), funext fun i => ?_⟩
    refine Fin.addCases (motive := fun i =>
      (A.sharpLift C p).2 (C.labelIndex i) = rv O ((A.sharpLift C p).1 i))
      (fun i => ?_) (fun j => ?_) i
    · simpa [sharpLift, StandardContraction.labelIndex, RetainedFieldFamily.terminalSelect,
        Function.comp_def, x] using (h.2 (σ.symm i)).symm
    · have e := (C.run.selected hx j).trans (congrFun hp.2 j).symm
      simpa [sharpLift, StandardContraction.labelIndex, RetainedFieldFamily.terminalSelect,
        Function.comp_def, x] using e
  · rintro ⟨hq, hl⟩
    let y : Pt n C.terminal.tags := (q.1 ∘ Fin.castAdd k ∘ σ, q.2 ∘ C.tags.symm)
    have hy : y ∈ C.lift '' (A.graphFamily.permuteVF σ).carrier := by
      apply (Set.ext_iff.mp C.run.lift_image y).mpr
      refine ⟨hq, fun i => ?_⟩
      simpa [y, StandardContraction.labelIndex, RetainedFieldFamily.terminalSelect,
        Function.comp_def] using (congrFun hl (Fin.castAdd k (σ i))).symm
    obtain ⟨x, hx, he⟩ := hy
    let p : Pt (n + k) (Fin (m + 1)) :=
      (Fin.append (x.1 ∘ σ.symm) (q.1 ∘ Fin.natAdd n), x.2)
    have ep : p.1 ∘ Fin.castAdd k ∘ σ = x.1 := by
      funext i
      simp [p, Function.comp_def]
    refine ⟨p, ⟨?_, funext fun i => ?_⟩, ?_⟩
    · change (p.1 ∘ Fin.castAdd k, p.2) ∈ A.graphFamily.carrier
      have hx' : (x.1 ∘ σ.symm, x.2) ∈ A.graphFamily.carrier := hx
      have ep' : p.1 ∘ Fin.castAdd k = x.1 ∘ σ.symm := by
        funext i
        simp [p]
      rw [ep']
      exact hx'
    · have e := C.run.selected hx i
      rw [he] at e
      have el := congrFun hl (Fin.natAdd n i)
      simp only [Function.comp_apply, StandardContraction.labelIndex, Fin.addCases_right] at el
      change rv O (p.1 (Fin.natAdd n i)) = p.2 (A.graphFamily.select i)
      have ei : p.1 (Fin.natAdd n i) = q.1 (Fin.natAdd n i) := by simp [p]
      rw [ei]
      exact el.symm.trans e
    · let z : Pt n A.graphFamily.tags := (p.1 ∘ Fin.castAdd k ∘ σ, p.2)
      have hz : z = x := Prod.ext ep rfl
      change (Fin.append ((C.lift z).1 ∘ σ.symm) (p.1 ∘ Fin.natAdd n),
        (C.lift z).2 ∘ C.tags) = q
      rw [hz, he]
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · refine Fin.addCases (motive := fun i => _ = q.1 i) (fun i => ?_) (fun i => ?_) i
        · simp [y, Function.comp_def]
        · simp [p, Function.comp_def]
      · simp [y, Function.comp_def]

private theorem measured_label (t : (A.measured C).carrier) :
    (A.measured C).label t = t.val ∘ C.labelIndex := by
  classical
  let s := RVLeObject.support (t.val ∘ C.labelIndex)
  have hcard : s.card = n + k := t.property.2
  have hs : s = Finset.univ := s.eq_univ_of_card (by simpa only [Fintype.card_fin] using hcard)
  have he := Finset.orderEmbOfFin_unique (f := id) hcard
    (fun i => by simp [hs]) strictMono_id
  exact congrArg (fun e : Fin (n + k) → Fin (n + k) => t.val ∘ C.labelIndex ∘ e) he.symm

private theorem mem_measured_lift (q : Pt (n + k) (Fin C.arity)) :
    q ∈ fromSorted (MuRVObject.lift (A.measured C)).carrier ↔
      (q.2 ∈ C.terminalObject.carrier ∧ q.2 ∘ C.labelIndex = rv O ∘ q.1) ∧
      (∀ i, q.1 i ≠ 0) := by
  refine (MuRVObject.mem_lift_iff (A.measured C) (mixedPoint q.1 q.2)).trans ?_
  change (∃ ht : q.2 ∈ (A.measured C).carrier,
    (A.measured C).label ⟨q.2, ht⟩ = rv O ∘ q.1) ↔ _
  constructor
  · rintro ⟨ht, hl⟩
    refine ⟨⟨ht.1, (A.measured_label C ⟨q.2, ht⟩).symm.trans hl⟩, fun i hi => ?_⟩
    have hn := (A.measured C).nonzero ⟨q.2, ht⟩ i
    refine hn ((congrFun hl i).trans ?_)
    change rv O (q.1 i) = 0
    rw [hi, map_zero]
  · rintro ⟨⟨ht, hl⟩, hn⟩
    have hsup : RVLeObject.support (rv O ∘ q.1) = Finset.univ :=
      RVLeObject.support_eq_univ fun i => (rv_eq_zero_iff O).not.mpr (hn i)
    have ht' : q.2 ∈ (A.measured C).carrier := ⟨ht, by
      change (RVLeObject.support (q.2 ∘ C.labelIndex)).card = n + k
      rw [hl, hsup, Finset.card_univ, Fintype.card_fin]⟩
    exact ⟨ht', (A.measured_label C ⟨q.2, ht'⟩).trans hl⟩

theorem proper_sharpLift_image (D : StandardContraction .proper A.graphFamily σ) :
    A.sharpLift D '' fromSorted A.sharp.carrier =
      fromSorted (MuRVObject.lift (A.measured D)).carrier := by
  rw [A.sharpLift_image D]
  refine Set.ext fun q => ⟨fun h => (A.mem_measured_lift D q).mpr ⟨h, ?_⟩,
    fun h => ((A.mem_measured_lift D q).mp h).1⟩
  intro i hi
  have he : q.2 (D.labelIndex i) = rv O (q.1 i) := congrFun h.2 i
  rw [hi, map_zero] at he
  exact A.proper_terminal_label_ne_zero D h.1 _ he

private theorem run_sub_eq {N j l : ℕ} {X : Fam N j} {Y : Fam 0 l} {f}
    (h : ContractionRun kind X Y f) {p q : Pt N X.tags}
    (hp : p ∈ X.carrier) (hq : q ∈ X.carrier) (ht : (f p).2 = (f q).2)
    (c : Fin N) (ha : ∀ i, c < i → p.1 i = q.1 i) (i : Fin N) (hi : c ≤ i) :
    (f p).1 i - (f q).1 i = p.1 i - q.1 i := by
  induction h with
  | done => rfl
  | @next N j l X B Y f g head tail ih =>
    have hcp : contractHead f p ∈ B.carrier :=
      head.image_contractHead.2.subset (mem_image_of_mem _ hp)
    have hcq : contractHead f q ∈ B.carrier :=
      head.image_contractHead.2.subset (mem_image_of_mem _ hq)
    have keep : ∀ x ∈ X.carrier, (f x).1 ∘ Fin.succ = x.1 ∘ Fin.succ := by
      cases head with
      | pseudo H => exact fun x _ => H.liftPoint_tail x
      | proper H => exact fun x hx => (H.keep x hx).1
    have hgp : (g (contractHead f p)).2 = (g (contractHead f q)).2 := ht
    obtain ⟨old, hold⟩ := tail.oldTags
    have hft : (f p).2 = (f q).2 := by
      change (contractHead f p).2 = (contractHead f q).2
      rw [← hold _ hcp, ← hold _ hcq, hgp]
    revert ha hi
    refine Fin.cases (motive := fun c => (∀ j, c < j → p.1 j = q.1 j) →
      c ≤ i → _) (fun ha _ => ?_) (fun c ha hi => ?_) c
    · have htail : p.1 ∘ Fin.succ = q.1 ∘ Fin.succ :=
        funext fun j => ha j.succ j.succ_pos
      refine Fin.cases (motive := fun i =>
        (consLift f g p).1 i - (consLift f g q).1 i = p.1 i - q.1 i) ?_ (fun j => ?_) i
      · exact head.head_sub_eq p hp q hq htail hft
      · have e : contractHead f p = contractHead f q := Prod.ext
          ((keep p hp).trans (htail.trans (keep q hq).symm)) hft
        have hj : p.1 j.succ = q.1 j.succ := congrFun htail j
        simp [consLift, e, hj]
    · refine Fin.cases (motive := fun i => c.succ ≤ i →
        (consLift f g p).1 i - (consLift f g q).1 i = p.1 i - q.1 i)
        (fun h => (c.succ_pos.not_ge h).elim) (fun j hj => ?_) i hi
      have h := ih hcp hcq hgp c (fun l hl => by
        change ((f p).1 ∘ Fin.succ) l = ((f q).1 ∘ Fin.succ) l
        rw [keep p hp, keep q hq]
        exact ha l.succ (by simpa using hl)) j (by simpa using hj)
      change _ = ((f p).1 ∘ Fin.succ) j - ((f q).1 ∘ Fin.succ) j at h
      rw [keep p hp, keep q hq] at h
      exact h

private theorem sharpLift_jacobian_eq_one {a : Fin (n + k) → K} {t : Fin (m + 1) → RV0 O}
    {U : Set (Fin (n + k) → K)} (hU : IsOpen U) (haU : a ∈ U)
    (h : ∀ b ∈ U, (b, t) ∈ fromSorted A.sharp.carrier ∧
      (A.sharpLift C (b, t)).2 = (A.sharpLift C (a, t)).2)
    {J : K} (hJ : HasVFJacobianAt (fun b => (A.sharpLift C (b, t)).1) a J) : J = 1 := by
  classical
  have : OrderTopology K := ⟨rfl⟩
  let e : Equiv.Perm (Fin (n + k)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin k))).trans finSumFinEquiv)
  have eL (i : Fin n) : e (Fin.castAdd k i) = Fin.castAdd k (σ i) := by simp [e]
  have eR (i : Fin k) : e (Fin.natAdd n i) = Fin.natAdd n i := by simp [e]
  let g := fun b : Fin (n + k) → K => (A.sharpLift C (b, t)).1
  let x (b : Fin (n + k) → K) : Pt n A.graphFamily.tags := (b ∘ Fin.castAdd k ∘ σ, t)
  have mem (b) (hb : b ∈ U) : x b ∈ (A.graphFamily.permuteVF σ).carrier := by
    change (b ∘ Fin.castAdd k ∘ σ ∘ σ.symm, t) ∈ A.graphFamily.carrier
    have hb' : (b ∘ Fin.castAdd k, t) ∈ A.graphFamily.carrier := (h b hb).1.1
    simpa [Function.comp_def] using hb'
  have tags (b) (hb : b ∈ U) : (C.lift (x b)).2 = (C.lift (x a)).2 := by
    funext j
    simpa [x, sharpLift, Function.comp_def] using congrFun (h b hb).2 (C.tags.symm j)
  have gL (b) (i : Fin n) : g b (e (Fin.castAdd k i)) = (C.lift (x b)).1 i := by
    simp [g, eL, x, sharpLift, Function.comp_def]
  have gR (b) (i : Fin k) : g b (e (Fin.natAdd n i)) = b (e (Fin.natAdd n i)) := by
    simp [g, eR, sharpLift]
  have split (i : Fin (n + k)) :
      (∃ l : Fin n, i = Fin.castAdd k l) ∨ (∃ l : Fin k, i = Fin.natAdd n l) :=
    Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) i
  have heq (i j : Fin (n + k)) (hij : j ≤ i) (s : K)
      (hs : Function.update a (e j) s ∈ U) :
      g (Function.update a (e j) s) (e i) - g a (e i) =
        Function.update a (e j) s (e i) - a (e i) := by
    let b := Function.update a (e j) s
    change g b (e i) - g a (e i) = b (e i) - a (e i)
    rcases split i with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rcases split j with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hcl : c ≤ l := by
          change j.val ≤ l.val at hij
          simpa [hc] using hij
        have htail (r : Fin n) (hr : c < r) : (x b).1 r = (x a).1 r := by
          change b (Fin.castAdd k (σ r)) = a (Fin.castAdd k (σ r))
          have hrj : Fin.castAdd k r ≠ j := fun q =>
            hr.ne (Fin.castAdd_injective n k (hc.symm.trans q.symm))
          simpa only [b, ← eL] using Function.update_of_ne (e.injective.ne hrj) s a
        rw [gL, gL, eL]
        exact run_sub_eq C.run (mem b hs) (mem a haU) (tags b hs) c htail l hcl
      · change j.val ≤ l.val at hij
        simp [hc] at hij
        omega
    · rw [gR, gR]
  obtain ⟨D, hD, rfl⟩ := hJ
  have hentry (i j : Fin (n + k)) (hij : j ≤ i) :
      D (e i) (e j) = if i = j then 1 else 0 := by
    have hcont : Continuous fun s : K => Function.update a (e j) s :=
      continuous_const.update _ continuous_id
    have hNear : ∀ᶠ s in nhds (a (e j)), Function.update a (e j) s ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds haU)
    have he := hNear.mono fun s hs => heq i j hij s hs
    have hd := hD (e i) (e j)
    change HasOrderDerivativeAt (fun s => g (Function.update a (e j) s) (e i))
      (a (e j)) _ at hd
    by_cases hij' : i = j
    · subst i
      simp only [ite_true]
      have hD' : HasOrderDerivativeAt
          (fun s => s + (g a (e j) - a (e j))) (a (e j)) 1 := by
        simpa [add_comm] using (hasOrderDerivativeAt_id (a (e j))).affine_change
          1 1 0 (g a (e j) - a (e j)) one_ne_zero one_ne_zero
      exact (hasOrderDerivativeAt_congr_nhds hd (he.mono fun s hs => by
        simp only [Function.update_self] at hs
        linarith)).unique hD'
    · simp only [hij', ite_false]
      exact (hasOrderDerivativeAt_congr_nhds hd (he.mono fun s hs => by
        simp only [Function.update_of_ne (e.injective.ne hij'), sub_self, sub_eq_zero] at hs
        exact hs)).unique (hasOrderDerivativeAt_const (g a (e i)) (a (e j)))
  rw [← Matrix.det_submatrix_equiv_self e D, Matrix.det_of_isUpperTriangular
    (M := D.submatrix e e) (fun i j hlt => by
      exact (hentry i j hlt.le).trans (ite_eq_right hlt.ne.symm))]
  simp only [Matrix.submatrix_apply, fun i => hentry i i le_rfl, ite_true, Finset.prod_const_one]

private theorem sharpLift_essential (I : VFDimensionInputs S) :
    ∃ E : EssentialBijection (M := M₀) (S := S) (n + k)
        A.sharp.carrier (MuRVObject.lift (A.measured C)).carrier,
      E.range = (MuRVObject.lift (A.measured C)).carrier ∧
      ∀ x : E.domain, mixedTuple (E.equiv x).val = A.sharpLift C (mixedTuple x.val) := by
  classical
  let B := MuRVObject.lift (A.measured C)
  let R := toSorted (A.sharpLift C '' fromSorted A.sharp.carrier)
  have hR : SortedDefinableOver M₀ S.carrier R := (mixedPred_image (A.sharpLift_graph C)).to_set
  have hBR : B.carrier ⊆ R := fun q hq => by
    change (q .vf, q .rv) ∈ A.sharpLift C '' fromSorted A.sharp.carrier
    rw [A.sharpLift_image C]
    exact ((A.mem_measured_lift C _).mp hq).1
  have hsmall : VFDimLT (R \ B.carrier) (n + k) := vfDimLT_zero_locus.mono fun q ⟨hq, hqB⟩ => by
    change (q .vf, q .rv) ∈ A.sharpLift C '' fromSorted A.sharp.carrier at hq
    rw [A.sharpLift_image C] at hq
    by_contra h
    exact hqB ((A.mem_measured_lift C _).mpr ⟨hq, fun i hi => h ⟨i, hi⟩⟩)
  let E := IntegrationTCVF.Section4.EssentialBijection.ofInjOn mem_fromSorted_iff (fun _ => Iff.rfl)
    A.sharp.definable hR (A.sharpLift_injOn C) rfl (A.sharpLift_graph C)
  let T := restrictionEssentialBijection B.definable hBR hsmall
  let F := E.comp I A.sharp.definable hR B.definable T
  refine ⟨F, Subset.antisymm F.range_subset (fun q hq => ?_), fun _ => rfl⟩
  exact ⟨hq, hBR hq⟩

/-- The lift represents a morphism of μVF[n + k] on its essential domain. -/
theorem lift_hom (I : MuVFInputs S) :
    ∃ f : A.sharp.Hom (MuRVObject.lift (A.measured C)),
      f.toEssential.range = (MuRVObject.lift (A.measured C)).carrier ∧ ∀ x : f.toEssential.domain,
      mixedTuple (f.toEssential.equiv x).val = A.sharpLift C (mixedTuple x.val) := by
  obtain ⟨E, hE, hmap⟩ := A.sharpLift_essential C I.toVFDimensionInputs
  obtain ⟨V, hV, hVk, hreg⟩ := I.reg E
  have hJ : IntegrationTCVF.Section4.EssentialBijection.JacobianOne E := by
    refine ⟨V, hV, hVk, fun x hx => ?_⟩
    obtain ⟨M, -, hJ⟩ := EssentialBijection.hasVFJacobian_of_isRegularAt E (hreg x hx)
    refine ⟨M.det, hJ, ?_⟩
    have hJone : M.det = 1 := by
      obtain ⟨U, g, hU, hxU, hval, hJg⟩ := hJ
      have hval' b (hb : b ∈ U) :
          (b, x.val .rv) ∈ fromSorted A.sharp.carrier ∧
          (A.sharpLift C (b, x.val .rv)).2 = (A.sharpLift C (mixedTuple x.val)).2 ∧
          (A.sharpLift C (b, x.val .rv)).1 = g b := by
        obtain ⟨hd, ht, hg⟩ := hval b hb
        have hm := hmap ⟨_, hd⟩
        exact ⟨E.domain_subset hd, (congrArg Prod.snd hm).symm.trans
          (ht.trans (congrArg Prod.snd (hmap x))), (congrArg Prod.fst hm).symm.trans hg⟩
      refine A.sharpLift_jacobian_eq_one C hU hxU
        (fun b hb => ⟨(hval' b hb).1, (hval' b hb).2.1⟩) ?_
      obtain ⟨M', hM', he⟩ := hJg
      exact ⟨M', fun i j => hasOrderDerivativeAt_partial_congr hU hxU
        (fun b hb => (hval' b hb).2.2.symm) (hM' i j), he⟩
    simp [hJone]
  refine ⟨⟨E, hJ.preserves (rv O) (map_one (rv O)) ?_⟩, hE, hmap⟩
  intro x
  let p : Pt n (Fin (m + 1)) := (x.val .vf ∘ Fin.castAdd k, x.val .rv)
  let y := E.equiv x
  let hy := E.range_subset y.property
  let t := ObjectLift.tag (A.measured C).toRVObject ⟨y.val, hy⟩
  have hx : x.val ∈ A.sharp.carrier := E.domain_subset x.property
  have hp : p ∈ A.graphFamily.carrier := hx.1
  have he : C.contract p = t.val :=
    (congrArg Prod.snd (hmap x)).symm.trans
      (ObjectLift.tag_val (A.measured C).toRVObject ⟨y.val, hy⟩).symm
  exact (A.measured_form C p hp t he).symm

private def diamondStepOfUnimodular {l : ℕ} {X Y : MuVFObject M₀ S l}
    {f : Pt l (Fin X.rvArity) → Pt l (Fin Y.rvArity)}
    (hunary : IsUnaryStepOn (fromSorted X.carrier) f)
    (hbij : BijOn f (fromSorted X.carrier) (fromSorted Y.carrier))
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted X.carrier) f))
    (hcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom (fromSorted X.carrier) f s t))
    (hcov : IsProperCovariant (L := L) O P (fromSorted X.carrier) f)
    (hjac : ∀ x ∈ fromSorted X.carrier, ∀ J : K,
      HasVFJacobianAt (fun a => (f (a, x.2)).1) x.1 J → J = 1)
    (hform : ∀ x ∈ fromSorted X.carrier, MuVFObject.formExt X x = MuVFObject.formExt Y (f x)) :
    DiamondStep X Y where
  map := f
  unary := hunary
  injOn := hbij.injOn
  image := hbij.image_eq
  graph := hgraph
  cont := hcont
  covariant := hcov
  jacobian := by
    refine ⟨∅, sortedDefinableOver_empty, vfDimLT_empty l, fun x hx _ J hJ => ?_⟩
    have hx' : (x .vf, x .rv) ∈ fromSorted X.carrier := (mem_fromSorted_iff x).mp hx
    rw [hjac _ hx' J hJ, map_one]
    exact (hform _ hx').trans (mul_one (M := RV0 O) _).symm

private def packCarrier {l r : ℕ} (X : Fam n k) (e : Fin n ⊕ Fin k ≃ Fin l)
    (tags : Fin r ≃ X.tags) : Set (Pt l (Fin r)) :=
  {p | (p.1 ∘ e ∘ Sum.inl, p.2 ∘ tags.symm) ∈ X.carrier ∧
    ∀ i : Fin k, rv O (p.1 (e (.inr i))) = p.2 (tags.symm (X.select i))}

private theorem packCarrier_pred {l r : ℕ} (X : Fam n k) (e : Fin n ⊕ Fin k ≃ Fin l)
    (tags : Fin r ≃ X.tags) :
    MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ packCarrier X e tags) := by
  have hX : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a,t) ∈ X.carrier) := X.definable
  exact (hX.comap (e ∘ Sum.inl) tags.symm).and
    (MixedPred.iInter fun i : Fin k =>
      (mixedPred_rv_eq (S := S) (e (.inr i)) (tags.symm (X.select i))).congr
        fun _ _ => eq_comm)

private theorem packCarrier_finite {l r : ℕ} (X : Fam n k) (e : Fin n ⊕ Fin k ≃ Fin l)
    (tags : Fin r ≃ X.tags) (a : Fin l → K) :
    {t | (a, t) ∈ packCarrier X e tags}.Finite := by
  let q (t : X.tags → RV0 O) := t ∘ tags
  refine ((X.finiteFibers (a ∘ e ∘ Sum.inl) (fun i => rv O (a (e (.inr i))))).image q).subset ?_
  intro t ht
  refine ⟨t ∘ tags.symm, ⟨ht.1, funext fun i => (ht.2 i).symm⟩, ?_⟩
  exact funext fun i => congrArg t (tags.symm_apply_apply i)

private def packObj {l r : ℕ} (X : Fam n k) (e : Fin n ⊕ Fin k ≃ Fin l)
    (tags : Fin r ≃ X.tags) (w : X.tags)
    (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) : MuVFObject M₀ S l where
  rvArity := r
  carrier := {a | mixedTuple a ∈ packCarrier X e tags}
  definable := (packCarrier_pred X e tags).to_set
  dimension := vfDimension_le_arity _
  finiteFibers a := (packCarrier_finite X e tags a).subset fun t ht =>
    (IntegrationTCVF.Section4.mem_mixedTuple_image_iff a t).mp ht
  form p := p.val .rv (tags.symm w)
  form_ne_zero p := hnz _ p.property.1
  form_graph := (definableRelation_of_mixedPred_rv
    (Q := fun a t z => (a,t) ∈ packCarrier X e tags ∧ z = t (tags.symm w))
    (((packCarrier_pred X e tags).comap id Sum.inl).and
      (MixedPred.eq_rv (Sum.inr 0) (Sum.inl (tags.symm w))))).congr
        fun _ _ => ⟨fun ⟨h, he⟩ => ⟨h, he⟩, fun ⟨h, he⟩ => ⟨h, he⟩⟩

private theorem packCarrier_proper {l r : ℕ} (X : Fam n k) (e : Fin n ⊕ Fin k ≃ Fin l)
    (tags : Fin r ≃ X.tags) (hX : IsProperInvariant O X.carrier) :
    IsProperInvariant O (packCarrier X e tags) := by
  let j : Fin (n + k) ≃ Fin l := finSumFinEquiv.symm.trans e
  let map (p : Pt l (Fin r)) := (p.1 ∘ j, p.2 ∘ tags.symm)
  let Z : Set (Pt (n + k) X.tags) := {p | (p.1 ∘ Fin.castAdd k, p.2) ∈ X.carrier ∧
    rv O ∘ p.1 ∘ Fin.natAdd n = p.2 ∘ X.select}
  have hm (p : Pt l (Fin r)) : map p ∈ Z ↔ p ∈ packCarrier X e tags := by
    have hl (i : Fin n) : j (Fin.castAdd k i) = e (.inl i) := by simp [j]
    have hr (i : Fin k) : j (Fin.natAdd n i) = e (.inr i) := by simp [j]
    have he : (p.1 ∘ j) ∘ Fin.castAdd k = p.1 ∘ e ∘ Sum.inl :=
      funext fun i => congrArg p.1 (hl i)
    change (((p.1 ∘ j) ∘ Fin.castAdd k, p.2 ∘ tags.symm) ∈ X.carrier ∧
      (rv O ∘ (p.1 ∘ j) ∘ Fin.natAdd n = (p.2 ∘ tags.symm) ∘ X.select)) ↔
        ((p.1 ∘ e ∘ Sum.inl, p.2 ∘ tags.symm) ∈ X.carrier ∧
          ∀ i : Fin k, rv O (p.1 (e (.inr i))) = p.2 (tags.symm (X.select i)))
    rw [he]
    exact and_congr_right fun _ => ⟨fun h i =>
      (congrArg (fun u => rv O (p.1 u)) (hr i).symm).trans (congrFun h i),
        fun h => funext fun i =>
        (congrArg (fun u => rv O (p.1 u)) (hr i)).trans (h i)⟩
  have hz := isProperInvariant_pad hX X.select
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp hz.bounded
    refine (isBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    have h := hb _ ⟨map p, (hm p).mpr hp, rfl⟩ (j.symm i)
    change O.valuation (p.1 (j (j.symm i))) ≤ γ at h
    rw [j.apply_symm_apply] at h
    exact h
  · obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp hz.doublyBounded
    refine (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    have h := hb _ ⟨map p, (hm p).mpr hp, rfl⟩ (tags i)
    change γ ≤ unsignedValue O (p.2 (tags.symm (tags i))) ∧
      unsignedValue O (p.2 (tags.symm (tags i))) ≤ γ⁻¹ at h
    rwa [tags.symm_apply_apply] at h
  · obtain ⟨γ, hγ, hrad⟩ := hz.radius
    refine ⟨γ, hγ, fun t => isInvariant_iff.mpr fun a b hab => ?_⟩
    change (a,t) ∈ packCarrier X e tags ↔ (b,t) ∈ packCarrier X e tags
    rw [← hm, ← hm]
    exact (isInvariant_iff.mp (hrad (t ∘ tags.symm))) (a ∘ j) (b ∘ j) (fun i => hab (j i))

private theorem packObj_proper {l r : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (X : Fam n k) (e : Fin n ⊕ Fin k ≃ Fin l)
    (tags : Fin r ≃ X.tags) (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0)
    (hX : IsProperInvariant O X.carrier) :
    MuVFObject.IsProperInvariantObject (packObj X e tags w hnz) := by
  refine isProperInvariantObject_of_const Icov _ (packCarrier_proper X e tags hX)
    ⟨1, one_ne_zero, ?_⟩
  rintro ⟨a,t⟩ ha b - hb
  rw [MuVFObject.formExt_of_mem _ hb, MuVFObject.formExt_of_mem _ ha]
  rfl

private def carryHead (e : Fin (n+1) ⊕ Fin k ≃ Fin d) : Fin n ⊕ Fin (k+1) ≃ Fin d :=
  (show Fin n ⊕ Fin (k+1) ≃ Fin (n+1) ⊕ Fin k from
    { toFun := Sum.elim (Sum.inl ∘ Fin.succ) (Fin.lastCases (.inl 0) Sum.inr)
      invFun := Sum.elim (Fin.cases (.inr (Fin.last k)) Sum.inl) (Sum.inr ∘ Fin.castSucc)
      left_inv := by
        intro i
        rcases i with i | i
        · rfl
        · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := by
        intro i
        rcases i with i | i
        · refine Fin.cases ?_ (fun j => ?_) i <;> simp
        · simp }).trans e

private theorem carryHead_left (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (i : Fin n) :
    carryHead e (.inl i) = e (.inl i.succ) := rfl

private theorem carryHead_right (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (i : Fin k) :
    carryHead e (.inr (Fin.castSucc i)) = e (.inr i) := by
  simp [carryHead]

private theorem carryHead_last (e : Fin (n+1) ⊕ Fin k ≃ Fin d) :
    carryHead e (.inr (Fin.last k)) = e (.inl 0) := by
  simp [carryHead]

private def packHeadMap {r s : ℕ} {X : Fam (n+1) k} {Y : Fam n (k+1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    (f : Pt (n+1) X.tags → Pt (n+1) Y.tags) (p : Pt d (Fin r)) : Pt d (Fin s) :=
  let q := f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)
  (Function.update p.1 (e (.inl 0)) (q.1 0), q.2 ∘ dst)


private theorem packHeadMap_active {kind : SpecialKind} {r s : ℕ} {X : Fam (n + 1) k} {Y : Fam n (k + 1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    {f : Pt (n+1) X.tags → Pt (n+1) Y.tags} (H : ContractionHead kind X Y f)
    {p : Pt d (Fin r)} (hp : p ∈ packCarrier X e src) :
    ((packHeadMap e src dst f p).1 ∘ e ∘ Sum.inl,
      (packHeadMap e src dst f p).2 ∘ dst.symm) = f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm) := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Function.update_self _ _ _
    · have hne : e (.inl j.succ) ≠ e (.inl 0) :=
        fun h => Fin.succ_ne_zero j (Sum.inl.inj (e.injective h))
      have keep : ∀ p ∈ X.carrier, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := by
        cases H with
        | pseudo H => exact fun p _ => H.liftPoint_tail p
        | proper H => exact fun p hp => (H.keep p hp).1
      have hkeep := congrFun (keep _ hp.1) j
      exact (Function.update_of_ne hne _ _).trans hkeep.symm
  · exact funext fun i => congrArg ((f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).2)
      (dst.apply_symm_apply i)

private theorem packHeadMap_frozen {r s : ℕ} {X : Fam (n+1) k} {Y : Fam n (k+1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    (f : Pt (n+1) X.tags → Pt (n+1) Y.tags) (p : Pt d (Fin r)) (i : Fin k) :
    (packHeadMap e src dst f p).1 (e (.inr i)) = p.1 (e (.inr i)) :=
  Function.update_of_ne (fun h => Sum.inr_ne_inl (e.injective h)) _ _

private theorem packHeadMap_bij {kind : SpecialKind} {r s : ℕ} {X : Fam (n + 1) k} {Y : Fam n (k + 1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    {f : Pt (n+1) X.tags → Pt (n+1) Y.tags} (H : ContractionHead kind X Y f) :
    BijOn (packHeadMap e src dst f) (packCarrier X e src) (packCarrier Y (carryHead e) dst) := by
  classical
  obtain ⟨old, hkeep, hselect⟩ := H.oldTags
  let g := packHeadMap e src dst f
  have hactive (p) (hp : p ∈ packCarrier X e src) :
      (g p).1 ∘ e ∘ Sum.inl = (f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).1 :=
    congrArg Prod.fst (packHeadMap_active e src dst H hp)
  have htags (p) (hp : p ∈ packCarrier X e src) :
      (g p).2 ∘ dst.symm = (f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).2 :=
    congrArg Prod.snd (packHeadMap_active e src dst H hp)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    let x : Pt (n+1) X.tags := (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)
    have hx : f x ∈ f '' X.carrier := mem_image_of_mem f hp.1
    rw [H.lift_image] at hx
    change ((g p).1 ∘ carryHead e ∘ Sum.inl, (g p).2 ∘ dst.symm) ∈ Y.carrier ∧
      ∀ i : Fin (k+1), rv O ((g p).1 (carryHead e (.inr i))) =
        (g p).2 (dst.symm (Y.select i))
    have he : (g p).1 ∘ carryHead e ∘ Sum.inl = (f x).1 ∘ Fin.succ :=
      funext fun i => congrFun (hactive p hp) i.succ
    refine ⟨?_, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · rw [he, htags p hp]
      exact hx.1
    · rw [carryHead_last]
      exact (congrArg (rv O) (congrFun (hactive p hp) 0)).trans
        (hx.2.trans (congrFun (htags p hp) (Y.select (Fin.last k))).symm)
    · rw [carryHead_right, packHeadMap_frozen]
      refine (hp.2 j).trans ((?_ : _ = (f x).2 (Y.select j.castSucc)).trans
        (congrFun (htags p hp) (Y.select j.castSucc)).symm)
      ·
        rw [hselect]
        exact (congrFun (hkeep x hp.1) (X.select j)).symm
  · intro p hp q hq he
    have hf : f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm) = f (q.1 ∘ e ∘ Sum.inl, q.2 ∘ src.symm) :=
      (packHeadMap_active e src dst H hp).symm.trans <|
        (congrArg (fun z : Pt d (Fin s) => (z.1 ∘ e ∘ Sum.inl, z.2 ∘ dst.symm)) he).trans
          (packHeadMap_active e src dst H hq)
    have h := H.image_contractHead.1 hp.1 hq.1 hf
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with j | j
      · exact congrFun (congrArg Prod.fst h) j
      · exact (packHeadMap_frozen e src dst f p j).symm.trans
          ((congrFun (congrArg Prod.fst he) (e (.inr j))).trans (packHeadMap_frozen e src dst f q j))
    · have hi := congrFun (congrArg Prod.snd h) (src i)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi
  · intro q hq
    let z : Pt (n+1) Y.tags := (q.1 ∘ e ∘ Sum.inl, q.2 ∘ dst.symm)
    have hz : z ∈ f '' X.carrier := by
      rw [H.lift_image]
      exact ⟨hq.1, (congrArg (fun i => rv O (q.1 i)) (carryHead_last e)).symm.trans
        (hq.2 (Fin.last k))⟩
    obtain ⟨x, hx, hfx⟩ := hz
    let p : Pt d (Fin r) := (Sum.elim x.1 (q.1 ∘ e ∘ Sum.inr) ∘ e.symm, x.2 ∘ src)
    have hpx : (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm) = x := by
      exact Prod.ext (funext fun i => by simp [p]) (funext fun i => by simp [p])
    have hp : p ∈ packCarrier X e src := by
      refine ⟨hpx.symm ▸ hx, fun j => ?_⟩
      have hkeep := congrFun (hkeep x hx) (X.select j)
      have hv := hq.2 (Fin.castSucc j)
      rw [carryHead_right, hselect] at hv
      have he : x.2 (X.select j) = q.2 (dst.symm (old (X.select j))) :=
        hkeep.symm.trans (congrFun (congrArg Prod.snd hfx) (old (X.select j)))
      simpa [p, he] using hv
    refine ⟨p, hp, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · obtain ⟨j, rfl⟩ := e.surjective i
      rcases j with j | j
      · exact congrFun ((hactive p hp).trans (congrArg Prod.fst ((congrArg f hpx).trans hfx))) j
      · rw [packHeadMap_frozen]
        simp [p]
    · have hi := congrFun ((htags p hp).trans (congrArg Prod.snd ((congrArg f hpx).trans hfx))) (dst i)
      change (g p).2 (dst.symm (dst i)) = q.2 (dst.symm (dst i)) at hi
      rwa [dst.symm_apply_apply] at hi

private theorem packHeadMap_graph {kind : SpecialKind} {r s : ℕ} {X : Fam (n + 1) k} {Y : Fam n (k + 1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    {f : Pt (n+1) X.tags → Pt (n+1) Y.tags} (H : ContractionHead kind X Y f) :
    MixedPred (O := O) (J := L) (P := P) S
      (GraphOn (packCarrier X e src) (packHeadMap e src dst f)) := by
  let j : Fin (n+1) → Fin d := e ∘ Sum.inl
  let go (p : Pt d (Fin r)) := packHeadMap e src dst f p
  let active (p : Pt d (Fin r)) : Pt (n+1) X.tags := (p.1 ∘ j, p.2 ∘ src.symm)
  let active' (p : Pt d (Fin s)) : Pt (n+1) Y.tags := (p.1 ∘ j, p.2 ∘ dst.symm)
  have h₁ := (packCarrier_pred X e src).comap (Sum.inl : Fin d → Fin d ⊕ Fin d)
    (Sum.inl : Fin r → Fin r ⊕ Fin s)
  let α : Fin (n+1) ⊕ Fin (n+1) → Fin d ⊕ Fin d := Sum.map j j
  let β : X.tags ⊕ Y.tags → Fin r ⊕ Fin s := Sum.map src.symm dst.symm
  have h₂ := (head_graph H).comap α β
  have h₃ : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin d ⊕ Fin d) (R := Fin r ⊕ Fin s)
      (fun v _ => ∀ i : Fin k, v (.inl (e (.inr i))) = v (.inr (e (.inr i)))) :=
    MixedPred.iInter fun i => MixedPred.eq_vf _ _
  refine (h₁.and (h₂.and h₃)).congr fun v t => ?_
  let p : Pt d (Fin r) := (v ∘ Sum.inl, t ∘ Sum.inl)
  let q : Pt d (Fin s) := (v ∘ Sum.inr, t ∘ Sum.inr)
  change (p ∈ packCarrier X e src ∧
    ((active p ∈ X.carrier ∧ f (active p) = active' q) ∧
      ∀ i : Fin k, p.1 (e (.inr i)) = q.1 (e (.inr i)))) ↔
        p ∈ packCarrier X e src ∧ go p = q
  constructor
  · rintro ⟨hp, ⟨_, hf⟩, hi⟩
    have he : active' (go p) = active' q := (packHeadMap_active e src dst H hp).trans hf
    refine ⟨hp, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with z | z
      · exact congrFun (congrArg Prod.fst he) z
      · exact (packHeadMap_frozen e src dst f p z).trans (hi z)
    · have he' := congrFun (congrArg Prod.snd he) (dst i)
      simpa only [active', Function.comp_apply, Equiv.symm_apply_apply] using he'
  · rintro ⟨hp, he⟩
    refine ⟨hp, ⟨hp.1, (packHeadMap_active e src dst H hp).symm.trans
      (congrArg active' he)⟩, fun i => ?_⟩
    exact (packHeadMap_frozen e src dst f p i).symm.trans
      (congrFun (congrArg Prod.fst he) (e (.inr i)))

private theorem packHeadMap_fibers {r s : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) {X : Fam (n+1) k} {Y : Fam n (k+1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    {f : Pt (n+1) X.tags → Pt (n+1) Y.tags} (H : ProperContractionHead X Y f) :
    ∀ (u : Fin r → RV0 O) (v : Fin s → RV0 O),
      IsOpen (fiberDom (packCarrier X e src) (packHeadMap e src dst f) u v) ∧
      IsOpen (fiberRan (packCarrier X e src) (packHeadMap e src dst f) u v) ∧
      ContinuousOn (fiberMap (packHeadMap e src dst f) u)
        (fiberDom (packCarrier X e src) (packHeadMap e src dst f) u v) := by
  classical
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := Icov.section2.nontrivial
  let g := packHeadMap e src dst f
  let g₀ := numberedMap H.src H.dst f
  let pi (a : Fin d → K) : Fin (n+1) → K := a ∘ e ∘ Sum.inl
  have hπ : Continuous pi := continuous_pi fun i => continuous_apply (e (.inl i))
  let U := packCarrier X e src
  let V := packCarrier Y (carryHead e) dst
  have hU := packCarrier_proper X e src H.sourceProper
  have hV := packCarrier_proper Y (carryHead e) dst H.targetProper
  intro u v
  let u₀ := u ∘ src.symm ∘ H.src
  let v₀ := v ∘ dst.symm ∘ H.dst
  have eu : u₀ ∘ H.src.symm = u ∘ src.symm := funext fun i =>
    congrArg (u ∘ src.symm) (H.src.apply_symm_apply i)
  let D₀ := fiberDom (numberedFamily X H.src) g₀ u₀ v₀
  let D := fiberDom U g u v
  have hD : D = vfFiber U u ∩ pi ⁻¹' D₀ := by
    ext a
    change ((a, u) ∈ U ∧ (f (pi a, u ∘ src.symm)).2 ∘ dst = v) ↔
      (a,u) ∈ U ∧ ((pi a, u₀ ∘ H.src.symm) ∈ X.carrier ∧
        (f (pi a, u₀ ∘ H.src.symm)).2 ∘ H.dst = v₀)
    rw [eu]
    refine and_congr_right fun ha => ⟨fun he => ⟨ha.1, ?_⟩, fun ⟨_, he⟩ => ?_⟩
    · funext i
      have hi := congrFun he (dst.symm (H.dst i))
      change (f (pi a, u ∘ src.symm)).2 (dst (dst.symm (H.dst i))) =
        v (dst.symm (H.dst i)) at hi
      rwa [dst.apply_symm_apply] at hi
    · funext i
      have hi := congrFun he (H.dst.symm (dst i))
      change (f (pi a, u ∘ src.symm)).2 (H.dst (H.dst.symm (dst i))) =
        v (dst.symm (H.dst (H.dst.symm (dst i)))) at hi
      rwa [H.dst.apply_symm_apply, dst.symm_apply_apply] at hi
  have hvo {r : ℕ} {Z : Set (Pt d (Fin r))} (hZ : IsProperInvariant O Z) (w : Fin r → RV0 O) :
      IsOpen (vfFiber Z w) := by
    obtain ⟨γ, hγ, hZ⟩ := hZ.radius
    exact (hZ w).isOpen hO.out hc0 hc hγ
  have hdo : IsOpen D := hD.symm ▸ (hvo hU u).inter
    ((diamond_fibers_clopen Icov H.covariant u₀ v₀).1.isOpen.preimage hπ)
  have hcont : ContinuousOn (fiberMap g u) D := by
    have hhead : ContinuousOn (fun a => (g₀ (pi a, u₀)).1 0) D :=
      (continuous_apply 0).comp_continuousOn ((H.continuous u₀ v₀).comp hπ.continuousOn
        (fun _ ha => (show _ ∈ vfFiber U u ∩ pi ⁻¹' D₀ from hD ▸ ha).2))
    apply continuousOn_pi.mpr
    intro i
    by_cases he : i = e (.inl 0)
    · subst i
      refine hhead.congr fun a _ => ?_
      change Function.update a (e (.inl 0)) ((f (pi a, u ∘ src.symm)).1 0) (e (.inl 0)) =
        (f (pi a, u₀ ∘ H.src.symm)).1 0
      rw [Function.update_self, eu]
    · exact (continuous_apply i).continuousOn.congr fun _ _ => Function.update_of_ne he _ _
  have htag {w : Fin r → RV0 O} {a : Fin d → K} (ha : (a,w) ∈ U) :
      ((g (a,w)).2 ∘ dst.symm) ∘ H.old = w ∘ src.symm :=
    (congrArg (fun z : Pt (n+1) Y.tags => z.2 ∘ H.old)
      (packHeadMap_active e src dst (.proper H) ha)).trans (H.keep _ ha.1).2
  have hbij := packHeadMap_bij e src dst (.proper H)
  have hro : IsOpen (fiberRan U g u v) := by
    by_cases he : (v ∘ dst.symm) ∘ H.old = u ∘ src.symm
    · rw [show fiberRan U g u v = vfFiber V v from ?_]
      · exact hvo hV v
      · ext b
        constructor
        · rintro ⟨a, ⟨ha, ht⟩, hab⟩
          have h : g (a,u) = ((b,v) : Pt d (Fin s)) := Prod.ext hab ht
          change (b,v) ∈ V
          exact h ▸ hbij.mapsTo ha
        · intro hb
          obtain ⟨⟨a,u'⟩, hp, hq⟩ := hbij.surjOn hb
          have ht : u' = u := by
            have ht₀ := congrArg (fun z : Pt d (Fin s) => (z.2 ∘ dst.symm) ∘ H.old) hq
            have ht₁ := (htag hp).symm.trans (ht₀.trans he)
            funext i
            have ht₂ := congrFun ht₁ (src i)
            simpa only [Function.comp_apply, Equiv.symm_apply_apply] using ht₂
          subst u'
          exact ⟨a, ⟨hp, congrArg Prod.snd hq⟩, congrArg Prod.fst hq⟩
    · rw [show fiberRan U g u v = ∅ from ?_]
      · exact isOpen_empty
      · apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨a, ⟨ha, ht⟩, -⟩
        exact he ((congrArg (fun p => (p ∘ dst.symm) ∘ H.old) ht).symm.trans (htag ha))
  exact ⟨hdo, hro, hcont⟩

private theorem packHead_form_ne_zero {X : Fam (n+1) k} {Y : Fam n (k+1)}
    {f : Pt (n+1) X.tags → Pt (n+1) Y.tags} (H : ProperContractionHead X Y f)
    (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) :
    ∀ p ∈ Y.carrier, p.2 (H.old w) ≠ 0 := by
  intro q hq
  obtain ⟨p, hp, he⟩ := (ContractionHead.proper H).image_contractHead.2.symm ▸ hq
  have ht := congrFun (congrArg Prod.snd he) (H.old w)
  exact (ht.symm.trans (congrFun (H.keep p hp).2 w)) ▸ hnz p hp

private theorem packHeadMap_jacobian {r s : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) {X : Fam (n+1) k} {Y : Fam n (k+1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    {f : Pt (n+1) X.tags → Pt (n+1) Y.tags} (H : ProperContractionHead X Y f)
    {g' : Pt d (Fin r) → Pt d (Fin s)}
    (he : EqOn g' (packHeadMap e src dst f) (packCarrier X e src))
    (p : Pt d (Fin r)) (hp : p ∈ packCarrier X e src) {J : K}
    (hJ : HasVFJacobianAt (fun a => (g' (a, p.2)).1) p.1 J) : J = 1 := by
  classical
  let : OrderTopology K := ⟨rfl⟩
  let g := packHeadMap e src dst f
  let z := e (Sum.inl 0)
  let U := fiberDom (packCarrier X e src) g p.2 (g p).2
  let t (a : Fin d → K) := (a ∘ e ∘ Sum.inl, p.2 ∘ src.symm)
  let φ (b : Fin d → K) := if ∀ i ≠ z, b i = p.1 i then p.1 z - (g p).1 z
    else b z - (g (b, p.2)).1 z
  have hU := (packHeadMap_fibers Icov e src dst H p.2 (g p).2).1
  have hpU : p.1 ∈ U := ⟨hp, rfl⟩
  have hφ (x : K) : φ (Function.update p.1 z x) = φ p.1 := by
    have h₁ : ∀ i ≠ z, Function.update p.1 z x i = p.1 i :=
      fun i hi => Function.update_of_ne hi _ _
    have h₂ : ∀ i ≠ z, p.1 i = p.1 i := fun _ _ => rfl
    simp only [φ, ite_eq_left h₁, ite_eq_left h₂]
  refine jacobian_eq_one_of_shear hU hpU z φ hφ (fun b hb => ?_) hJ
  have hg := he hb.1
  change g' (b, p.2) = g (b, p.2) at hg
  rw [hg]
  have hbtag : (g (b, p.2)).2 = (g p).2 := hb.2
  have hz : (g (b, p.2)).1 z = b z - φ b := by
    by_cases h : ∀ i ≠ z, b i = p.1 i
    · have ht : (t b).1 ∘ Fin.succ = (t p.1).1 ∘ Fin.succ := funext fun i =>
        h (e (.inl i.succ)) fun he => Fin.succ_ne_zero i (Sum.inl.inj (e.injective he))
      have htag : (f (t b)).2 = (f (t p.1)).2 :=
        (congrArg Prod.snd (packHeadMap_active e src dst (.proper H) hb.1)).symm.trans
          ((congrArg (· ∘ dst.symm) hbtag).trans
            (congrArg Prod.snd (packHeadMap_active e src dst (.proper H) hp)))
      have hs := (ContractionHead.proper H).head_sub_eq _ hb.1.1 _ hp.1 ht htag
      have eq (a : Fin d → K) :
          (g (a, p.2)).1 z = (f (t a)).1 0 := Function.update_self _ _ _
      rw [show φ b = p.1 z - (g p).1 z from ite_eq_left h, eq b, show (g p).1 z = _ from eq p.1]
      change (f (t b)).1 0 - (f (t p.1)).1 0 = b z - p.1 z at hs
      linarith only [hs]
    · change _ = b z - (if _ then _ else _)
      rw [ite_eq_right h, sub_sub_cancel]
  funext i
  change (g (b, p.2)).1 i = Function.update b z (b z - φ b) i
  by_cases hi : i = z
  · subst i
    rw [Function.update_self]
    exact hz
  · rw [Function.update_of_ne hi]
    exact Function.update_of_ne hi _ _

private def packHead_diamondStep {r s : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) {X : Fam (n+1) k} {Y : Fam n (k+1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    {f : Pt (n+1) X.tags → Pt (n+1) Y.tags} (H : ProperContractionHead X Y f)
    (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) :
    DiamondStep (packObj X e src w hnz)
      (packObj Y (carryHead e) dst (H.old w) (packHead_form_ne_zero H w hnz)) := by
  classical
  let U := packCarrier X e src
  let V := packCarrier Y (carryHead e) dst
  let A := packObj X e src w hnz
  let B := packObj Y (carryHead e) dst (H.old w) (packHead_form_ne_zero H w hnz)
  let g := packHeadMap e src dst f
  let g' (p : Pt d (Fin r)) : Pt d (Fin s) := if p ∈ U then g p else (0,0)
  have he : EqOn g' g U := fun _ hp => ite_eq_left hp
  have hu : MixedPred (O := O) (J := L) (P := P) S (fun a t => (a,t) ∈ U) :=
    packCarrier_pred X e src
  have hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn U g) :=
    packHeadMap_graph e src dst (.proper H)
  have hg' : MixedPred (O := O) (J := L) (P := P) S (GraphOn U g') :=
    hg.congr fun _ _ => and_congr_right fun h => by rw [he h]
  have hdef : MapDefinable (L := L) (P := P) g' := by
    have hzv := MixedPred.iInter fun i : Fin d => MixedPred.eq_zero Icov.section2.terms (S := S)
      (I := Fin d ⊕ Fin d) (R := Fin r ⊕ Fin s) (.inr i)
    have hzr := MixedPred.iInter fun j : Fin s => mixedPred_rv_eq_param (S := S)
      (I := Fin d ⊕ Fin d) (R := Fin r ⊕ Fin s) (.inr j) 0 zero_mem_base
    refine MixedPred.toTop ((hg.or ((hu.comap Sum.inl Sum.inl).not.and (hzv.and hzr))).congr
      fun v t => ?_)
    by_cases hx : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ U <;>
      simp [GraphOn, g', hx, Prod.ext_iff, funext_iff, eq_comm]
  have h₀ := packHeadMap_bij e src dst (.proper H)
  have hb : BijOn g' U V := by
    refine ⟨fun _ hp => (he hp).symm ▸ h₀.mapsTo hp,
      fun _ hp _ hq h => h₀.injOn hp hq ((he hp).symm.trans (h.trans (he hq))), ?_⟩
    intro q hq
    obtain ⟨p,hp,h⟩ := h₀.surjOn hq
    exact ⟨p, hp, (he hp).trans h⟩
  have hdom u v := (diamond_fiber_eqOn he u v).1
  have hran u v := (diamond_fiber_eqOn he u v).2.2
  have hcont u v : ContinuousOn (fiberMap g' u) (fiberDom U g' u v) :=
    hdom u v ▸ (packHeadMap_fibers Icov e src dst H u v).2.2.congr
      (diamond_fiber_eqOn he u v).2.1
  have hcov := isProperCovariant_of_bijective Icov (MixedPred.toTop hu) hdef
    (packCarrier_proper X e src H.sourceProper) (packCarrier_proper Y (carryHead e) dst H.targetProper)
    hb.image_eq hb.injOn hcont
    (fun u v => (hdom u v).symm ▸ (packHeadMap_fibers Icov e src dst H u v).1)
    (fun u v => (hran u v).symm ▸ (packHeadMap_fibers Icov e src dst H u v).2.1)
  refine diamondStepOfUnimodular (X := A) (Y := B)
    (Or.inl ⟨e (.inl 0), fun p hp i hi => ?_⟩) hb hg' hcont hcov
      (fun p hp _ => packHeadMap_jacobian Icov e src dst H he p hp) ?_
  · exact (congrFun (congrArg Prod.fst (he hp)) i).trans (Function.update_of_ne hi _ _)
  · intro p hp
    change Pt d (Fin r) at p
    have hp' : g' p ∈ fromSorted B.carrier := hb.mapsTo hp
    have hsource : MuVFObject.formExt A p = p.2 (src.symm w) :=
      MuVFObject.formExt_of_mem A hp
    have htarget : MuVFObject.formExt B (g' p) = (g' p).2 (dst.symm (H.old w)) :=
      MuVFObject.formExt_of_mem B hp'
    have ha := congrArg (fun q : Pt (n+1) Y.tags => q.2 (H.old w))
      (packHeadMap_active e src dst (.proper H) hp)
    have hc := congrFun (H.keep _ hp.1).2 w
    exact hsource.trans ((ha.trans hc).symm.trans
      ((congrArg (fun q : Pt d (Fin s) => q.2 (dst.symm (H.old w))) (he hp).symm).trans
        htarget.symm))

private theorem packHead_diamondStep_map {r s : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) {X : Fam (n+1) k} {Y : Fam n (k+1)}
    (e : Fin (n+1) ⊕ Fin k ≃ Fin d) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    {f : Pt (n+1) X.tags → Pt (n+1) Y.tags} (H : ProperContractionHead X Y f)
    (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) :
    EqOn (packHead_diamondStep Icov e src dst H w hnz).map
      (packHeadMap e src dst f) (packCarrier X e src) := by
  classical
  intro p hp
  change (if p ∈ packCarrier X e src then packHeadMap e src dst f p else (0,0)) = _
  exact ite_eq_left hp

private def recodeDiamondStep {l : ℕ} {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    {X Y : MuVFObject M₀ S l} (hX : IsProperInvariant O (fromSorted X.carrier))
    (hY : IsProperInvariant O (fromSorted Y.carrier)) (e : Fin Y.rvArity ≃ Fin X.rvArity)
    (himg : (fun p : Pt l (Fin X.rvArity) => (p.1, p.2 ∘ e)) '' fromSorted X.carrier =
      fromSorted Y.carrier)
    (hform : ∀ p ∈ fromSorted X.carrier, MuVFObject.formExt X p =
      MuVFObject.formExt Y (p.1, p.2 ∘ e)) : DiamondStep X Y := by
  classical
  let f := fun p : Pt l (Fin X.rvArity) => (p.1, p.2 ∘ e)
  have hi : InjOn f (fromSorted X.carrier) := fun p _ q _ h => by
    refine Prod.ext (show (f p).1 = (f q).1 from congrArg Prod.fst h) (funext fun j => ?_)
    simpa [f, Function.comp_def] using congrFun (congrArg Prod.snd h) (e.symm j)
  have hx := MixedPred.of_set X.definable
  have hg : MixedPred (O := O) (J := L) (P := P) S
      (fun v t => f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
    have h₁ : MixedPred S (I := Fin l ⊕ Fin l) (R := Fin X.rvArity ⊕ Fin Y.rvArity)
        (fun v _ => ∀ i : Fin l, v (.inl i) = v (.inr i)) :=
      MixedPred.iInter fun _ => MixedPred.eq_vf _ _
    have h₂ : MixedPred S (I := Fin l ⊕ Fin l) (R := Fin X.rvArity ⊕ Fin Y.rvArity)
        (fun _ t => ∀ i : Fin Y.rvArity, t (.inl (e i)) = t (.inr i)) :=
      MixedPred.iInter fun _ => MixedPred.eq_rv _ _
    refine (h₁.and h₂).congr fun v t => ?_
    simp [f, Prod.ext_iff, funext_iff, Function.comp_def]
  have hr s t : fiberRan (fromSorted X.carrier) f s t = fiberDom (fromSorted X.carrier) f s t :=
    image_id _
  have hc s t : ContinuousOn (fiberMap f s) (fiberDom (fromSorted X.carrier) f s t) :=
    continuous_id.continuousOn
  have ho s t : IsOpen (fiberDom (fromSorted X.carrier) f s t) := by
    by_cases he : s ∘ e = t
    · have : OrderTopology K := ⟨rfl⟩
      obtain ⟨c, hc₀, hc₁⟩ := Icov.section2.nontrivial
      obtain ⟨γ, hγ, hinv⟩ := hX.radius
      have hd : fiberDom (fromSorted X.carrier) f s t = vfFiber (fromSorted X.carrier) s :=
        Set.ext fun a => and_iff_left he
      rw [hd]
      exact (hinv s).isOpen hO.out hc₀ hc₁ hγ
    · have hd : fiberDom (fromSorted X.carrier) f s t = ∅ :=
        eq_empty_of_forall_notMem fun a ha => he ha.2
      rw [hd]
      exact isOpen_empty
  have hcov := isProperCovariant_of_bijective Icov (MixedPred.toTop hx) (MixedPred.toTop hg)
    hX hY himg hi hc ho (fun s t => hr s t ▸ ho s t)
  exact diamondStepOfUnimodular (Or.inr fun _ _ => rfl) (himg ▸ hi.bijOn_image)
    ((hx.comap Sum.inl Sum.inl).and hg) hc hcov
    (fun x _ _ hJ => jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ x.1)
      (fun _ _ => rfl) hJ) hform

private def packedRunMap {N j l r s : ℕ} {X : Fam N j} {Y : Fam 0 d}
    (e : Fin N ⊕ Fin j ≃ Fin l) (src : Fin r ≃ X.tags) (dst : Fin s ≃ Y.tags)
    (f : Pt N X.tags → Pt N Y.tags) (p : Pt l (Fin r)) : Pt l (Fin s) :=
  let q := f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)
  (Sum.elim q.1 (p.1 ∘ e ∘ Sum.inr) ∘ e.symm, q.2 ∘ dst)

private theorem packRun_diamond {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    {N j l r : ℕ} {X : Fam N j} {Y : Fam 0 d} {f}
    (h : ContractionRun .proper X Y f) (e : Fin N ⊕ Fin j ≃ Fin l) (src : Fin r ≃ X.tags)
    (w : X.tags) (hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0) (hX : IsProperInvariant O X.carrier) :
    ∃ (r' : ℕ) (dst : Fin r' ≃ Y.tags) (E : Fin 0 ⊕ Fin d ≃ Fin l) (w' : Y.tags)
      (hnz' : ∀ p ∈ Y.carrier, p.2 w' ≠ 0),
      IsProperInvariant O Y.carrier ∧
      ∃ Φ : DiamondHom (packObj X e src w hnz) (packObj Y E dst w' hnz'),
        EqOn Φ.map (packedRunMap e src dst f) (packCarrier X e src) ∧
        ∀ p ∈ packCarrier X e src, (Φ.map p).2 (dst.symm w') = p.2 (src.symm w) := by
  induction h generalizing r with
  | done X =>
    refine ⟨r, src, e, w, hnz, hX, DiamondHom.id _ (packObj_proper Icov X e src w hnz hX),
      ?_, fun _ _ => rfl⟩
    intro p _
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨u, rfl⟩ := e.surjective i
      rcases u with u | u
      · exact u.elim0
      · simp [packedRunMap, DiamondHom.id]
    · change p.2 i = p.2 (src.symm (src i))
      exact congrArg p.2 (src.symm_apply_apply i).symm
  | @next N j D X B Y f g head tail ih =>
    cases head with
    | proper H =>
      let Q := packHead_diamondStep Icov e src H.dst H w hnz
      let hB := packHead_form_ne_zero H w hnz
      obtain ⟨r', dst, E, w', hnz', hY, Φ, hΦ, hw'⟩ :=
        ih (carryHead e) H.dst (H.old w) hB H.targetProper
      let h₁ : DiamondHom (packObj X e src w hnz)
          (packObj B (carryHead e) H.dst (H.old w) hB) :=
        ⟨Q.map, .cons (packObj_proper Icov X e src w hnz hX) Q
          (.refl _ (packObj_proper Icov B (carryHead e) H.dst (H.old w) hB H.targetProper))⟩
      refine ⟨r', dst, E, w', hnz', hY, h₁.comp Φ, ?_, ?_⟩
      · intro p hp
        let q := packHeadMap e src H.dst f p
        have hq : q ∈ packCarrier B (carryHead e) H.dst :=
          (packHeadMap_bij e src H.dst (.proper H)).mapsTo hp
        have hq₁ : q.1 ∘ e ∘ Sum.inl = (f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).1 :=
          congrArg Prod.fst (packHeadMap_active e src H.dst (.proper H) hp)
        have hq₂ : q.2 ∘ H.dst.symm = (f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)).2 :=
          congrArg Prod.snd (packHeadMap_active e src H.dst (.proper H) hp)
        have he : q.1 ∘ carryHead e ∘ Sum.inl = (q.1 ∘ e ∘ Sum.inl) ∘ Fin.succ := rfl
        have hfold : (q.1 ∘ carryHead e ∘ Sum.inl, q.2 ∘ H.dst.symm) =
            contractHead f (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm) :=
          Prod.ext (he.trans (congrArg (· ∘ Fin.succ) hq₁)) hq₂
        change Φ.map (Q.map p) = packedRunMap e src dst (consLift f g) p
        rw [packHead_diamondStep_map Icov e src H.dst H w hnz hp]
        change Φ.map q = _
        rw [hΦ hq]
        refine Prod.ext (funext fun i => ?_) ?_
        · obtain ⟨i, rfl⟩ := e.surjective i
          rcases i with i | i
          · refine Fin.cases ?_ (fun j => ?_) i
            · have hc : (carryHead e).symm (e (.inl 0)) = .inr (Fin.last _) :=
                (congrArg (carryHead e).symm (carryHead_last e).symm).trans
                  ((carryHead e).symm_apply_apply _)
              simp only [packedRunMap, Function.comp_apply, Equiv.symm_apply_apply,
                Sum.elim_inr, hc, carryHead_last, Sum.elim_inl, consLift, Fin.cons_zero]
              exact congrFun hq₁ 0
            · have hc : (carryHead e).symm (e (.inl j.succ)) = .inl j :=
                (congrArg (carryHead e).symm (carryHead_left e j).symm).trans
                  ((carryHead e).symm_apply_apply _)
              simp only [packedRunMap, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
                hc, consLift, Fin.cons_succ]
              exact congrArg (fun z => (g z).1 j) hfold
          · have hc : (carryHead e).symm (e (.inr i)) = .inr (Fin.castSucc i) :=
              (congrArg (carryHead e).symm (carryHead_right e i).symm).trans
                ((carryHead e).symm_apply_apply _)
            simpa only [packedRunMap, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
              hc, carryHead_right] using packHeadMap_frozen e src H.dst f p i
        · exact congrArg (fun z => (g z).2 ∘ dst) hfold
      · intro p hp
        let q := packHeadMap e src H.dst f p
        have hq : q ∈ packCarrier B (carryHead e) H.dst :=
          (packHeadMap_bij e src H.dst (.proper H)).mapsTo hp
        change (Φ.map (Q.map p)).2 (dst.symm w') = p.2 (src.symm w)
        rw [packHead_diamondStep_map Icov e src H.dst H w hnz hp]
        change (Φ.map q).2 (dst.symm w') = _
        rw [hw' q hq]
        exact (congrFun (congrArg Prod.snd (packHeadMap_active e src H.dst (.proper H) hp)) (H.old w)).trans
          (congrFun (H.keep _ hp.1).2 w)

/-- In μVF^◇ the lift is a composite of Section 4 diamond steps on the whole carrier. -/
theorem lift_diamond {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (hp : IsProperInvariantPair (L := L) (P := P)
      A.carrier A.form) (D : StandardContraction .proper A.graphFamily σ) :
    ∃ f : DiamondHom A.sharp (MuRVObject.lift (A.measured D)),
      EqOn f.map (A.sharpLift D) (fromSorted A.sharp.carrier) := by
  let X := A.graphFamily.permuteVF σ
  let src : Fin (m + 1) ≃ X.tags := Equiv.refl _
  let e : Fin n ⊕ Fin k ≃ Fin (n + k) := (Equiv.sumCongr σ (Equiv.refl _)).trans finSumFinEquiv
  let w : X.tags := Fin.last m
  have el (i : Fin n) : e (.inl i) = Fin.castAdd k (σ i) := by simp [e]
  have er (i : Fin k) : e (.inr i) = Fin.natAdd n i := by simp [e]
  have ex (a : Fin (n + k) → K) : a ∘ e ∘ Sum.inl = a ∘ Fin.castAdd k ∘ σ :=
    funext fun i => congrArg a (el i)
  have hX : IsProperInvariant O X.carrier := by
    let q (p : Pt n X.tags) := (p.1 ∘ σ.symm, p.2)
    have h := D.properDomain rfl
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp h.bounded
      refine (isBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩ i
      have hi := hb _ ⟨q p, hp, rfl⟩ (σ i)
      change O.valuation (p.1 (σ.symm (σ i))) ≤ γ at hi
      simpa only [Equiv.symm_apply_apply] using hi
    · obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp h.doublyBounded
      exact (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, fun t ⟨p, hp, ht⟩ =>
        hb t ⟨q p, hp, ht⟩⟩
    · obtain ⟨γ, hγ, hrad⟩ := h.radius
      exact ⟨γ, hγ, fun t => isInvariant_iff.mpr fun a b hab =>
        (isInvariant_iff.mp (hrad t)) _ _ (fun i => hab (σ.symm i))⟩
  have hnz : ∀ p ∈ X.carrier, p.2 w ≠ 0 :=
    fun p hp => A.graphFamily_form_ne_zero (p := (p.1 ∘ σ.symm, p.2)) hp
  have hsrc : fromSorted A.sharp.carrier = packCarrier X e src := by
    ext p
    change ((p.1 ∘ Fin.castAdd k, p.2) ∈ A.graphFamily.carrier ∧
      rv O ∘ p.1 ∘ Fin.natAdd n = p.2 ∘ A.graphFamily.select) ↔
      (((p.1 ∘ e ∘ Sum.inl) ∘ σ.symm, p.2 ∘ src.symm) ∈ A.graphFamily.carrier ∧
        ∀ i : Fin k, rv O (p.1 (e (.inr i))) = (p.2 ∘ src.symm) (A.graphFamily.select i))
    have hs : p.2 ∘ src.symm = p.2 := rfl
    rw [ex, hs]
    have ev : (p.1 ∘ Fin.castAdd k ∘ σ) ∘ σ.symm = p.1 ∘ Fin.castAdd k := by
      funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [ev]
    refine and_congr_right fun _ => ⟨fun h i => ?_, fun h => funext fun i => ?_⟩
    · rw [er]
      exact congrFun h i
    · exact (congrArg (fun j => rv O (p.1 j)) (er i)).symm.trans (h i)
  let U := packObj X e src w hnz
  let V := MuRVObject.lift (A.measured D)
  have hAs := A.sharp_isProperInvariantObject Icov (hp.isProperInvariant_formGraph Icov)
  have hU := packObj_proper Icov X e src w hnz hX
  have hV := A.measured_lift_isProperInvariantObject Icov D
  have hstart : fromSorted A.sharp.carrier = fromSorted U.carrier := hsrc
  have hUi : IsProperInvariant O (fromSorted U.carrier) := packCarrier_proper X e src hX
  have hAi : IsProperInvariant O (fromSorted A.sharp.carrier) := hstart.symm ▸ hUi
  have hstartForm (p : Pt (n + k) (Fin (m + 1))) (hp : p ∈ fromSorted A.sharp.carrier) :
      MuVFObject.formExt A.sharp p = MuVFObject.formExt U p := by
    exact (MuVFObject.formExt_of_mem A.sharp hp).trans
      (MuVFObject.formExt_of_mem U (hstart.subset hp)).symm
  have hQmap : (fun p : Pt (n + k) (Fin (m + 1)) => (p.1, p.2 ∘ Equiv.refl _)) ''
      fromSorted A.sharp.carrier = fromSorted U.carrier := by
    have e : (fun p : Pt (n + k) (Fin (m + 1)) => (p.1, p.2 ∘ Equiv.refl _)) = id :=
      funext fun p => Prod.ext rfl (funext fun _ => rfl)
    rw [e, image_id]
    exact hstart
  let Q := recodeDiamondStep Icov hAi hUi (Equiv.refl _)
    hQmap (fun p hp => hstartForm p hp)
  let start : DiamondHom A.sharp U := ⟨Q.map, .cons hAs Q (.refl _ hU)⟩
  obtain ⟨r', dst, E, w', hnz', hY, Φ, hΦ, hw'⟩ := packRun_diamond Icov D.run e src w hnz hX
  let W := packObj D.terminal E dst w' hnz'
  have hW := packObj_proper Icov D.terminal E dst w' hnz' hY
  let β := D.tags.trans dst.symm
  let R (q : Pt (n + k) (Fin r')) := (q.1, q.2 ∘ β)
  have heq : EqOn (R ∘ Φ.map) (A.sharpLift D) (fromSorted A.sharp.carrier) := by
    intro p hp
    change Pt (n + k) (Fin (m + 1)) at p
    change R (Φ.map p) = A.sharpLift D p
    rw [hΦ (hsrc.subset hp)]
    let x : Pt n X.tags := (p.1 ∘ Fin.castAdd k ∘ σ, p.2)
    let z : Pt n X.tags := (p.1 ∘ e ∘ Sum.inl, p.2 ∘ src.symm)
    have hx : z = x := Prod.ext (ex p.1) rfl
    change (Sum.elim (D.lift z).1 (p.1 ∘ e ∘ Sum.inr) ∘ e.symm,
      ((D.lift z).2 ∘ dst) ∘ β) = _
    rw [show D.lift z = D.lift x from congrArg D.lift hx]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨j, rfl⟩ := e.surjective i
      rcases j with j | j
      · change Sum.elim (D.lift x).1 (p.1 ∘ e ∘ Sum.inr) (e.symm (e (.inl j))) = _
        rw [e.symm_apply_apply]
        change (D.lift x).1 j = (A.sharpLift D p).1 (e (.inl j))
        rw [el]
        simp [sharpLift, x, Function.comp_def]
        rfl
      · change Sum.elim (D.lift x).1 (p.1 ∘ e ∘ Sum.inr) (e.symm (e (.inr j))) = _
        rw [e.symm_apply_apply]
        change p.1 (e (.inr j)) = (A.sharpLift D p).1 (e (.inr j))
        rw [er]
        simp only [sharpLift, Fin.append_right, Function.comp_apply]
    · change (D.lift x).2 (dst (dst.symm (D.tags i))) = (A.sharpLift D p).2 i
      rw [dst.apply_symm_apply]
      rfl
  have hR : R '' fromSorted W.carrier = fromSorted V.carrier := by
    have hi : Φ.map '' fromSorted U.carrier = fromSorted W.carrier := Φ.bijOn.image_eq
    have hj : R '' (Φ.map '' fromSorted U.carrier) = (R ∘ Φ.map) '' fromSorted U.carrier :=
      (image_comp _ _ _).symm
    have hk : (R ∘ Φ.map) '' fromSorted U.carrier = (R ∘ Φ.map) '' fromSorted A.sharp.carrier :=
      congrArg ((R ∘ Φ.map) '' ·) hstart.symm
    exact (congrArg (R '' ·) hi.symm).trans
      (hj.trans (hk.trans (heq.image_eq.trans (A.proper_sharpLift_image D))))
  have hRF (q : Pt (n + k) (Fin r')) (hq : q ∈ fromSorted W.carrier) :
      MuVFObject.formExt W q = MuVFObject.formExt V (R q) := by
    obtain ⟨p, hp, rfl⟩ := Φ.bijOn.surjOn hq
    have hp' : p ∈ fromSorted A.sharp.carrier := hsrc.symm.subset hp
    have hy := hR.subset (mem_image_of_mem R hq)
    let x : Pt n (Fin (m + 1)) := (p.1 ∘ Fin.castAdd k, p.2)
    let y : V.carrier := ⟨mixedPoint (R (Φ.map p)).1 (R (Φ.map p)).2, hy⟩
    let t := ObjectLift.tag (A.measured D).toRVObject y
    have ht : (R (Φ.map p)).2 = t.val := (ObjectLift.tag_val (A.measured D).toRVObject y).symm
    have hc : D.contract x = t.val :=
      (show (A.sharpLift D p).2 = (R (Φ.map p)).2 from
        (congrArg Prod.snd (heq hp')).symm).trans ht
    have hWform := MuVFObject.formExt_of_mem W hq
    have hVform := MuVFObject.formExt_of_mem V hy
    exact hWform.trans ((hw' p hp).trans
      ((A.measured_form D x hp'.1 t hc).symm.trans hVform.symm))
  have hWi : IsProperInvariant O (fromSorted W.carrier) := packCarrier_proper _ E dst hY
  have hVi := (MuRVObject.isProperInvariant_lift (A.measured D)
    (A.measured_doublyBounded D).1 (A.measured_doublyBounded D).2).1
  let T := recodeDiamondStep Icov hWi hVi β hR hRF
  let finish : DiamondHom W V := ⟨T.map, .cons hW T (.refl _ hV)⟩
  exact ⟨(start.comp Φ).comp finish, fun p hp => heq hp⟩

/-- The corresponding equality in the degree-(n + k) measured VF semigroup. -/
theorem lift_class (I : MuVFInputs S) :
    (muVFLevels O L P S).lpcls A.sharp =
      (muVFLevels O L P S).lpcls (MuRVObject.lift (A.measured C)) := by
  obtain ⟨f, _, _⟩ := A.lift_hom C I
  exact GradedScissors.lpcls_eq_of_iso (C := muVFLevels O L P S) ⟨f⟩

/-- Both ends of the proper lift are proper invariant objects with the same diamond class. -/
theorem lift_diamond_class {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (D : StandardContraction .proper A.graphFamily σ) :
    ∃ (hs : MuVFObject.IsProperInvariantObject A.sharp)
      (ht : MuVFObject.IsProperInvariantObject (MuRVObject.lift (A.measured D))),
      (muVFDiamondLevels O L P S).lpcls ⟨A.sharp, hs⟩ =
        (muVFDiamondLevels O L P S).lpcls ⟨MuRVObject.lift (A.measured D), ht⟩ := by
  obtain ⟨f, -⟩ := A.lift_diamond Icov hp D
  exact ⟨A.sharp_isProperInvariantObject Icov (D.properDomain rfl),
    A.measured_lift_isProperInvariantObject Icov D, f.lpcls_eq _ _⟩

end ContractionPair

end IntegrationTCVF.Section5
