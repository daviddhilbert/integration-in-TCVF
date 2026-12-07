module

public import TCVFSection4.LiftFactorizationPaperPath
import all TCVFSection4.DiamondIsoLift
import TCVFSection4.LiftRegularLocus
public import TCVFSection4.PureUnaryFactorization

/-!
# Lemma 4.24 · Transport along regular field paths

A regular field path acts on a lifted carrier by retaining its tags and dividing the
volume form by the Jacobian. A final recoding gives the target lift on the matching tags.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

variable {F : OrderedFieldTerms L}

local notation "VolGraph(" U ", " ω ")" =>
  Set.ofPred (fun (t : _ ⊕ Fin 1 → _) => t ∘ Sum.inl ∈ U ∧ t (Sum.inr 0) = ω (t ∘ Sum.inl))
local notation "TupleGraph(" U ", " f ")" =>
  Set.ofPred (fun (t : _ ⊕ _ → _) => t ∘ Sum.inl ∈ U ∧ t ∘ Sum.inr = f (t ∘ Sum.inl))
local notation "FieldGraph(" S ", " f ")" =>
  MixedPred (O := O) (J := L) (P := P) S (R := Empty)
    (fun v _ => v ∘ Sum.inr = f (v ∘ Sum.inl))
local notation "VF[" k "]" => fieldAssignment k (CanonicalSort O)

local notation "MixedOver(" S ")" => MixedPred (O := O) (J := L) (P := P) S
local notation "Point[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

private theorem pointwiseRecodingPath {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} (ψ : (Fin A.rvArity → RV0 O) → Fin B.rvArity → RV0 O)
    (hg : MixedOver(S) (GraphOn (fromSorted A.carrier) fun x => (x.1, ψ x.2)))
    (hi : InjOn (fun x => (x.1, ψ x.2)) (fromSorted A.carrier))
    (he : (fun x => (x.1, ψ x.2)) '' fromSorted A.carrier = fromSorted B.carrier)
    (hf : ∀ x ∈ fromSorted A.carrier, MuVFObject.formExt A x = MuVFObject.formExt B (x.1, ψ x.2)) :
    PointwiseUnaryPath A B (fun x => (x.1, ψ x.2)) :=
  Section4.PointwiseUnaryStep.path (Section4.PointwiseUnaryStep.ofTagRecoding ψ hg hi he hf)

local notation "FieldImage(" A ", " p ")" =>
  (fun x => (p (Prod.fst x), Prod.snd x)) '' fromSorted (MuVFObject.carrier A)

/-- A field transport of the original formed object, with its labels unchanged and its form
divided by the Jacobian of the field map. -/
private structure PointwiseFieldTransport {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k) (p : (Fin k → K) → Fin k → K) where
  form : Point[k, 𝒜.rvArity] → RV0 O
  definable : MixedOver(S) (fun v t => (v, t) ∈ FieldImage(𝒜, p))
  finite : ∀ b, {t | (b, t) ∈ FieldImage(𝒜, p)}.Finite
  nonzero : ∀ x ∈ FieldImage(𝒜, p), form x ≠ 0
  form_def : MixedOver(S) (fun v (t : Fin 𝒜.rvArity ⊕ Fin 1 → RV0 O) =>
    (v, t ∘ Sum.inl) ∈ FieldImage(𝒜, p) ∧ t (.inr 0) = form (v, t ∘ Sum.inl))
  transport : ∀ x ∈ fromSorted 𝒜.carrier, ∀ J, HasVFJacobianAt p x.1 J →
    form (p x.1, x.2) = Section4.MuVFObject.formExt 𝒜 x / rv O J

/-- Realize a field transport as a formed object. -/
private abbrev PointwiseFieldTransport.object {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 : MuVFObject M₀ S k} {p : (Fin k → K) → Fin k → K} (T : PointwiseFieldTransport 𝒜 p) :
    MuVFObject M₀ S k :=
  let B : Set Point[k, 𝒜.rvArity] := FieldImage(𝒜, p)
  { rvArity := 𝒜.rvArity
    carrier := toSorted B
    definable := T.definable.to_set
    dimension := vfDimension_le_arity _
    finiteFibers := fun a => (T.finite a).subset fun t ht => by
      change mixedPoint a t ∈ toSorted B
      exact (Section4.mem_mixedTuple_image_iff a t).mp ht
    form := fun x => T.form (x.val .vf, x.val .rv)
    form_ne_zero := fun x => T.nonzero _ (show (x.val .vf, x.val .rv) ∈ B from x.property)
    form_graph := (Section4.definableRelation_of_mixedPred_rv
      (Q := fun v t w => (v, t) ∈ B ∧ w = T.form (v, t)) T.form_def).congr fun _ _ =>
          ⟨fun ⟨hx, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨hx, he⟩⟩ }

/-- The points of the transported object are the images under the field map with labels retained. -/
private theorem PointwiseFieldTransport.carrier {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 : MuVFObject M₀ S k} {p : (Fin k → K) → Fin k → K} (T : PointwiseFieldTransport 𝒜 p) :
    fromSorted T.object.carrier = FieldImage(𝒜, p) :=
  rfl

/-- The transported volume form has the specified value at each point of the object. -/
private theorem PointwiseFieldTransport.formExt {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 : MuVFObject M₀ S k} {p : (Fin k → K) → Fin k → K} (T : PointwiseFieldTransport 𝒜 p)
    {x} (hx : x ∈ FieldImage(𝒜, p)) :
    Section4.MuVFObject.formExt T.object x = T.form x :=
  by
    rcases x with ⟨a, t⟩
    exact Section4.MuVFObject.formExt_of_mem T.object
      (show mixedPoint a t ∈ T.object.carrier from hx)

set_option maxHeartbeats 1500000 in
/-- A regular field bijection transports the form by division by its Jacobian. -/
private def pointwiseFieldTransport {S : SortedSubstructure M₀} {k : ℕ}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (𝒜 : MuVFObject M₀ S k)
    {D : Set (Fin k → K)} (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {p q : (Fin k → K) → Fin k → K}
    (hp : FieldGraph(S, p))
    (hleft : LeftInvOn q p D)
    (hregs : ∀ a ∈ D, ∃ M : Matrix (Fin k) (Fin k) K, HasStrictPartialsAt p a M)
    (hdet : ∀ a ∈ D, ∀ M, HasStrictPartialsAt p a M → M.det ≠ 0) :
    PointwiseFieldTransport 𝒜 p := by
  classical
  let A := fromSorted 𝒜.carrier
  let B := (fun x => (p x.1, x.2)) '' A
  let ω := Section4.MuVFObject.formExt 𝒜
  let M (a : Fin k → K) : Matrix (Fin k) (Fin k) K :=
    if ha : a ∈ D then (hregs a ha).choose else 0
  let J (a : Fin k → K) := (M a).det
  let σ (x : Point[k, 𝒜.rvArity]) := ω (q x.1, x.2) / rv O (J (q x.1))
  have hM a (ha : a ∈ D) : HasStrictPartialsAt p a (M a) := by
    simpa only [M, dite_eq_left ha] using (hregs a ha).choose_spec
  have hJ a (ha : a ∈ D) : HasVFJacobianAt p a (J a) :=
    ⟨M a, fun i j => (hM a ha).hasOrderDerivativeAt_partial j i, rfl⟩
  have hP a t (ha : (a, t) ∈ A) : a ∈ D := hproj ▸ mem_image_of_mem Prod.fst ha
  have hJ0 a (ha : a ∈ D) : J a ≠ 0 :=
    hdet a ha _ (hM a ha)
  have hGraph := Section4.diamond_field_graph (A := A) (MixedPred.of_set 𝒜.definable) hp
  have hFinite (b : Fin k → K) : {t | (b, t) ∈ B}.Finite := by
    refine (𝒜.finiteFibers (q b)).subset ?_
    rintro t ⟨⟨a, s⟩, ha, hab⟩
    apply (IntegrationTCVF.Section4.mem_mixedTuple_image_iff (q b) t).mpr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    change (q (p a), s) ∈ A
    rwa [hleft (hP a s ha)]
  have hσEq a t (ha : (a, t) ∈ A) : σ (p a, t) = ω (a, t) / rv O (J a) := by
    change ω (q (p a), t) / rv O (J (q (p a))) = _
    rw [hleft (hP a t ha)]
  have hFormNZ : ∀ x ∈ B, σ x ≠ 0 := by
    rintro _ ⟨⟨a, t⟩, ha, rfl⟩
    rw [hσEq a t ha]
    exact rv_div_ne_zero (Section4.diamond_formExt_ne_zero 𝒜 ha)
      ((map_ne_zero (rv O)).mpr (hJ0 a (hP a t ha)))
  have hFormDef : MixedPred (O := O) (J := L) (P := P) S (I := Fin k)
      (R := Fin 𝒜.rvArity ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ B ∧ t (.inr 0) = σ (v, t ∘ Sum.inl)) := by
    let R := (Fin 𝒜.rvArity ⊕ Fin 1) ⊕ Fin 2
    have hωdef := (Section4.MuVFObject.mixedPred_formExt 𝒜).comap (Sum.inr : Fin k → Fin k ⊕ Fin k)
      (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr (0 : Fin 2)) : Fin 𝒜.rvArity ⊕ Fin 1 → R)
    have hjdef := (Section4.mixedPred_hasVFJacobian_rv hF p
      (hp.comap id (Empty.elim : Empty → Unit))).comap
      (Sum.inr : Fin k → Fin k ⊕ Fin k) (fun _ => (Sum.inr (1 : Fin 2) : R))
    have hpdef := hp.comap Sum.swap (Empty.elim : Empty → R)
    have hdiv := Section4.mixedPred_of_isRVSet (I := Fin k ⊕ Fin k)
      (isRVSet_div (S := S) (Sum.inr (0 : Fin 2) : R) (Sum.inr (1 : Fin 2))
        (Sum.inl (Sum.inr 0))) id
    refine ((hωdef.and (hpdef.and (hjdef.and hdiv))).exists_mixed
      (Y := Fin k) (Z := Fin 2)).congr fun b t => ?_
    change (∃ (a : Fin k → K) (w : Fin 2 → RV0 O), ((a, t ∘ Sum.inl) ∈ A ∧
      w 0 = ω (a, t ∘ Sum.inl)) ∧ b = p a ∧
      (∃ J', HasVFJacobianAt p a J' ∧ rv O J' = w 1) ∧ t (.inr 0) = w 0 / w 1) ↔ _
    constructor
    · rintro ⟨a, w, ⟨ha, hw⟩, rfl, ⟨J', hj', hrv'⟩, he⟩
      refine ⟨⟨(a, t ∘ Sum.inl), ha, rfl⟩, ?_⟩
      rw [hσEq a _ ha, ← Section4.hasVFJacobianAt_unique hj' (hJ a (hP a _ ha)), hrv', ← hw]
      exact he
    · rintro ⟨⟨⟨a, t'⟩, ha, he⟩, hw⟩
      obtain ⟨rfl, ht⟩ := Prod.mk.inj he
      change t' = t ∘ Sum.inl at ht
      subst t'
      rw [hσEq a _ ha] at hw
      exact ⟨a, ![ω (a, t ∘ Sum.inl), rv O (J a)], ⟨ha, rfl⟩, rfl,
        ⟨J a, hJ a (hP a _ ha), rfl⟩, hw⟩
  refine ⟨σ, Section4.mixedPred_image hGraph, hFinite, hFormNZ, hFormDef, fun x hx J' hJ' => ?_⟩
  rw [hσEq x.1 x.2 hx, Section4.hasVFJacobianAt_unique hJ' (hJ x.1 (hP x.1 x.2 hx))]

/-- A pure graph regular on the field projection gives a weighted field transport. -/
private def pointwiseTransportOfPureGraph {S : SortedSubstructure M₀} {k : ℕ}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (𝒜 : MuVFObject M₀ S k)
    {D : Set (Fin k → K)} (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {R : VF[k] → VF[k] → Prop}
    (hR : PureFieldGraph S R) (hreg : ∀ a ∈ D, PureFieldGraph.RegularAt R a) :
    PointwiseFieldTransport 𝒜 (PureFieldGraph.toFun R) := by
  have hDom a (ha : a ∈ D) := interior_subset (hreg a ha).1
  exact pointwiseFieldTransport hF 𝒜 hproj (hR.toFun_definable hF)
    (fun a ha => hR.leftInvOn_toFun (hDom a ha))
    (fun a ha => ⟨_, (hreg a ha).2.2.choose_spec.choose_spec.1⟩)
    (fun a ha M hM => by
      obtain ⟨_, _, J, _, hJ, _, hn⟩ := hreg a ha
      rw [Section4.hasStrictPartialsAt_matrix_unique hM hJ]
      exact hn)

/-- The identity on the carrier gives the initial step to the transported object. -/
private theorem pointwiseTransportBase {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k)
    {D : Set (Fin k → K)} (hD : IsOpen D) (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {p : (Fin k → K) → Fin k → K} (hfix : EqOn p id D) (T : PointwiseFieldTransport 𝒜 p) :
    ∃ g, PointwiseUnaryPath 𝒜 T.object g ∧
      EqOn g (fun x => (p x.1, x.2)) (fromSorted 𝒜.carrier) := by
  have hP x (hx : x ∈ fromSorted 𝒜.carrier) : x.1 ∈ D := hproj ▸ mem_image_of_mem _ hx
  have he : EqOn (fun x => (p x.1, x.2)) id (fromSorted 𝒜.carrier) :=
    fun x hx => Prod.ext (hfix (hP x hx)) rfl
  have hcar : fromSorted T.object.carrier = fromSorted 𝒜.carrier :=
    T.carrier.trans (he.image_eq.trans (image_id _))
  have hg := Section4.diamond_field_graph (p := id) (A := fromSorted 𝒜.carrier)
    (MixedPred.of_set 𝒜.definable) ((MixedPred.iInter fun i : Fin k =>
      MixedPred.eq_vf (S := S) (R := Empty) (Sum.inr i) (Sum.inl i)).congr
        fun _ _ => funext_iff.symm)
  suffices hform : ∀ x ∈ fromSorted 𝒜.carrier,
      MuVFObject.formExt 𝒜 x = MuVFObject.formExt T.object x by
    exact ⟨id, pointwiseRecodingPath (A := 𝒜) (B := T.object) id hg Function.injective_id.injOn
      ((image_id _).trans hcar.symm) hform, he.symm⟩
  intro x hx
  have hJ : HasVFJacobianAt p x.1 1 := Section4.diamond_hasVFJacobian_congr hD (hP x hx) hfix.symm
    ⟨1, fun i j => by simpa only [Matrix.one_apply, id_eq] using
      hasOrderDerivativeAt_update_coord x.1 i j, Matrix.det_one⟩
  have ht := (T.formExt (mem_image_of_mem _ hx)).trans (T.transport x hx 1 hJ)
  change MuVFObject.formExt T.object (p x.1, x.2) = _ at ht
  rw [show (p x.1, x.2) = x from he hx] at ht
  change MuVFObject.formExt 𝒜 x = MuVFObject.formExt T.object x
  rw [ht, map_one]
  have h := rv_div_mul_aux (Section4.diamond_formExt_ne_zero 𝒜 hx)
    ((map_ne_zero (rv O)).mpr (one_ne_zero (α := K)))
  rw [map_one, mul_one (M := RV0 O)] at h
  exact h.symm

/-- The unary factor defines a pointwise step between consecutive field transports. -/
private theorem pointwiseTransportSnoc {S : SortedSubstructure M₀} {k : ℕ}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (𝒜 : MuVFObject M₀ S k) {D : Set (Fin k → K)}
    (hD : IsOpen D) (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {Q R : VF[k] → VF[k] → Prop}
    (hQ : PureFieldGraph S Q) (hR : PureFieldGraph S R) (i : Option (Fin k))
    (hfix : ∀ a b, R a b → ∀ j, some j ≠ i → b .vf j = a .vf j)
    (hQreg : ∀ a ∈ D, PureFieldGraph.RegularAt Q a)
    (hStep : ∀ a ∈ D, PureFieldGraph.RegularAt R (PureFieldGraph.toFun Q a))
    (hComp : ∀ a ∈ D, PureFieldGraph.RegularAt (fun a c => ∃ b, Q a b ∧ R b c) a)
    (TQ : PointwiseFieldTransport 𝒜 (PureFieldGraph.toFun Q))
    (TC : PointwiseFieldTransport 𝒜 (PureFieldGraph.toFun (fun a c => ∃ b, Q a b ∧ R b c))) :
    ∃ f, PointwiseUnaryPath TQ.object TC.object f ∧
      EqOn f (fun x => (PureFieldGraph.toFun R x.1, x.2)) (fromSorted TQ.object.carrier) := by
  let : OrderTopology K := ⟨rfl⟩
  let p := PureFieldGraph.toFun Q
  let g := PureFieldGraph.toFun R
  let h := PureFieldGraph.toFun (fun a c => ∃ b, Q a b ∧ R b c)
  let A := fromSorted 𝒜.carrier
  have hP x (hx : x ∈ A) : x.1 ∈ D := hproj ▸ mem_image_of_mem Prod.fst hx
  have hEq : EqOn (g ∘ p) h D := fun a ha =>
    (hQ.toFun_comp hR (interior_subset (hComp a ha).1)).symm
  have hDom x (hx : x ∈ fromSorted TQ.object.carrier) : x.1 ∈ PureFieldGraph.domain R := by
    rw [TQ.carrier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact interior_subset (hStep y.1 (hP y hy)).1
  have hImage : (fun x : Point[k, 𝒜.rvArity] => (g x.1, x.2)) ''
      fromSorted TQ.object.carrier = fromSorted TC.object.carrier := by
    rw [TQ.carrier, TC.carrier, image_image]
    exact EqOn.image_eq (fun x hx => Prod.ext (hEq (hP x hx)) rfl)
  have hInj : InjOn (fun x : Point[k, 𝒜.rvArity] => (g x.1, x.2))
      (fromSorted TQ.object.carrier) := fun x hx y hy he => by
    have h2 := congrArg Prod.snd he
    exact Prod.ext (hR.bijOn_toFun.injOn (hDom x hx) (hDom y hy) (congrArg Prod.fst he)) h2
  have hUnary : IsUnaryStepOn (O := O) (fromSorted TQ.object.carrier)
      (fun x : Point[k, 𝒜.rvArity] => (g x.1, x.2)) := by
    cases i with
    | none =>
      exact Or.inr (fun x hx => funext fun j =>
        hfix _ _ (PureFieldGraph.mem_toFun (hDom x hx)) j (by simp))
    | some i =>
      exact Or.inl ⟨i, fun x hx j hj =>
        hfix _ _ (PureFieldGraph.mem_toFun (hDom x hx)) j (by simpa using hj)⟩
  have hGraph := Section4.diamond_field_graph (A := fromSorted TQ.object.carrier)
    (MixedPred.of_set TQ.object.definable) (hR.toFun_definable hF)
  have hDiff : ∀ x ∈ fromSorted TQ.object.carrier, ∃ M, HasStrictPartialsAt g x.1 M := by
    intro x hx
    rw [TQ.carrier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨_, _, M, _, hM, _, _⟩ := hStep y.1 (hP y hy)
    exact ⟨M, hM⟩
  suffices hJ : ∀ x ∈ fromSorted TQ.object.carrier, ∀ JG, HasVFJacobianAt g x.1 JG →
      MuVFObject.formExt TQ.object x =
        MuVFObject.formExt TC.object (g x.1, x.2) * rv O JG by
    let s : PointwiseUnaryStep TQ.object TC.object :=
      ⟨fun x => (g x.1, x.2), hUnary, hInj, hImage, hGraph, hDiff, hJ⟩
    exact ⟨s.map, .cons s (.refl _), fun _ _ => rfl⟩
  intro x hx JG hJG
  rw [TQ.carrier] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyD := hP y hy
  obtain ⟨_, _, MP, _, hMP, _, hMP0⟩ := hQreg y.1 hyD
  obtain ⟨_, _, MG, _, hMG, _, hMG0⟩ := hStep y.1 hyD
  have hJP : HasVFJacobianAt p y.1 MP.det :=
    ⟨MP, fun i j => hMP.hasOrderDerivativeAt_partial j i, rfl⟩
  have hJGe := Section4.hasVFJacobianAt_unique hJG
    ⟨MG, fun i j => hMG.hasOrderDerivativeAt_partial j i, rfl⟩
  have hJC := Section4.diamond_hasVFJacobian_congr hD hyD hEq
    (J := MG.det * MP.det) ⟨MG * MP, fun i j => by
      rw [Matrix.mul_apply]
      exact hMG.hasOrderDerivativeAt_curve (γ := fun r => p (Function.update y.1 j r))
        (by rw [Function.update_eq_self]) (fun l => hMP.hasOrderDerivativeAt_partial j l) i,
      Matrix.det_mul _ _⟩
  change MuVFObject.formExt TQ.object (p y.1, y.2) =
    MuVFObject.formExt TC.object (g (p y.1), y.2) * rv O JG
  rw [show g (p y.1) = h y.1 from hEq hyD, hJGe,
    TQ.formExt (mem_image_of_mem _ hy), TC.formExt (mem_image_of_mem _ hy),
    TQ.transport y hy _ hJP, TC.transport y hy _ hJC, map_mul,
    mul_comm (rv O MG.det) (rv O MP.det)]
  let w := MuVFObject.formExt 𝒜 y
  let rp := rv O MP.det
  let rg := rv O MG.det
  change w / rp = w / (rp * rg) * rg
  have hdiv : w / (rp * rg) = (w / rp) / rg := by
    rw [div_eq_mul_inv w (rp * rg), mul_inv_rev rp rg, mul_comm rg⁻¹ rp⁻¹, ← mul_assoc,
      ← div_eq_mul_inv w rp, ← div_eq_mul_inv (w / rp) rg]
  rw [hdiv]
  exact (rv_div_mul_aux
    (rv_div_ne_zero (Section4.diamond_formExt_ne_zero 𝒜 hy) ((map_ne_zero (rv O)).mpr hMP0))
    ((map_ne_zero (rv O)).mpr hMG0)).symm

/-- A regular unary field path transports a measured object along its composite field map. -/
private theorem pointwisePathOfRegularPath {S : SortedSubstructure M₀} {k : ℕ}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (𝒜 : MuVFObject M₀ S k)
    {D : Set (Fin k → K)} (hD : IsOpen D) (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {Q : VF[k] → VF[k] → Prop}
    (path : RegularPureUnaryPath S D Q) :
    ∃ (T : PointwiseFieldTransport 𝒜 (PureFieldGraph.toFun Q))
      (g : Point[k, 𝒜.rvArity] → Point[k, 𝒜.rvArity]),
      PointwiseUnaryPath 𝒜 T.object g ∧
      EqOn g (fun x => (PureFieldGraph.toFun Q x.1, x.2)) (fromSorted 𝒜.carrier) := by
  induction path with
  | base hQ hfix hreg =>
    let T := pointwiseTransportOfPureGraph hF 𝒜 hproj hQ hreg
    obtain ⟨g, hg, he⟩ := pointwiseTransportBase 𝒜 hD hproj hfix T
    exact ⟨T, g, hg, he⟩
  | snoc path hR i hfix hStep hComp ih =>
    obtain ⟨TQ, f, hf, he⟩ := ih
    let TC := pointwiseTransportOfPureGraph hF 𝒜 hproj (path.graph.comp hR) hComp
    obtain ⟨g, hg, he'⟩ := pointwiseTransportSnoc hF 𝒜 hD hproj path.graph
      hR i hfix path.regular hStep hComp TQ TC
    refine ⟨TC, g ∘ f, Section4.PointwiseUnaryPath.comp hf hg, fun x hx => ?_⟩
    have hxD : x.1 ∈ D := hproj ▸ mem_image_of_mem Prod.fst hx
    rw [Function.comp_apply, he' ((Section4.PointwiseUnaryPath.bijOn hf).mapsTo hx), he hx]
    exact Prod.ext (path.graph.toFun_comp hR (interior_subset (hComp x.1 hxD).1)).symm rfl

/-- A recoding with matching field coordinates and forms gives a differentiable unary path. -/
private theorem pointwisePathRecodeOfSet
    {S : SortedSubstructure M₀} {k : ℕ}
    (A : MuVFObject M₀ S k)
    {U : Set (Fin A.rvArity → RV0 O)} {V : Set (Fin k → RV0 O)}
    (hV : isRVSet M₀ S V)
    (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0) (σ : (Fin k → RV0 O) → RV0 O)
    (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hσ : isRVSet M₀ S VolGraph(V, σ))
    {Φ : (Fin A.rvArity → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S TupleGraph(U, Φ))
    (hc : ∀ a u, (a, u) ∈ fromSorted A.carrier ↔ u ∈ U ∧ rv O ∘ a = Φ u)
    (hform : ∀ x ∈ fromSorted A.carrier, MuVFObject.formExt A x = σ (Φ x.2)) :
    PointwiseUnaryPath A (MuRVObject.lift (MuRVObject.ofSet V hV hVnz σ hσnz hσ))
      (fun x => (x.1, Φ x.2)) := by
  let B := MuRVObject.lift (MuRVObject.ofSet V hV hVnz σ hσnz hσ)
  have hB (a u) : (a, u) ∈ fromSorted B.carrier ↔ u ∈ V ∧ rv O ∘ a = u :=
    Section4.mem_idLift_iff hV hVnz (mixedPoint a u)
  have hU x (hx : x ∈ fromSorted A.carrier) : x.2 ∈ U := ((hc x.1 x.2).mp hx).1
  have hmap : MapsTo (fun x => (x.1, Φ x.2)) (fromSorted A.carrier) (fromSorted B.carrier) :=
    fun x hx => (hB _ _).mpr ⟨hΦb.mapsTo (hU x hx), ((hc _ _).mp hx).2⟩
  have hbij : BijOn (fun x => (x.1, Φ x.2)) (fromSorted A.carrier) (fromSorted B.carrier) := by
    refine ⟨hmap, fun x hx y hy he => Prod.ext (congrArg (fun z : Point[k, k] => z.1) he)
      (hΦb.injOn (hU x hx) (hU y hy) (congrArg Prod.snd he)), ?_⟩
    rintro ⟨a, v⟩ hv
    obtain ⟨u, hu, rfl⟩ := hΦb.surjOn ((hB a v).mp hv).1
    exact ⟨(a, u), (hc a u).mpr ⟨hu, ((hB a (Φ u)).mp hv).2⟩, rfl⟩
  have hg : MixedOver(S) (GraphOn (fromSorted A.carrier) fun x => (x.1, Φ x.2)) :=
    (((MixedPred.of_set A.definable).comap Sum.inl Sum.inl).and
      ((MixedPred.iInter fun i : Fin k => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
        (Section4.mixedPred_of_isRVSet (I := Fin k ⊕ Fin k) hΦ id))).congr fun v t =>
      and_congr_right fun ha =>
        ⟨fun ⟨hv, _, ht⟩ => Prod.ext (funext hv) ht.symm, fun he =>
          ⟨fun i => congrFun (congrArg Prod.fst he) i, hU (v ∘ Sum.inl, t ∘ Sum.inl) ha,
            (congrArg Prod.snd he).symm⟩⟩
  exact pointwiseRecodingPath (A := A) (B := B) Φ hg hbij.injOn hbij.image_eq fun x hx =>
    (hform x hx).trans (Section4.formExt_liftOfSet hV hVnz σ hσnz hσ (hmap hx)).symm

/-- A regular unary field path with the required Jacobian transports the lifted forms pointwise. -/
theorem pointwiseLiftRegularPiece
    {S : SortedSubstructure M₀} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ u ∈ U, ω u ≠ 0) (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S VolGraph(U, ω)) (hσ : isRVSet M₀ S VolGraph(V, σ))
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S TupleGraph(U, Φ))
    {g : (Fin k → K) → Fin k → K}
    (hgb : BijOn g {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hgΦ : ∀ a, rv O ∘ a ∈ U → rv O ∘ g a = Φ (rv O ∘ a))
    (hJ : ∀ a, rv O ∘ a ∈ U → ∀ J, HasVFJacobianAt g a J →
      ω (rv O ∘ a) = σ (Φ (rv O ∘ a)) * rv O J)
    {R : VF[k] → VF[k] → Prop}
    (hpath : RegularPureUnaryPath S {a | rv O ∘ a ∈ U} R)
    (he : EqOn (PureFieldGraph.toFun R) g {a | rv O ∘ a ∈ U}) :
    ∃ p, PointwiseUnaryPath (MuRVObject.lift (MuRVObject.ofSet U hU hUnz ω hωnz hω))
      (MuRVObject.lift (MuRVObject.ofSet V hV hVnz σ hσnz hσ)) p ∧
      ∀ x ∈ fromSorted (MuRVObject.lift (MuRVObject.ofSet U hU hUnz ω hωnz hω)).carrier,
        (p x).2 = Φ x.2 := by
  let A := MuRVObject.lift (MuRVObject.ofSet U hU hUnz ω hωnz hω)
  let D : Set (Fin k → K) := {a | rv O ∘ a ∈ U}
  have hA (a u) : (a, u) ∈ fromSorted A.carrier ↔ u ∈ U ∧ rv O ∘ a = u :=
    Section4.mem_idLift_iff hU hUnz (mixedPoint a u)
  have hp : Prod.fst '' fromSorted A.carrier = D := by
    ext a
    constructor
    · rintro ⟨⟨b, u⟩, hb, rfl⟩
      obtain ⟨hu, e⟩ := (hA b u).mp hb
      exact e.symm ▸ hu
    · intro ha
      exact ⟨(a, rv O ∘ a), (hA _ _).mpr ⟨ha, rfl⟩, rfl⟩
  have hD : IsOpen D := by
    have hUnion : D = ⋃ u : U, {a | rv O ∘ a = u.val} := by
      ext a
      simp only [mem_iUnion, mem_ofPred_eq, D]
      exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨u, e⟩ => e.symm ▸ u.property⟩
    rw [hUnion]
    exact isOpen_iUnion fun u =>
      (Section4.isClopen_rv_tuple_fiber hc0 hc (hUnz u.val u.property)).isOpen
  obtain ⟨T, p, hpathT, heT⟩ := pointwisePathOfRegularPath hF A hD hp hpath
  let B := T.object
  have hB (a u) : (a, u) ∈ fromSorted B.carrier ↔ u ∈ U ∧ rv O ∘ a = Φ u := by
    change (a, u) ∈ fromSorted T.object.carrier ↔ _
    rw [T.carrier]
    constructor
    · rintro ⟨⟨b, t⟩, hb, hba⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hba
      obtain ⟨ht, ht'⟩ := (hA b t).mp hb
      have hbd : b ∈ D := show rv O ∘ b ∈ U from ht'.symm ▸ ht
      exact ⟨ht, (congrArg (rv O ∘ ·) (he hbd)).trans ((hgΦ b hbd).trans (congrArg Φ ht'))⟩
    · rintro ⟨hu, hra⟩
      obtain ⟨b, hb, hr⟩ := hgb.surjOn (show rv O ∘ a ∈ V from hra.symm ▸ hΦb.mapsTo hu)
      have hbu : rv O ∘ b = u := hΦb.injOn hb hu ((hgΦ b hb).symm.trans
        ((congrArg (rv O ∘ ·) hr).trans hra))
      exact ⟨(b, u), (hA _ _).mpr ⟨hu, hbu⟩, Prod.ext ((he hb).trans hr) rfl⟩
  suffices hform : ∀ x ∈ fromSorted B.carrier, MuVFObject.formExt B x = σ (Φ x.2) by
    have hq := pointwisePathRecodeOfSet B hV hVnz σ hσnz hσ hΦb hΦ hB hform
    refine ⟨_, Section4.PointwiseUnaryPath.comp hpathT hq, fun x hx => ?_⟩
    have htag := congrArg (fun z : Point[k, k] => z.2) (heT hx)
    exact congrArg Φ htag
  rintro ⟨a, u⟩ ha
  change (a, u) ∈ fromSorted T.object.carrier at ha
  rw [T.carrier] at ha
  obtain ⟨⟨b, t⟩, hb, hba⟩ := ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hba
  obtain ⟨ht, ht'⟩ := (hA b t).mp hb
  have hbd : b ∈ D := show rv O ∘ b ∈ U from ht'.symm ▸ ht
  obtain ⟨_, _, J, _, hJb, _, hJ0⟩ := hpath.regular b hbd
  have hj : HasVFJacobianAt (PureFieldGraph.toFun R) b J.det :=
    ⟨J, fun i j => hJb.hasOrderDerivativeAt_partial j i, rfl⟩
  have heq := hJ b hbd J.det (Section4.diamond_hasVFJacobian_congr hD hbd he hj)
  have hform := (T.formExt (mem_image_of_mem _ hb)).trans (T.transport (b, t) hb J.det hj)
  change MuVFObject.formExt T.object (PureFieldGraph.toFun R b, t) = σ (Φ t)
  rw [hform, Section4.formExt_liftOfSet hU hUnz ω hωnz hω hb, ← ht', heq,
    mul_comm (σ (Φ (rv O ∘ b))) (rv O J.det)]
  exact rv_mul_div_cancel_left O ((map_ne_zero (rv O)).mpr hJ0) _

end IntegrationTCVF.Section4
