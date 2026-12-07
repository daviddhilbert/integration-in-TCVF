module

public import TCVFSection5.PaperHeads
public import TCVFSection4.PaperSpecialChain
public import TCVFSection4.PaperSpecialPrepared
public import TCVFSection4.RelativePaperSpecial
public import TCVFSection4.PaperCovarianceUniform
import TCVFSection5.PseudoLiftedChains

/-! Fiberwise special covariant heads on proper invariant sets and their measured standard contractions. -/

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
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

attribute [local instance] Preorder.topology

variable {n k d r s m : ℕ}

/-- A pseudo unary map on the source agrees with an alternating lift composed with
the initial regularization. A proper descending chain already admits regularization
and has an alternating form after regularization. When bounded preparation is needed,
the partition preparation comes first so that regularization preserves the proper domain. -/
@[expose] def PaperUnarySpecial (B : SortedSubstructure M₀) (kind : SpecialKind)
    (D : Set (Pt 1 (Fin r))) (G : Pt 1 (Fin r) → Pt 1 (Fin s)) : Prop :=
  match kind with
  | .pseudo => ∃ G' : Pt 1 (Fin (1 + r)) → Pt 1 (Fin s),
      IsPaperSpecialCovariant B .pseudo (regularize O '' D) G' ∧
      EqOn (G' ∘ regularize O) G D
  | .proper => IsPaperProperSpecialCovariant B (fun _ _ => True) D G

/-- The regularization and alternating lift give an ordinary pseudo chain on the source. -/
theorem PaperUnarySpecial.pseudo_exists_ofLength {B : SortedSubstructure M₀}
    {D : Set (Pt 1 (Fin r))} {G : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : PaperUnarySpecial B .pseudo D G) :
    ∃ ℓ, IsSpecialCovariantOfLength B .pseudo ℓ D G := by
  obtain ⟨G', ⟨ℓ, _, hG'⟩, hG⟩ := h
  refine ⟨ℓ, ?_⟩
  simpa only [Nat.zero_add] using
    ((IsSpecialCovariantOfLength.regularize (kind := .pseudo) D trivial).comp
      (pseudoAlternatingChain_toOfLength hG'.toChain)).congr hG

/-- Both kinds of unary special covariant maps are injective on their domains. -/
theorem PaperUnarySpecial.injOn {B : SortedSubstructure M₀} {kind : SpecialKind}
    {D : Set (Pt 1 (Fin r))} {G : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : PaperUnarySpecial B kind D G) : InjOn G D := by
  cases kind with
  | pseudo =>
    obtain ⟨_, hG⟩ := h.pseudo_exists_ofLength
    exact hG.injOn
  | proper =>
    exact IsPaperProperSpecialCovariant.injOn h

/-- A proper head fixes the other field coordinates and all original RV coordinates.
The entire map is continuous on its VF fibers and proper covariant over the base. Over
each fixed tail and original RV tuple the unary map is presented by a special covariant
lift, with the kind and the preparation allowed to vary with the fiber. On a pseudo fiber,
`PaperFiberPresentation` presents the alternating lift composed with the initial regularization,
as in `PaperPseudoFiberSpecial`. The image contains every point of each selected leading-term
disc. The target bundles finiteness over the selected
coordinates, derived in the contraction construction from head-start finiteness and
the special covariant maps. -/
structure PaperProperHead (A : Fam (n + 1) k) where
  target : Fam n (k + 1)
  lift : Pt (n + 1) A.tags → Pt (n + 1) target.tags
  old : A.tags ↪ target.tags
  lead : target.tags
  fresh : lead ∉ Set.range old
  oldSel : ∀ j, target.select j.castSucc = old (A.select j)
  newSel : target.select (Fin.last k) = lead
  keepTail : ∀ p ∈ A.carrier, (lift p).1 ∘ Fin.succ = p.1 ∘ Fin.succ
  keepOld : ∀ p ∈ A.carrier, (lift p).2 ∘ old = p.2
  srcArity : ℕ
  dstArity : ℕ
  src : Fin srcArity ≃ A.tags
  dst : Fin dstArity ≃ target.tags
  sourceProper : IsProperInvariant O A.carrier
  covariant : IsProperCovariantOver S (numberedFamily A src) (numberedMap src dst lift)
  continuous : ∀ u v, ContinuousOn (fiberMap (numberedMap src dst lift) u)
    (fiberDom (numberedFamily A src) (numberedMap src dst lift) u v)
  image : lift '' A.carrier =
    {q | (q.1 ∘ Fin.succ, q.2) ∈ target.carrier ∧ rv O (q.1 0) = q.2 lead}
  special : ∀ b t, (paperFiberSource A src b t).Nonempty →
    ∃ (s : ℕ) (G : Pt 1 (Fin srcArity) → Pt 1 (Fin s)) (kind : SpecialKind),
      PaperUnarySpecial (paperMixedBase S b t) kind (paperFiberSource A src b t) G ∧
      PaperFiberPresentation A src b t lift G

namespace PaperProperHead

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 1) k}
  (H : PaperProperHead A)

/-- The contracted family consists of the labels that occur over each tail. -/
theorem contract_image : contractHead H.lift '' A.carrier = H.target.carrier := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := mem_image_of_mem H.lift hp
    rw [H.image] at h
    exact h.1
  · intro hz
    obtain ⟨x, hx⟩ := rv_surjective O (z.2 H.lead)
    have h : (Fin.cons x z.1, z.2) ∈ H.lift '' A.carrier := by
      rw [H.image]
      simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_comp_succ] using And.intro hz hx
    obtain ⟨p, hp, he⟩ := h
    exact ⟨p, hp, by simp only [contractHead, he, Fin.cons_comp_succ]⟩

/-- Contracting a head retains all of its bounded output RV coordinates. -/
theorem target_doublyBounded : IsDoublyBoundedRV O (Prod.snd '' H.target.carrier) := by
  obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp H.covariant.doublyBounded_ran
  refine (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ j
  rw [← H.contract_image] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have he : (p.2 ∘ H.src) ∘ H.src.symm = p.2 :=
    funext fun i => congrArg p.2 (H.src.apply_symm_apply i)
  have hmem : (p.1, p.2 ∘ H.src) ∈ numberedFamily A H.src := by
    change (p.1, (p.2 ∘ H.src) ∘ H.src.symm) ∈ A.carrier
    rwa [he]
  have hval := hb _ ⟨_, mem_image_of_mem _ hmem, rfl⟩ (H.dst.symm j)
  simpa only [numberedMap, he, contractHead, Function.comp_apply, H.dst.apply_symm_apply] using hval

/-- The range-fiber invariance radius also works after dropping the moving coordinate. -/
theorem targetProper {F : OrderedFieldTerms L} (I : CovarianceInputs O P F) :
    IsProperInvariant O H.target.carrier := by
  let X := numberedFamily A H.src
  let f := numberedMap H.src H.dst H.lift
  have hcov := H.covariant
  have htop : IsProperCovariantOver (⊤ₛ : SortedSubstructure M₀) X f := by
    refine ⟨MixedPred.toTop hcov.definable, hcov.bounded_dom, hcov.bounded_ran,
      hcov.doublyBounded_dom, hcov.doublyBounded_ran, fun w hw => ?_⟩
    obtain ⟨α, β, hα, hβ, hr⟩ := hcov.radii w hw
    have hbase : ∀ s, (rvTupleBase S w).carrier s ⊆
        (rvTupleBase (⊤ₛ : SortedSubstructure M₀) w).carrier s := fun s x _ =>
      carrier_subset_rvTupleBase w s (mem_univ x)
    exact ⟨α, β, fun i => (hα i).mono hbase, fun i => (hβ i).mono hbase, hr⟩
  have hpts : BaseVFPoints (⊤ₛ : SortedSubstructure M₀) :=
    fun _ _ ⟨x, hx⟩ => ⟨x, hx, fun i => mem_univ (x .vf i)⟩
  obtain ⟨δ, hδ, _, hδinv⟩ := htop.exists_uniform I hpts
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hcov.bounded_ran
  have hrecover (p : Pt (n + 1) A.tags) : (p.2 ∘ H.src) ∘ H.src.symm = p.2 :=
    funext fun i => congrArg p.2 (H.src.apply_symm_apply i)
  have hpack (p : Pt (n + 1) A.tags) (hp : p ∈ A.carrier) : (p.1, p.2 ∘ H.src) ∈ X := by
    change (p.1, (p.2 ∘ H.src) ∘ H.src.symm) ∈ A.carrier
    rwa [hrecover]
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, H.target_doublyBounded,
    δ, hδ, fun t => (isInvariant_const_iff hδ).mpr ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ i
    rw [← H.contract_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hb' := hb (f (p.1, p.2 ∘ H.src)).1
      ⟨_, ⟨_, hpack p hp, rfl⟩, rfl⟩ i.succ
    simpa only [f, numberedMap, hrecover, contractHead, Function.comp_apply] using hb'
  · intro b hb b' hbb'
    have hbt : (b, t) ∈ H.target.carrier := hb
    rw [← H.contract_image] at hbt
    obtain ⟨p, hp, hpt⟩ := hbt
    let p₀ := (p.1, p.2 ∘ H.src)
    have hp₀ : p₀ ∈ X := hpack p hp
    have htail : (f p₀).1 ∘ Fin.succ = b := by
      simpa only [p₀, f, numberedMap, hrecover, contractHead] using congrArg Prod.fst hpt
    have htags : (f p₀).2 = t ∘ H.dst := by
      have ht : (H.lift p).2 = t := congrArg Prod.snd hpt
      simpa only [p₀, f, numberedMap, hrecover] using congrArg (fun u => u ∘ H.dst) ht
    have hindex : Fin.append p₀.2 (t ∘ H.dst) ∈ fiberIndex X f := by
      simp only [fiberIndex, mem_ofPred_eq, leftPart_append, rightPart_append]
      exact ⟨p₀.1, hp₀, htags⟩
    obtain ⟨_, _, _, _, _, _, _, hi⟩ := hδinv _ hindex
    rw [leftPart_append, rightPart_append] at hi
    have hmem : (f p₀).1 ∈ fiberRan X f p₀.2 (t ∘ H.dst) :=
      ⟨p₀.1, ⟨hp₀, htags⟩, rfl⟩
    have hmem' : Fin.cons ((f p₀).1 0) b' ∈ fiberRan X f p₀.2 (t ∘ H.dst) := by
      apply (isInvariant_const_iff hδ).mp hi _ hmem
      rw [mem_openPolydisc] at hbb' ⊢
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [zero_lt_iff.mpr hδ]
      · have htailj := congrFun htail j
        simp only [Function.comp_apply] at htailj
        simpa only [Fin.cons_succ, htailj] using hbb' j
    obtain ⟨a, ⟨ha, hat⟩, haf⟩ := hmem'
    let x : Pt (n + 1) A.tags := (a, p₀.2 ∘ H.src.symm)
    have hx : x ∈ A.carrier := ha
    change (b', t) ∈ H.target.carrier
    rw [← H.contract_image]
    refine ⟨x, hx, Prod.ext ?_ ?_⟩
    · change (H.lift x).1 ∘ Fin.succ = b'
      change (H.lift x).1 = Fin.cons ((f p₀).1 0) b' at haf
      rw [haf, Fin.cons_comp_succ]
    · change (H.lift x).2 = t
      change (H.lift x).2 ∘ H.dst = t ∘ H.dst at hat
      exact H.dst.surjective.injective_comp_right hat

/-- The retained tail and RV tags reduce injectivity to the unary special covariant maps. -/
theorem injOn : InjOn H.lift A.carrier := by
  intro p hp q hq he
  let b := p.1 ∘ Fin.succ
  have hb : b = q.1 ∘ Fin.succ := by
    change p.1 ∘ Fin.succ = q.1 ∘ Fin.succ
    rw [← H.keepTail p hp, he, H.keepTail q hq]
  have ht : p.2 = q.2 := by
    rw [← H.keepOld p hp, he, H.keepOld q hq]
  let x : Pt 1 (Fin H.srcArity) := (fun _ => p.1 0, p.2 ∘ H.src)
  let y : Pt 1 (Fin H.srcArity) := (fun _ => q.1 0, p.2 ∘ H.src)
  have ex : (Fin.cons (x.1 0) b, p.2) = p :=
    Prod.ext (Fin.cons_self_tail p.1) rfl
  have ey : (Fin.cons (y.1 0) b, p.2) = q :=
    Prod.ext (hb ▸ Fin.cons_self_tail q.1) ht
  have hx : x ∈ paperFiberSource A H.src b p.2 := ⟨rfl, ex ▸ hp⟩
  have hy : y ∈ paperFiberSource A H.src b p.2 := ⟨rfl, ey ▸ hq⟩
  obtain ⟨_, G, _, hG, code, hcode, _, present⟩ := H.special b p.2 ⟨x, hx⟩
  have ep := present x hx
  have eq := present y hy
  rw [ex] at ep
  rw [ey] at eq
  have hout := ep.symm.trans (he.trans eq)
  have hr := hcode (mem_image_of_mem _ (mem_image_of_mem _ hx))
    (mem_image_of_mem _ (mem_image_of_mem _ hy)) (congrArg Prod.snd hout)
  have hxy : x = y := hG.injOn hx hy (Prod.ext
    (funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      simpa only [Fin.cons_zero] using congrArg (fun z : Pt (n + 1) H.target.tags => z.1 0) hout)
    (funext fun j => congrFun hr (.inr j)))
  have e := congrArg (fun z : Pt 1 (Fin H.srcArity) => z.1 0) hxy
  refine ex.symm.trans ?_
  rw [e]
  exact ey

/-- Every occurring raw RV tuple in a unary image carries its full leading-term fiber. -/
theorem fiber_pullback {S : SortedSubstructure M₀} {A : RetainedFieldFamily M₀ S (n + 1) k}
    (H : PaperProperHead A) {b : Fin n → K} {t : A.tags → RV0 O}
    {G : Pt 1 (Fin H.srcArity) → Pt 1 (Fin s)}
    (hG : PaperFiberPresentation (O := O) (L := L) (P := P) A H.src b t H.lift G) (q : Pt 1 (Fin s)) :
    q ∈ G '' paperFiberSource A H.src b t ↔
      paperRawLabels q ∈ paperRawLabels '' (G '' paperFiberSource A H.src b t) := by
  refine ⟨fun h => mem_image_of_mem _ h, ?_⟩
  rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
  obtain ⟨code, hcode, _, present⟩ := hG
  let x : Pt (n + 1) A.tags := (Fin.cons (p.1 0) b, t)
  let z : Pt (n + 1) H.target.tags := (Fin.cons (q.1 0) b, code (paperRawLabels (G p)))
  have hx : H.lift x ∈
      {y | (y.1 ∘ Fin.succ, y.2) ∈ H.target.carrier ∧ rv O (y.1 0) = y.2 H.lead} := by
    rw [← H.image]
    exact mem_image_of_mem _ hp.2
  rw [show H.lift x = _ from present p hp] at hx
  have hrv : rv O ((G p).1 0) = rv O (q.1 0) := congrFun he (.inl ())
  have hz : z ∈ H.lift '' A.carrier := by
    rw [H.image]
    simpa only [z, mem_ofPred_eq, Fin.cons_comp_succ, Fin.cons_zero, ← hrv] using hx
  obtain ⟨y, hy, hyz⟩ := hz
  have hb : y.1 ∘ Fin.succ = b := by
    rw [← H.keepTail y hy, hyz]
    exact Fin.cons_comp_succ _ _
  have ht : y.2 = t := by
    rw [← H.keepOld y hy, hyz, ← congrArg Prod.snd (present p hp), H.keepOld x hp.2]
  let p' : Pt 1 (Fin H.srcArity) := (fun _ => y.1 0, t ∘ H.src)
  have hy' : (Fin.cons (p'.1 0) b, t) = y := by
    refine Prod.ext ?_ ht.symm
    change Fin.cons (y.1 0) b = y.1
    rw [← hb]
    exact Fin.cons_self_tail y.1
  have hp' : p' ∈ paperFiberSource A H.src b t := ⟨rfl, hy' ▸ hy⟩
  have h := present p' hp'
  rw [hy', hyz] at h
  have hl := hcode (mem_image_of_mem _ (mem_image_of_mem _ hp))
    (mem_image_of_mem _ (mem_image_of_mem _ hp')) (congrArg Prod.snd h)
  refine ⟨p', hp', Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · rw [Fin.eq_zero i]
    exact (congrArg (fun w : Pt (n + 1) H.target.tags => w.1 0) h).symm
  · exact congrFun (hl.symm.trans he) (.inr j)

end PaperProperHead

/-- A run of proper heads, indexed by its endpoint and its actual composite. -/
inductive PaperProperRun : {n k d : ℕ} → (A : Fam n k) → (B : Fam 0 d) →
    (Pt n A.tags → Pt n B.tags) → Prop
  | done {k : ℕ} (A : Fam 0 k) : PaperProperRun A A id
  | next {n k d : ℕ} {A : Fam (n + 1) k} {C : Fam 0 d}
      (head : PaperProperHead A) {g : Pt n head.target.tags → Pt n C.tags}
      (tail : PaperProperRun head.target C g) :
      PaperProperRun A C (consLift head.lift g)

namespace PaperProperRun

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S n k}
  {B : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S 0 d}

/-- The terminal carrier is the RV image of the composite. -/
theorem terminal_image {f} (h : PaperProperRun A B f) :
    (fun p => (Fin.elim0, (f p).2)) '' A.carrier = B.carrier := by
  induction h with
  | done A =>
    have e : (fun p : Pt 0 A.tags => (Fin.elim0, p.2)) = id := by
      funext p
      exact Prod.ext (Subsingleton.elim _ _) rfl
    simp only [id_eq, e, image_id]
  | @next n k d A C head g tail ih =>
    change ((fun p => (Fin.elim0, (g p).2)) ∘ contractHead head.lift) '' A.carrier = C.carrier
    rw [Set.image_comp, head.contract_image, ih]

/-- The entire terminal RV projection is doubly bounded, including for an empty run. -/
theorem terminal_doublyBounded {f} (h : PaperProperRun A B f)
    (hA : IsDoublyBoundedRV O (Prod.snd '' A.carrier)) :
    IsDoublyBoundedRV O (Prod.snd '' B.carrier) := by
  induction h with
  | done _ => exact hA
  | next head _ ih => exact ih head.target_doublyBounded

/-- All the source RV coordinates can be read at the terminal family. -/
theorem oldTags {f} (h : PaperProperRun A B f) :
    ∃ old : A.tags → B.tags, ∀ p ∈ A.carrier, (f p).2 ∘ old = p.2 := by
  induction h with
  | done A => exact ⟨id, fun _ _ => rfl⟩
  | @next n k d A C head g tail ih =>
    obtain ⟨old, hold⟩ := ih
    refine ⟨old ∘ head.old, fun p hp => ?_⟩
    have hc : contractHead head.lift p ∈ head.target.carrier := by
      rw [← head.contract_image]
      exact mem_image_of_mem _ hp
    change ((g (contractHead head.lift p)).2 ∘ old) ∘ head.old = p.2
    rw [hold _ hc]
    exact head.keepOld p hp

theorem selected_count {f} (h : PaperProperRun A B f) : k + n = d := by
  induction h with
  | done => simp
  | next _ _ ih => omega

/-- The first selected terminal coordinates are the input's head-start coordinates. -/
theorem selected {f} (h : PaperProperRun A B f) {p : Pt n A.tags} (hp : p ∈ A.carrier) (i : Fin k) :
    (f p).2 (B.select (Fin.cast h.selected_count (Fin.castAdd n i))) = p.2 (A.select i) := by
  induction h with
  | done A => rfl
  | @next n k d A C head g tail ih =>
    have hc : contractHead head.lift p ∈ head.target.carrier := by
      rw [← head.contract_image]
      exact mem_image_of_mem _ hp
    have hi : Fin.cast tail.selected_count (Fin.castAdd n i.castSucc) =
        Fin.cast (PaperProperRun.next head tail).selected_count (Fin.castAdd (n + 1) i) := Fin.ext rfl
    change (g (contractHead head.lift p)).2 (C.select _) = _
    rw [← hi, ih hc i.castSucc, head.oldSel]
    exact congrFun (head.keepOld p hp) (A.select i)

/-- The appended selected coordinates are the leading terms in contraction order. -/
theorem selected_lead {f} (h : PaperProperRun A B f) {p : Pt n A.tags} (hp : p ∈ A.carrier)
    (i : Fin n) :
    (f p).2 (B.select (Fin.cast h.selected_count (Fin.natAdd k i))) = rv O ((f p).1 i) := by
  induction h with
  | done A => exact i.elim0
  | @next n k d A C head g tail ih =>
    have hh := mem_image_of_mem head.lift hp
    rw [head.image] at hh
    have hc : contractHead head.lift p ∈ head.target.carrier := hh.1
    refine Fin.cases (motive := fun i =>
      (consLift head.lift g p).2 (C.select
        (Fin.cast (PaperProperRun.next head tail).selected_count (Fin.natAdd k i))) =
          rv O ((consLift head.lift g p).1 i)) ?_ (fun j => ?_) i
    · have hz : Fin.cast tail.selected_count (Fin.castAdd n (Fin.last k)) =
          Fin.cast (PaperProperRun.next head tail).selected_count (Fin.natAdd k 0) :=
        Fin.ext (by simp)
      change (g (contractHead head.lift p)).2 (C.select _) = rv O ((head.lift p).1 0)
      rw [← hz, tail.selected hc, head.newSel]
      exact hh.2.symm
    · have hs : Fin.cast tail.selected_count (Fin.natAdd (k + 1) j) =
          Fin.cast (PaperProperRun.next head tail).selected_count (Fin.natAdd k j.succ) :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)
      change (g (contractHead head.lift p)).2 (C.select _) =
        rv O ((g (contractHead head.lift p)).1 j)
      rw [← hs]
      exact ih hc j

end PaperProperRun

/-- A proper standard contraction in the order `σ`, with a numbered RV endpoint. -/
structure PaperProperStandardContraction (A : Fam n k) (σ : Equiv.Perm (Fin n)) where
  headStart : IsRVHeadStart A
  properDomain : IsProperInvariant O A.carrier
  terminal : Fam 0 (k + n)
  lift : Pt n A.tags → Pt n terminal.tags
  run : PaperProperRun (A.permuteVF σ) terminal lift
  arity : ℕ
  tags : Fin arity ≃ terminal.tags

namespace PaperProperStandardContraction

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S n k}
  {σ : Equiv.Perm (Fin n)} (C : PaperProperStandardContraction A σ)

/-- The numbered terminal labels, evaluated on inputs in the original coordinate order. -/
@[expose] def contract (p : Pt n A.tags) : Fin C.arity → RV0 O :=
  (C.lift (p.1 ∘ σ, p.2)).2 ∘ C.tags

/-- Read the selected labels in original field-coordinate order, followed by the head start. -/
@[expose] def labelIndex : Fin (n + k) → Fin C.arity :=
  C.terminal.terminalSelect C.tags ∘
    Fin.addCases (fun i => Fin.natAdd k (σ.symm i)) (Fin.castAdd n)

private def readingOrder (σ : Equiv.Perm (Fin n)) : Fin (n + k) ≃ Fin (k + n) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σ.symm (Equiv.refl (Fin k)))).trans
    ((Equiv.sumComm (Fin n) (Fin k)).trans finSumFinEquiv)

private theorem readingOrder_apply (σ : Equiv.Perm (Fin n)) (i : Fin (n + k)) :
    readingOrder σ i = Fin.addCases (fun j => Fin.natAdd k (σ.symm j)) (Fin.castAdd n) i := by
  refine Fin.addCases (motive := fun j => readingOrder σ j = _) (fun j => ?_) (fun j => ?_) i <;>
    simp [readingOrder]

/-- The terminal labels as an RV object before taking the component in degree `n + k`. -/
@[expose] def terminalObject : RVLeObject M₀ S (n + k) where
  arity := C.arity
  carrier := C.terminal.terminalLabels C.tags
  definable := C.terminal.terminalLabels_definable C.tags
  label x := x.val ∘ C.labelIndex
  graph := rvGraph_comp_coords (fun x : C.terminal.terminalLabels C.tags => x.val)
    (definable_identity_label M₀ S (C.terminal.terminalLabels_definable C.tags)) C.labelIndex
  finiteFibers y := by
    let r := readingOrder (k := k) σ
    apply ((C.terminal.terminalLabels_finite C.tags (y ∘ r.symm)).preimage
      (f := fun x : C.terminal.terminalLabels C.tags => x.val) Subtype.val_injective.injOn).subset
    intro x hx
    refine ⟨x.property, funext fun i => ?_⟩
    have hi : x.val (C.terminal.terminalSelect C.tags
        (Fin.addCases (fun j => Fin.natAdd k (σ.symm j)) (Fin.castAdd n) (r.symm i))) = y (r.symm i) :=
      congrFun hx (r.symm i)
    rw [← readingOrder_apply, r.apply_symm_apply] at hi
    exact hi

private theorem permute_mem {p : Pt n A.tags} (hp : p ∈ A.carrier) :
    (p.1 ∘ σ, p.2) ∈ (A.permuteVF σ).carrier := by
  change ((p.1 ∘ σ) ∘ σ.symm, p.2) ∈ A.carrier
  rw [show (p.1 ∘ σ) ∘ σ.symm = p.1 from funext fun i => congrArg p.1 (σ.apply_symm_apply i)]
  exact hp

theorem contract_image : C.contract '' A.carrier = C.terminalObject.carrier := by
  ext t
  change t ∈ C.contract '' A.carrier ↔ (Fin.elim0, t ∘ C.tags.symm) ∈ C.terminal.carrier
  rw [← C.run.terminal_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.1 ∘ σ, p.2), permute_mem hp, Prod.ext rfl ?_⟩
    funext i
    exact congrArg (C.lift (p.1 ∘ σ, p.2)).2 (C.tags.apply_symm_apply i).symm
  · rintro ⟨p, hp, he⟩
    refine ⟨(p.1 ∘ σ.symm, p.2), hp, ?_⟩
    have ep : ((p.1 ∘ σ.symm) ∘ σ, p.2) = p :=
      Prod.ext (funext fun i => congrArg p.1 (σ.symm_apply_apply i)) rfl
    apply (congrArg (fun z : Pt n (A.permuteVF σ).tags => (C.lift z).2 ∘ C.tags) ep).trans
    funext i
    exact (congrFun (congrArg Prod.snd he) (C.tags i)).trans (congrArg t (C.tags.symm_apply_apply i))

/-- Every original RV coordinate has a readout among the numbered terminal labels. -/
theorem exists_oldTags : ∃ old : A.tags → Fin C.arity,
    ∀ p ∈ A.carrier, C.contract p ∘ old = p.2 := by
  obtain ⟨old, hold⟩ := C.run.oldTags
  refine ⟨C.tags.symm ∘ old, fun p hp => ?_⟩
  funext i
  exact (congrArg (C.lift (p.1 ∘ σ, p.2)).2 (C.tags.apply_symm_apply (old i))).trans
    (congrFun (hold _ (permute_mem hp)) i)

theorem labelIndex_field (i : Fin n) :
    C.labelIndex (Fin.castAdd k i) = C.tags.symm (C.terminal.select (Fin.natAdd k (σ.symm i))) := by
  simp only [labelIndex, Function.comp_apply, Fin.addCases_left]
  rfl

theorem labelIndex_headStart (i : Fin k) :
    C.labelIndex (Fin.natAdd n i) = C.tags.symm (C.terminal.select (Fin.castAdd n i)) := by
  simp only [labelIndex, Function.comp_apply, Fin.addCases_right]
  rfl

/-- The whole numbered terminal carrier is doubly bounded. -/
theorem terminal_doublyBounded : IsDoublyBoundedRV O C.terminalObject.carrier := by
  have hperm : IsDoublyBoundedRV O (Prod.snd '' (A.permuteVF σ).carrier) := by
    refine isDoublyBoundedRV_mono C.properDomain.doublyBounded ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1 ∘ σ.symm, p.2), hp, rfl⟩
  obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp (C.run.terminal_doublyBounded hperm)
  refine (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, fun t ht j => ?_⟩
  change Fin C.arity → RV0 O at t
  change Fin C.arity at j
  change (Fin.elim0, t ∘ C.tags.symm) ∈ C.terminal.carrier at ht
  have hj := hb _ ⟨_, ht, rfl⟩ (C.tags j)
  change γ ≤ unsignedValue O (t (C.tags.symm (C.tags j))) ∧
    unsignedValue O (t (C.tags.symm (C.tags j))) ≤ γ⁻¹ at hj
  rwa [C.tags.symm_apply_apply] at hj

theorem terminal_label_ne_zero {t : Fin C.arity → RV0 O}
    (ht : t ∈ C.terminalObject.carrier) (i : Fin C.arity) : t i ≠ 0 := by
  obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp C.terminal_doublyBounded
  intro hi
  have h := (hb t ht i).1
  rw [hi, map_zero] at h
  exact hγ (le_antisymm h zero_le)

/-- Every terminal point is in the component of full degree. -/
theorem terminal_degreeSet : C.terminalObject.degreeSet (n + k) = C.terminalObject.carrier :=
  C.terminalObject.degreeSet_self_of_ne_zero fun x j =>
    C.terminal_label_ne_zero x.property (C.labelIndex j)

end PaperProperStandardContraction

namespace ContractionPair

variable (A : ContractionPair S n m k) {σ : Equiv.Perm (Fin n)}
  (C : PaperProperStandardContraction A.graphFamily σ)

/-- The degree `n + k` endpoint, with the form read from the retained graph coordinate. -/
@[expose] def measuredPaperProper : MuRVObject M₀ S (n + k) where
  toRVObject := C.terminalObject.component (n + k)
  form t := t.val (C.exists_oldTags.choose (Fin.last m))
  form_ne_zero t := by
    have ht : t.val ∈ C.terminalObject.carrier := t.property.1
    rw [← C.contract_image] at ht
    obtain ⟨p, hp, he⟩ := ht
    rw [← he, show C.contract p (C.exists_oldTags.choose (Fin.last m)) = p.2 (Fin.last m)
      from congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)]
    exact A.graphFamily_form_ne_zero hp
  form_graph := rvGraph_comp_coords (fun x : (C.terminalObject.component (n + k)).carrier => x.val)
    (definable_identity_label M₀ S (C.terminalObject.component (n + k)).definable)
    (fun _ : Fin 1 => C.exists_oldTags.choose (Fin.last m))

theorem measuredPaperProper_form (p : Pt n (Fin (m + 1))) (hp : p ∈ A.graphFamily.carrier)
    (t : (A.measuredPaperProper C).carrier) (ht : C.contract p = t.val) :
    (A.measuredPaperProper C).form t = p.2 (Fin.last m) := by
  change t.val (C.exists_oldTags.choose (Fin.last m)) = _
  rw [← ht]
  exact congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)

theorem measuredPaperProper_carrier :
    (A.measuredPaperProper C).carrier = C.terminalObject.carrier :=
  C.terminal_degreeSet

/-- The measured terminal object has doubly bounded structural labels. -/
theorem measuredPaperProper_doublyBounded :
    MuRVObject.IsDoublyBounded (A.measuredPaperProper C) := by
  let U := A.measuredPaperProper C
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp C.terminal_doublyBounded
  refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x j => abs_le.mpr ?_⟩
  let y : C.terminalObject.carrier := ⟨x.val, x.property.1⟩
  have hlabel : U.label x j =
      x.val (C.labelIndex ((RVLeObject.support (C.terminalObject.label y)).orderEmbOfFin
        x.property.2 j)) := rfl
  have h := hb x.val x.property.1
    (C.labelIndex ((RVLeObject.support (C.terminalObject.label y)).orderEmbOfFin x.property.2 j))
  constructor
  · rw [← ofMul_inv, inv_inv, Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd (U.nonzero x j), hlabel, Units.val_mk0]
    exact h.1
  · rw [Additive.ofMul_le]
    apply Units.val_le_val.mp
    rw [signedLabel_snd (U.nonzero x j), hlabel, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact h.2

/-- A proper run yields a measured RV object with doubly bounded labels in degree `n + k`. -/
@[expose] def measuredPaperProperDb : (muRVdb M₀ S).Obj (n + k) :=
  ⟨A.measuredPaperProper C, A.measuredPaperProper_doublyBounded C⟩

end ContractionPair

end IntegrationTCVF.Section5
