module

public import TCVFSection5.PaperHeads
public import TCVFSection5.ContractionComparison
import all TCVFSection5.ContractionRuns
import Section5.StandardHeadContractions
import Section5.TaggedCenterFiniteness
import all Section5.PreparationGraph

/-! Realizing fiberwise pseudo heads by unrestricted unary preparations. -/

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

variable {n k d m : ℕ}

section Offsets

local notation "vfCons" => Fin.cons (α := fun _ => K)

variable {A : RetainedFieldFamily (canonicalStructure (L := L) O hO.out P) S (n + 1) k}
  {J : Type} {r : ℕ}

private theorem rawHead_sub_eq {lift : Pt (n + 1) A.tags → Pt (n + 1) J}
    (src : Fin r ≃ A.tags)
    (special : ∀ b t, (paperFiberSource A src b t).Nonempty →
      ∃ (s ℓ : ℕ) (G : Pt 1 (Fin r) → Pt 1 (Fin s)),
        IsSpecialCovariantOfLength (paperMixedBase S b t) .pseudo ℓ (paperFiberSource A src b t) G ∧
          PaperFiberPresentation A src b t lift G)
    (b : Fin n → K) (t : A.tags → RV0 O) {x z : K}
    (hx : (vfCons x b, t) ∈ A.carrier) (hz : (vfCons z b, t) ∈ A.carrier)
    (he : (lift (vfCons x b, t)).2 = (lift (vfCons z b, t)).2) :
    x - (lift (vfCons x b, t)).1 0 = z - (lift (vfCons z b, t)).1 0 := by
  let p : Pt 1 (Fin r) := (fun _ => x, t ∘ src)
  let q : Pt 1 (Fin r) := (fun _ => z, t ∘ src)
  have hp : p ∈ paperFiberSource A src b t := ⟨rfl, hx⟩
  have hq : q ∈ paperFiberSource A src b t := ⟨rfl, hz⟩
  obtain ⟨_, _, G, hG, code, hcode, _, present⟩ := special b t ⟨p, hp⟩
  have ex := present p hp
  have ez := present q hq
  change lift (vfCons x b, t) = _ at ex
  change lift (vfCons z b, t) = _ at ez
  rw [ex, ez] at he ⊢
  have hr := hcode (mem_image_of_mem _ (mem_image_of_mem _ hp))
    (mem_image_of_mem _ (mem_image_of_mem _ hq)) he
  have ht : (G p).2 = (G q).2 := funext fun j => congrFun hr (.inr j)
  have hs := (unarySpecial_tags_sub hG p hp q hq ht).2
  change (G p).1 0 - (G q).1 0 = x - z at hs
  simp only [Fin.cons_zero]
  linear_combination -hs

private def rawOffsetRel (A : Fam (n + 1) k)
    (lift : Pt (n + 1) A.tags → Pt (n + 1) J)
    (b : Fin n → K) (t : A.tags → RV0 O) (q : J → RV0 O) (d : K) : Prop :=
  ∃ x : K, (vfCons x b, t) ∈ A.carrier ∧
    (lift (vfCons x b, t)).2 = q ∧ x - (lift (vfCons x b, t)).1 0 = d

private def rawOffset (A : Fam (n + 1) k)
    (lift : Pt (n + 1) A.tags → Pt (n + 1) J)
    (b : Fin n → K) (t : A.tags → RV0 O) (q : J → RV0 O) : K :=
  open Classical in
  if h : ∃ d, rawOffsetRel A lift b t q d then h.choose else 0

private theorem rawOffset_eq_iff {lift : Pt (n + 1) A.tags → Pt (n + 1) J}
    (subEq : ∀ (b : Fin n → K) (t : A.tags → RV0 O) {x z : K},
      (vfCons x b, t) ∈ A.carrier → (vfCons z b, t) ∈ A.carrier →
      (lift (vfCons x b, t)).2 = (lift (vfCons z b, t)).2 →
      x - (lift (vfCons x b, t)).1 0 = z - (lift (vfCons z b, t)).1 0)
    (b : Fin n → K) (t : A.tags → RV0 O) (q : J → RV0 O) (d : K) :
    rawOffset A lift b t q = d ↔ rawOffsetRel A lift b t q d ∨
      (¬ ∃ e, rawOffsetRel A lift b t q e) ∧ d = 0 := by
  classical
  unfold rawOffset
  split
  next h =>
    simp only [h, not_true_eq_false, false_and, or_false]
    refine ⟨fun e => e ▸ h.choose_spec, ?_⟩
    rintro ⟨z, hz, hqz, hdz⟩
    obtain ⟨x, hx, hqx, hdx⟩ := h.choose_spec
    exact hdx.symm.trans ((subEq b t hx hz (hqx.trans hqz.symm)).trans hdz)
  next h =>
    exact ⟨fun e => Or.inr ⟨h, e.symm⟩,
      fun he => he.elim (fun hr => False.elim (h ⟨d, hr⟩)) (fun hr => hr.2.symm)⟩

private theorem rawOffsetRel_definable {lift : Pt (n + 1) A.tags → Pt (n + 1) J}
    (I : ContractionComparisonInputs S)
    (graph : MixedPred S (paperHeadGraph A.carrier lift))
    (keepTail : ∀ p ∈ A.carrier, (lift p).1 ∘ Fin.succ = p.1 ∘ Fin.succ) :
    MixedPred S (I := Fin n ⊕ Unit) (R := A.tags ⊕ J) (fun v t =>
      rawOffsetRel A lift (v ∘ Sum.inl) (t ∘ Sum.inl) (t ∘ Sum.inr) (v (.inr ()))) := by
  let W := (Fin n ⊕ Unit) ⊕ Fin 2
  let x : W := .inr 0
  let y : W := .inr 1
  let d : W := .inl (.inr ())
  let f : Fin (n + 1) ⊕ Fin (n + 1) → W :=
    Sum.elim (Fin.cases x (fun i => .inl (.inl i)))
      (Fin.cases y (fun i => .inl (.inl i)))
  let var (i : W) :
      SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars W (A.tags ⊕ J) s) .vf :=
    .var (.inr i)
  have hlt : MixedPred S (I := W) (R := A.tags ⊕ J)
      (fun v _ => v d < v x - v y) := by
    refine (MixedPred.lt I.algebra.interpret (var d)
      (vfSubTerm I.algebra.terms (var x) (var y))).congr fun v t => ?_
    rw [realize_vfSubTerm O hO.out P I.algebra.interpret]
    rfl
  have hsub : MixedPred S (I := W) (R := A.tags ⊕ J)
      (fun v _ => v x - v y = v d) := by
    refine ((MixedPred.sub_lt I.algebra.interpret x y d).not.and hlt.not).congr fun v _ => ?_
    simp only [not_lt]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  refine (((graph.comap f id).and hsub).exists_vf (Y := Fin 2)).congr fun v t => ?_
  have e (w : Fin 2 → K) (i : Fin (n + 1)) :
      Sum.elim v w (f (.inl i)) = vfCons (w 0) (v ∘ Sum.inl) i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have e' (w : Fin 2 → K) (i : Fin (n + 1)) :
      Sum.elim v w (f (.inr i)) = vfCons (w 1) (v ∘ Sum.inl) i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  change (∃ w : Fin 2 → K,
    ((Sum.elim v w ∘ f ∘ Sum.inl, t ∘ Sum.inl) ∈ A.carrier ∧
      lift (Sum.elim v w ∘ f ∘ Sum.inl, t ∘ Sum.inl) =
        (Sum.elim v w ∘ f ∘ Sum.inr, t ∘ Sum.inr)) ∧
      _ ) ↔ _
  simp only [show ∀ w : Fin 2 → K,
    Sum.elim v w ∘ f ∘ Sum.inl = vfCons (w 0) (v ∘ Sum.inl) from fun w => funext (e w),
    show ∀ w : Fin 2 → K,
      Sum.elim v w ∘ f ∘ Sum.inr = vfCons (w 1) (v ∘ Sum.inl) from fun w => funext (e' w)]
  constructor
  · rintro ⟨w, ⟨hw, he⟩, hs⟩
    refine ⟨w 0, hw, congrArg Prod.snd he, ?_⟩
    rw [he]
    exact hs
  · rintro ⟨a, ha, hq, hv⟩
    let p : Pt (n + 1) A.tags := (vfCons a (v ∘ Sum.inl), t ∘ Sum.inl)
    let w : Fin 2 → K := ![a, (lift p).1 0]
    refine ⟨w, ⟨ha, Prod.ext ?_ hq⟩, hv⟩
    change (lift p).1 = vfCons ((lift p).1 0) (v ∘ Sum.inl)
    have hb : (lift p).1 ∘ Fin.succ = v ∘ Sum.inl :=
      (keepTail p ha).trans (Fin.cons_comp_succ _ _)
    rw [← hb]
    exact (Fin.cons_self_tail _).symm

private theorem rawOffset_graph {lift : Pt (n + 1) A.tags → Pt (n + 1) J}
    (I : ContractionComparisonInputs S)
    (graph : MixedPred S (paperHeadGraph A.carrier lift))
    (keepTail : ∀ p ∈ A.carrier, (lift p).1 ∘ Fin.succ = p.1 ∘ Fin.succ)
    (subEq : ∀ (b : Fin n → K) (t : A.tags → RV0 O) {x z : K},
      (vfCons x b, t) ∈ A.carrier → (vfCons z b, t) ∈ A.carrier →
      (lift (vfCons x b, t)).2 = (lift (vfCons z b, t)).2 →
      x - (lift (vfCons x b, t)).1 0 = z - (lift (vfCons z b, t)).1 0) :
    MixedPred S (I := Fin n ⊕ Unit) (R := A.tags ⊕ J) (fun v t =>
      rawOffset A lift (v ∘ Sum.inl) (t ∘ Sum.inl) (t ∘ Sum.inr) = v (.inr ())) := by
  have hd := rawOffsetRel_definable I graph keepTail
  have hex : MixedPred S (I := Fin n) (R := A.tags ⊕ J) (fun b t =>
      ∃ d, rawOffsetRel A lift b (t ∘ Sum.inl) (t ∘ Sum.inr) d) := by
    exact (hd.exists_vf (Y := Unit)).congr fun _ _ =>
      ⟨fun ⟨f, hf⟩ => ⟨f (), hf⟩, fun ⟨d, hd⟩ => ⟨fun _ => d, hd⟩⟩
  have hz := MixedPred.eq_zero (S := S) (R := A.tags ⊕ J) I.algebra.interpret
    (Sum.inr () : Fin n ⊕ Unit)
  exact (hd.or ((hex.comap Sum.inl id).not.and hz)).congr fun v t =>
    (rawOffset_eq_iff subEq (v ∘ Sum.inl) (t ∘ Sum.inl) (t ∘ Sum.inr) (v (.inr ()))).symm

attribute [local instance] Preorder.topology in
private theorem rawOffset_finite {lift : Pt (n + 1) A.tags → Pt (n + 1) J}
    (I : ContractionComparisonInputs S)
    (finiteJ : Finite J) (graph : MixedPred S (paperHeadGraph A.carrier lift))
    (keepTail : ∀ p ∈ A.carrier, (lift p).1 ∘ Fin.succ = p.1 ∘ Fin.succ)
    (subEq : ∀ (b : Fin n → K) (t : A.tags → RV0 O) {x z : K},
      (vfCons x b, t) ∈ A.carrier → (vfCons z b, t) ∈ A.carrier →
      (lift (vfCons x b, t)).2 = (lift (vfCons z b, t)).2 →
      x - (lift (vfCons x b, t)).1 0 = z - (lift (vfCons z b, t)).1 0)
    (b : Fin n → K) :
    (Set.range (fun t : A.tags ⊕ J → RV0 O =>
      rawOffset A lift b (t ∘ Sum.inl) (t ∘ Sum.inr))).Finite := by
  let finiteSource : Finite A.tags := A.finiteTags
  let finiteTarget : Finite J := finiteJ
  obtain ⟨eps, heps, hsmall⟩ := I.covariance.section2.nontrivial
  let c (b : Fin n → K) (t : A.tags ⊕ J → RV0 O) :=
    rawOffset A lift b (t ∘ Sum.inl) (t ∘ Sum.inr)
  have hC : DefinableRelation M₀ S.carrier (fun
      (v : SortedAssignment (CanonicalSort O) (MixedVariables n (A.tags ⊕ J)))
      (w : fieldAssignment 1 (CanonicalSort O)) => c (v .vf) (v .rv) = w .vf 0) := by
    let relabel : ∀ s, VRVars (Fin n ⊕ Unit) (A.tags ⊕ J) s →
        SumVariables (MixedVariables n (A.tags ⊕ J)) (MixedVariables 1 Empty) s
      | .vf => Sum.map id (fun _ => 0)
      | .rv => Sum.inl
    exact (rawOffset_graph I graph keepTail subEq).pullback_relabel relabel
  exact finite_tagged_center_range O hO.out P S I.head heps hsmall c hC b

namespace PaperPseudoHead

variable (H : PaperPseudoHead (O := O) (L := L) (P := P) (S := S) A)

/-- The head translates each occurring label by a fixed offset. Unused labels have offset zero. -/
def offset (b : Fin n → K) (t : A.tags → RV0 O) (q : H.target.tags → RV0 O) : K :=
  rawOffset A H.lift b t q

/-- A source point reads the translation of its label as its coordinate displacement. -/
theorem offset_eq (b : Fin n → K) (t : A.tags → RV0 O) (x : K)
    (hx : (vfCons x b, t) ∈ A.carrier) :
    H.offset b t (H.lift (vfCons x b, t)).2 = x - (H.lift (vfCons x b, t)).1 0 :=
  (rawOffset_eq_iff (rawHead_sub_eq H.src H.special) _ _ _ _).2 (Or.inl ⟨x, hx, rfl, rfl⟩)

/-- The offset graph is definable over the base of the whole head. -/
theorem offset_graph (I : ContractionComparisonInputs S) :
    MixedPred S (I := Fin n ⊕ Unit) (R := A.tags ⊕ H.target.tags) (fun v t =>
      H.offset (v ∘ Sum.inl) (t ∘ Sum.inl) (t ∘ Sum.inr) = v (.inr ())) :=
  rawOffset_graph I H.graph H.keepTail (rawHead_sub_eq H.src H.special)

/-- An occurring label cuts out its entire translated leading-term fiber in the source line. -/
theorem labelFiber_eq (b : Fin n → K) (t : A.tags → RV0 O) (q : H.target.tags → RV0 O)
    (hq : (b, q) ∈ H.target.carrier) (ht : q ∘ H.old = t) :
    {x | (vfCons x b, t) ∈ A.carrier ∧ (H.lift (vfCons x b, t)).2 = q} =
      {x | rv O (x - H.offset b t q) = q H.lead} := by
  ext x
  change _ ↔ rv O (x - H.offset b t q) = q H.lead
  constructor
  · rintro ⟨hx, he⟩
    have hi := mem_image_of_mem H.lift hx
    rw [H.image] at hi
    rw [← he, H.offset_eq b t x hx, sub_sub_cancel]
    exact hi.2
  · intro hx
    let y := x - H.offset b t q
    have hy : (vfCons y b, q) ∈ H.lift '' A.carrier := by
      rw [H.image]
      simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_comp_succ] using And.intro hq hx
    obtain ⟨p, hp, he⟩ := hy
    have hb : p.1 ∘ Fin.succ = b := by
      rw [← H.keepTail p hp, he, Fin.cons_comp_succ]
    have ht' : p.2 = t := by rw [← H.keepOld p hp, he]; exact ht
    have ep : (vfCons (p.1 0) b, t) = p :=
      Prod.ext (hb ▸ Fin.cons_self_tail p.1) ht'.symm
    have hoff := H.offset_eq b t (p.1 0) (ep ▸ hp)
    rw [ep, he] at hoff
    have ex : p.1 0 = x := by
      change H.offset b t q = p.1 0 - (vfCons y b) 0 at hoff
      rw [Fin.cons_zero] at hoff
      dsimp only [y] at hoff
      linarith
    rw [ex] at ep
    exact ⟨ep ▸ hp, by rw [ep, he]⟩

/-- The offsets over a fixed field tail form a finite set as both RV tuples vary. -/
theorem finite_offsets (I : ContractionComparisonInputs S) (b : Fin n → K) :
    (Set.range (fun t : A.tags ⊕ H.target.tags → RV0 O =>
      H.offset b (t ∘ Sum.inl) (t ∘ Sum.inr))).Finite :=
  rawOffset_finite I H.target.finiteTags H.graph H.keepTail (rawHead_sub_eq H.src H.special) b

/-- The paper derives the finiteness of the selected target fibers from the finite source fibers
and the unary special covariant presentations. -/
theorem target_finite_of_raw (I : ContractionComparisonInputs S) (finiteJ : Finite J)
    (Y : Set (Pt n J)) (select : Fin (k + 1) → J)
    (lift : Pt (n + 1) A.tags → Pt (n + 1) J)
    (old : A.tags ↪ J) (lead : J)
    (oldSel : ∀ i, select i.castSucc = old (A.select i))
    (newSel : select (Fin.last k) = lead)
    (keepTail : ∀ p ∈ A.carrier, (lift p).1 ∘ Fin.succ = p.1 ∘ Fin.succ)
    (keepOld : ∀ p ∈ A.carrier, (lift p).2 ∘ old = p.2)
    (graph : MixedPred S (paperHeadGraph A.carrier lift))
    (image : lift '' A.carrier =
      {q | (q.1 ∘ Fin.succ, q.2) ∈ Y ∧ rv O (q.1 0) = q.2 lead})
    (src : Fin r ≃ A.tags)
    (special : ∀ b t, (paperFiberSource A src b t).Nonempty →
      ∃ (s ℓ : ℕ) (G : Pt 1 (Fin r) → Pt 1 (Fin s)),
        IsSpecialCovariantOfLength (paperMixedBase S b t) .pseudo ℓ (paperFiberSource A src b t) G ∧
          PaperFiberPresentation A src b t lift G)
    (b : Fin n → K) (v : Fin (k + 1) → RV0 O) :
    {q : J → RV0 O | (b, q) ∈ Y ∧ q ∘ select = v}.Finite := by
  obtain ⟨y, hy⟩ := rv_surjective O (v (Fin.last k))
  have hSub := rawHead_sub_eq src special
  let offsets := Set.range (fun t : A.tags ⊕ J → RV0 O =>
    rawOffset A lift b (t ∘ Sum.inl) (t ∘ Sum.inr))
  have hf : offsets.Finite := rawOffset_finite I finiteJ graph keepTail hSub b
  let labels (d : K) := (fun t : A.tags → RV0 O => (lift (vfCons (y + d) b, t)).2) ''
    {t | (vfCons (y + d) b, t) ∈ A.carrier ∧ t ∘ A.select = v ∘ Fin.castSucc}
  have hfin := hf.biUnion (t := labels) fun d _ =>
    (A.finiteFibers (vfCons (y + d) b) (v ∘ Fin.castSucc)).image _
  apply hfin.subset
  rintro q ⟨hq, hsel⟩
  have hlead := congrFun hsel (Fin.last k)
  change q (select (Fin.last k)) = v (Fin.last k) at hlead
  rw [newSel] at hlead
  have him : (vfCons y b, q) ∈ lift '' A.carrier := by
    rw [image]
    simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_comp_succ, hlead] using And.intro hq hy
  obtain ⟨p, hp, he⟩ := him
  have hb : p.1 ∘ Fin.succ = b := by rw [← keepTail p hp, he, Fin.cons_comp_succ]
  have hq' : q ∘ old = p.2 := by rw [← keepOld p hp, he]
  have ep : (vfCons (p.1 0) b, p.2) = p :=
    Prod.ext (hb ▸ Fin.cons_self_tail p.1) rfl
  have hoff : rawOffset A lift b p.2 q = p.1 0 - y := by
    apply (rawOffset_eq_iff hSub b p.2 q _).2
    have he' := (congrArg lift ep).trans he
    exact Or.inl ⟨p.1 0, ep ▸ hp, congrArg Prod.snd he',
      congrArg (fun z : Pt (n + 1) J => p.1 0 - z.1 0) he'⟩
  have hxy : y + rawOffset A lift b p.2 q = p.1 0 := by rw [hoff]; ring
  refine mem_iUnion₂.2 ⟨rawOffset A lift b p.2 q, ⟨Sum.elim p.2 q, rfl⟩, ?_⟩
  refine ⟨p.2, ⟨by rw [hxy, ep]; exact hp, ?_⟩, ?_⟩
  · funext i
    change p.2 (A.select i) = v i.castSucc
    rw [← hq', Function.comp_apply, ← oldSel]
    exact congrFun hsel i.castSucc
  · change (lift (vfCons (y + rawOffset A lift b p.2 q) b, p.2)).2 = q
    rw [hxy, ep, he]

end PaperPseudoHead

end Offsets

private def historyNumbering : (l : ℕ) → HistoryIndex l ≃ Fin (l + 1)
  | 0 => finOneEquiv.symm
  | l + 1 => ((historyNumbering l).sumCongr finOneEquiv.symm).trans finSumFinEquiv

private abbrev PackedHistory (J T : Type) := (Unit ⊕ (J ⊕ T)) ⊕ Unit

private def packedHistoryNumbering (J T : Type) [Finite J] [Finite T] :
    HistoryIndex (Nat.card J + Nat.card T + 1) ≃ PackedHistory J T :=
  Equiv.sumCongr
    ((historyNumbering _).trans
      ((finCongr (by omega :
        Nat.card J + Nat.card T + 1 = 1 + (Nat.card J + Nat.card T))).trans
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr
            finOneEquiv (finSumFinEquiv.symm.trans
              (Equiv.sumCongr (Finite.equivFin J).symm (Finite.equivFin T).symm))))))
    (Equiv.refl _)

private def packPaper {J T : Type} (lead : J) (q : J → RV0 O) : PackedHistory J T → RV0 O :=
  Sum.elim (Sum.elim (fun _ => 0) (Sum.elim q (fun _ => 0))) (fun _ => q lead)

private def packComplement {J T : Type} (lead : T) (q : T → RV0 O) :
    PackedHistory J T → RV0 O :=
  Sum.elim (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) q)) (fun _ => q lead)

private abbrev paperSlot {J T : Type} (j : J) : PackedHistory J T := .inl (.inr (.inl j))
private abbrev complementSlot {J T : Type} (j : T) : PackedHistory J T := .inl (.inr (.inr j))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem packPaper_iff {J T : Type} (lead : J) (q : J → RV0 O)
    (h : PackedHistory J T → RV0 O) :
    packPaper lead q = h ↔
      q = h ∘ paperSlot ∧ h (.inl (.inl ())) = 0 ∧
        (∀ j, h (complementSlot j) = 0) ∧ h (.inr ()) = h (paperSlot lead) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  · rintro ⟨rfl, hflag, hpad, hlead⟩
    funext j
    rcases j with ((⟨⟩ | (j | j)) | ⟨⟩)
    · exact hflag.symm
    · rfl
    · exact (hpad j).symm
    · exact hlead.symm

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem packComplement_iff {J T : Type} (lead : T) (q : T → RV0 O)
    (h : PackedHistory J T → RV0 O) :
    packComplement lead q = h ↔
      q = h ∘ complementSlot ∧ h (.inl (.inl ())) = 1 ∧
        (∀ j, h (paperSlot j) = 0) ∧ h (.inr ()) = h (complementSlot lead) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  · rintro ⟨rfl, hflag, hpad, hlead⟩
    funext j
    rcases j with ((⟨⟩ | (j | j)) | ⟨⟩)
    · exact hflag.symm
    · exact (hpad j).symm
    · rfl
    · exact hlead.symm

/-- The full-line preparation uses the packed paper label on the source and a packed
ordinary history on the complement. Its lift realizes the paper head on the encoded source. -/
private theorem realizePaperHead (I : ContractionComparisonInputs S)
    {A A' : Fam (n + 1) k} (H : PaperPseudoHead A)
    (encode : (A.tags → RV0 O) → (A'.tags → RV0 O)) (read : A.tags → A'.tags)
    (hread : ∀ t, encode t ∘ read = t)
    (hcarrier : (fun p : Pt (n + 1) A.tags => (p.1, encode p.2)) '' A.carrier = A'.carrier)
    (hselect : ∀ t i, encode t (A'.select i) = t (A.select i)) :
    ∃ (D : TaggedHeadContractionData A')
      (out : (H.target.tags → RV0 O) → (D.target.tags → RV0 O))
      (readOut : H.target.tags → D.target.tags),
      (∀ q, out q ∘ readOut = q) ∧
      (fun p : Pt n H.target.tags => (p.1, out p.2)) '' H.target.carrier = D.target.carrier ∧
      (∀ q i, out q (D.target.select i) = q (H.target.select i)) ∧
      ∀ p ∈ A.carrier, D.liftPoint (p.1, encode p.2) = ((H.lift p).1, out (H.lift p).2) := by
  classical
  let targetFinite : Finite H.target.tags := H.target.finiteTags
  obtain ⟨B⟩ := head_contraction_data_exists hO.out P S I.head.minusOne I.head.minusOne_realizes
    I.head.fieldTerms I.head.fieldTerms_realize A' (I.head.saturated n A'.tags A'.finiteTags)
    (I.head.immediate n)
  let len := Nat.card H.target.tags + Nat.card (HistoryIndex B.length) + 1
  let e : HistoryIndex len ≃ PackedHistory H.target.tags (HistoryIndex B.length) :=
    packedHistoryNumbering _ _
  have elast : e (lastIndex len) = .inr () := rfl
  let pslot (j : H.target.tags) := e.symm (paperSlot j)
  let cslot (j : HistoryIndex B.length) := e.symm (complementSlot j)
  let pcode (q : H.target.tags → RV0 O) := packPaper (T := HistoryIndex B.length) H.lead q ∘ e
  let ccode (q : HistoryIndex B.length → RV0 O) := packComplement (J := H.target.tags) (lastIndex B.length) q ∘ e
  have hpRead (q) : pcode q ∘ pslot = q := funext fun j => by
    simp only [pcode, pslot, Function.comp_apply, Equiv.apply_symm_apply, packPaper, Sum.elim_inl, Sum.elim_inr]
  have hcRead (q) : ccode q ∘ cslot = q := funext fun j => by
    simp only [ccode, cslot, Function.comp_apply, Equiv.apply_symm_apply, packComplement, Sum.elim_inl, Sum.elim_inr]
  have hpLead (q) : pcode q (lastIndex len) = q H.lead := by
    simp only [pcode, Function.comp_apply, elast, packPaper, Sum.elim_inr]
  have hcLead (q) : ccode q (lastIndex len) = q (lastIndex B.length) := by
    simp only [ccode, Function.comp_apply, elast, packComplement, Sum.elim_inr]
  have separate (q r) : pcode q ≠ ccode r := by
    intro h
    have hh := congrFun h (e.symm (.inl (.inl ())))
    exact WithZero.coe_ne_zero (a := (1 : RV O))
      (by simpa [pcode, ccode, packPaper, packComplement] using hh.symm)
  have encoded (p : Pt (n + 1) A.tags) (hp : p ∈ A.carrier) :
      (p.1, encode p.2) ∈ A'.carrier := by
    rw [← hcarrier]
    exact mem_image_of_mem _ hp
  have decoded (x : K) (b : Fin n → K) (t : A'.tags → RV0 O)
      (hx : (Fin.cons x b, t) ∈ A'.carrier) :
      (Fin.cons x b, t ∘ read) ∈ A.carrier ∧ encode (t ∘ read) = t := by
    rw [← hcarrier] at hx
    obtain ⟨p, hp, hp'⟩ := hx
    have hv : p.1 = Fin.cons x b := congrArg Prod.fst hp'
    have ht : encode p.2 = t := congrArg Prod.snd hp'
    rw [← hv, ← ht, hread]
    exact ⟨hp, rfl⟩
  let lift (b : Fin n → K) (t : A'.tags → RV0 O) (x : K) :=
    H.lift (Fin.cons x b, t ∘ read)
  let code (b : Fin n → K) (t : A'.tags → RV0 O) (x : K) :=
    if (Fin.cons x b, t) ∈ A'.carrier then pcode (lift b t x).2
    else ccode (encodeHistory O B.length ((B.preparation b).label x))
  let offset (b : Fin n → K) (t : A'.tags → RV0 O) (w : HistoryIndex len → RV0 O) :=
    if w = pcode (w ∘ pslot) then H.offset b (t ∘ read) (w ∘ pslot)
    else if w = ccode (w ∘ cslot) then (B.preparation b).offset (decodeHistory O B.length (w ∘ cslot))
    else 0
  have offsetP (b t q) : offset b t (pcode q) = H.offset b (t ∘ read) q := by
    unfold offset
    rw [hpRead, ite_eq_left rfl]
  have offsetC (b t q) :
      offset b t (ccode q) = (B.preparation b).offset (decodeHistory O B.length q) := by
    unfold offset
    rw [hcRead, ite_eq_right (Ne.symm (separate (ccode q ∘ pslot) q)), ite_eq_left rfl]
  have onSource (x b t) (hx : (Fin.cons x b, t) ∈ A'.carrier) :
      code b t x = pcode (lift b t x).2 ∧
      x - offset b t (code b t x) = (lift b t x).1 0 := by
    have hc : code b t x = pcode (lift b t x).2 := ite_eq_left hx
    refine ⟨hc, ?_⟩
    rw [hc, offsetP b t]
    exact (congrArg (x - ·) (H.offset_eq b (t ∘ read) x (decoded x b t hx).1)).trans
      (sub_sub_cancel _ _)
  have offSource (x b t) (hx : (Fin.cons x b, t) ∉ A'.carrier) :
      code b t x = ccode (encodeHistory O B.length ((B.preparation b).label x)) ∧
      x - offset b t (code b t x) = ((B.preparation b).map x).1 := by
    have hc : code b t x = ccode (encodeHistory O B.length ((B.preparation b).label x)) :=
      ite_eq_right hx
    refine ⟨hc, ?_⟩
    rw [hc, offsetC b t, decode_encode_history]
    rfl
  have sameCode (b t x y)
      (h : rv O (y - offset b t (code b t x)) = code b t x (lastIndex len)) :
      code b t y = code b t x := by
    by_cases hx : (Fin.cons x b, t) ∈ A'.carrier
    · obtain ⟨hx', ht⟩ := decoded x b t hx
      have hq := H.contract_image ▸ mem_image_of_mem (contractHead H.lift) hx'
      have htail := (H.keepTail _ hx').trans (Fin.cons_comp_succ _ _)
      change ((lift b t x).1 ∘ Fin.succ, (lift b t x).2) ∈ H.target.carrier at hq
      rw [htail] at hq
      have hold : (lift b t x).2 ∘ H.old = t ∘ read := H.keepOld _ hx'
      rw [(onSource x b t hx).1, offsetP b t, hpLead] at h
      have hy : y ∈ {z | (Fin.cons z b, t ∘ read) ∈ A.carrier ∧
          (H.lift (Fin.cons z b, t ∘ read)).2 = (lift b t x).2} := by
        rw [H.labelFiber_eq b (t ∘ read) (lift b t x).2 hq hold]
        exact h
      have hy' : (Fin.cons y b, t) ∈ A'.carrier := ht ▸ encoded _ hy.1
      rw [(onSource y b t hy').1, (onSource x b t hx).1, show (lift b t y).2 = _ from hy.2]
    · rw [(offSource x b t hx).1, offsetC b t, decode_encode_history, hcLead] at h
      have hlead := B.finalLead b (encodeHistory O B.length ((B.preparation b).label x))
      rw [decode_encode_history] at hlead
      have hl := (B.preparation b).constant_label (h.trans hlead.symm)
      have hy : (Fin.cons y b, t) ∉ A'.carrier := fun hy => hx ((B.constant b y x t hl).mp hy)
      rw [(offSource y b t hy).1, (offSource x b t hx).1, hl]
  let prep (b : Fin n → K) (t : A'.tags → RV0 O) :
      UnaryPreparation O (PreparationLabels O (RV0 O) len) :=
    { label := fun x => decodeHistory O len (code b t x)
      offset := fun w => offset b t (encodeHistory O len w)
      lead := fun w => encodeHistory O len w (lastIndex len)
      leading := fun x => by
        simp only [encode_decode_history]
        by_cases hx : (Fin.cons x b, t) ∈ A'.carrier
        · rw [(onSource x b t hx).2, (onSource x b t hx).1, hpLead]
          have hh := mem_image_of_mem H.lift (decoded x b t hx).1
          rw [H.image] at hh
          exact hh.2
        · have hlead := B.finalLead b (encodeHistory O B.length ((B.preparation b).label x))
          rw [decode_encode_history] at hlead
          rw [(offSource x b t hx).2, (offSource x b t hx).1, hcLead, ← hlead]
          exact (B.preparation b).leading x
      constant_label := fun h => by
        simp only [encode_decode_history] at h
        rw [sameCode b t _ _ h] }
  have sourceMap (b t x) (hx : (Fin.cons x b, t) ∈ A'.carrier) :
      (prep b t).map x = ((lift b t x).1 0, decodeHistory O len (pcode (lift b t x).2)) := by
    refine Prod.ext ?_ (congrArg (decodeHistory O len) (onSource x b t hx).1)
    simpa only [prep, UnaryPreparation.map, encode_decode_history] using (onSource x b t hx).2
  have complementMap (b t x) (hx : (Fin.cons x b, t) ∉ A'.carrier) :
      (prep b t).map x = (((B.preparation b).map x).1,
        decodeHistory O len (ccode (encodeHistory O B.length ((B.preparation b).label x)))) := by
    refine Prod.ext ?_ (congrArg (decodeHistory O len) (offSource x b t hx).1)
    simpa only [prep, UnaryPreparation.map, encode_decode_history] using (offSource x b t hx).2

  let flag := e.symm (.inl (.inl ()))
  have elast' : e.symm (.inr ()) = lastIndex len := e.symm_apply_eq.mpr elast.symm
  have packed_iff (a : PackedHistory H.target.tags (HistoryIndex B.length) → RV0 O)
      (w : HistoryIndex len → RV0 O) : a ∘ e = w ↔ a = w ∘ e.symm := by
    constructor
    · intro h
      funext j
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm j)
    · intro h
      funext j
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (e j)
  have paperCode_iff (q w) : pcode q = w ↔
      q = w ∘ pslot ∧ w flag = 0 ∧ (∀ j, w (cslot j) = 0) ∧
        w (lastIndex len) = w (pslot H.lead) := by
    change packPaper H.lead q ∘ e = w ↔ _
    rw [packed_iff, packPaper_iff]
    simp only [Function.comp_def, elast', flag, pslot, cslot]
  have complementCode_iff (q w) : ccode q = w ↔
      q = w ∘ cslot ∧ w flag = 1 ∧ (∀ j, w (pslot j) = 0) ∧
        w (lastIndex len) = w (cslot (lastIndex B.length)) := by
    change packComplement (lastIndex B.length) q ∘ e = w ↔ _
    rw [packed_iff, packComplement_iff]
    simp only [Function.comp_def, elast', flag, pslot, cslot]
  have historyInj : Function.Injective (decodeHistory O len) := fun _ _ h => by
    simpa only [encode_decode_history] using congrArg (encodeHistory O len) h
  let coord (i : Fin 2) : Fin (n + 1) → Fin 2 ⊕ Fin n := Fin.cons (.inl i) Sum.inr
  have fields (v : Fin 2 ⊕ Fin n → K) (i : Fin 2) :
      v ∘ coord i = Fin.cons (v (.inl i)) (v ∘ Sum.inr) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  let V := Fin 2 ⊕ Fin n
  let R := HistoryIndex len ⊕ A'.tags
  have sourceDef : MixedPred S (I := V) (R := R) (fun v w =>
      (Fin.cons (v (.inl 0)) (v ∘ Sum.inr), w ∘ Sum.inr) ∈ A'.carrier) := by
    have h : MixedPred S (fun (v : Fin (n + 1) → K) (w : A'.tags → RV0 O) =>
        (v, w) ∈ A'.carrier) := A'.definable
    exact (h.comap (coord 0) Sum.inr).congr fun v w => by rw [fields]
  have paperDef : MixedPred S (I := V) (R := R) (fun v w =>
      (Fin.cons (v (.inl 0)) (v ∘ Sum.inr), (w ∘ Sum.inr) ∘ read) ∈ A.carrier ∧
      lift (v ∘ Sum.inr) (w ∘ Sum.inr) (v (.inl 0)) =
        (Fin.cons (v (.inl 1)) (v ∘ Sum.inr), (w ∘ Sum.inl) ∘ pslot)) := by
    refine (H.graph.comap (Sum.elim (coord 0) (coord 1))
      (Sum.elim (Sum.inr ∘ read) (Sum.inl ∘ pslot))).congr fun v w => ?_
    change ((v ∘ coord 0, (w ∘ Sum.inr) ∘ read) ∈ A.carrier ∧
      H.lift (v ∘ coord 0, (w ∘ Sum.inr) ∘ read) = (v ∘ coord 1, (w ∘ Sum.inl) ∘ pslot)) ↔ _
    rw [fields, fields]
  have baseDef : MixedPred S (I := V) (R := R) (fun v w =>
      (B.preparation (v ∘ Sum.inr)).map (v (.inl 0)) =
        (v (.inl 1), decodeHistory O B.length ((w ∘ Sum.inl) ∘ cslot))) :=
    (show MixedPred S (fun (v : V → K) (w : HistoryIndex B.length → RV0 O) =>
      (B.preparation (v ∘ Sum.inr)).map (v (.inl 0)) =
        (v (.inl 1), decodeHistory O B.length w)) from B.mapGraph).comap id (Sum.inl ∘ cslot)
  have paperShape : MixedPred S (I := V) (R := R) (fun _ w =>
      w (.inl flag) = 0 ∧ (∀ j, w (.inl (cslot j)) = 0) ∧
        w (.inl (lastIndex len)) = w (.inl (pslot H.lead))) :=
    (mixedPred_rv_eq_param _ 0 zero_mem_base).and
      ((MixedPred.iInter fun _ => mixedPred_rv_eq_param _ 0 zero_mem_base).and (MixedPred.eq_rv _ _))
  have baseShape : MixedPred S (I := V) (R := R) (fun _ w =>
      w (.inl flag) = 1 ∧ (∀ j, w (.inl (pslot j)) = 0) ∧
        w (.inl (lastIndex len)) = w (.inl (cslot (lastIndex B.length)))) :=
    (mixedPred_rv_eq_param _ 1 one_mem_base).and
      ((MixedPred.iInter fun _ => mixedPred_rv_eq_param _ 0 zero_mem_base).and (MixedPred.eq_rv _ _))
  have mapDef : MixedPred S (I := V) (R := R) (fun v w =>
      (prep (v ∘ Sum.inr) (w ∘ Sum.inr)).map (v (.inl 0)) =
        (v (.inl 1), decodeHistory O len (w ∘ Sum.inl))) := by
    refine ((sourceDef.and (paperDef.and paperShape)).or
      (sourceDef.not.and (baseDef.and baseShape))).congr fun v w => ?_
    let b := v ∘ Sum.inr
    let t := w ∘ Sum.inr
    let z := w ∘ Sum.inl
    let x := v (.inl 0)
    let y := v (.inl 1)
    change (((Fin.cons x b, t) ∈ A'.carrier ∧
      (((Fin.cons x b, t ∘ read) ∈ A.carrier ∧ lift b t x = (Fin.cons y b, z ∘ pslot)) ∧
      z flag = 0 ∧ (∀ j, z (cslot j) = 0) ∧ z (lastIndex len) = z (pslot H.lead))) ∨
      ((Fin.cons x b, t) ∉ A'.carrier ∧
      (B.preparation b).map x = (y, decodeHistory O B.length (z ∘ cslot)) ∧
      z flag = 1 ∧ (∀ j, z (pslot j) = 0) ∧ z (lastIndex len) = z (cslot (lastIndex B.length)))) ↔
      (prep b t).map x = (y, decodeHistory O len z)
    by_cases hx : (Fin.cons x b, t) ∈ A'.carrier
    · have hx' := (decoded x b t hx).1
      simp only [hx, hx', true_and, not_true_eq_false, false_and, or_false, sourceMap b t x hx]
      have tail : (lift b t x).1 ∘ Fin.succ = b :=
        (H.keepTail _ hx').trans (Fin.cons_comp_succ _ _)
      have fieldEq : (lift b t x).1 = Fin.cons y b ↔ (lift b t x).1 0 = y := by
        refine ⟨fun h => by rw [h, Fin.cons_zero], fun h => ?_⟩
        calc
          (lift b t x).1 = Fin.cons ((lift b t x).1 0) ((lift b t x).1 ∘ Fin.succ) :=
            (Fin.cons_self_tail (lift b t x).1).symm
          _ = Fin.cons y b := congrArg₂ (Fin.cons (α := fun _ => K)) h tail
      simp only [Prod.ext_iff, fieldEq, historyInj.eq_iff, paperCode_iff]
      exact and_assoc
    · simp only [hx, false_and, not_false_eq_true, true_and, false_or, complementMap b t x hx]
      have labelEq : encodeHistory O B.length ((B.preparation b).label x) = z ∘ cslot ↔
          (B.preparation b).label x = decodeHistory O B.length (z ∘ cslot) := by
        constructor
        · intro h
          rw [← h, decode_encode_history]
        · intro h
          rw [h, encode_decode_history]
      simp only [UnaryPreparation.map, Prod.mk.injEq, historyInj.eq_iff, complementCode_iff, labelEq]
      exact and_assoc
  let D : TaggedHeadContractionData A' :=
    { length := len
      preparation := prep
      mapGraph := mapDef
      constant := fun b t x y h => by
        have he := congrArg (encodeHistory O len) h
        change encodeHistory O len (decodeHistory O len (code b t x)) =
          encodeHistory O len (decodeHistory O len (code b t y)) at he
        rw [encode_decode_history, encode_decode_history] at he
        change (Fin.cons x b, t) ∈ A'.carrier ↔ (Fin.cons y b, t) ∈ A'.carrier
        by_cases hx : (Fin.cons x b, t) ∈ A'.carrier <;>
          by_cases hy : (Fin.cons y b, t) ∈ A'.carrier
        · exact iff_of_true hx hy
        · exact (separate _ _ ((onSource x b t hx).1.symm.trans
            (he.trans (offSource y b t hy).1))).elim
        · exact (separate _ _ ((onSource y b t hy).1.symm.trans
            (he.symm.trans (offSource x b t hx).1))).elim
        · exact iff_of_false hx hy
      finiteOffsets := fun b => by
        refine (((H.finite_offsets I b).union (B.finiteOffsets b)).union
          (Set.finite_singleton 0)).subset ?_
        rintro o ⟨t, w, rfl⟩
        change offset b t (encodeHistory O len w) ∈ _
        unfold offset
        split
        · exact Or.inl (Or.inl ⟨Sum.elim (t ∘ read) (encodeHistory O len w ∘ pslot), rfl⟩)
        · split
          · exact Or.inl (Or.inr ⟨_, rfl⟩)
          · exact Or.inr rfl
      finalLead := fun _ _ q => congrFun (encode_decode_history O len q) (lastIndex len) }
  let out (q : H.target.tags → RV0 O) : D.target.tags → RV0 O :=
    Sum.elim (pcode q) (encode (q ∘ H.old))
  have liftEq (p : Pt (n + 1) A.tags) (hp : p ∈ A.carrier) :
      D.liftPoint (p.1, encode p.2) = ((H.lift p).1, out (H.lift p).2) := by
    have splitField : Fin.cons (p.1 0) (p.1 ∘ Fin.succ) = p.1 := Fin.cons_self_tail p.1
    have hx : (Fin.cons (p.1 0) (p.1 ∘ Fin.succ), encode p.2) ∈ A'.carrier := by
      rw [splitField]
      exact encoded p hp
    have hl : lift (p.1 ∘ Fin.succ) (encode p.2) (p.1 0) = H.lift p := by
      dsimp only [lift]
      rw [splitField, hread]
    apply Prod.ext
    · change Fin.cons ((prep (p.1 ∘ Fin.succ) (encode p.2)).map (p.1 0)).1
        (p.1 ∘ Fin.succ) = (H.lift p).1
      rw [sourceMap _ _ _ hx, hl, ← H.keepTail p hp]
      exact Fin.cons_self_tail (H.lift p).1
    · change Sum.elim (encodeHistory O len (decodeHistory O len
        (code (p.1 ∘ Fin.succ) (encode p.2) (p.1 0)))) (encode p.2) = out (H.lift p).2
      rw [encode_decode_history, (onSource _ _ _ hx).1, hl]
      exact congrArg (Sum.elim (pcode (H.lift p).2)) (congrArg encode (H.keepOld p hp).symm)
  refine ⟨D, out, Sum.inl ∘ pslot, hpRead, ?_, ?_, liftEq⟩
  · rw [← H.contract_image, ← (ContractionHead.pseudo D).image_contractHead.2,
      ← hcarrier, ← Set.image_comp, ← Set.image_comp]
    exact Set.image_congr (fun p hp => by simp only [Function.comp_apply, contractHead, liftEq p hp])
  · intro q i
    refine Fin.lastCases (motive := fun i => out q (D.target.select i) = q (H.target.select i))
      ?_ (fun j => ?_) i
    · rw [D.target_select_last, H.newSel]
      exact hpLead q
    · rw [D.target_select_castSucc, H.oldSel]
      exact hselect (q ∘ H.old) j

/-- Realizing a run keeps the field coordinates and gives a projection from its new tags
to the original terminal tags. -/
private theorem realizePaperRun (I : ContractionComparisonInputs S)
    {A : Fam n k} {B : Fam 0 d} {f} (r : PaperPseudoRun A B f) {A' : Fam n k}
    (encode : (A.tags → RV0 O) → (A'.tags → RV0 O)) (read : A.tags → A'.tags)
    (hread : ∀ t, encode t ∘ read = t)
    (hcarrier : (fun p : Pt n A.tags => (p.1, encode p.2)) '' A.carrier = A'.carrier)
    (hselect : ∀ t i, encode t (A'.select i) = t (A.select i)) :
    ∃ (B' : Fam 0 d) (g : Pt n A'.tags → Pt n B'.tags),
      ContractionRun .pseudo A' B' g ∧
      ∃ (out : (B.tags → RV0 O) → (B'.tags → RV0 O)) (readOut : B.tags → B'.tags),
        (∀ t, out t ∘ readOut = t) ∧
        (fun p : Pt 0 B.tags => (p.1, out p.2)) '' B.carrier = B'.carrier ∧
        (∀ t i, out t (B'.select i) = t (B.select i)) ∧
        ∀ p ∈ A.carrier, g (p.1, encode p.2) = ((f p).1, out (f p).2) := by
  induction r with
  | done A =>
    exact ⟨A', id, .done A', encode, read, hread, hcarrier, hselect, fun _ _ => rfl⟩
  | @next n k d A B head g tail ih =>
    obtain ⟨D, out, readOut, hr, hc, hs, hhead⟩ := realizePaperHead I head encode read hread hcarrier hselect
    obtain ⟨B', g', run, encode', read', hr', hc', hs', htail⟩ := ih out readOut hr hc hs
    refine ⟨B', consLift D.liftPoint g', .next (.pseudo D) run, encode', read', hr', hc', hs', ?_⟩
    intro p hp
    let q := contractHead head.lift p
    have hq : q ∈ head.target.carrier := head.contract_image.subset (mem_image_of_mem _ hp)
    have e : contractHead D.liftPoint (p.1, encode p.2) = (q.1, out q.2) :=
      congrArg (fun z : Pt (n + 1) D.target.tags => (z.1 ∘ Fin.succ, z.2)) (hhead p hp)
    simp only [consLift, e, htail q hq, hhead p hp, q]

private theorem measured_isomorphic_of_terminal_encoding
    (I : ContractionComparisonInputs S) (A : ContractionPair S n m k)
    {σ : Equiv.Perm (Fin n)} (C : PaperStandardContractionGeneral A.graphFamily σ)
    (D : StandardContraction .pseudo A.graphFamily σ)
    (encode : (C.terminal.tags → RV0 O) → (D.terminal.tags → RV0 O))
    (read : C.terminal.tags → D.terminal.tags)
    (hread : ∀ t, encode t ∘ read = t)
    (hselect : ∀ t i, encode t (D.terminal.select i) = t (C.terminal.select i))
    (hlift : ∀ p ∈ A.graphFamily.carrier,
      (D.lift (p.1 ∘ σ, p.2)).2 = encode (C.lift (p.1 ∘ σ, p.2)).2) :
    (A.measured D).Isomorphic (A.measuredGeneral C) := by
  let decode : Fin C.arity → Fin D.arity := D.tags.symm ∘ read ∘ C.tags
  let unpack (t : Fin D.arity → RV0 O) : Fin C.arity → RV0 O := t ∘ decode
  let pack (t : Fin C.arity → RV0 O) : Fin D.arity → RV0 O := encode (t ∘ C.tags.symm) ∘ D.tags
  have recover (t : Fin C.arity → RV0 O) : unpack (pack t) = t := by
    funext i
    change encode (t ∘ C.tags.symm) (D.tags (D.tags.symm (read (C.tags i)))) = t i
    rw [D.tags.apply_symm_apply]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      congrFun (hread (t ∘ C.tags.symm)) (C.tags i)
  have hpack : Function.Injective pack := fun t u e =>
    (recover t).symm.trans ((congrArg unpack e).trans (recover u))
  have hcontract (p : Pt n (Fin (m + 1))) (hp : p ∈ A.graphFamily.carrier) :
      D.contract p = pack (C.contract p) := by
    change (D.lift (p.1 ∘ σ, p.2)).2 ∘ D.tags =
      encode (((C.lift (p.1 ∘ σ, p.2)).2 ∘ C.tags) ∘ C.tags.symm) ∘ D.tags
    rw [hlift p hp]
    congr 2
    funext i
    exact (congrArg (C.lift (p.1 ∘ σ, p.2)).2 (C.tags.apply_symm_apply i)).symm
  have hlabel (t : Fin C.arity → RV0 O) : pack t ∘ D.labelIndex = t ∘ C.labelIndex := by
    funext i
    let j : Fin (k + n) := Fin.addCases (fun a => Fin.natAdd k (σ.symm a)) (Fin.castAdd n) i
    change encode (t ∘ C.tags.symm) (D.tags (D.tags.symm (D.terminal.select j))) =
      t (C.tags.symm (C.terminal.select j))
    exact (congrArg (encode (t ∘ C.tags.symm)) (D.tags.apply_symm_apply _)).trans (hselect _ j)
  have hterminal (t : Fin C.arity → RV0 O) :
      t ∈ C.terminalObject.carrier ↔ pack t ∈ D.terminalObject.carrier := by
    rw [← C.contract_image, ← D.contract_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, hcontract p hp⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, hpack ((hcontract p hp).symm.trans he)⟩
  have htop (t : Fin C.arity → RV0 O) :
      t ∈ (A.measuredGeneral C).carrier ↔ pack t ∈ (A.measured D).carrier := by
    have e := congrArg (fun z => (RVLeObject.support z).card) (hlabel t)
    exact ⟨fun ⟨ht, hc⟩ => ⟨(hterminal t).mp ht, e.trans hc⟩,
      fun ⟨ht, hc⟩ => ⟨(hterminal t).mpr ht, e.symm.trans hc⟩⟩
  have hex (x : (A.measured D).carrier) :
      ∃ p ∈ A.graphFamily.carrier, D.contract p = x.val := by
    exact D.contract_image.symm.subset x.property.1
  have repack (x : (A.measured D).carrier) : pack (unpack x.val) = x.val := by
    obtain ⟨p, hp, he⟩ := hex x
    have hx : x.val = pack (C.contract p) := he.symm.trans (hcontract p hp)
    exact (congrArg (pack ∘ unpack) hx).trans ((congrArg pack (recover _)).trans hx.symm)
  have hdecode (x : (A.measured D).carrier) :
      unpack x.val ∈ (A.measuredGeneral C).carrier :=
    (htop _).mpr ((repack x).symm ▸ x.property)
  let equiv : (A.measured D).carrier ≃ (A.measuredGeneral C).carrier :=
    { toFun := fun x => ⟨unpack x.val, hdecode x⟩
      invFun := fun y => ⟨pack y.val, (htop _).mp y.property⟩
      left_inv := fun x => Subtype.ext (repack x)
      right_inv := fun y => Subtype.ext (recover y.val) }
  refine isomorphic_of_diamond_recoding I.algebra.laws I.algebra.sat equiv ?_ ?_ ?_
  · exact rvGraph_comp_coords (fun x : (A.measured D).carrier => x.val)
      (definable_identity_label _ _ (A.measured D).definable) decode
  · intro x
    let y := equiv x
    have e : y.val ∘ C.labelIndex = x.val ∘ D.labelIndex :=
      (hlabel (unpack x.val)).symm.trans (congrArg (· ∘ D.labelIndex) (repack x))
    let s := RVLeObject.support (y.val ∘ C.labelIndex)
    let t := RVLeObject.support (x.val ∘ D.labelIndex)
    have hs : s.card = n + k := y.property.2
    have ht : t.card = n + k := x.property.2
    have e' : s = t := congrArg RVLeObject.support e
    change (y.val ∘ C.labelIndex) ∘ s.orderEmbOfFin hs = (x.val ∘ D.labelIndex) ∘ t.orderEmbOfFin ht
    exact congrArg₂ (fun z (r : Fin (n + k) ↪o Fin (n + k)) => z ∘ r) e
      (RVLeObject.orderEmbOfFin_congr e' hs ht)
  · intro x
    obtain ⟨p, hp, he⟩ := hex x
    have hx : x.val = pack (C.contract p) := he.symm.trans (hcontract p hp)
    have hq : C.contract p = (equiv x).val := ((congrArg unpack hx).trans (recover _)).symm
    exact (A.measuredGeneral_form C p hp (equiv x) hq).trans (A.measured_form D p hp x he).symm

/-- A pseudo run realizing a fiberwise contraction preserves its terminal labels and form. -/
theorem PaperStandardContractionGeneral.exists_measured_isomorphic
    (I : ContractionComparisonInputs S) (A : ContractionPair S n m k)
    {σ : Equiv.Perm (Fin n)} (C : PaperStandardContractionGeneral A.graphFamily σ) :
    ∃ D : StandardContraction .pseudo A.graphFamily σ,
      (A.measured D).Isomorphic (A.measuredGeneral C) := by
  let X := A.graphFamily.permuteVF σ
  have hcarrier : (fun p : Pt n X.tags => (p.1, id p.2)) '' X.carrier = X.carrier :=
    image_id _
  obtain ⟨B, g, run, out, read, hread, _, hselect, hlift⟩ :=
    realizePaperRun I C.run (A' := X) id id (fun _ => rfl) hcarrier (fun _ _ => rfl)
  let finiteB : Finite B.tags := B.finiteTags
  obtain ⟨arity, ⟨tags⟩⟩ := Finite.exists_equiv_fin B.tags
  let D : StandardContraction .pseudo A.graphFamily σ :=
    { headStart := C.headStart
      properDomain := by intro h; cases h
      terminal := B
      lift := g
      run := run
      arity := arity
      tags := tags.symm }
  refine ⟨D, measured_isomorphic_of_terminal_encoding I A C D out read hread hselect ?_⟩
  intro p hp
  have hperm : (p.1 ∘ σ, p.2) ∈ X.carrier := by
    change ((p.1 ∘ σ) ∘ σ.symm, p.2) ∈ A.graphFamily.carrier
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using hp
  exact congrArg Prod.snd (hlift (p.1 ∘ σ, p.2) hperm)

end IntegrationTCVF.Section5
