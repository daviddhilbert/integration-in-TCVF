module

public import TCVFSection4.SpecialFamilies
public import TCVFSection4.ChainContinuity

/-!
# Frozen chains and the inverse on the tail

The proof of Proposition 4.13 prepares the field coordinates from the last to the first. A chain
frozen below `k` (all steps `FrozenGood k`) never moves the coordinates `< k`, and reads them only
through their leading terms. Hence:

* two points of the set that agree on the coordinates `≥ k` and on the `RV`-coordinates, and whose
  coordinates `< k` have the same leading terms, have images that agree on the coordinates `≥ k`
  and on the `RV`-coordinates (`IsSpecialCovariantFor.frozen_agree`);
* if moreover the set is an `RV`-pullback and the chain records the leading terms of the coordinates
  `< k`, the coordinates `≥ k` of a point are determined by the coordinates `≥ k` and the
  `RV`-coordinates of its image: there is an inverse on the tail (`exists_tailInverse`), definable
  over the base and continuous on the `VF`-fibers of the image (Corollary 2.37).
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
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- **Frozen chains are cylindrical**: they keep the coordinates `< k`, and points that agree on
the coordinates `≥ k` and the `RV`-coordinates, with the same leading terms below `k`, have
images that agree on the coordinates `≥ k` and the `RV`-coordinates. -/
theorem IsSpecialCovariantFor.frozen_agree {S : SortedSubstructure M₀} {kind : SpecialKind}
    {n k r r' : ℕ} {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S kind (FrozenGood k) H 𝒞 f) :
    (∀ p ∈ H, ∀ i : Fin (n + 1), i.val < k → (f p).1 i = p.1 i) ∧
      ∀ p ∈ H, ∀ q ∈ H, (∀ i : Fin (n + 1), i.val < k → rv O (p.1 i) = rv O (q.1 i)) →
        (∀ i : Fin (n + 1), k ≤ i.val → p.1 i = q.1 i) → p.2 = q.2 →
        (∀ i : Fin (n + 1), k ≤ i.val → (f p).1 i = (f q).1 i) ∧ (f p).2 = (f q).2 := by
  classical
  induction h with
  | id A 𝒞 _ => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ ht hr => ⟨ht, hr⟩⟩
  | regularize A 𝒞 _ =>
    refine ⟨fun _ _ _ _ => rfl, fun p _ q _ hb ht hr => ⟨ht, ?_⟩⟩
    have hrv : rv O ∘ p.1 = rv O ∘ q.1 := funext fun i =>
      if hi : i.val < k then hb i hi else congrArg (rv O) (ht i (Nat.le_of_not_gt hi))
    simp only [Section4.regularize, hrv, hr]
  | centripetal A 𝒞 T _ _ hgood _ _ =>
    obtain ⟨hcoord, hfocus⟩ := hgood.1
    refine ⟨fun p _ i hi => ?_, fun p _ q _ hb ht hr => ?_⟩
    · have hne : i ≠ T.coord := fun e => (not_lt_of_ge hcoord) (e ▸ hi)
      simp [Centripetal.lift, Function.update_of_ne hne]
    · have hpoly : polydiscRVMap O p = polydiscRVMap O q :=
        Prod.ext (funext fun i => if hi : i.val < k then hb i hi
          else congrArg (rv O) (ht i (Nat.le_of_not_gt hi))) hr
      have hl : T.InLocus p = T.InLocus q := by simp only [Centripetal.InLocus, hpoly]
      have hf := hfocus p q hb ht hr
      have hc : T.Collapsed p = T.Collapsed q := by
        simp only [Centripetal.Collapsed, Centripetal.collapseRadius, hl, ht T.coord hcoord, hf]
      refine ⟨fun i hi => ?_, by simp only [Centripetal.lift, hc, hr]⟩
      by_cases hne : i = T.coord
      · subst i
        simp only [Centripetal.lift, Function.update_self, hc, hl, hf, ht T.coord hcoord]
      · simpa only [Centripetal.lift, Function.update_of_ne hne] using ht i hi
  | comp _ _ _ ihf ihg =>
    refine ⟨fun p hp i hi => (ihg.1 _ ⟨p, hp, rfl⟩ i hi).trans (ihf.1 p hp i hi), ?_⟩
    intro p hp q hq hb ht hr
    obtain ⟨ht', hr'⟩ := ihf.2 p hp q hq hb ht hr
    exact ihg.2 _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      (fun i hi => by rw [ihf.1 p hp i hi, ihf.1 q hq i hi, hb i hi]) ht' hr'
  | congr _ he ih =>
    exact ⟨fun p hp i hi => by rw [← he hp]; exact ih.1 p hp i hi,
      fun p hp q hq hb ht hr => by rw [← he hp, ← he hq]; exact ih.2 p hp q hq hb ht hr⟩

/-- The image tail and `RV` tuple determine the input tail on an `RV`-pullback. -/
private theorem tail_eq_of_frozen_image {S : SortedSubstructure M₀} {kind : SpecialKind}
    {n k r r' : ℕ} {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S kind (FrozenGood k) H 𝒞 f) (hHpb : rvHull O H = H)
    (hτ : ∃ τ : {i : Fin (n + 1) // i.val < k} → Fin r', ∀ y ∈ H, ∀ i,
      (f y).2 (τ i) = rv O (y.1 i.1)) {p q} (hp : p ∈ H) (hq : q ∈ H)
    (ht : ∀ i : Fin (n + 1), k ≤ i.val → (f p).1 i = (f q).1 i)
    (hr : (f p).2 = (f q).2) : ∀ i : Fin (n + 1), k ≤ i.val → p.1 i = q.1 i := by
  obtain ⟨τ, hτ⟩ := hτ
  obtain ⟨hkeep, hagree⟩ := IsSpecialCovariantFor.frozen_agree h
  have hb (i : Fin (n + 1)) (hi : i.val < k) : rv O (p.1 i) = rv O (q.1 i) := by
    rw [← hτ p hp ⟨i, hi⟩, ← hτ q hq ⟨i, hi⟩, hr]
  let w := (fun i : Fin (n + 1) => if i.val < k then p.1 i else q.1 i, q.2)
  have hwb i (hi : i.val < k) : w.1 i = p.1 i := ite_eq_left hi
  have hwt i (hi : k ≤ i.val) : w.1 i = q.1 i := ite_eq_right (not_lt.mpr hi)
  have hwrv i : rv O (w.1 i) = rv O (q.1 i) := by
    by_cases hi : i.val < k
    · rw [hwb i hi, hb i hi]
    · rw [hwt i (Nat.le_of_not_gt hi)]
  have hw : w ∈ H := by
    rw [← hHpb]
    exact ⟨q, hq, Prod.ext (funext fun i => (hwrv i).symm) rfl⟩
  obtain ⟨ht', hr'⟩ := hagree w hw q hq (fun i _ => hwrv i) hwt rfl
  have he : f w = f p := Prod.ext (funext fun i => by
    by_cases hi : i.val < k
    · rw [hkeep w hw i hi, hkeep p hp i hi, hwb i hi]
    · exact (ht' i (Nat.le_of_not_gt hi)).trans (ht i (Nat.le_of_not_gt hi)).symm)
    (hr'.trans hr.symm)
  rw [← IsSpecialCovariant.injOn (IsSpecialCovariantFor.toSpecial h) hw hp he]
  exact hwt

/-- A left inverse of a proper continuous frozen chain is continuous on each image `VF`-fiber. -/
private theorem continuousOn_frozen_leftInverse (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {n k r r' : ℕ}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S .proper (FrozenGood k) H 𝒞 f)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn H f))
    (hHi : IsProperInvariant O H) (hHdb : IsDoublyBoundedVF O (Prod.fst '' H))
    {G : (Fin (n + 1) → K) × (Fin r' → RV0 O) → Fin (n + 1) → K}
    (hG : ∀ y ∈ H, G (f y) = y.1) (t' : Fin r' → RV0 O) :
    ContinuousOn (fun a => G (a, t')) (vfFiber (f '' H) t') := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := IsSpecialCovariantFor.exists_rvIndex h
  let s := t' ∘ σ
  have hran : vfFiber (f '' H) t' = fiberRan H f s t' := by
    ext a
    constructor
    · rintro ⟨⟨b, t⟩, hb, he⟩
      have ht : t = s := (hσ (b, t) hb).symm.trans
        (congrArg (fun y => y.2 ∘ σ) he)
      subst t
      exact ⟨b, ⟨hb, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
    · rintro ⟨b, ⟨hb, ht⟩, ha⟩
      exact ⟨(b, s), hb, Prod.ext ha ht⟩
  have hsub : fiberDom H f s t' ⊆ vfFiber H s := fun _ ha => ha.1
  obtain ⟨hcont, hlocal⟩ := IsContSpecialCovariant.continuousOn_fiber I
    (IsSpecialCovariantFor.toCont h (fun _ _ _ hg => hg.2)) hHi hHdb s
  have hinj : InjOn (fiberMap f s) (fiberDom H f s t') := fun a ha b hb he =>
    congrArg Prod.fst (IsSpecialCovariant.injOn (IsSpecialCovariantFor.toSpecial h) ha.1 hb.1
      (Prod.ext he (ha.2.trans hb.2.symm)))
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hinv⟩ := hHi.radius
  have hopen := IsInvariant.isOpen hO.out hc0 hc hγ (hinv s)
  have hclosed := IsInvariant.isClosed hO.out hc0 hc hγ (hinv s)
  have hdomClosed : IsClosed (fiberDom H f s t') := by
    refine isClosed_iff_frequently.mpr fun a ha => ?_
    have haH := isClosed_iff_frequently.mp hclosed a (ha.mono fun b hb => hsub hb)
    have he := hlocal a haH
    rw [hopen.nhdsWithin_eq haH] at he
    obtain ⟨b, hb, hab⟩ := (ha.and_eventually he).exists
    exact ⟨haH, hab.symm.trans hb.2⟩
  obtain ⟨δ, hδ, hbd⟩ := (isBoundedVF_iff _).mp hHi.bounded
  have hdomBounded : IsBoundedVF O (fiberDom H f s t') :=
    (isBoundedVF_iff _).mpr ⟨δ, hδ, fun a ha => hbd a ⟨(a, s), ha.1, rfl⟩⟩
  obtain ⟨e, he⟩ := exists_homeomorph_fiber_of_graphOn I (MixedPred.toTop hf) s t'
    (hcont.mono hsub) hinj hdomClosed hdomBounded
  rw [hran, continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp e.symm.continuous).congr fun a => ?_
  let b := e.symm a
  have hab : f (b.val, s) = (a.val, t') := Prod.ext
    ((he b).symm.trans (congrArg Subtype.val (e.apply_symm_apply a))) b.property.2
  exact (hG (b.val, s) b.property.1).symm.trans (congrArg G hab)

/-- **The inverse on the tail.** For a proper chain frozen below `k` on a definable, proper
invariant, doubly bounded `RV`-pullback `H` that records the leading terms of the coordinates
`< k`, there is a map `G` with `G (f y) = y.1` on `H`, whose coordinates `≥ k` depend only on the
coordinates `≥ k` and the `RV`-coordinates of its argument, definable over the base and
continuous on the `VF`-fibers of `f '' H`. -/
theorem exists_tailInverse (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {n k r r' : ℕ}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hHi : IsProperInvariant O H) (hHdb : IsDoublyBoundedVF O (Prod.fst '' H))
    (hHpb : rvHull O H = H) {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S .proper (FrozenGood k) H 𝒞 f)
    (hτ : ∃ τ : {i : Fin (n + 1) // i.val < k} → Fin r', ∀ y ∈ H, ∀ i,
      (f y).2 (τ i) = rv O (y.1 i.1)) :
    ∃ G : (Fin (n + 1) → K) × (Fin r' → RV0 O) → Fin (n + 1) → K,
      (∀ y ∈ H, G (f y) = y.1) ∧
      (∀ y' y'' : (Fin (n + 1) → K) × (Fin r' → RV0 O),
        (∀ i : Fin (n + 1), k ≤ i.val → y'.1 i = y''.1 i) → y'.2 = y''.2 →
        ∀ i : Fin (n + 1), k ≤ i.val → G y' i = G y'' i) ∧
      MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r')
        (fun v t => G (v ∘ Sum.inl, t) = v ∘ Sum.inr) ∧
      ∀ t', ContinuousOn (fun a => G (a, t')) (vfFiber (f '' H) t') := by
  have hF := I.section2.terms
  classical
  let tail (y : (Fin (n + 1) → K) × (Fin r' → RV0 O)) :=
    (fun i : {i : Fin (n + 1) // k ≤ i.val} => y.1 i.1, y.2)
  let W (y : (Fin (n + 1) → K) × (Fin r' → RV0 O)) q := q ∈ H ∧ tail (f q) = tail y
  let G (y : (Fin (n + 1) → K) × (Fin r' → RV0 O)) (i : Fin (n + 1)) :=
    if i.val < k then y.1 i else if hy : ∃ q, W y q then (Classical.choose hy).1 i else 0
  have htail y q (hq : W y q) i (hi : k ≤ i.val) : G y i = q.1 i := by
    have hy : ∃ q, W y q := ⟨q, hq⟩
    simp only [G, ite_eq_right (not_lt.mpr hi), dite_eq_left hy]
    have hq' := Classical.choose_spec hy
    have he := hq'.2.trans hq.2.symm
    have hr := congrArg Prod.snd he
    exact tail_eq_of_frozen_image h hHpb hτ hq'.1 hq.1
      (fun j hj => congrFun (congrArg Prod.fst he) ⟨j, hj⟩) hr i hi
  have hleft (y) (hy : y ∈ H) : G (f y) = y.1 := by
    funext i
    by_cases hi : i.val < k
    · simpa only [G, ite_eq_left hi] using (IsSpecialCovariantFor.frozen_agree h).1 y hy i hi
    · exact htail (f y) y ⟨hy, rfl⟩ i (Nat.le_of_not_gt hi)
  have hf := IsSpecialCovariant.mixedPred_graph hF (IsSpecialCovariantFor.toSpecial h) hH
  refine ⟨G, hleft, ?_, ?_, continuousOn_frozen_leftInverse I h hf hHi hHdb hleft⟩
  · intro y y' ht hr i hi
    have he : tail y = tail y' := Prod.ext (funext fun j => ht j.1 j.2) hr
    simp only [G, ite_eq_right (not_lt.mpr hi), W, he]
  have hwitness : MixedPred (O := O) (J := L) (P := P) S
      (fun (v : Fin (n + 1) ⊕ Fin (n + 1) → K) t => ∃ q, W (v ∘ Sum.inl, t) q ∧
        ∀ i : {i : Fin (n + 1) // k ≤ i.val}, q.1 i.1 = v (Sum.inr i.1)) := by
    -- Quantify the input and output field tuples of `f`, and its input `RV` tuple.
    have hrel : MixedPred (O := O) (J := L) (P := P) S
        (I := (Fin (n + 1) ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) ⊕ Fin (n + 1)))
        (R := Fin r' ⊕ Fin r) _ :=
      (hf.comap Sum.inr Sum.swap).and
        ((MixedPred.iInter fun i : {i : Fin (n + 1) // k ≤ i.val} =>
            MixedPred.eq_vf (Sum.inr (Sum.inr i.1)) (Sum.inl (Sum.inl i.1))).and
          (MixedPred.iInter fun i : {i : Fin (n + 1) // k ≤ i.val} =>
            MixedPred.eq_vf (Sum.inr (Sum.inl i.1)) (Sum.inl (Sum.inr i.1))))
    refine hrel.exists_mixed.congr fun v t => ?_
    constructor
    · rintro ⟨x, z, ⟨hx, hfx⟩, ht, ha⟩
      have hr := congrArg Prod.snd hfx
      have hv := congrArg Prod.fst hfx
      exact ⟨(x ∘ Sum.inl, z), ⟨hx, Prod.ext (funext fun i => (congrFun hv i.1).trans (ht i))
        hr⟩, ha⟩
    · rintro ⟨q, ⟨hq, ht⟩, ha⟩
      have hr := congrArg Prod.snd ht
      have hv := congrArg Prod.fst ht
      exact ⟨Sum.elim q.1 (f q).1, q.2, ⟨hq, Prod.ext rfl hr⟩, fun i => congrFun hv i, ha⟩
  have hex : MixedPred (O := O) (J := L) (P := P) S
      (fun (v : Fin (n + 1) → K) t => ∃ q, W (v, t) q) := by
    refine hwitness.exists_vf.congr fun v t => ?_
    exact ⟨fun ⟨_, q, hq, _⟩ => ⟨q, hq⟩,
      fun ⟨q, hq⟩ => ⟨q.1, q, hq, fun _ => rfl⟩⟩
  have hhead : MixedPred (O := O) (J := L) (P := P) S
      (fun (v : Fin (n + 1) ⊕ Fin (n + 1) → K) (_ : Fin r' → RV0 O) =>
        ∀ i : {i : Fin (n + 1) // i.val < k}, v (Sum.inl i.1) = v (Sum.inr i.1)) :=
    MixedPred.iInter fun i => MixedPred.eq_vf _ _
  have hzero : MixedPred (O := O) (J := L) (P := P) S
      (fun (v : Fin (n + 1) ⊕ Fin (n + 1) → K) (_ : Fin r' → RV0 O) =>
        ∀ i : {i : Fin (n + 1) // k ≤ i.val}, v (Sum.inr i.1) = 0) :=
    MixedPred.iInter fun i => MixedPred.eq_zero hF _
  refine (hhead.and (hwitness.or ((hex.comap Sum.inl id).not.and hzero))).congr fun v t => ?_
  let y := (v ∘ Sum.inl, t)
  constructor
  · rintro ⟨hb, hw⟩
    funext i
    by_cases hi : i.val < k
    · simpa only [G, ite_eq_left hi, Function.comp_apply] using hb ⟨i, hi⟩
    · have hit := Nat.le_of_not_gt hi
      rcases hw with ⟨q, hq, ha⟩ | ⟨hn, h0⟩
      · exact (htail y q hq i hit).trans (ha ⟨i, hit⟩)
      · change ¬ ∃ q, W y q at hn
        have hz : G y i = 0 := by simp only [G, ite_eq_right hi, dite_eq_right hn]
        exact hz.trans (h0 ⟨i, hit⟩).symm
  · intro he
    refine ⟨fun i => ?_, ?_⟩
    · simpa only [G, ite_eq_left i.2, Function.comp_apply] using congrFun he i.1
    · by_cases hy : ∃ q, W y q
      · obtain ⟨q, hq⟩ := hy
        exact Or.inl ⟨q, hq, fun i => (htail y q hq i.1 i.2).symm.trans (congrFun he i.1)⟩
      · refine Or.inr ⟨hy, fun i => (congrFun he i.1).symm.trans ?_⟩
        show G y i.1 = 0
        simp only [G, ite_eq_right (not_lt.mpr i.2), dite_eq_right hy]

end IntegrationTCVF.Section4
