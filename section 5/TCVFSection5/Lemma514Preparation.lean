module

public import TCVFSection5.StandardContractions
import all TCVFSection4.CenterPreparation
import all TCVFSection4.ChainContinuity

/-!
# Proper head preparation

Continuous centers, regularization, and the first centering step with its
continuity and valuation bounds.
-/

public section

namespace IntegrationTCVF.Section5

/-! ## Continuous centers -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set Filter Topology

open scoped Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L}

local notation "Pt" => fun (n r : ℕ) => PreparationPoint O (Fin n) (Fin r)
attribute [local instance] Preorder.topology

variable {n r : ℕ} {D : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}

/-- A common nonzero invariance radius can be chosen in the base. -/
theorem exists_head_base_radius (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    (hD : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r)
      (fun v t => (v, t) ∈ D))
    (hp : IsProperInvariant O D) :
    ∃ d : K, d ∈ S.carrier .vf ∧ d ≠ 0 ∧
      ∀ t : Fin r → RV0 O, IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber D t) := by
  let Φ (e : K) := ∀ t : Fin r → RV0 O,
    IsInvariant O (fun _ : Fin (n + 1) => O.valuation e) (vfFiber D t)
  have hΦ : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty)
      (fun v _ => Φ (v 0)) := mixedPred_isInvariant_radius (A := D) I.section2.terms hD
  have hex : ∃ e : K, e ≠ 0 ∧ Φ e := by
    obtain ⟨γ, hγ, hi⟩ := hp.radius
    obtain ⟨d, hd⟩ := O.valuation_surjective γ
    refine ⟨d, fun h => hγ (by rw [← hd, h, map_zero]), ?_⟩
    dsimp [Φ]
    rw [hd]
    exact hi
  exact exists_base_point_ne_zero (Φ := Φ) pts I.section2.terms hΦ hex

/-- The continuous centres for membership in a head fiber depend on its exact tail. -/
theorem exists_head_centers (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
    (hD : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r)
      (fun v t => (v, t) ∈ D)) {d : K}
    (hInv : ∀ t : Fin r → RV0 O,
      IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber D t))
    (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) :
    ∃ (M : ℕ) (c : Fin M → (Fin n → K) → K),
      (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = c j (v ∘ Sum.inl))) ∧
      (∀ j, ContinuousOn (c j) ((fun p : Pt (n + 1) r => p.1 ∘ Fin.succ) '' D)) ∧
      ∀ (a : Fin n → K) (t : Fin r → RV0 O) (x x' : K),
        (∀ j, truncRV O d (x - c j a) = truncRV O d (x' - c j a)) →
        (((Fin.cons (α := fun _ => K) x a : Fin (n + 1) → K), t) ∈ D ↔
          ((Fin.cons (α := fun _ => K) x' a : Fin (n + 1) → K), t) ∈ D) := by
  let D' : Set (K × (Fin 0 → K) × (Fin n → K) × (Fin r → RV0 O)) :=
    {p | (Fin.cons (α := fun _ => K) p.1 p.2.2.1, p.2.2.2) ∈ D}
  let Y : Set ((Fin 0 → K) × (Fin n → K)) := {a | ∃ x t, (x, a.1, a.2, t) ∈ D'}
  let e : Fin (n + 1) → Unit ⊕ Fin 0 ⊕ Fin n := Fin.cases (.inl ()) (Sum.inr ∘ Sum.inr)
  have he (v : Unit ⊕ Fin 0 ⊕ Fin n → K) :
      v ∘ e = Fin.cons (α := fun _ => K) (v (.inl ())) (v ∘ Sum.inr ∘ Sum.inr) := by
    funext i
    exact Fin.cases (motive := fun i => (v ∘ e) i =
      Fin.cons (α := fun _ => K) (v (.inl ())) (v ∘ Sum.inr ∘ Sum.inr) i) rfl (fun _ => rfl) i
  have hD' : MixedPred (O := O) (J := L) (P := P) S (I := Unit ⊕ Fin 0 ⊕ Fin n) (R := Fin r)
      (fun v t => (v (.inl ()), v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr, t) ∈ D') :=
    (hD.comap e id).congr fun v _ => by rw [he]; rfl
  have hY : MixedPred (O := O) (J := L) (P := P) S (I := Fin 0 ⊕ Fin n) (R := Empty)
      (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y) := by
    let swap : Unit ⊕ (Fin 0 ⊕ Fin n) → (Fin 0 ⊕ Fin n) ⊕ Unit := Sum.elim Sum.inr Sum.inl
    refine ((hD'.comap swap Sum.inr).exists_mixed (Y := Unit) (Z := Fin r)).congr fun v t => ?_
    exact ⟨fun ⟨x, u, hx⟩ => ⟨x (), u, hx⟩, fun ⟨x, u, hx⟩ => ⟨fun _ => x, u, hx⟩⟩
  have hi (z : Fin 0 → K) (t : Fin r → RV0 O) :
      IsInvariant O (fun _ : Unit ⊕ Fin n => O.valuation d)
        {w | (w (.inl ()), z, w ∘ Sum.inr, t) ∈ D'} := by
    refine isInvariant_iff.mpr fun a b hab => (isInvariant_iff.mp (hInv t) _ _ ?_)
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using hab (.inl ())
    · simpa only [Fin.cons_succ, Function.comp_apply] using hab (.inr i)
  have hy (z : Fin 0 → K) : IsInvariant O (fun _ : Fin n => O.valuation d) {b | (z, b) ∈ Y} := by
    refine isInvariant_iff.mpr fun a b hab => exists_congr fun x => exists_congr fun t => ?_
    refine isInvariant_iff.mp (hInv t) _ _ fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using sameClass_refl (O := O) (O.valuation d) x
    · simpa only [Fin.cons_succ] using hab i
  obtain ⟨M, c, hc, hcont, hdec⟩ := exists_continuous_centers I Pin hd hd0 n 0 D' Y hD' hY hi hy
  let c' (j : Fin M) (a : Fin n → K) := c j Fin.elim0 a
  refine ⟨M, c', ?_, ?_, ?_⟩
  · intro j
    refine ((hc j).comap (Sum.map (Sum.elim Fin.elim0 id) id) id).congr fun v _ => ?_
    exact Eq.congr rfl (congrArg (fun q => c j q (v ∘ Sum.inl)) (Subsingleton.elim _ _))
  · intro j
    apply (hcont j Fin.elim0).mono
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p.1 0, p.2, ?_⟩
    change (Fin.cons (p.1 0) (Fin.tail p.1), p.2) ∈ D
    simpa only [Fin.cons_self_tail] using hp
  · intro a t x x' h
    rcases truncRV_decide h with hrv | hclose
    · exact hdec Fin.elim0 a x x' t hrv
    · refine isInvariant_iff.mp (hInv t) _ _ fun i => ?_
      refine Fin.cases (?_ : SameClass O (O.valuation d) _ _) (fun j => ?_) i
      · simpa only [Fin.cons_zero] using (sameClass_iff ((map_ne_zero O.valuation).mpr hd0)).mpr hclose
      · simpa only [Fin.cons_succ] using sameClass_refl (O := O) (O.valuation d) (a j)

/-- Bounded preparation in the head coordinate, preserving the exact tail. -/
@[expose] def headBoundedPreparation (O : ValuationSubring K) (b : K)
    (p : PreparationPoint O (Fin (n + 1)) (Fin r)) :
    PreparationPoint O (Fin (n + 1)) (Fin (r + 1)) :=
  let q := boundedPreparation O b ((fun _ : Fin 1 => p.1 0), p.2)
  (Fin.cons (α := fun _ => K) (q.1 0) (p.1 ∘ Fin.succ), q.2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headBoundedPreparation_tail (b : K) (p : Pt (n + 1) r) :
    (headBoundedPreparation O b p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := Fin.cons_comp_succ _ _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headBoundedPreparation_old (b : K) (p : Pt (n + 1) r) :
    (headBoundedPreparation O b p).2 ∘ Fin.castAdd 1 = p.2 := by
  funext j
  simp only [Function.comp_apply, headBoundedPreparation, boundedPreparation, Fin.append_left]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headBoundedPreparation_head (b : K) (p : Pt (n + 1) r) :
    O.valuation b ≤ O.valuation ((headBoundedPreparation O b p).1 0) := by
  simpa only [headBoundedPreparation, Fin.cons_zero] using
    le_valuation_boundedPreparation b ((fun _ : Fin 1 => p.1 0), p.2) 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headBoundedPreparation_unary (b : K) (a : Fin n → K) (p : Pt 1 r) :
    (fun _ : Fin 1 => (headBoundedPreparation O b (Fin.cons (α := fun _ => K) (p.1 0) a, p.2)).1 0,
      (headBoundedPreparation O b (Fin.cons (α := fun _ => K) (p.1 0) a, p.2)).2) = boundedPreparation O b p := by
  have hp : (fun _ : Fin 1 => p.1 0) = p.1 := funext fun i => congrArg p.1 (Fin.eq_zero i).symm
  simp only [headBoundedPreparation, Fin.cons_zero, hp]
  exact Prod.ext (funext fun i => congrArg (boundedPreparation O b p).1 (Fin.eq_zero i).symm) rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem isInvariant_headBoundedPreparation_image {b : K} (hb : b ≠ 0)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber D t)) :
    ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b)
      (vfFiber (headBoundedPreparation O b '' D) t) := by
  intro t
  refine (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hb)).mpr ?_
  rintro a ⟨p, hp, hpa⟩ w hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpa
  let x := if O.valuation (p.1 0) < O.valuation b then w 0 - b else w 0
  let q : Pt (n + 1) r := (Fin.cons (α := fun _ => K) x (w ∘ Fin.succ), p.2)
  have hclose (i : Fin (n + 1)) : O.valuation (q.1 i - p.1 i) < O.valuation b := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := hw 0
      simp only [Fin.cons_zero, boundedPreparation] at h
      simp only [q, Fin.cons_zero, x]
      split_ifs at h ⊢
      · simpa only [sub_sub, add_comm] using h
      · exact h
    · exact hw j.succ
  have hq := (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hb)).mp
    (hinv p.2) p.1 hp (mem_openPolydisc.mpr hclose)
  have hm := moved_iff_of_close (hclose 0)
  change O.valuation x < O.valuation b ↔ O.valuation (p.1 0) < O.valuation b at hm
  refine ⟨q, hq, Prod.ext (funext fun i => ?_) ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [headBoundedPreparation, Fin.cons_zero, boundedPreparation, q, hm]
      simp only [x]
      split_ifs <;> simp
    · simp only [headBoundedPreparation, Fin.cons_succ, q, Function.comp_apply]
  · simp only [headBoundedPreparation, boundedPreparation, q, Fin.cons_zero, hm]

omit hO in
theorem isProperInvariant_headBoundedPreparation_image {b : K} (hb : b ≠ 0)
    (hD : IsProperInvariant O D)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber D t)) :
    IsProperInvariant O (headBoundedPreparation O b '' D) := by
  refine ⟨?_, ?_, O.valuation b, (map_ne_zero O.valuation).mpr hb,
    isInvariant_headBoundedPreparation_image hb hinv⟩
  · obtain ⟨β, hβ, hbound⟩ := (isBoundedVF_iff _).mp hD.bounded
    refine (isBoundedVF_iff _).mpr ⟨max β (O.valuation b),
      ((zero_lt_iff.mpr hβ).trans_le (le_max_left _ _)).ne', ?_⟩
    rintro a ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [headBoundedPreparation, Fin.cons_zero, valuation_boundedPreparation]
      split_ifs
      · exact le_max_right _ _
      · exact (hbound p.1 ⟨p, hp, rfl⟩ 0).trans (le_max_left _ _)
    · exact (hbound p.1 ⟨p, hp, rfl⟩ j.succ).trans (le_max_left _ _)
  · let e (p : Pt (n + 1) r) : Pt 1 r := ((fun _ => p.1 0), p.2)
    have hb : IsDoublyBoundedRV O (Prod.snd '' (e '' D)) := by
      rw [Set.image_image]
      exact hD.doublyBounded
    have h := isDoublyBoundedRV_boundedPreparation_image (b := b) hb
    simpa only [Set.image_image, headBoundedPreparation, e, Function.comp_def] using h

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headFiber_headBoundedPreparation_image (b : K) (a : Fin n → K) :
    headFiber (headBoundedPreparation O b '' D) a = boundedPreparation O b '' headFiber D a := by
  ext p
  constructor
  · rintro ⟨q, hq, h⟩
    have ht := congrArg (fun v => v.1 ∘ Fin.succ) h
    rw [headBoundedPreparation_tail, Fin.cons_comp_succ] at ht
    refine ⟨((fun _ => q.1 0), q.2), ?_, ?_⟩
    · change (Fin.cons (α := fun _ => K) (q.1 0) a, q.2) ∈ D
      rw [← ht]
      change (Fin.cons (q.1 0) (Fin.tail q.1), q.2) ∈ D
      simpa only [Fin.cons_self_tail] using hq
    · have hs := congrArg Prod.snd h
      have h0 := congrFun (congrArg Prod.fst h) 0
      exact Prod.ext (funext fun j => by
        rw [Fin.eq_zero j]
        simpa only [headBoundedPreparation, Fin.cons_zero] using h0) hs
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(Fin.cons (α := fun _ => K) (q.1 0) a, q.2), hq, ?_⟩
    have hq' : (fun _ : Fin 1 => q.1 0) = q.1 := funext fun j => congrArg q.1 (Fin.eq_zero j).symm
    simp only [headBoundedPreparation, Fin.cons_zero, Fin.cons_comp_succ, hq']

theorem mixedPred_headBoundedPreparation_graph (hF : InterpretsOrderedFieldTerms (A := K) F)
    {b : K} (hb : b ∈ S.carrier .vf)
    (hD : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r)
      (fun v t => (v, t) ∈ D)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn D (headBoundedPreparation O b)) := by
  let e : Fin 1 → Fin (n + 1) := fun _ => 0
  have hgraph := mixedPred_boundedPreparation_graph (n := 1) (r := r) hF hb
  have htail : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r ⊕ Fin (r + 1))
      (fun v _ => ∀ i : Fin n, v (.inl i.succ) = v (.inr i.succ)) :=
    MixedPred.iInter fun _ => MixedPred.eq_vf _ _
  refine ((hD.comap Sum.inl Sum.inl).and ((hgraph.comap (Sum.map e e) id).and htail)).congr
    fun v t => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, ht⟩
    have hs := congrArg Prod.snd h
    refine Prod.ext (funext fun i => ?_) hs
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrFun (congrArg Prod.fst h) 0
    · simpa only [headBoundedPreparation, Fin.cons_succ, Function.comp_apply] using ht j
  · intro h
    have hs := congrArg Prod.snd h
    refine ⟨Prod.ext (funext fun i => ?_) hs, fun i => ?_⟩
    · rw [Fin.eq_zero i]
      exact congrFun (congrArg Prod.fst h) 0
    · exact congrFun (congrArg Prod.fst h) i.succ

theorem continuousOn_headBoundedPreparation (I : CovarianceInputs (L := L) O P F) {b : K}
    (hb : b ≠ 0) (s : Fin r → RV0 O) :
    ContinuousOn (fiberMap (headBoundedPreparation (n := n) O b) s) (vfFiber D s) ∧
      ∀ a ∈ vfFiber D s, ∀ᶠ a' in 𝓝[vfFiber D s] a,
        (headBoundedPreparation O b (a', s)).2 = (headBoundedPreparation O b (a, s)).2 := by
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨hcont, hlocal⟩ := continuousOn_boundedPreparation_fiber hc0 hc hb
    (Set.univ : Set (Pt 1 r)) s
  let e (v : Fin (n + 1) → K) (_ : Fin 1) := v 0
  have he : Continuous e := continuous_pi fun _ => continuous_apply 0
  have hs : vfFiber (Set.univ : Set (Pt 1 r)) s = Set.univ := Set.ext fun _ => Iff.rfl
  rw [hs, continuousOn_univ] at hcont
  have hf : Continuous (fiberMap (headBoundedPreparation (n := n) O b) s) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases (motive := fun j => Continuous (fun v => fiberMap
      (headBoundedPreparation (n := n) O b) s v j)) ?_ (fun j => ?_) i
    · have hhead : Continuous (fun v : Fin (n + 1) → K =>
          (boundedPreparation O b (e v, s)).1 0) :=
        (continuous_apply (0 : Fin 1)).comp (hcont.comp he)
      simpa only [fiberMap, headBoundedPreparation, Fin.cons_zero] using hhead
    · simpa only [fiberMap, headBoundedPreparation, Fin.cons_succ, Function.comp_apply] using
        (continuous_apply j.succ : Continuous (fun v : Fin (n + 1) → K => v j.succ))
  refine ⟨hf.continuousOn, fun a _ => ?_⟩
  have h := hlocal (e a) (by simp [hs])
  rw [hs, nhdsWithin_univ] at h
  exact ((he.continuousAt.tendsto.eventually h).filter_mono nhdsWithin_le_nhds)

end

/-! ## Regularizing a head -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] {O : ValuationSubring K} {n r : ℕ}

local notation "Pt" => fun (n : ℕ) (r : ℕ) => PreparationPoint O (Fin n) (Fin r)

/-- The unary map obtained by fixing the exact tail of a head map. -/
@[expose] def headFiberMap {s : ℕ} (f : Pt (n + 1) r → Pt (n + 1) s) (a : Fin n → K)
    (p : Pt 1 r) : Pt 1 s :=
  let q := f (Fin.cons (p.1 0) a, p.2)
  (fun _ => q.1 0, q.2)

theorem headFiber_image_of_keep {s : ℕ} {D : Set (Pt (n + 1) r)}
    {f : Pt (n + 1) r → Pt (n + 1) s}
    (hkeep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ) (a : Fin n → K) :
    headFiber (f '' D) a = headFiberMap f a '' headFiber D a := by
  ext p
  constructor
  · rintro ⟨q, hq, he⟩
    have htail : q.1 ∘ Fin.succ = a := by rw [← hkeep q hq, he, Fin.cons_comp_succ]
    have hqa : Fin.cons (q.1 0) a = q.1 := htail ▸ Fin.cons_self_tail q.1
    refine ⟨((fun _ : Fin 1 => q.1 0), q.2), ?_, ?_⟩
    · change (Fin.cons (q.1 0) a, q.2) ∈ D
      rwa [hqa]
    · change (fun _ : Fin 1 => (f (Fin.cons (q.1 0) a, q.2)).1 0,
        (f (Fin.cons (q.1 0) a, q.2)).2) = p
      rw [hqa, he]
      refine Prod.ext (funext fun i => ?_) rfl
      change (Fin.cons (p.1 0) a : Fin (n + 1) → K) 0 = p.1 i
      simp only [Fin.cons_zero, Fin.eq_zero i]
  · rintro ⟨q, hq, rfl⟩
    let x : Pt (n + 1) r := (Fin.cons (q.1 0) a, q.2)
    have ht : (f x).1 ∘ Fin.succ = a := (hkeep x hq).trans (Fin.cons_comp_succ _ _)
    refine ⟨x, hq, Prod.ext ?_ rfl⟩
    change (f x).1 = Fin.cons ((f x).1 0) a
    rw [← ht]
    exact (Fin.cons_self_tail (f x).1).symm

theorem headFiberMap_comp_of_keep {s t : ℕ} {D : Set (Pt (n + 1) r)}
    {f : Pt (n + 1) r → Pt (n + 1) s} {g : Pt (n + 1) s → Pt (n + 1) t}
    (hkeep : ∀ p ∈ D, (f p).1 ∘ Fin.succ = p.1 ∘ Fin.succ) (a : Fin n → K) :
    EqOn (headFiberMap g a ∘ headFiberMap f a) (headFiberMap (g ∘ f) a) (headFiber D a) := by
  intro p hp
  let q := f (Fin.cons (p.1 0) a, p.2)
  have htail : q.1 ∘ Fin.succ = a := (hkeep _ hp).trans (Fin.cons_comp_succ _ _)
  have hq : Fin.cons (q.1 0) a = q.1 := htail ▸ Fin.cons_self_tail q.1
  change (fun _ : Fin 1 => (g (Fin.cons (q.1 0) a, q.2)).1 0, (g (Fin.cons (q.1 0) a, q.2)).2) =
    (fun _ : Fin 1 => (g q).1 0, (g q).2)
  rw [hq, Prod.eta]

/-- Record the head leading term, leaving the field tuple and earlier tags unchanged. -/
@[expose] def regularizeHead (O : ValuationSubring K)
    (p : PreparationPoint O (Fin (n + 1)) (Fin r)) : PreparationPoint O (Fin (n + 1)) (Fin (1 + r)) :=
  (p.1, Fin.append (fun _ : Fin 1 => rv O (p.1 0)) p.2)

@[simp] theorem regularizeHead_lead (p : Pt (n + 1) r) :
    (regularizeHead O p).2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0) :=
  Fin.append_left (fun _ : Fin 1 => rv O (p.1 0)) p.2 0

@[simp] theorem regularizeHead_old (p : Pt (n + 1) r) (j : Fin r) :
    (regularizeHead O p).2 (Fin.natAdd 1 j) = p.2 j :=
  Fin.append_right (fun _ : Fin 1 => rv O (p.1 0)) p.2 j

theorem regularizeHead_unary (a : Fin n → K) (p : Pt 1 r) :
    (fun _ : Fin 1 => (regularizeHead O (Fin.cons (p.1 0) a, p.2)).1 0,
      (regularizeHead O (Fin.cons (p.1 0) a, p.2)).2) = regularize O p := by
  have hp : (fun _ : Fin 1 => p.1 0) = p.1 := funext fun i => congrArg p.1 (Fin.eq_zero i).symm
  simp only [regularizeHead, Fin.cons_zero, regularize]
  exact Prod.ext hp (congrArg (fun x => Fin.append (rv O ∘ x) p.2) hp)

theorem isInvariant_regularizeHead_image {D : Set (Pt (n + 1) r)} {γ δ : O.ValueGroup}
    (hγ : γ ≠ 0) (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => γ) (vfFiber D t))
    (hδ : ∀ p ∈ D, δ ≤ O.valuation (p.1 0)) {ρ : O.ValueGroup}
    (hρ : ρ ≠ 0) (hργ : ρ ≤ γ) (hρδ : ρ ≤ δ) :
    ∀ t, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber (regularizeHead O '' D) t) := by
  intro t
  refine (isInvariant_const_iff hρ).mpr ?_
  rintro a ⟨⟨a₀, t⟩, ha, he⟩ b hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hbD := (isInvariant_const_iff hγ).mp (hinv t) a₀ ha (openPolydisc_mono a₀ hργ hb)
  have hrv : rv O (b 0) = rv O (a₀ 0) :=
    IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt ((hb 0).trans_le (hρδ.trans (hδ _ ha)))
  exact ⟨(b, t), hbD, Prod.ext rfl (congrArg (fun s => Fin.append (fun _ : Fin 1 => s) t) hrv)⟩

theorem isProperInvariant_regularizeHead_image {D : Set (Pt (n + 1) r)}
    (hD : IsProperInvariant O D) {δ : O.ValueGroup} (hδ : δ ≠ 0)
    (hlower : ∀ p ∈ D, δ ≤ O.valuation (p.1 0)) : IsProperInvariant O (regularizeHead O '' D) := by
  obtain ⟨β, hβ, hbound⟩ := (isBoundedVF_iff _).mp hD.bounded
  obtain ⟨ε, hε, htag⟩ := (isDoublyBoundedRV_iff _).mp hD.doublyBounded
  obtain ⟨γ, hγ, hinv⟩ := hD.radius
  let d := min (min δ ε) β⁻¹
  have hd : d ≠ 0 := (lt_min (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε))
    (zero_lt_iff.mpr (inv_ne_zero hβ))).ne'
  refine ⟨?_, (isDoublyBoundedRV_iff _).mpr ⟨d, hd, ?_⟩,
    min γ δ, (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hδ)).ne',
    isInvariant_regularizeHead_image hγ hinv hlower
      (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hδ)).ne' (min_le_left _ _) (min_le_right _ _)⟩
  · rw [Set.image_image]
    change IsBoundedVF O (Prod.fst '' D)
    exact hD.bounded
  · rintro t ⟨_, ⟨p, hp, rfl⟩, rfl⟩ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.eq_zero i, regularizeHead_lead, unsignedValue_rv]
      have hleδ : d ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
      refine ⟨hleδ.trans (hlower p hp), (hbound _ ⟨p, hp, rfl⟩ 0).trans ?_⟩
      simpa only [inv_inv] using inv_anti₀ (zero_lt_iff.mpr hd) (min_le_right (min δ ε) β⁻¹)
    · rw [regularizeHead_old]
      have hleε : d ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
      obtain ⟨hlo, hhi⟩ := htag _ ⟨p, hp, rfl⟩ i
      exact ⟨hleε.trans hlo, hhi.trans (inv_anti₀ (zero_lt_iff.mpr hd) hleε)⟩

variable [LinearOrder K] [IsStrictOrderedRing K] [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

attribute [local instance] Preorder.topology

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- A predicate stays definable on naming an exact field tuple in the base. -/
theorem mixedPred_fixTail {I R : Type} {Q : (I ⊕ Fin n → K) → (R → RV0 O) → Prop}
    (hQ : MixedPred (O := O) (J := L) (P := P) S Q) (a : Fin n → K) :
    MixedPred (O := O) (J := L) (P := P)
      (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a))
      (fun v t => Q (Sum.elim v a) t) := by
  let W := VRVars (Fin n) Empty
  let values : SortedAssignment (CanonicalSort O) W := vrPoint a Empty.elim
  let relabel : (s : TCsort) → VRVars (I ⊕ Fin n) R s → VRVars I R s ⊕ W s
    | .vf => id
    | .rv => Sum.inl
  let names := centerAssignment O hO.out P S a
  have hmem (s : TCsort) : S.carrier s ∪ Set.range (values s) ⊆
      (SortedStructure.termGenerated M₀ names).carrier s := by
    rintro x (hx | ⟨j, rfl⟩)
    · exact ⟨.var (.inl ⟨x, hx⟩), by cases s <;> rfl⟩
    · cases s with
      | vf => exact ⟨.var (.inr j), rfl⟩
      | rv => exact j.elim
  exact ((SortedDefinableOver.pullback_relabel hQ relabel).fix_right values).mono hmem

theorem headFiber_mixedPred {D : Set (Pt (n + 1) r)}
    (hD : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ D)) (a : Fin n → K) :
    MixedPred (O := O) (J := L) (P := P)
      (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a))
      (fun v t => (v, t) ∈ headFiber D a) := by
  refine (mixedPred_fixTail (hD.comap (Fin.cases (Sum.inl (0 : Fin 1)) Sum.inr) id) a).congr
    fun v t => ?_
  have hv : Sum.elim v a ∘ Fin.cases (Sum.inl (0 : Fin 1)) Sum.inr = Fin.cons (v 0) a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [hv]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem isInvariant_headFiber {D : Set (Pt (n + 1) r)} {γ : O.ValueGroup}
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => γ) (vfFiber D t)) (a : Fin n → K) :
    ∀ t, IsInvariant O (fun _ : Fin 1 => γ) (vfFiber (headFiber D a) t) := by
  intro t
  refine isInvariant_iff.mpr fun x y h => (isInvariant_iff.mp (hinv t))
    (Fin.cons (x 0) a) (Fin.cons (y 0) a) fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using h 0
  · simpa only [Fin.cons_succ] using sameClass_refl γ (a j)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headFiber_proper {D : Set (Pt (n + 1) r)} (hD : IsProperInvariant O D) (a : Fin n → K) :
    IsProperInvariant O (headFiber D a) := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hD.bounded
  obtain ⟨δ, hδ, hdb⟩ := (isDoublyBoundedRV_iff _).mp hD.doublyBounded
  obtain ⟨γ, hγ, hi⟩ := hD.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩,
    γ, hγ, isInvariant_headFiber hi a⟩
  · rintro _ ⟨⟨x, t⟩, hp, rfl⟩ i
    simpa only [Fin.eq_zero i, Fin.cons_zero] using hb _ ⟨(Fin.cons (x 0) a, t), hp, rfl⟩ 0
  · rintro _ ⟨⟨x, t⟩, hp, rfl⟩
    exact hdb t ⟨(Fin.cons (x 0) a, t), hp, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headFiber_doublyBounded {D : Set (Pt (n + 1) r)} (hD : IsBoundedVF O (Prod.fst '' D))
    {δ : O.ValueGroup} (hδ : δ ≠ 0) (hlower : ∀ p ∈ D, δ ≤ O.valuation (p.1 0))
    (a : Fin n → K) : IsDoublyBoundedVF O (Prod.fst '' headFiber D a) := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hD
  let d := min δ β⁻¹
  have hd : d ≠ 0 := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr (inv_ne_zero hβ))).ne'
  refine (isDoublyBoundedVF_iff _).mpr ⟨d, hd, ?_⟩
  rintro _ ⟨⟨x, t⟩, hp, rfl⟩ i
  have hlo := hlower (Fin.cons (x 0) a, t) hp
  have hhi := hb _ ⟨(Fin.cons (x 0) a, t), hp, rfl⟩ 0
  simp only [Fin.eq_zero i]
  simp only [Fin.cons_zero] at hlo hhi
  refine ⟨(min_le_left _ _).trans hlo, hhi.trans ?_⟩
  simpa only [inv_inv] using inv_anti₀ (zero_lt_iff.mpr hd) (min_le_right δ β⁻¹)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem headFiber_regularizeHead_image {D : Set (Pt (n + 1) r)} (a : Fin n → K) :
    headFiber (regularizeHead O '' D) a = regularize O '' headFiber D a := by
  have he : headFiberMap (regularizeHead O (n := n) (r := r)) a = regularize O :=
    funext (regularizeHead_unary a)
  rw [headFiber_image_of_keep (f := regularizeHead O) (D := D) (fun _ _ => rfl) a, he]

theorem regularizeHead_graph :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn univ (regularizeHead O (n := n) (r := r))) := by
  let I := Fin (n + 1) ⊕ Fin (n + 1)
  let R := Fin r ⊕ Fin (1 + r)
  have hv := MixedPred.iInter fun i : Fin (n + 1) =>
    MixedPred.eq_vf (S := S) (I := I) (R := R) (Sum.inl i) (Sum.inr i)
  have hnew := mixedPred_rv_eq (S := S) (I := I) (R := R) (Sum.inl 0) (Sum.inr (Fin.castAdd r (0 : Fin 1)))
  have hold := MixedPred.iInter fun i : Fin r =>
    MixedPred.eq_rv (S := S) (I := I) (R := R) (Sum.inr (Fin.natAdd 1 i)) (Sum.inl i)
  refine ((hv.and hnew).and hold).congr fun v t => ?_
  constructor
  · rintro ⟨⟨hv, hnew⟩, hold⟩
    refine ⟨mem_univ _, Prod.ext (funext hv) (funext (Fin.addCases (fun i => ?_) (fun i => ?_)))⟩
    · simpa only [Fin.eq_zero i, regularizeHead_lead, Function.comp_apply] using hnew.symm
    · simpa only [regularizeHead_old, Function.comp_apply] using (hold i).symm
  · rintro ⟨_, h⟩
    have h' := congrArg Prod.snd h
    exact ⟨⟨congrFun (congrArg Prod.fst h), by
      simpa only [regularizeHead_lead, Function.comp_apply] using
        (congrFun h' (Fin.castAdd r (0 : Fin 1))).symm⟩,
      fun i => by simpa only [regularizeHead_old, Function.comp_apply] using
        (congrFun h' (Fin.natAdd 1 i)).symm⟩

private theorem regularizeHead_eventually_tags {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {a : Fin (n + 1) → K} (ha : a 0 ≠ 0) (t : Fin r → RV0 O) :
    ∀ᶠ b in 𝓝 a, (regularizeHead O (b, t)).2 = (regularizeHead O (a, t)).2 := by
  have : OrderTopology K := ⟨rfl⟩
  have hr := (continuous_apply (0 : Fin (n + 1))).continuousAt.tendsto.eventually
    (GeneralizedEuler.Section3.eventually_rv_eq O hO.out (abs_pos.mpr hc0)
      (by rwa [valuation_abs]) ha)
  exact hr.mono fun _ h => congrArg (fun s => Fin.append (fun _ : Fin 1 => s) t) h

theorem regularizeHead_continuousOn_fiber {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {D : Set (Pt (n + 1) r)} (hnonzero : ∀ p ∈ D, p.1 0 ≠ 0) (s : Fin r → RV0 O) :
    ContinuousOn (fun a => (regularizeHead O (a, s)).1) (vfFiber D s) ∧
      ∀ a ∈ vfFiber D s, ∀ᶠ b in 𝓝[vfFiber D s] a,
        (regularizeHead O (b, s)).2 = (regularizeHead O (a, s)).2 :=
  ⟨continuous_id.continuousOn, fun a ha => nhdsWithin_le_nhds
    (regularizeHead_eventually_tags hc0 hc (hnonzero (a, s) ha) s)⟩

end

/-! ## The centering step -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] {O : ValuationSubring K} {n r M : ℕ}

local notation "Pₙ" => fun n r => (Fin n → K) × (Fin r → RV0 O)

variable (O) in
/-- The locus test uses the leading term of the regularized head and the exact tail. -/
@[expose] def headCenterActive (c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K)
    (d : K) (a : Fin n → K) (s : Fin (1 + r) → RV0 O) : Prop :=
  ¬ O.valuation (c a s) < O.valuation d ∧ rv O (c a s) = s (Fin.castAdd r (0 : Fin 1))

variable (O) in
/-- The collapse test on the regularized family. -/
@[expose] def headCenterCollapsed (c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K)
    (d e : K) (p : Pₙ (n + 1) (1 + r)) : Prop :=
  headCenterActive O c d (p.1 ∘ Fin.succ) p.2 ∧
    O.valuation (p.1 0 - c (p.1 ∘ Fin.succ) p.2) < O.valuation (p.1 0) * O.valuation e

variable (O) in
/-- The recorded clause and the regularized head label recover the translation. -/
@[expose] def headCenterOffset (c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K)
    (d e : K) (a : Fin n → K) (t : Fin ((1 + r) + 1) → RV0 O) : K :=
  open Classical in
  let s := Fin.init t
  c a s * (if t (Fin.last (1 + r)) = rv O 2 then 1 - e
    else if headCenterActive O c d a s then 1 else 0)

variable (O) in
/-- A single relative head step. Its unary fibers are Section 4 centripetal lifts. -/
@[expose] def headCenterLift (c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K)
    (d e : K) (p : Pₙ (n + 1) (1 + r)) : Pₙ (n + 1) ((1 + r) + 1) :=
  open Classical in
  let a := p.1 ∘ Fin.succ
  let t := Fin.snoc p.2 (if headCenterCollapsed O c d e p then rv O 2 else rv O 1)
  (Fin.cons (p.1 0 - headCenterOffset O c d e a t) a, t)

theorem headCenterLift_keeps (c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K)
    (d e : K) (p : Pₙ (n + 1) (1 + r)) :
    (headCenterLift O c d e p).1 ∘ Fin.succ = p.1 ∘ Fin.succ ∧
      (headCenterLift O c d e p).2 ∘ Fin.castSucc = p.2 := by
  exact ⟨rfl, funext (fun i => by simp only [headCenterLift, Function.comp_apply, Fin.snoc_castSucc])⟩

theorem headCenterLift_head (c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K)
    (d e : K) (p : Pₙ (n + 1) (1 + r)) :
    (headCenterLift O c d e p).1 0 = p.1 0 -
      headCenterOffset O c d e (p.1 ∘ Fin.succ) (headCenterLift O c d e p).2 := rfl

variable [LinearOrder K] [IsStrictOrderedRing K] [hO : Fact (IsOrderConvex O)]

attribute [local instance] Preorder.topology

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem valuation_sub_lt_add {x y x' y' : K} {δ : O.ValueGroup}
    (hx : O.valuation (x' - x) < δ) (hy : O.valuation (y' - y) < δ) :
    O.valuation ((x' + y') - (x + y)) < δ := by
  rw [show x' + y' - (x + y) = (x' - x) + (y' - y) by ring]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt hx hy)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem headCenterActive_congr {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    {d : K} {a b : Fin n → K} {s : Fin (1 + r) → RV0 O}
    (h : O.valuation (c b s - c a s) < O.valuation d) :
    headCenterActive O c d a s ↔ headCenterActive O c d b s := by
  have h' : O.valuation (c a s - c b s) < O.valuation d := by
    rwa [← neg_sub, Valuation.map_neg]
  have transfer {x y : K} (hxy : O.valuation (y - x) < O.valuation d)
      (hx : ¬ O.valuation x < O.valuation d ∧ rv O x = s (Fin.castAdd r (0 : Fin 1))) :
      ¬ O.valuation y < O.valuation d ∧ rv O y = s (Fin.castAdd r (0 : Fin 1)) := by
    have he := IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt (hxy.trans_le (le_of_not_gt hx.1))
    have hv : O.valuation y = O.valuation x := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) he
    exact ⟨hv.symm ▸ hx.1, he.trans hx.2⟩
  exact ⟨transfer h, transfer h'⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem valuation_sub_lt_of_congr {x y : K} {γ : O.ValueGroup}
    (h : O.valuation (y - x) < γ) : O.valuation y < γ ↔ O.valuation x < γ := by
  have h' : O.valuation (x - y) < γ := by rwa [← neg_sub, Valuation.map_neg]
  exact ⟨fun hy => by
    rw [show x = y + (x - y) by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hy h'), fun hx => by
    rw [show y = x + (y - x) by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hx h)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Recover an input close to the old input when the output moves inside a smaller polydisc. -/
theorem isInvariant_headCenterLift_image [CharZero K]
    {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} {d e : K}
    {A B : Set (Pₙ (n + 1) (1 + r))} (hBA : B ⊆ A) {ρ α β : O.ValueGroup}
    (hρ : ρ ≠ 0) (hβ : β ≠ 0) (hαρ : α ≤ ρ) (hρd : ρ ≤ O.valuation d)
    (hβa : β ≤ α) (hβe : β ≤ ρ * O.valuation e) (he : O.valuation e ≤ 1)
    (hAi : ∀ s, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber A s))
    (hBi : ∀ s, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber B s))
    (hval : ∀ p ∈ A, ρ ≤ O.valuation (p.1 0))
    (hcov : ∀ p ∈ A, ∀ a : Fin n → K,
      (Fin.cons (p.1 0) a, p.2) ∈ A →
      (∀ i, O.valuation (a i - p.1 i.succ) < α) →
      O.valuation (c a p.2 - c (p.1 ∘ Fin.succ) p.2) < ρ) :
    ∀ t, IsInvariant O (fun _ : Fin (n + 1) => β)
      (vfFiber (headCenterLift O c d e '' B) t) := by
  classical
  intro t
  refine (isInvariant_const_iff hβ).mpr ?_
  rintro _ ⟨p, hp, ht⟩ w hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
  let q := headCenterLift O c d e p
  let a := p.1 ∘ Fin.succ
  let b := w ∘ Fin.succ
  let s := p.2
  let z := c a s
  let z' := c b s
  have ht : Fin.init q.2 = s := Fin.init_snoc _ _
  have hb (i : Fin n) : O.valuation (b i - a i) < β := hw i.succ
  have hw0 : O.valuation (w 0 - q.1 0) < β := hw 0
  have hβρ := hβa.trans hαρ
  have hbA : (Fin.cons (p.1 0) b, s) ∈ A := by
    apply (isInvariant_const_iff hρ).mp (hAi s) p.1 (hBA hp)
    intro i
    refine Fin.cases ?_ (fun j => (hb j).trans_le hβρ) i
    simpa only [Fin.cons_zero, sub_self, map_zero] using zero_lt_iff.mpr hρ
  have hz : O.valuation (z' - z) < ρ := hcov p (hBA hp) b hbA (fun j => (hb j).trans_le hβa)
  have hl := headCenterActive_congr (c := c) (d := d) (hz.trans_le hρd)
  let v := q.2 (Fin.last (1 + r)) = rv O 2
  let u : K := if v then 1 - e else if headCenterActive O c d a s then 1 else 0
  have hoff (a' : Fin n → K) (ha' : headCenterActive O c d a' s ↔ headCenterActive O c d a s) :
      headCenterOffset O c d e a' q.2 = c a' s * u := by
    simp only [headCenterOffset, ht, ha', u, v]
  have hq : q.1 0 = p.1 0 - z * u := by
    rw [headCenterLift_head, hoff a Iff.rfl]
  let x := w 0 + z' * u
  have hx : x - p.1 0 = (w 0 - q.1 0) + (z' - z) * u := by
    dsimp only [x]
    rw [hq]
    ring
  have hu : O.valuation u ≤ 1 := by
    dsimp only [u]
    split_ifs
    · exact (Valuation.map_sub _ _ _).trans (by simp only [map_one, max_eq_left he, le_refl])
    · simp
    · simp
  have hxu : O.valuation (x - p.1 0) < ρ := by
    have hm : O.valuation ((z' - z) * u) ≤ O.valuation (z' - z) := by
      rw [map_mul]
      exact mul_le_of_le_one_right zero_le hu
    rw [hx]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (hw0.trans_le hβρ) (hm.trans_lt hz))
  let p' : Pₙ (n + 1) (1 + r) := (Fin.cons x b, s)
  have hp' : p' ∈ B := by
    apply (isInvariant_const_iff hρ).mp (hBi s) p.1 hp
    exact fun i => Fin.cases hxu (fun j => (hb j).trans_le hβρ) i
  have hvr : O.valuation x = O.valuation (p.1 0) := by
    have hr := IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt (hxu.trans_le (hval p (hBA hp)))
    simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hr
  have hcl : headCenterCollapsed O c d e p' ↔ headCenterCollapsed O c d e p := by
    change (headCenterActive O c d b s ∧ O.valuation (x - z') < O.valuation x * O.valuation e) ↔
      (headCenterActive O c d a s ∧ O.valuation (p.1 0 - z) < O.valuation (p.1 0) * O.valuation e)
    rw [hvr, propext hl.symm]
    refine and_congr_right fun ha => ?_
    have hc : O.valuation ((x - z') - (p.1 0 - z)) < O.valuation (p.1 0) * O.valuation e := by
      have hbound := hβe.trans (mul_le_mul_of_nonneg_right (hval p (hBA hp)) zero_le)
      by_cases h : v
      · have hdiff : (x - z') - (p.1 0 - z) = (w 0 - q.1 0) + (z - z') * e := by
          have hh : u = 1 - e := ite_eq_left h
          dsimp only [x]
          rw [hq, hh]
          ring
        have hz' : O.valuation (z - z') < ρ := by rwa [← neg_sub, Valuation.map_neg]
        rw [hdiff]
        have he0 : 0 < O.valuation e := by
          by_contra hn
          have hez := le_antisymm (le_of_not_gt hn) zero_le
          rw [hez, mul_zero] at hβe
          exact hβ (le_antisymm hβe zero_le)
        exact (Valuation.map_add _ _ _).trans_lt (max_lt (hw0.trans_le hbound)
          (by rw [map_mul]; exact mul_lt_mul_of_pos_right (hz'.trans_le (hval p (hBA hp))) he0))
      · have hdiff : (x - z') - (p.1 0 - z) = w 0 - q.1 0 := by
          have hh : u = 1 := by simp [u, h, ha]
          dsimp only [x]
          rw [hq, hh]
          ring
        exact hdiff ▸ hw0.trans_le hbound
    exact valuation_sub_lt_of_congr hc
  have htag : (headCenterLift O c d e p').2 = q.2 := by
    simp only [headCenterLift, p', q, hcl, s]
  have hfield : (headCenterLift O c d e p').1 = w := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    rw [headCenterLift_head, htag]
    change x - headCenterOffset O c d e b q.2 = w 0
    rw [hoff b hl.symm]
    exact add_sub_cancel_right _ _
  exact ⟨p', hp', Prod.ext hfield htag⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unaryCenterLabelsConst
    (D : Set (Pₙ 1 (1 + r))) (d : K) (c : Fin M → (Fin (1 + r) → RV0 O) → K) :
    CentersRVConst d (fun j (p : Pₙ 1 (1 + r)) => c j p.2) D := by
  intro x _ y _ h i j
  have e := congrArg Prod.snd h
  change y.2 = x.2 at e
  dsimp only
  simp only [e, and_self]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- On a fixed tail, the relative step is the unary Section 4 step. -/
private theorem headCenterLift_eq_centerStep [CharZero K] {D : Set (Pₙ (n + 1) (1 + r))}
    {c : Fin (M + 1) → (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    {d ρ α e : K} (he : e ≠ 0) (a : Fin n → K)
    {p : Pₙ 1 (1 + r)} (hp : p ∈ headFiber D a) (hhead : p.1 0 ≠ 0)
    (hreg : p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0)) :
    let q := headCenterLift O (c 0) d e (Fin.cons (p.1 0) a, p.2)
    ((fun _ : Fin 1 => q.1 0), q.2) =
      (IntegrationTCVF.Section4.centerStep 0 (Fin.castAdd r (0 : Fin 1)) (headFiber D a)
        (fun y => c 0 a y.2) d ρ α e).lift p := by
  classical
  dsimp only
  let T := IntegrationTCVF.Section4.centerStep 0 (Fin.castAdd r (0 : Fin 1)) (headFiber D a)
    (fun y => c 0 a y.2) d ρ α e
  let z : Pₙ (n + 1) (1 + r) := (Fin.cons (p.1 0) a, p.2)
  have hloc : T.InLocus p ↔ headCenterActive O (c 0) d a p.2 := by
    exact (IntegrationTCVF.Section4.centerStep_inLocus_iff
      (unaryCenterLabelsConst _ d (fun j => c j a)) hp).trans
      (by rw [headCenterActive, hreg])
  have hγ : O.valuation (p.1 0) * O.valuation e ≠ 0 :=
    mul_ne_zero ((map_ne_zero O.valuation).mpr hhead) ((map_ne_zero O.valuation).mpr he)
  have hc : headCenterCollapsed O (c 0) d e z ↔ T.Collapsed p := by
    change _ ↔ T.InLocus p ∧ SameClass O (O.valuation (p.1 0) * O.valuation e) (p.1 0) (c 0 a p.2)
    rw [sameClass_iff hγ, hloc]
    rfl
  change ((fun _ : Fin 1 => (headCenterLift O (c 0) d e z).1 0),
    (headCenterLift O (c 0) d e z).2) = T.lift p
  have htags : (headCenterLift O (c 0) d e z).2 = (T.lift p).2 := by
    change @Fin.snoc (1 + r) (fun _ => RV0 O) p.2
      (if headCenterCollapsed O (c 0) d e z then rv O 2 else rv O 1) = _
    simp only [Centripetal.lift, hc]
  refine Prod.ext (funext fun i => ?_) htags
  rw [Fin.eq_zero i]
  have hcoord : T.coord = 0 := rfl
  have hfocus : T.focus p = c 0 a p.2 := rfl
  have heq : T.liftPoint = e := rfl
  rw [headCenterLift_head, htags]
  change p.1 0 - headCenterOffset O (c 0) d e a (T.lift p).2 = (T.lift p).1 0
  have hne : (1 : RV0 O) ≠ rv O 2 := by
    rw [← (rv O).map_one]
    exact (IntegrationTCVF.Section4.rv_two_ne_rv_one O).symm
  by_cases hcol : T.Collapsed p
  · simp [headCenterOffset, hcol, Centripetal.lift, hcoord, hfocus, heq]
  · by_cases hl : T.InLocus p <;>
      simp [headCenterOffset, hcol, Centripetal.lift, hcoord, hfocus, hne, ← hloc, hl]

variable {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

/-- Definability of a focus as a function of the tail and old tags. -/
abbrev HeadFocusGraph {s : ℕ} (c : (Fin n → K) → (Fin s → RV0 O) → K) : Prop :=
  MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Fin s)
    (fun v t => v (.inr ()) = c (v ∘ Sum.inl) t)

private theorem headRVTwo_mem (hF : InterpretsOrderedFieldTerms (A := K) F) :
    rv O (2 : K) ∈ S.carrier .rv := by
  rw [← canonicalStructure_rvMap (L := L) O hO.out P]
  apply S.rvMap_mem
  let B := vfReductOfSortedSubstructure O hO.out P S
  let V := subfieldOfFieldSubstructure F hF B
  have h : (2 : K) ∈ V := natCast_mem V 2
  exact (mem_subfieldOfFieldSubstructure F hF B 2).mp h

private theorem mixedPred_headFocus_active_value (hF : InterpretsOrderedFieldTerms (A := K) F)
    {I R : Type} {d : K} (hd : d ∈ S.carrier .vf) (i : I) (j : R) :
    MixedPred S (fun (v : I → K) (s : R → RV0 O) =>
      ¬ O.valuation (v i) < O.valuation d ∧ rv O (v i) = s j) := by
  let Q : Set K := {d}
  have hv := mixedPredS_val_le hF (R := R) (singleton_subset_iff.mpr hd)
    (.var (.inl (⟨d, rfl⟩ : Q))) (.var (.inr (0 : Fin 1))) ![i]
  exact (hv.and (mixedPred_rv_eq i j)).congr fun _ _ => by simp [not_lt, eq_comm]

private theorem mixedPred_headCenterActive (hF : InterpretsOrderedFieldTerms (A := K) F)
    {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} (hc : HeadFocusGraph (S := S) c)
    {d : K} (hd : d ∈ S.carrier .vf) :
    MixedPred S (fun a t => headCenterActive O c d a t) := by
  refine (hc.and (mixedPred_headFocus_active_value hF hd (.inr ())
    (Fin.castAdd r (0 : Fin 1)))).exists_vf.congr fun a s => ?_
  change (∃ w : Unit → K, w () = c a s ∧ _) ↔ _
  exact ⟨fun ⟨_, h, ha⟩ => by simpa only [Sum.elim_inr, h, headCenterActive] using ha,
    fun h => ⟨fun _ => c a s, rfl, h⟩⟩

private theorem mixedPred_headCenterCollapsed (hF : InterpretsOrderedFieldTerms (A := K) F)
    {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} (hc : HeadFocusGraph (S := S) c)
    {d e : K} (hd : d ∈ S.carrier .vf) (he : e ∈ S.carrier .vf) :
    MixedPred S (fun v t => headCenterCollapsed O c d e (v, t)) := by
  let I := Fin (n + 1) ⊕ Unit
  let x : I := .inl 0
  let z : I := .inr ()
  let Q : Set K := {e}
  let p : Q := ⟨e, rfl⟩
  let u (i : Fin 2) : (convexLanguage L).Term (Q ⊕ Fin 2) := .var (.inr i)
  let v : Fin 2 → I := ![x, z]
  have hlt : MixedPred S (I := I) (R := Fin (1 + r)) (fun w _ =>
      O.valuation (w x - w z) < O.valuation (w x) * O.valuation e) :=
    (mixedPredS_val_le hF (singleton_subset_iff.mpr he)
      (cMul F.toFieldTerms (u 0) (.var (.inl p))) (cSub F.toFieldTerms (u 0) (u 1)) v).not.congr
      fun _ _ => by simp [u, v, p, realize_cMul hF.toInterpretsFieldTerms,
        realize_cSub hF.toInterpretsFieldTerms]
  refine ((hc.comap (Sum.map Fin.succ id) id).and
    ((mixedPred_headFocus_active_value hF hd z (Fin.castAdd r (0 : Fin 1))).and hlt)).exists_vf.congr
    fun a t => ?_
  change (∃ w : Unit → K, w () = c (a ∘ Fin.succ) t ∧ _) ↔ _
  refine ⟨fun ⟨_, h, ht⟩ => ?_, fun h => ⟨fun _ => c (a ∘ Fin.succ) t, rfl, h⟩⟩
  simpa only [z, x, Sum.elim_inr, h, Sum.elim_inl, headCenterCollapsed, headCenterActive] using ht

/-- The surviving centers use the same offset as the moved coordinate. -/
@[expose] def headCenterTransport (c : Fin (M + 1) → (Fin n → K) → (Fin (1 + r) → RV0 O) → K)
    (d e : K) (j : Fin M) (a : Fin n → K) (t : Fin ((1 + r) + 1) → RV0 O) : K :=
  c j.succ a (Fin.init t) - headCenterOffset O (c 0) d e a t

theorem headCenterTransport_graph (hF : InterpretsOrderedFieldTerms (A := K) F)
    {c : Fin (M + 1) → (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    (hc : ∀ j, HeadFocusGraph (S := S) (c j)) {d e : K}
    (hd : d ∈ S.carrier .vf) (he : e ∈ S.carrier .vf) (j : Fin M) :
    HeadFocusGraph (S := S) (headCenterTransport c d e j) := by
  classical
  let V := (Fin n ⊕ Unit) ⊕ Fin 2
  let z : V := .inl (.inr ())
  let a : V := .inr 0
  let b : V := .inr 1
  let old (i : Fin 2) : Fin n ⊕ Unit → V := Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => .inr i)
  have ha := (hc j.succ).comap (old 0) Fin.castSucc
  have hb := (hc 0).comap (old 1) Fin.castSucc
  have hl := (mixedPred_headCenterActive hF (hc 0) hd).comap (Sum.inl ∘ Sum.inl : Fin n → V)
    Fin.castSucc
  have ht := mixedPred_rv_eq_param (S := S) (I := V) (Fin.last (1 + r)) (rv O 2) (headRVTwo_mem hF)
  let Q : Set K := {e}
  let p : Q := ⟨e, rfl⟩
  let var (i : Fin 3) : (convexLanguage L).Term (Q ⊕ Fin 3) := .var (.inr i)
  let vs : Fin 3 → V := ![z, a, b]
  have hsub : MixedPred S (I := V) (R := Fin ((1 + r) + 1))
      (fun v _ => v z = v a - v b) :=
    (mixedPredS_eq_term hF (singleton_subset_iff.mpr he)
      (var 0) (cSub F.toFieldTerms (var 1) (var 2)) vs).congr fun _ _ => by
      simp [realize_cSub hF.toInterpretsFieldTerms, var, vs]
  have hmul : MixedPred S (I := V) (R := Fin ((1 + r) + 1))
      (fun v _ => v z - (v a - v b) = v b * e) :=
    (mixedPredS_eq_term hF (singleton_subset_iff.mpr he)
      (cSub F.toFieldTerms (var 0) (cSub F.toFieldTerms (var 1) (var 2)))
      (cMul F.toFieldTerms (var 2) (.var (.inl p))) vs).congr fun _ _ => by
      simp [realize_cSub hF.toInterpretsFieldTerms, realize_cMul hF.toInterpretsFieldTerms, var, vs, p]
  have hbranches := (ht.and hmul).or
    (ht.not.and ((hl.and hsub).or (hl.not.and (MixedPred.eq_vf z a))))
  refine (ha.and (hb.and hbranches)).exists_vf.congr fun v t => ?_
  change (∃ w : Fin 2 → K,
    w 0 = c j.succ (v ∘ Sum.inl) (Fin.init t) ∧ w 1 = c 0 (v ∘ Sum.inl) (Fin.init t) ∧ _) ↔ _
  simp [Fin.exists_fin_succ_pi, headCenterTransport, headCenterOffset, z, a, b]
  by_cases ht : t (Fin.last (1 + r)) = rv O 2
  · simp only [ht, ite_true, true_and, not_true_eq_false, false_and, or_false]
    constructor <;> intro h <;> linear_combination h
  · have hv (w : Fin 2 → K) : Sum.elim v w ∘ Sum.inl ∘ Sum.inl = v ∘ Sum.inl := rfl
    have he : t ∘ Fin.castSucc = Fin.init t := rfl
    by_cases hl : headCenterActive O (c 0) d (v ∘ Sum.inl) (Fin.init t) <;>
      simp [ht, hl, hv, he]

/-- The relative lift has a definable graph over the original base. -/
theorem headCenterLift_graph (hF : InterpretsOrderedFieldTerms (A := K) F)
    {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} (hc : HeadFocusGraph (S := S) c)
    {d e : K} (hd : d ∈ S.carrier .vf) (he : e ∈ S.carrier .vf)
    {D : Set (Pₙ (n + 1) (1 + r))} (hD : MixedPred S (fun a t => (a, t) ∈ D)) :
    MixedPred S (GraphOn D (headCenterLift O c d e)) := by
  classical
  let C : Fin (1 + 1) → (Fin n → K) → (Fin (1 + r) → RV0 O) → K := Fin.cons c 0
  have hC (j : Fin (1 + 1)) : HeadFocusGraph (S := S) (C j) :=
    Fin.cases hc (fun _ => MixedPred.eq_zero hF (Sum.inr () : Fin n ⊕ Unit)) j
  let V := Fin (n + 1) ⊕ Fin (n + 1)
  let R := Fin (1 + r) ⊕ Fin ((1 + r) + 1)
  have htail : MixedPred S (I := V) (R := R)
      (fun a _ => ∀ i : Fin n, a (.inl i.succ) = a (.inr i.succ)) :=
    MixedPred.iInter fun _ => MixedPred.eq_vf _ _
  have hold : MixedPred S (I := V) (R := R)
      (fun _ t => ∀ i : Fin (1 + r), t (.inl i) = t (.inr i.castSucc)) :=
    MixedPred.iInter fun _ => MixedPred.eq_rv _ _
  have hcol := (mixedPred_headCenterCollapsed hF hc hd he).comap (Sum.inl : Fin (n + 1) → V)
    (Sum.inl : Fin (1 + r) → R)
  let last : R := .inr (Fin.last (1 + r))
  have htwo := mixedPred_rv_eq_param (S := S) (I := V) last (rv O 2) (headRVTwo_mem hF)
  have hone := mixedPred_rv_eq_param (S := S) (I := V) last 1 one_mem_base
  have htag := (hcol.and htwo).or (hcol.not.and hone)
  have htr := (headCenterTransport_graph hF hC hd he 0).comap
    (Sum.map (Sum.inl ∘ Fin.succ) id : Fin n ⊕ Unit → V ⊕ Unit) (Sum.inr : Fin ((1 + r) + 1) → R)
  let W := V ⊕ Unit
  have hsub : MixedPred S (I := W) (R := R)
      (fun v _ => v (.inl (.inr 0)) - v (.inl (.inl 0)) = v (.inr ())) :=
    (mixedPredS_eq_term hF (empty_subset (S.carrier .vf))
      (cSub F.toFieldTerms (.var (.inr (0 : Fin 3))) (.var (.inr 1))) (.var (.inr 2))
      ![.inl (.inr 0), .inl (.inl 0), .inr ()]).congr
      fun _ _ => by simp [realize_cSub hF.toInterpretsFieldTerms]
  have hval := (htr.and hsub).exists_vf
  refine ((hD.comap Sum.inl Sum.inl).and (htail.and (hold.and (htag.and hval)))).congr
    fun v t => and_congr_right fun _ => ?_
  let x : Pₙ (n + 1) (1 + r) := (v ∘ Sum.inl, t ∘ Sum.inl)
  let y : Pₙ (n + 1) ((1 + r) + 1) := (v ∘ Sum.inr, t ∘ Sum.inr)
  let f := headCenterLift O c d e
  have hvalue : (∃ w : Unit → K, w () = headCenterTransport C d e 0
      (x.1 ∘ Fin.succ) y.2 ∧ y.1 0 - x.1 0 = w ()) ↔
      y.1 0 = x.1 0 - headCenterOffset O c d e (x.1 ∘ Fin.succ) y.2 := by
    simp only [headCenterTransport, C, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_sub]
    constructor
    · rintro ⟨w, hw, h⟩
      rw [hw] at h
      linear_combination h
    · intro h
      refine ⟨fun _ => -headCenterOffset O c d e (x.1 ∘ Fin.succ) y.2, rfl, ?_⟩
      linear_combination h
  change ((∀ i : Fin n, x.1 i.succ = y.1 i.succ) ∧
    (∀ i : Fin (1 + r), x.2 i = y.2 i.castSucc) ∧
    ((headCenterCollapsed O c d e x ∧ y.2 (Fin.last (1 + r)) = rv O 2) ∨
      (¬ headCenterCollapsed O c d e x ∧ y.2 (Fin.last (1 + r)) = 1)) ∧
    (∃ w : Unit → K, w () = headCenterTransport C d e 0 (x.1 ∘ Fin.succ) y.2 ∧
      y.1 0 - x.1 0 = w ())) ↔ f x = y
  rw [hvalue]
  constructor
  · rintro ⟨ht, hs, hl, hv⟩
    have htags : (f x).2 = y.2 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rcases hl with ⟨hc, he⟩ | ⟨hc, he⟩ <;> simp [f, headCenterLift, hc, he]
      · simpa only [f, headCenterLift, Fin.snoc_castSucc] using hs j
    refine Prod.ext (funext fun i => ?_) htags
    refine Fin.cases ?_ (fun j => ht j) i
    rw [headCenterLift_head, htags, hv]
  · intro hy
    rw [← hy]
    refine ⟨fun _ => rfl, fun j => ?_, ?_, (headCenterLift_head c d e x)⟩
    · simp only [f, headCenterLift, Fin.snoc_castSucc]
    · by_cases h : headCenterCollapsed O c d e x <;> simp [f, headCenterLift, h]

/-- A relative lift restricts to each exact-tail fiber and transports its center labels. -/
theorem headCenterLift_on_headFiber (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A B : Set (Pₙ (n + 1) (1 + r))} (hBA : B ⊆ A)
    (hA : MixedPred S (fun v t => (v, t) ∈ A)) (hB : MixedPred S (fun v t => (v, t) ∈ B))
    (hAp : IsProperInvariant O A) {d ρ α e : K}
    (hd : d ∈ S.carrier .vf) (hρ : ρ ∈ S.carrier .vf) (hα : α ∈ S.carrier .vf)
    (he : e ∈ S.carrier .vf) (hd0 : d ≠ 0) (hρ0 : ρ ≠ 0) (hα0 : α ≠ 0) (he0 : e ≠ 0)
    (hαρ : O.valuation α ≤ O.valuation ρ) (he1 : O.valuation e ≤ 1)
    (hAi : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber A t))
    (hBi : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber B t))
    (hlo : ∀ p ∈ A, O.valuation ρ ≤ O.valuation (p.1 0))
    (hap : ∀ p ∈ A, O.valuation (p.1 0) * O.valuation e < O.valuation d ∧
      O.valuation (p.1 0) * O.valuation e ≤ O.valuation ρ)
    (hreg : ∀ p ∈ A, p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0))
    {c : Fin (M + 1) → (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    (hc : ∀ j, HeadFocusGraph (S := S) (c j)) (a : Fin n → K)
    (hHull : rvHull O (headFiber A a) = headFiber A a)
    (hPull : IsCenterPullback (0 : Fin 1) d (fun j p => c j a p.2) (headFiber B a)) :
    let f := headCenterLift O (c 0) d e
    IsContSpecialCovariant ((canonicalStructure (L := L) O hO.out P).termGenerated
      (centerAssignment O hO.out P S a)) .proper (headFiber B a)
      (headFiberMap f a) ∧
    rvHull O (headFiber (f '' A) a) = headFiber (f '' A) a ∧
    IsCenterPullback (0 : Fin 1) d (fun j p => headCenterTransport c d e j a p.2)
      (headFiber (f '' B) a) := by
  classical
  let D := headFiber A a
  let G := headFiber B a
  let S' := (canonicalStructure (L := L) O hO.out P).termGenerated (centerAssignment O hO.out P S a)
  let c' (j : Fin (M + 1)) (p : Pₙ 1 (1 + r)) := c j a p.2
  let ℓ : Fin 1 → Fin (1 + r) := Fin.castAdd r
  let T := IntegrationTCVF.Section4.centerStep 0 (ℓ 0) D (c' 0) d ρ α e
  have hρv := (map_ne_zero O.valuation).mpr hρ0
  have hlo' (p : Pₙ 1 (1 + r)) (hp : p ∈ D) (i : Fin 1) :
      O.valuation ρ ≤ O.valuation (p.1 i) := Fin.eq_zero i ▸ hlo (Fin.cons (p.1 0) a, p.2) hp
  have hnz (p : Pₙ 1 (1 + r)) (hp : p ∈ D) : p.1 0 ≠ 0 :=
    (map_ne_zero O.valuation).mp ((zero_lt_iff.mpr hρv).trans_le (hlo' p hp 0)).ne'
  have hreg' (p : Pₙ 1 (1 + r)) (hp : p ∈ D) : p.2 (ℓ 0) = rv O (p.1 0) :=
    hreg (Fin.cons (p.1 0) a, p.2) hp
  have hcrv := unaryCenterLabelsConst D d (fun j => c j a)
  have hfrozen (j : Fin (M + 1)) : IntegrationTCVF.Section4.CenterFrozen 0 (c' j) :=
    fun p q _ ht => congrArg (c j a) ht
  have hT : T.Valid .proper D :=
    IntegrationTCVF.Section4.centerStep_valid (headFiber_proper hAp a)
      (headFiber_doublyBounded hAp.bounded hρv hlo a) (isInvariant_headFiber hAi a) hlo' hreg'
      (hfrozen 0) hcrv hρ0 hα0 he0 hαρ he1 (fun _ _ _ _ _ => sameClass_refl _ _)
      (fun p hp => (hap (Fin.cons (p.1 0) a, p.2) hp).2)
  have hmem {z : K} (hz : z ∈ S.carrier .vf) : z ∈ S'.carrier .vf :=
    ⟨SortedTerm.var (.inl ⟨z, hz⟩), rfl⟩
  have hc' (j : Fin (M + 1)) : IntegrationTCVF.Section4.CenterGraph (S := S') (c' j) := by
    let i : Fin n ⊕ Unit → (Fin 1 ⊕ Unit) ⊕ Fin n := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    exact (mixedPred_fixTail ((hc j).comap i id) a).congr fun _ _ => Iff.rfl
  have hdef : CentripetalDefinable S' T := by
    have hl := IntegrationTCVF.Section4.mixedPred_centerStep_locus (k := (0 : Fin 1))
      (lead := ℓ 0) (ρ := ρ) (α := α) (e := e) hF (hmem hd) (headFiber_mixedPred hA a) (hc' 0)
    refine ⟨hl, hc' 0, IntegrationTCVF.Section4.mixedPred_centerStep_radius hl (hmem hα),
      IntegrationTCVF.Section4.mixedPred_centerStep_radius hl (hmem hρ), ?_, hmem he⟩
    change rv O e ∈ S'.carrier .rv
    rw [← canonicalStructure_rvMap (L := L) O hO.out P]
    exact S'.rvMap_mem (hmem he)
  have hsub : G ⊆ D := fun _ hp => hBA hp
  have hres := hT.restrictLocus_of_isInvariant hρv (fun _ _ => ⟨hαρ, le_rfl⟩) hlo' hsub
    (isInvariant_headFiber hBi a)
  let f := headCenterLift O (c 0) d e
  let f' := headFiberMap f a
  have hf : EqOn f' T.lift D := fun p hp =>
    headCenterLift_eq_centerStep (ρ := ρ) (α := α) he0 a hp (hnz p hp) (hreg' p hp)
  have hfocus : (T.restrictLocus G).FocusContinuousOn G := by
    intro t
    change ContinuousOn (fun _ : Fin 1 → K => c 0 a t) _
    exact continuousOn_const
  refine ⟨.congr (.centripetal G (T.restrictLocus G) hres
    (hdef.restrictLocus (headFiber_mixedPred hB a)) hfocus hres.domain)
      ((Centripetal.restrictLocus_lift_eqOn.trans (hf.mono hsub).symm)), ?_, ?_⟩
  · rw [headFiber_image_of_keep (fun p _ => (headCenterLift_keeps (c 0) d e p).1), hf.image_eq]
    exact Centripetal.isRVPullback_lift hT hHull.le (fun p hp => hnz p hp)
  · rw [headFiber_image_of_keep (fun p _ => (headCenterLift_keeps (c 0) d e p).1), (hf.mono hsub).image_eq]
    have hrec (p) (hp : p ∈ D) : (fun i => p.2 (ℓ i)) = rv O ∘ p.1 :=
      funext fun i => Fin.eq_zero i ▸ hreg' p hp
    have hsmall (p : Pₙ 1 (1 + r)) (hp : p ∈ D) : T.collapseRadius p < O.valuation d :=
      (hap (Fin.cons (p.1 0) a, p.2) hp).1
    have hoff (p : Pₙ 1 (1 + r)) (hp : p ∈ D) (hn : ¬ T.InLocus p) :
        O.valuation (c' 0 p) < O.valuation d ∨ rv O (c' 0 p) ≠ rv O (p.1 0) := by
      have heq : T.InLocus p ↔ ¬ O.valuation (c' 0 p) < O.valuation d ∧
          rv O (c' 0 p) = rv O (p.1 0) := IntegrationTCVF.Section4.centerStep_inLocus_iff hcrv hp
      simpa only [not_and_or, not_not] using mt heq.mpr hn
    have hcoord : T.coord = (0 : Fin 1) := rfl
    have h := IntegrationTCVF.Section4.isCenterPullback_lift_image hcoord rfl hrec hfrozen hT hHull.le
      (fun p hp => hnz p hp) hcrv hoff hd0 hsmall hsub hPull
    -- The transported center agrees on the image because the recorded head label
    -- determines the locus test on this fixed tail.
    intro p hp q hrv hlabels
    obtain ⟨x, hx, rfl⟩ := hp
    have htag : q.2 = (T.lift x).2 :=
      show (polydiscRVMap O q).2 = (polydiscRVMap O (T.lift x)).2 from congrArg Prod.snd hrv
    have hloc : T.InLocus x ↔ headCenterActive O (c 0) d a x.2 :=
      (IntegrationTCVF.Section4.centerStep_inLocus_iff hcrv (hsub hx)).trans
        (by rw [headCenterActive, hreg' x (hsub hx)])
    have hsame (j : Fin M) (z : Pₙ 1 ((1 + r) + 1)) (hz : z.2 = (T.lift x).2) :
        headCenterTransport c d e j a z.2 = IntegrationTCVF.Section4.transportedCenter T ℓ c' j z := by
      have hpol := IntegrationTCVF.Section4.recordedPolydisc_lift (T := T) hrec (hsub hx)
      have hrvOne : rv O (1 : K) = 1 := (rv O).map_one
      have hrvTwo : rv O (2 : K) ≠ 1 := by
        rw [← hrvOne]
        exact IntegrationTCVF.Section4.rv_two_ne_rv_one O
      change c j.succ a (Fin.init z.2) - headCenterOffset O (c 0) d e a z.2 =
        c j.succ a (Fin.init z.2) - c 0 a (Fin.init z.2) *
          IntegrationTCVF.Section4.centerTranslation T ℓ z.2
      rw [hz]
      have hl_eq : polydiscRVMap O x ∈ T.locus ↔ headCenterActive O (c 0) d a x.2 := hloc
      simp only [headCenterOffset, IntegrationTCVF.Section4.centerTranslation, hpol, hl_eq]
      have hinit : Fin.init (T.lift x).2 = x.2 := Fin.init_snoc _ _
      have hTval : T.liftPoint = e := rfl
      rw [hinit, hTval]
      by_cases hcol : T.Collapsed x
      · simp only [Centripetal.lift, Fin.snoc_last, hcol, ite_true, hrvTwo, ite_false]
      · simp only [Centripetal.lift, Fin.snoc_last, hcol, ite_false, hrvOne, Ne.symm hrvTwo, ite_true]
    refine h (T.lift x) ⟨x, hx, rfl⟩ q hrv (fun j => ?_)
    change truncRV O d (q.1 0 - IntegrationTCVF.Section4.transportedCenter T ℓ c' j q) =
      truncRV O d ((T.lift x).1 0 - IntegrationTCVF.Section4.transportedCenter T ℓ c' j (T.lift x))
    rw [← hsame j q htag, ← hsame j (T.lift x) rfl]
    exact hlabels j

end

/-! ## Continuity of centering -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 IntegrationTCVF.Section2
  IntegrationTCVF.Section4 Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {n r : ℕ}

attribute [local instance] Preorder.topology

local notation "Pt" => fun n r => (Fin n → K) × (Fin r → RV0 O)
local notation "tailProj" => fun (a : Fin (n + 1) → K) => a ∘ Fin.succ

private theorem eventually_headCenterActive {u : K} (hu0 : u ≠ 0) (hu : O.valuation u < 1)
    {d : K} (hd : d ≠ 0) {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    {D : Set (Fin n → K)} {a : Fin n → K} {s : Fin (1 + r) → RV0 O}
    (hc : ContinuousWithinAt (fun b => c b s) D a) :
    ∀ᶠ b in 𝓝[D] a, headCenterActive O c d b s ↔ headCenterActive O c d a s := by
  have : OrderTopology K := ⟨rfl⟩
  have hval := hc.tendsto.eventually (IntegrationTCVF.Section4.eventually_mem_disc_iff hu0 hu
    ((map_ne_zero O.valuation).mpr hd) (c a s))
  by_cases ha : O.valuation (c a s) < O.valuation d
  · filter_upwards [hval] with b hb
    change (O.valuation (c b s) < O.valuation d ↔ O.valuation (c a s) < O.valuation d) at hb
    simp [headCenterActive, ha, hb.mpr ha]
  · have hca : c a s ≠ 0 := fun h => ha (by
      rw [h, map_zero]
      exact zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hd))
    have hrv := hc.tendsto.eventually (GeneralizedEuler.Section3.eventually_rv_eq O hO.out
      (abs_pos.mpr hu0) (by rwa [valuation_abs]) hca)
    filter_upwards [hval, hrv] with b hv hr
    change (O.valuation (c b s) < O.valuation d ↔ O.valuation (c a s) < O.valuation d) at hv
    change rv O (c b s) = rv O (c a s) at hr
    simp only [headCenterActive, hv, hr]

private theorem continuousOn_headCenterOffset {u : K} (hu0 : u ≠ 0) (hu : O.valuation u < 1)
    {d e : K} (hd : d ≠ 0) {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    {D : Set (Fin n → K)} {t : Fin ((1 + r) + 1) → RV0 O}
    (hc : ContinuousOn (fun b => c b (Fin.init t)) D) :
    ContinuousOn (fun b => headCenterOffset O c d e b t) D := by
  have : OrderTopology K := ⟨rfl⟩
  classical
  intro a ha
  have hact := eventually_headCenterActive hu0 hu hd (hc a ha)
  let q : K := if t (Fin.last (1 + r)) = rv O 2 then 1 - e
    else if headCenterActive O c d a (Fin.init t) then 1 else 0
  refine ((hc a ha).mul (continuousWithinAt_const (b := q))).congr_of_eventuallyEq_of_mem ?_ ha
  filter_upwards [hact] with b hb
  simp only [headCenterOffset, q, hb, Pi.mul_apply]

theorem headCenterLift_continuousOn_fiber {u : K} (hu0 : u ≠ 0) (hu : O.valuation u < 1)
    {d e : K} (hd : d ≠ 0) (he : e ≠ 0)
    {A : Set (Pt (n + 1) (1 + r))} {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    (hnonzero : ∀ p ∈ A, p.1 0 ≠ 0)
    (hCont : ∀ s, ContinuousOn (fun a => c a s) (tailProj '' vfFiber A s))
    (s : Fin (1 + r) → RV0 O) :
    ContinuousOn (fun a => (headCenterLift O c d e (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ b in 𝓝[vfFiber A s] a,
        (headCenterLift O c d e (b, s)).2 = (headCenterLift O c d e (a, s)).2 := by
  have : OrderTopology K := ⟨rfl⟩
  classical
  suffices ∀ a ∈ vfFiber A s,
      ContinuousWithinAt (fun v => (headCenterLift O c d e (v, s)).1) (vfFiber A s) a ∧
      ∀ᶠ b in 𝓝[vfFiber A s] a, (headCenterLift O c d e (b, s)).2 = (headCenterLift O c d e (a, s)).2
    from ⟨fun a ha => (this a ha).1, fun a ha => (this a ha).2⟩
  intro a ha
  have hproj : Continuous tailProj := continuous_pi fun i => continuous_apply i.succ
  have htend : Tendsto tailProj (𝓝[vfFiber A s] a) (𝓝[tailProj '' vfFiber A s] (tailProj a)) :=
    hproj.continuousWithinAt.tendsto_nhdsWithin_image
  have hact := htend.eventually (eventually_headCenterActive hu0 hu hd (hCont s _ ⟨a, ha, rfl⟩))
  have hcv : ContinuousWithinAt (fun v => c (tailProj v) s) (vfFiber A s) a :=
    ((hCont s).comp hproj.continuousOn (mapsTo_image _ _)) a ha
  have hsub := (continuous_apply (0 : Fin (n + 1))).continuousWithinAt.sub hcv
  have hδ : O.valuation (a 0) * O.valuation e ≠ 0 :=
    mul_ne_zero ((map_ne_zero O.valuation).mpr (hnonzero (a, s) ha)) ((map_ne_zero O.valuation).mpr he)
  have htest := hsub.tendsto.eventually
    (IntegrationTCVF.Section4.eventually_mem_disc_iff hu0 hu hδ (a 0 - c (tailProj a) s))
  have hrv : ∀ᶠ b in 𝓝[vfFiber A s] a, rv O (b 0) = rv O (a 0) :=
    (continuous_apply (0 : Fin (n + 1))).continuousWithinAt.tendsto.eventually
      (GeneralizedEuler.Section3.eventually_rv_eq O hO.out (abs_pos.mpr hu0)
        (by rwa [valuation_abs]) (hnonzero (a, s) ha))
  let t := (headCenterLift O c d e (a, s)).2
  have htag : ∀ᶠ b in 𝓝[vfFiber A s] a, (headCenterLift O c d e (b, s)).2 = t := by
    filter_upwards [hact, htest, hrv] with b hb htest hr
    change headCenterActive O c d (tailProj b) s ↔ headCenterActive O c d (tailProj a) s at hb
    change rv O (b 0) = rv O (a 0) at hr
    have hv : O.valuation (b 0) = O.valuation (a 0) := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hr
    have hcol : headCenterCollapsed O c d e (b, s) ↔ headCenterCollapsed O c d e (a, s) := by
      change (headCenterActive O c d (tailProj b) s ∧
        O.valuation (b 0 - c (tailProj b) s) < O.valuation (b 0) * O.valuation e) ↔ _
      rw [hv]
      exact and_congr hb htest
    simp only [t, headCenterLift, hcol]
  have ht : Fin.init t = s := by simp only [t, headCenterLift, Fin.init_snoc]
  have hco : ContinuousOn (fun v => c v (Fin.init t)) (tailProj '' vfFiber A s) := by
    simpa only [ht] using hCont s
  have hoff := (continuousOn_headCenterOffset (e := e) hu0 hu hd hco).comp hproj.continuousOn
    (mapsTo_image _ _)
  have hmove : ContinuousWithinAt (fun v => (Fin.cons (v 0 - headCenterOffset O c d e (tailProj v) t)
      (tailProj v) : Fin (n + 1) → K)) (vfFiber A s) a := by
    apply continuousWithinAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hfun : ((fun v : Fin (n + 1) → K => v 0) -
          ((fun b => headCenterOffset O c d e b t) ∘ tailProj)) =
          (fun v => v 0 - headCenterOffset O c d e (tailProj v) t) := by
        funext v
        simp only [Pi.sub_apply, Function.comp_apply]
      simpa only [Fin.cons_zero, hfun] using
        (continuous_apply (0 : Fin (n + 1))).continuousWithinAt.sub (hoff a ha)
    · simpa only [Fin.cons_succ, Function.comp_apply] using
        (continuous_apply (A := fun _ : Fin (n + 1) => K) j.succ).continuousWithinAt
  refine ⟨hmove.congr_of_eventuallyEq_of_mem ?_ ha, htag⟩
  filter_upwards [htag] with b hb
  change (Fin.cons (b 0 - headCenterOffset O c d e (tailProj b) (headCenterLift O c d e (b, s)).2)
    (tailProj b) : Fin (n + 1) → K) = _
  rw [hb]

/-- The other centers move by the same translation as the head and are continuous in its tail. -/
theorem continuousOn_headCenter_transport {u : K} (hu0 : u ≠ 0) (hu : O.valuation u < 1)
    {d e : K} (hd : d ≠ 0) {A : Set (Pt (n + 1) (1 + r))}
    {b c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K}
    (hb : ∀ s, ContinuousOn (fun a => b a s) (tailProj '' vfFiber A s))
    (hc : ∀ s, ContinuousOn (fun a => c a s) (tailProj '' vfFiber A s))
    (t : Fin ((1 + r) + 1) → RV0 O) :
    ContinuousOn (fun a => b a (Fin.init t) - headCenterOffset O c d e a t)
      (tailProj '' vfFiber (headCenterLift O c d e '' A) t) := by
  have : OrderTopology K := ⟨rfl⟩
  refine ((hb _).sub (continuousOn_headCenterOffset hu0 hu hd (hc _))).mono ?_
  rintro _ ⟨v, ⟨p, hp, he⟩, rfl⟩
  have htail : v ∘ Fin.succ = p.1 ∘ Fin.succ :=
    (congrArg (fun q => q.1 ∘ Fin.succ) he).symm.trans (headCenterLift_keeps c d e p).1
  have hinit : Fin.init t = p.2 := by
    have htag : (headCenterLift O c d e p).2 = t := congrArg Prod.snd he
    rw [← htag]
    simp only [headCenterLift, Fin.init_snoc]
  exact ⟨p.1, hinit ▸ hp, htail.symm⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Continuity of the field part and local constancy of the tags along a composite. -/
theorem head_fiber_components_comp {X U V W : Type*} [TopologicalSpace X] {i j k : Type*}
    {A : Set ((i → X) × U)} {f : (i → X) × U → (j → X) × V}
    {g : (j → X) × V → (k → X) × W}
    (hf : ∀ s, ContinuousOn (fun a => (f (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ b in 𝓝[vfFiber A s] a, (f (b, s)).2 = (f (a, s)).2)
    (hg : ∀ t, ContinuousOn (fun a => (g (a, t)).1) (vfFiber (f '' A) t) ∧
      ∀ a ∈ vfFiber (f '' A) t, ∀ᶠ b in 𝓝[vfFiber (f '' A) t] a, (g (b, t)).2 = (g (a, t)).2) :
    ∀ s, ContinuousOn (fun a => ((g ∘ f) (a, s)).1) (vfFiber A s) ∧
      ∀ a ∈ vfFiber A s, ∀ᶠ b in 𝓝[vfFiber A s] a, ((g ∘ f) (b, s)).2 = ((g ∘ f) (a, s)).2 :=
  fun s => IntegrationTCVF.Section4.fiber_components_comp (hf s) hg

end

/-! ## Bounds after centering -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 Set

universe u

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} {n r : ℕ}

local notation "Pt" => fun (n : ℕ) (r : ℕ) => PreparationPoint O (Fin n) (Fin r)

/-- The head lift has the same scalar bounds as the unary centripetal lift. -/
theorem headCenterLift_bounds {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} {d e : K}
    (he : O.valuation e ≤ 1) (p : Pt (n + 1) (1 + r))
    (hreg : p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0)) :
    O.valuation (p.1 0) * O.valuation e ≤ O.valuation ((headCenterLift O c d e p).1 0) ∧
      O.valuation ((headCenterLift O c d e p).1 0) ≤ O.valuation (p.1 0) := by
  classical
  let a := p.1 ∘ Fin.succ
  have hfoc (ha : headCenterActive O c d a p.2) :
      O.valuation (c a p.2) = O.valuation (p.1 0) := by
    rw [← unsignedValue_rv, ha.2, hreg, unsignedValue_rv]
  have hne : rv O (1 : K) ≠ rv O 2 := (IntegrationTCVF.Section4.rv_two_ne_rv_one O).symm
  have hve : O.valuation (p.1 0) * O.valuation e ≤ O.valuation (p.1 0) := mul_le_of_le_one_right' he
  rw [headCenterLift_head]
  by_cases hc : headCenterCollapsed O c d e p
  · have ho : headCenterOffset O c d e a (headCenterLift O c d e p).2 = c a p.2 * (1 - e) := by
      simp only [headCenterLift, headCenterOffset, hc, ite_true, Fin.snoc_last, Fin.init_snoc]
    have hvc := hfoc hc.1
    have hvadd : O.valuation (p.1 0 - c a p.2) < O.valuation (c a p.2 * e) := by
      rw [map_mul, hvc]
      exact hc.2
    rw [ho, show p.1 0 - c a p.2 * (1 - e) = (p.1 0 - c a p.2) + c a p.2 * e by ring,
      Valuation.map_add_eq_of_lt_right _ hvadd, map_mul, hvc]
    exact ⟨le_rfl, hve⟩
  · by_cases ha : headCenterActive O c d a p.2
    · have ho : headCenterOffset O c d e a (headCenterLift O c d e p).2 = c a p.2 := by
        simp only [headCenterLift, headCenterOffset, hc, ite_false, Fin.snoc_last, Fin.init_snoc,
          hne, ha, ite_true, mul_one]
      rw [ho]
      exact ⟨not_lt.mp fun h => hc ⟨ha, h⟩, by
        simpa only [hfoc ha, max_self] using O.valuation.map_sub (p.1 0) (c a p.2)⟩
    · have ho : headCenterOffset O c d e a (headCenterLift O c d e p).2 = 0 := by
        simp only [headCenterLift, headCenterOffset, hc, ite_false, Fin.snoc_last, Fin.init_snoc,
          hne, ha, mul_zero]
      rw [ho, sub_zero]
      exact ⟨hve, le_rfl⟩

/-- A bound on the source head gives a lower bound on the lifted head. -/
theorem headCenterLift_lower {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} {d e : K}
    (he : O.valuation e ≤ 1) {p : Pt (n + 1) (1 + r)}
    (hreg : p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0)) {ρ : O.ValueGroup}
    (hρ : ρ ≤ O.valuation (p.1 0)) :
    ρ * O.valuation e ≤ O.valuation ((headCenterLift O c d e p).1 0) :=
  (mul_le_mul_of_nonneg_right hρ zero_le).trans (headCenterLift_bounds (c := c) (d := d) he p hreg).1

/-- Once its uniform invariance radius is known, the image of a relative lift is proper invariant. -/
theorem isProperInvariant_headCenterLift_image
    {c : (Fin n → K) → (Fin (1 + r) → RV0 O) → K} {d e : K}
    {D : Set (Pt (n + 1) (1 + r))} (hD : IsProperInvariant O D) (he : O.valuation e ≤ 1)
    (hreg : ∀ p ∈ D, p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0))
    (hinv : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ t, IsInvariant O (fun _ : Fin (n + 1) => γ)
      (vfFiber (headCenterLift O c d e '' D) t)) :
    IsProperInvariant O (headCenterLift O c d e '' D) := by
  classical
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hD.bounded
  obtain ⟨δ, hδ, hdb⟩ := (isDoublyBoundedRV_iff _).mp hD.doublyBounded
  let γ := min δ (min (O.valuation 2) 1)
  have hv2 : O.valuation (2 : K) ≤ 1 := by
    rw [show (2 : K) = 1 + 1 by norm_num]
    simpa using O.valuation.map_add 1 1
  have hγ : 0 < γ := lt_min (zero_lt_iff.mpr hδ)
    (lt_min (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr two_ne_zero)) zero_lt_one)
  have hγδ : γ ≤ δ := min_le_left _ _
  have hγ1 : γ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hγ2 : γ ≤ O.valuation (2 : K) := (min_le_right _ _).trans (min_le_left _ _)
  have h1inv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ).mpr hγ1
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ.ne', ?_⟩, hinv⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
    refine Fin.cases (motive := fun j => O.valuation ((headCenterLift O c d e p).1 j) ≤ β) ?_ (fun j => ?_) i
    · exact (headCenterLift_bounds he p (hreg p hp)).2.trans (hb _ ⟨p, hp, rfl⟩ 0)
    · exact hb _ ⟨p, hp, rfl⟩ j.succ
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
    refine Fin.lastCases (motive := fun j => γ ≤ unsignedValue O ((headCenterLift O c d e p).2 j) ∧
      unsignedValue O ((headCenterLift O c d e p).2 j) ≤ γ⁻¹) ?_ (fun j => ?_) i
    · simp only [headCenterLift, Fin.snoc_last]
      split_ifs
      · rw [unsignedValue_rv]
        exact ⟨hγ2, hv2.trans h1inv⟩
      · rw [unsignedValue_rv, map_one]
        exact ⟨hγ1, h1inv⟩
    · simp only [headCenterLift, Fin.snoc_castSucc]
      obtain ⟨hl, hu⟩ := hdb _ ⟨p, hp, rfl⟩ j
      exact ⟨hγδ.trans hl, hu.trans (inv_anti₀ hγ hγδ)⟩

end

end IntegrationTCVF.Section5
