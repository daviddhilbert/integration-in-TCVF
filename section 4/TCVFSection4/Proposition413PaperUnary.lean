module

public import TCVFSection4.PaperSpecialPrepared
public import TCVFSection4.CenterPreparation

import all TCVFSection4.CenterPreparation

/-!
# Descending head chains for Proposition 4.13

The head construction reads its foci on the live tail and the retained RV labels.
A step is inactive on a head coordinate already removed from the mask.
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

local notation "Point[" n ", " r "]" => (Fin (n + 1) → K) × (Fin r → RV0 O)
local notation "Mask[" n ", " r "]" => (Fin r → RV0 O) → Finset (Fin (n + 1))

private abbrev HeadGraph {S : SortedSubstructure M₀} {n r : ℕ}
    (A : Set Point[n, r]) (N : Point[n, r] → K) : Prop :=
  MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
    (fun v t => (v ∘ Sum.inl, t) ∈ A ∧ v (Sum.inr ()) = N (v ∘ Sum.inl, t))

open Classical in
private theorem headGraph_step {S : SortedSubstructure M₀} {n r q : ℕ}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (k : Fin (n + 1))
    {A : Set Point[n, r]} {f : Point[n, r] → Point[n, q]} (tag : Fin q)
    (htag : rv O 2 ∈ S.carrier .rv) {c : Point[n, r] → K} {N : Point[n, q] → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hc : CenterGraph (S := S) c) (hN : HeadGraph (S := S) (f '' A) N) :
    HeadGraph (S := S) A (fun y => if (f y).2 tag = rv O 2 then c y
      else N (f y) + (y.1 k - (f y).1 k)) := by
  let X := (Fin (n + 1) ⊕ Unit) ⊕ (Fin (n + 1) ⊕ Unit)
  let R := Fin r ⊕ Fin q
  let x : X := .inl (.inr ())
  let u : X := .inr (.inr ())
  let a : X := .inl (.inl k)
  let b : X := .inr (.inl k)
  have hc' := hc.comap (Sum.inl : Fin (n + 1) ⊕ Unit → X) (Sum.inl : Fin r → R)
  have hN' := hN.comap (Sum.inr : Fin (n + 1) ⊕ Unit → X) (Sum.inr : Fin q → R)
  have hf' := hf.comap (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) :
    Fin (n + 1) ⊕ Fin (n + 1) → X) (id : R → R)
  have ht := Section4.mixedPred_rv_eq_param (S := S) (I := X) (R := R) (.inr tag) _ htag
  have ha : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun v _ => v x = v u + (v a - v b)) := by
    refine (Section4.mixedPredS_eq_term hF (S := S) (empty_subset (S.carrier .vf))
      (cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1)))
      (cSub F.toFieldTerms (.var (.inr 2)) (.var (.inr 3))) ![x, u, a, b]).congr ?_
    intro v _
    simp only [realize_cSub (O := O) hF.toInterpretsFieldTerms, Term.realize_var, Sum.elim_inr]
    change v x - v u = v a - v b ↔ _
    exact sub_eq_iff_eq_add.trans (by rw [add_comm (v u)])
  refine (hf'.and ((ht.and hc').or (ht.not.and (hN'.and ha)))).exists_mixed.congr ?_
  intro v t
  let y : Point[n, r] := (v ∘ Sum.inl, t)
  change (∃ w : Fin (n + 1) ⊕ Unit → K, ∃ z : Fin q → RV0 O,
    (y ∈ A ∧ f y = (w ∘ Sum.inl, z)) ∧
      ((z tag = rv O 2 ∧ v (Sum.inr ()) = c y) ∨
        (z tag ≠ rv O 2 ∧ (((w ∘ Sum.inl, z) ∈ f '' A) ∧
          w (Sum.inr ()) = N (w ∘ Sum.inl, z)) ∧
          v (Sum.inr ()) = w (Sum.inr ()) + (y.1 k - w (Sum.inl k))))) ↔
    y ∈ A ∧ v (Sum.inr ()) = if (f y).2 tag = rv O 2 then c y
      else N (f y) + (y.1 k - (f y).1 k)
  constructor
  · rintro ⟨w, z, ⟨hy, he⟩, ⟨ht, hEq⟩ | ⟨ht, ⟨_, hn⟩, hEq⟩⟩
    · refine ⟨hy, ?_⟩
      simpa only [he, ite_eq_left ht] using hEq
    · refine ⟨hy, ?_⟩
      rw [he, ite_eq_right ht, ← hn]
      exact hEq
  · rintro ⟨hy, hEq⟩
    let w := Sum.elim (f y).1 (fun _ : Unit => N (f y))
    refine ⟨w, (f y).2, ⟨hy, rfl⟩, ?_⟩
    by_cases ht : (f y).2 tag = rv O 2
    · exact Or.inl ⟨ht, by simpa only [ite_eq_left ht] using hEq⟩
    · exact Or.inr ⟨ht, ⟨⟨y, hy, rfl⟩, rfl⟩,
        by simpa only [w, Sum.elim_inr, Sum.elim_inl, ite_eq_right ht] using hEq⟩

open Classical in
/-- The head construction of Proposition 4.13 gives a descending chain when its centres
read only the live tail and the RV labels. A forgotten head stays outside the active locus
when its value is below the truncation threshold or its centres are zero on that branch.
On a collapsed disc the centre gives a definable continuous representative for the original
head coordinate, within the input invariance radius. -/
theorem exists_paper_center_chain (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {n : ℕ} (k : Fin (n + 1)) {d : K} (hd : d ∈ S.carrier .vf)
    (hd0 : d ≠ 0) :
    ∀ (M : ℕ) {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (ρ : K)
      (c : Fin M → Point[n, r] → K) (J : Mask[n, r]),
      MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A) →
      IsProperInvariant O A → IsDoublyBoundedVF O (Prod.fst '' A) → rvHull O A = A →
      ρ ∈ S.carrier .vf → ρ ≠ 0 → O.valuation ρ ≤ O.valuation d →
      (∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber A t)) →
      (∀ y ∈ A, ∀ i, O.valuation ρ ≤ O.valuation (y.1 i)) →
      (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
        (fun v t => v (Sum.inr ()) = c j (v ∘ Sum.inl, t))) →
      (∀ j (y y' : (Fin (n + 1) → K) × (Fin r → RV0 O)),
        (∀ i : Fin (n + 1), k < i → y.1 i = y'.1 i) → y.2 = y'.2 → c j y = c j y') →
      (∀ j t, ContinuousOn (fun a => c j (a, t)) (vfFiber A t)) →
      CentersRVConst d c A →
      (∀ j, ∀ y ∈ A, ∀ y' ∈ A, y.2 = y'.2 →
        (∀ i ∈ J y.2, k < i → y.1 i = y'.1 i) → c j y = c j y') →
      (∀ y ∈ A, k ∉ J y.2 → O.valuation (y.1 k) < O.valuation d ∨ ∀ j, c j y = 0) →
      ∃ (r' ℓ : ℕ) (g : Point[n, r] → Point[n, r']) (J' : Mask[n, r']) (ρ' : K),
        IsSpecialCovariantFor S .proper (FrozenGood k.val) A (invClass O (O.valuation ρ) A) g ∧
        (∀ B ∈ invClass O (O.valuation ρ) A,
          MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B) →
          SpecialKind.Domain O .proper B →
          IsDescendingSpecialOfLength S .proper (fun {s} T A => FrozenGood k.val s A T)
            ℓ B (J ∘ Prod.snd) g (J' ∘ Prod.snd)) ∧
        ρ' ∈ S.carrier .vf ∧ ρ' ≠ 0 ∧ O.valuation ρ' ≤ O.valuation ρ ∧
        (∀ B' ∈ invClass O (O.valuation ρ) A,
          g '' B' ∈ invClass O (O.valuation ρ') (g '' A)) ∧
        (∀ y ∈ g '' A, ∀ i, O.valuation ρ' ≤ O.valuation (y.1 i)) ∧
        rvHull O (g '' A) = g '' A ∧
        (∀ B ⊆ A, IsCenterPullback k d c B → rvHull O (g '' B) = g '' B) ∧
        (∀ y ∈ A, ∀ i, i ≠ k → (g y).1 i = y.1 i) ∧
        (∀ y ∈ A, J' (g y).2 ⊆ J y.2 ∧ ∀ i ≠ k, i ∈ J' (g y).2 ↔ i ∈ J y.2) ∧
        ∃ N : Point[n, r] → K,
          MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
            (fun v t => (v ∘ Sum.inl, t) ∈ A ∧ v (Sum.inr ()) = N (v ∘ Sum.inl, t)) ∧
          (∀ t, ContinuousOn (fun a => N (a, t)) (vfFiber A t)) ∧
          (∀ y ∈ A, O.valuation (N y - y.1 k) < O.valuation ρ) ∧
          ∀ y ∈ A, ∀ z ∈ A, k ∈ J y.2 → (g y).2 = (g z).2 →
            (∀ i ∈ J' (g y).2, k ≤ i → (g y).1 i = (g z).1 i) → N y = N z := by
  have hF := I.section2.terms
  intro M
  induction M with
  | zero =>
    intro r A ρ c J hA hAi hAdb hpb hρ hρ0 _ _ hval _ _ _ _ _ _
    refine ⟨r, 0, id, J, ρ, .id _ _ ⟨hAi, hAdb, hAi.doublyBounded⟩,
      fun B _ _ hB => .id B hB (fun _ _ => rfl), hρ, hρ0, le_rfl,
      ?_, ?_, ?_, ?_, fun _ _ _ _ => rfl, fun _ _ => ⟨Subset.rfl, fun _ _ => Iff.rfl⟩, ?_⟩
    · simpa only [image_id] using fun B' hB' => hB'
    · simpa only [image_id] using hval
    · simpa only [image_id] using hpb
    · intro B _ hBc
      simpa only [image_id] using
        Subset.antisymm ((Section4.isCenterPullback_zero_iff k d c B).mp hBc) (subset_rvHull O B)
    · refine ⟨fun y => y.1 k, ?_, fun _ => (continuous_apply k).continuousOn,
        fun y _ => ?_, fun y _ z _ hk _ h => h k hk le_rfl⟩
      · exact (hA.comap Sum.inl id).and
          (MixedPred.eq_vf (Sum.inr () : Fin (n + 1) ⊕ Unit) (Sum.inl k))
      · rw [sub_self, map_zero]
        exact zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hρ0)
  | succ M ih =>
    intro r A ρ c J hA hAi hAdb hApb hρ hρ0 hρd hAiρ hval hc hcf hcc hcrv hJc hJ0
    -- Record the original VF leading terms before moving the head.
    let A₀ := regularize O '' A
    let c₀ := regularizedCenter c
    let J₀ : Mask[n, n + 1 + r] := fun t => J (t ∘ Fin.natAdd (n + 1))
    have hJreg (y : Point[n, r]) : J₀ (Section4.regularize O y).2 = J y.2 := by
      simp [J₀, Section4.regularize, Function.comp_def]
    have hJc₀ (j : Fin (M + 1)) :
        ∀ y ∈ A₀, ∀ y' ∈ A₀, y.2 = y'.2 →
          (∀ i ∈ J₀ y.2, k < i → y.1 i = y'.1 i) → c₀ j y = c₀ j y' := by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ he hv
      dsimp only [c₀]
      rw [Section4.regularizedCenter_apply, Section4.regularizedCenter_apply]
      have hrv : y.2 = y'.2 := by
        simpa [Section4.regularize, Function.comp_def] using
          congrArg (fun t => t ∘ Fin.natAdd (n + 1)) he
      exact hJc j y hy y' hy' hrv (by rwa [hJreg] at hv)
    have hJ₀ : ∀ y ∈ A₀, k ∉ J₀ y.2 →
        O.valuation (y.1 k) < O.valuation d ∨ ∀ j, c₀ j y = 0 := by
      rintro _ ⟨y, hy, rfl⟩ hk
      change O.valuation (y.1 k) < O.valuation d ∨
        ∀ j, regularizedCenter c j (Section4.regularize O y) = 0
      simpa only [Section4.regularizedCenter_apply] using hJ0 y hy (hJreg y ▸ hk)
    have hρv : O.valuation ρ ≠ 0 := by simpa using hρ0
    have hA₀ : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A₀) :=
      Section4.mixedPred_image ((hA.comap Sum.inl Sum.inl).and Section4.mixedPred_regularize_graph)
    have hA₀i : IsProperInvariant O A₀ := IsProperInvariant.regularize hAi hAdb
    have hA₀db : IsDoublyBoundedVF O (Prod.fst '' A₀) := by
      rwa [Set.image_image]
    have hA₀pb : rvHull O A₀ = A₀ := IntegrationTCVF.Section4.rvHull_regularize hApb
    have hregMap (B' : Set _) (hB' : B' ∈ invClass O (O.valuation ρ) A) :
        regularize O '' B' ∈ invClass O (O.valuation ρ) A₀ :=
      Section4.regularize_mem_invClass hρv hval hB'
    have hA₀inv := hregMap A ⟨Subset.rfl, hAiρ⟩
    have hA₀val : ∀ y ∈ A₀, ∀ i, O.valuation ρ ≤ O.valuation (y.1 i) := by
      rintro _ ⟨y, hy, rfl⟩ i
      exact hval y hy i
    have hA₀nz : ∀ y ∈ A₀, y.1 k ≠ 0 := fun y hy =>
      (map_ne_zero O.valuation).mp ((zero_lt_iff.mpr hρv).trans_le (hA₀val y hy k)).ne'
    let ℓ : Fin (n + 1) → Fin (n + 1 + r) := Fin.castAdd r
    have hrec : ∀ y ∈ A₀, (fun i => y.2 (ℓ i)) = rv O ∘ y.1 :=
      by
        rintro _ ⟨y, -, rfl⟩
        exact funext fun i => Fin.append_left _ _ i
    have hc₀ : ∀ j, MixedPred (O := O) (J := L) (P := P) S
        (I := Fin (n + 1) ⊕ Unit) (R := Fin (n + 1 + r))
        (fun v t => v (Sum.inr ()) = c₀ j (v ∘ Sum.inl, t)) :=
      fun j => (hc j).comap id (Fin.natAdd (n + 1))
    have hc₀f : ∀ j (y y' : (Fin (n + 1) → K) × (Fin (n + 1 + r) → RV0 O)),
        (∀ i : Fin (n + 1), k < i → y.1 i = y'.1 i) → y.2 = y'.2 → c₀ j y = c₀ j y' :=
      fun j y y' hv ht => hcf j (y.1, y.2 ∘ Fin.natAdd (n + 1))
        (y'.1, y'.2 ∘ Fin.natAdd (n + 1)) hv (congrArg (fun u => u ∘ Fin.natAdd (n + 1)) ht)
    have hc₀c : ∀ j t, ContinuousOn (fun a => c₀ j (a, t)) (vfFiber A₀ t) :=
      fun j => Section4.continuousOn_regularizedCenter (hcc j)
    have hc₀rv : CentersRVConst d c₀ A₀ := Section4.centersRVConst_regularize hcrv
    obtain ⟨α, hα, hα0, hαρ, hcov⟩ :=
      Section4.exists_center_radius I pts hρ hρ0 hA₀ hA₀i hA₀inv.2 (hc₀ 0) (hc₀c 0)
    obtain ⟨e, he, he0, he1, heval⟩ :=
      Section4.exists_center_aperture I pts (k := k) hd hd0 hρ hρ0 hA₀ hA₀i.bounded
    let T := centerStep k (ℓ k) A₀ (c₀ 0) d ρ α e
    have hap (y) (hy : y ∈ A₀) : T.collapseRadius y < O.valuation d := (heval y hy).1
    have hT : T.Valid .proper A₀ :=
      Section4.centerStep_valid hA₀i hA₀db hA₀inv.2 hA₀val
        (fun y hy => congrFun (hrec y hy) k) (hc₀f 0) hc₀rv hρ0 hα0 he0 hαρ he1 hcov
        (fun y hy => (heval y hy).2)
    have hdef : CentripetalDefinable S T := by
      have hl := Section4.mixedPred_centerStep_locus (k := k) (lead := ℓ k)
        (ρ := ρ) (α := α) (e := e) hF hd hA₀ (hc₀ 0)
      refine ⟨hl, hc₀ 0, Section4.mixedPred_centerStep_radius hl hα,
        Section4.mixedPred_centerStep_radius hl hρ, ?_, he⟩
      change rv O e ∈ S.carrier .rv
      rw [← canonicalStructure_rvMap (L := L) O hO.out P]
      exact S.rvMap_mem he
    have hgood : FrozenGood k.val _ A₀ T :=
      ⟨⟨le_rfl, fun y y' _ h hrv => hc₀f 0 y y' (fun i hi => h i hi.le) hrv⟩,
        fun t => (hc₀c 0 t).mono fun _ hy => hy.1⟩
    let A₁ := T.lift '' A₀
    let c₁ := transportedCenter T ℓ c₀
    let J₁ : Mask[n, n + 1 + r + 1] := fun t =>
      if t (Fin.last _) = rv O 2 then (J₀ (Fin.init t)).erase k else J₀ (Fin.init t)
    have hin (y : Point[n, n + 1 + r]) : Fin.init (T.lift y).2 = y.2 := by
      simp [Centripetal.lift]
    have hmask (y : Point[n, n + 1 + r]) :
        J₁ (T.lift y).2 = if T.Collapsed y then (J₀ y.2).erase k else J₀ y.2 := by
      simp only [J₁, hin, ← Section4.Centripetal.collapsed_iff_tag]
    have hcoord (y : Point[n, n + 1 + r]) (i : Fin (n + 1)) (hi : i ≠ k) :
        (T.lift y).1 i = y.1 i := by
      simp only [Centripetal.lift, Function.update_of_ne (show i ≠ T.coord from hi)]
    have hlocLive (y) (hy : y ∈ A₀) (hl : T.InLocus y) : k ∈ J₀ y.2 := by
      by_contra hk
      have htest := (Section4.centerStep_inLocus_iff hc₀rv hy).mp hl
      rcases hJ₀ y hy hk with hv | hz
      · exact htest.1 ((Section4.valuation_eq_of_same_rv htest.2).trans_lt hv)
      · apply htest.1
        simp only [hz 0, map_zero]
        exact (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hd0))
    have hdesc : T.DescendsOn A₀ (J₀ ∘ Prod.snd) := by
      refine ⟨hlocLive, ?_⟩
      intro y hy y' hy' _ he hu
      rw [← he] at hu
      exact hJc₀ 0 y hy y' hy' (Section4.snd_eq_of_unliftPoint hu)
        (fun i hi _ => Section4.coord_eq_of_unliftPoint hu hi)
    have hJc₁ (j : Fin M) : ∀ y ∈ A₁, ∀ y' ∈ A₁, y.2 = y'.2 →
        (∀ i ∈ J₁ y.2, k < i → y.1 i = y'.1 i) → c₁ j y = c₁ j y' := by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ he hv
      have h_old : y.2 = z.2 := by simpa only [hin] using congrArg Fin.init he
      have hf (i : Fin (M + 1)) : c₀ i y = c₀ i z := by
        apply hJc₀ i y hy z hz h_old
        intro a ha hak
        have hne := ne_of_gt hak
        have ha' : a ∈ J₁ (T.lift y).2 := by
          rw [hmask]
          split_ifs
          · exact Finset.mem_erase.mpr ⟨hne, ha⟩
          · exact ha
        simpa only [hcoord _ _ hne] using hv a ha' hak
      change transportedCenter T ℓ c₀ j (T.lift y) =
        transportedCenter T ℓ c₀ j (T.lift z)
      simp only [transportedCenter, Section4.center_on_lift (T := T) (k := k) rfl hc₀f]
      rw [hf j.succ, hf 0, he]
    have hJ₁ : ∀ y ∈ A₁, k ∉ J₁ y.2 →
        O.valuation (y.1 k) < O.valuation d ∨ ∀ j, c₁ j y = 0 := by
      rintro _ ⟨y, hy, rfl⟩ hm
      rw [hmask] at hm
      by_cases hcol : T.Collapsed y
      · left
        have hγ : 0 < T.collapseRadius y := mul_pos
          (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr (hA₀nz y hy)))
          (zero_lt_iff.mpr hT.kind_spec.1)
        have hsmall := (Section4.sameClass_iff hγ.ne').mp hcol.2
        have hrv : O.valuation (T.focus y) = O.valuation (y.1 k) :=
          Section4.valuation_eq_of_same_rv (hT.focus_rv y hy hcol.1)
        have hprod : O.valuation (T.focus y * e) = T.collapseRadius y := by
          rw [map_mul, hrv]
          rfl
        have hval_lt := O.valuation.map_add_lt (hsmall.trans (hap y hy))
          (hprod.trans_lt (hap y hy))
        change O.valuation ((T.lift y).1 T.coord) < O.valuation d
        simp only [Centripetal.lift, Function.update_self, ite_eq_left hcol, mul_sub, mul_one]
        exact (show y.1 T.coord - (T.focus y - T.focus y * T.liftPoint) =
          y.1 T.coord - T.focus y + T.focus y * e by
            change y.1 k - (c₀ 0 y - c₀ 0 y * e) = y.1 k - c₀ 0 y + c₀ 0 y * e
            ring) ▸ hval_lt
      · have hdead : k ∉ J₀ y.2 := by simpa [hcol] using hm
        have hn : ¬ T.InLocus y := fun hl => hdead (hlocLive y hy hl)
        rcases hJ₀ y hy hdead with hv | hz
        · exact Or.inl (by simpa [Centripetal.lift, hcol, hn] using hv)
        · exact Or.inr fun j => by
            simp only [c₁, transportedCenter,
              Section4.center_on_lift (T := T) (k := k) rfl hc₀f,
              Section4.centerTranslation_lift hrec hy, ite_eq_right hcol, ite_eq_right hn,
              hz, zero_mul, sub_zero]
    obtain ⟨b, hb, hb0, hbα, hbc⟩ :=
      Section4.exists_center_image_radius pts hF hα hα0 hρ hρ0 he he0
    have hbv : O.valuation b ≠ 0 := by simpa using hb0
    have hbρ := hbα.trans hαρ
    have hres (B' : Set _) (hB' : B' ∈ invClass O (O.valuation ρ) A₀) :
        (T.restrictLocus B').Valid .proper B' :=
      Section4.Centripetal.Valid.restrictLocus_of_isInvariant hT hρv
        (fun _ _ => ⟨hαρ, le_rfl⟩) hA₀val hB'.1 hB'.2
    have hmap : ∀ B' ∈ invClass O (O.valuation ρ) A₀,
        T.lift '' B' ∈ invClass O (O.valuation b) A₁ :=
      fun B' hB' => ⟨image_mono hB'.1, Section4.Centripetal.isInvariant_lift_image_restrict
        (fun _ _ => ⟨le_rfl, hαρ⟩) hA₀val hB'.1 (hres B' hB') hB'.2
        hbv hbρ hbρ hbα hbc⟩
    have hA₁ : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A₁) :=
      Section4.mixedPred_image ((hA₀.comap Sum.inl Sum.inl).and
        (Section4.Centripetal.mixedPred_lift_graph hF hT hdef))
    obtain ⟨hA₁i, hA₁db⟩ := Section4.Centripetal.isProperInvariant_lift_image I hT hdef
    have hTchain : IsSpecialCovariantFor S .proper (FrozenGood k.val) A₀
        (invClass O (O.valuation ρ) A₀) T.lift := by
      refine .centripetal _ _ T hT hdef hgood (fun B' hB' _ => hres B' hB') ?_
      intro B' hB' _
      obtain ⟨hsub, hinv⟩ := hmap B' hB'
      have hi := hA₁i.subset_bounded hsub ⟨_, hbv, hinv⟩
      exact ⟨hi, Section4.isDoublyBoundedVF_mono hA₁db (image_mono hsub), hi.doublyBounded⟩
    have hA₁pb : rvHull O A₁ = A₁ :=
      Section4.Centripetal.isRVPullback_lift hT hA₀pb.le hA₀nz
    have hA₁val : ∀ y ∈ A₁, ∀ i, O.valuation b ≤ O.valuation (y.1 i) := by
      rintro _ ⟨y, hy, rfl⟩ i
      exact hbc.trans (Section4.Centripetal.le_valuation_lift hT hρv hA₀val y hy i)
    have hoff : ∀ y ∈ A₀, ¬ T.InLocus y →
        O.valuation (c₀ 0 y) < O.valuation d ∨ rv O (c₀ 0 y) ≠ rv O (y.1 k) := by
      intro y hy hn
      simpa only [T, Section4.centerStep_inLocus_iff hc₀rv hy, not_and_or, not_not] using hn
    -- Recurse on the surviving centres, then compose the three maps.
    obtain ⟨r', m, g, J', ρ', hg, hgdesc, hρ', hρ'0, hρ'b, hgmap, hgval,
        hgpb, hgB, hgfixed, hgmask, N₁, hN₁def, hN₁cont, hN₁close, hN₁eq⟩ :=
      ih A₁ b c₁ J₁ hA₁ hA₁i hA₁db hA₁pb hb hb0 (hbρ.trans hρd)
        (hmap A₀ hA₀inv).2 hA₁val
        (fun j => Section4.mixedPred_transportedCenter (ℓ := ℓ) hF hdef hc₀ j)
        (Section4.transportedCenter_frozen hc₀f)
        (Section4.continuousOn_transportedCenter rfl hrec hA₀pb.le hc₀f hc₀c)
        (Section4.centersRVConst_transportedCenter rfl rfl hrec hc₀f hT hc₀rv hap) hJc₁ hJ₁
    refine ⟨r', 0 + (1 + m), (g ∘ T.lift) ∘ regularize O, J', ρ',
      .comp (.regularize _ _ ⟨hAi, hAdb, hAi.doublyBounded⟩)
        (.comp hTchain hg fun B' hB' _ => hmap B' hB')
        (fun B' hB' _ => hregMap B' hB'), ?_, hρ', hρ'0, hρ'b.trans hbρ, ?_⟩
    · intro B hB hBdef hBdom
      let B₀ := Section4.regularize O '' B
      have hB₀class : B₀ ∈ invClass O (O.valuation ρ) A₀ := hregMap B hB
      have hB₀def : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B₀) :=
        Section4.mixedPred_image
          ((hBdef.comap Sum.inl Sum.inl).and Section4.mixedPred_regularize_graph)
      have hvalid := hres B₀ hB₀class
      have hdef' := Section4.CentripetalDefinable.restrictLocus hdef hB₀def
      have he : EqOn (T.restrictLocus B₀).lift T.lift B₀ :=
        Section4.Centripetal.restrictLocus_lift_eqOn
      have hB₀desc : (T.restrictLocus B₀).DescendsOn B₀ (J₀ ∘ Prod.snd) :=
        ⟨fun y hy hl => hdesc.live_coord y (hB₀class.1 hy) hl.1,
          fun y hy z hz hl => hdesc.focus_eq y (hB₀class.1 hy) z (hB₀class.1 hz) hl.1⟩
      have hB₀good : FrozenGood k.val _ B₀ (T.restrictLocus B₀) :=
        ⟨⟨hgood.1.coord_ge, hgood.1.focus_eq⟩,
          fun t => (hgood.2 t).mono fun _ ha => ⟨hB₀class.1 ha.1, ha.2.1⟩⟩
      have hBstep : IsDescendingSpecialOfLength S .proper (fun {s} T A => FrozenGood k.val s A T)
          1 B₀ (J₀ ∘ Prod.snd) T.lift (J₁ ∘ Prod.snd) := by
        refine .congr (.centripetal B₀ _ hvalid hdef' (SpecialKind.Domain.regularize hBdom)
          hB₀good hB₀desc ?_) he (fun x hx => congrArg (J₁ ∘ Prod.snd) (he hx).symm)
        intro x hx
        change J₁ ((T.restrictLocus B₀).lift x).2 = _
        rw [he hx, hmask, Section4.Centripetal.collapsed_restrictLocus_iff hx]
        rfl
      have hB₁def : MixedPred (O := O) (J := L) (P := P) S
          (fun v t => (v, t) ∈ T.lift '' B₀) := Section4.mixedPred_image
        ((hB₀def.comap Sum.inl Sum.inl).and
          (Section4.Centripetal.mixedPred_lift_graph hF hT hdef))
      exact .comp (.regularize B hBdom (fun y _ => hJreg y))
        (.comp hBstep (hgdesc _ (hmap B₀ hB₀class) hB₁def
          (by
            obtain ⟨hsub, hinv⟩ := hmap B₀ hB₀class
            have hi := hA₁i.subset_bounded hsub ⟨_, hbv, hinv⟩
            exact ⟨hi, Section4.isDoublyBoundedVF_mono hA₁db (image_mono hsub),
              hi.doublyBounded⟩)))
    simp only [Set.image_comp]
    refine ⟨fun B' hB' => hgmap _ (hmap _ (hregMap B' hB')), hgval, hgpb, ?_, ?_, ?_, ?_⟩
    · intro B hBA hBc
      have hsub : regularize O '' B ⊆ A₀ := image_mono hBA
      exact hgB _ (image_mono hsub)
        (Section4.isCenterPullback_lift_image rfl rfl hrec hc₀f hT hA₀pb.le
          hA₀nz hc₀rv hoff hd0 hap hsub (Section4.isCenterPullback_regularize hBc))
    · intro y hy i hi
      change (g (T.lift (regularize O y))).1 i = y.1 i
      rw [hgfixed _ ⟨_, ⟨_, hy, rfl⟩, rfl⟩ i hi]
      exact hcoord (Section4.regularize O y) i hi
    · intro y hy
      let z := Section4.regularize O y
      have hz : z ∈ A₀ := ⟨y, hy, rfl⟩
      obtain ⟨hsub, hrest⟩ := hgmask _ ⟨z, hz, rfl⟩
      change J' (g (T.lift z)).2 ⊆ J y.2 ∧
        ∀ i ≠ k, i ∈ J' (g (T.lift z)).2 ↔ i ∈ J y.2
      rw [← hJreg y]
      rw [hmask] at hsub hrest
      split_ifs at hsub hrest
      · refine ⟨hsub.trans (Finset.erase_subset _ _), fun i hi => (hrest i hi).trans ?_⟩
        exact ⟨Finset.mem_of_mem_erase, fun h => Finset.mem_erase.mpr ⟨hi, h⟩⟩
      · exact ⟨hsub, hrest⟩

    · let f := T.lift ∘ Section4.regularize O
      let tag := Fin.last (n + 1 + r)
      have hyf (y : Point[n, r]) (hy : y ∈ A) : f y ∈ A₁ :=
        ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hf (y : Point[n, r]) (i : Fin (n + 1)) (hi : i ≠ k) :
          (f y).1 i = y.1 i := hcoord (Section4.regularize O y) i hi
      have hfmask (y : Point[n, r]) :
          J₁ (f y).2 = if T.Collapsed (Section4.regularize O y)
            then (J y.2).erase k else J y.2 := by
        simpa only [f, Function.comp_apply, hJreg] using hmask (Section4.regularize O y)
      have hcol (y : Point[n, r]) :
          T.Collapsed (Section4.regularize O y) ↔ (f y).2 tag = rv O 2 :=
        Section4.Centripetal.collapsed_iff_tag T _
      let N (y : Point[n, r]) : K := if (f y).2 tag = rv O 2 then c 0 y
        else N₁ (f y) + (y.1 k - (f y).1 k)
      have hfGraph := Section4.mixedPred_graph_comp
        ((hA.comap Sum.inl Sum.inl).and Section4.mixedPred_regularize_graph)
        ((hA₀.comap Sum.inl Sum.inl).and (Section4.Centripetal.mixedPred_lift_graph hF hT hdef))
      let W := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
      have htwo := (mem_subfieldOfFieldSubstructure F hF
        (vfReductOfSortedSubstructure O hO.out P S) (2 : K)).mp (natCast_mem W 2)
      have htag : rv O 2 ∈ S.carrier .rv := by
        rw [← canonicalStructure_rvMap (L := L) O hO.out P]
        exact S.rvMap_mem htwo
      have hfImage : f '' A = A₁ := image_comp _ _ _
      have hNdef := headGraph_step hF k tag htag hfGraph (hc 0) (hfImage.symm ▸ hN₁def)
      refine ⟨N, hNdef, ?_, ?_, ?_⟩
      · intro t a ha
        have hfs : IsContSpecialCovariant S .proper A f := Section4.IsContSpecialCovariant.comp
          (Section4.IsContSpecialCovariant.regularize _ ⟨hAi, hAdb, hAi.doublyBounded⟩)
          (Section4.IsContSpecialCovariant.centripetal A₀ T hT hdef hgood.2
            ⟨hA₀i, hA₀db, hA₀i.doublyBounded⟩)
        obtain ⟨hfcont, hflocal⟩ :=
          Section4.IsContSpecialCovariant.continuousOn_fiber I hfs hAi hAdb t
        let z := (f (a, t)).2
        have hz : (f (a, t)).1 ∈ vfFiber A₁ z := by
          have := hyf (a, t) ha
          exact this
        have ht : Tendsto (fun w => (f (w, t)).1) (𝓝[vfFiber A t] a)
            (𝓝[vfFiber A₁ z] (f (a, t)).1) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨hfcont a ha, ?_⟩
          filter_upwards [self_mem_nhdsWithin, hflocal a ha] with w hw hr
          have he : f (w, t) = ((f (w, t)).1, z) := Prod.ext rfl hr
          exact he ▸ hyf (w, t) hw
        have hNcomp : ContinuousWithinAt (fun w => N₁ (f (w, t))) (vfFiber A t) a := by
          have hNcont : ContinuousWithinAt (fun w => N₁ ((f (w, t)).1, z)) (vfFiber A t) a :=
            ((hN₁cont z) _ hz).tendsto.comp ht
          refine hNcont.congr_of_eventuallyEq_of_mem ?_ ha
          filter_upwards [hflocal a ha] with w hw
          exact congrArg N₁ (Prod.ext rfl hw)
        let : OrderTopology K := ⟨rfl⟩
        have hdif : ContinuousWithinAt (fun w => w k - (f (w, t)).1 k) (vfFiber A t) a :=
          (continuous_apply k).continuousWithinAt.sub
            ((continuous_apply k).continuousAt.comp_continuousWithinAt (hfcont a ha))
        by_cases hc' : (f (a, t)).2 tag = rv O 2
        · refine (hcc 0 t a ha).congr_of_eventuallyEq_of_mem ?_ ha
          filter_upwards [hflocal a ha] with w hw
          simp only [N, hw, ite_eq_left hc']
        · refine (hNcomp.add hdif).congr_of_eventuallyEq_of_mem ?_ ha
          filter_upwards [hflocal a ha] with w hw
          simp only [N, hw, ite_eq_right hc', Pi.add_apply]
      · intro y hy
        let z := Section4.regularize O y
        have hz : z ∈ A₀ := ⟨y, hy, rfl⟩
        by_cases hc' : T.Collapsed z
        · rw [show N y = c 0 y from ite_eq_left ((hcol y).mp hc')]
          have hclose := (Section4.sameClass_iff
            (mul_ne_zero ((map_ne_zero O.valuation).mpr (hA₀nz _ hz)) hT.kind_spec.1)).mp hc'.2
          have heq : O.valuation (c 0 y - y.1 k) =
              O.valuation (z.1 T.coord - T.focus z) := by
            change O.valuation (c 0 y - y.1 k) =
              O.valuation (y.1 k - regularizedCenter c 0 (Section4.regularize O y))
            rw [Section4.regularizedCenter_apply, O.valuation.map_sub_swap]
          exact heq.trans_lt (hclose.trans_le (heval _ hz).2)
        · rw [show N y = N₁ (f y) + (y.1 k - (f y).1 k) from
            ite_eq_right (mt (hcol y).mpr hc')]
          rw [show N₁ (f y) + (y.1 k - (f y).1 k) - y.1 k = N₁ (f y) - (f y).1 k by ring]
          exact (hN₁close _ (hyf y hy)).trans_le hbρ
      · intro y hy z hz hk hr hv
        obtain ⟨σ, hσ⟩ := Section4.IsSpecialCovariantFor.exists_rvIndex hg
        have he : (f y).2 = (f z).2 := by
          rw [← hσ _ (hyf y hy), ← hσ _ (hyf z hz)]
          exact congrArg (fun t => t ∘ σ) hr
        have h_old : (Section4.regularize O y).2 = (Section4.regularize O z).2 := by
          simpa only [f, Function.comp_apply, hin] using congrArg Fin.init he
        have ht : ∀ i ∈ J y.2, k < i → y.1 i = z.1 i := by
          intro i hi hik
          have hi' : i ∈ J₁ (f y).2 := by
            rw [hfmask]
            split_ifs
            · exact Finset.mem_erase.mpr ⟨ne_of_gt hik, hi⟩
            · exact hi
          have hi'' := (hgmask _ (hyf y hy)).2 i (ne_of_gt hik)
          have hh : (g (f y)).1 i = (g (f z)).1 i := hv i (hi''.mpr hi') hik.le
          simpa only [hgfixed _ (hyf y hy) i (ne_of_gt hik),
            hgfixed _ (hyf z hz) i (ne_of_gt hik),
            hf y i (ne_of_gt hik), hf z i (ne_of_gt hik)] using hh
        have hcEq := hJc 0 y hy z hz (by
          simpa [Section4.regularize, Function.comp_def] using
            congrArg (fun t => t ∘ Fin.natAdd (n + 1)) h_old) ht
        have hlEq : T.InLocus (Section4.regularize O y) ↔
            T.InLocus (Section4.regularize O z) := by
          have hy₀ : Section4.regularize O y ∈ A₀ := ⟨y, hy, rfl⟩
          have hz₀ : Section4.regularize O z ∈ A₀ := ⟨z, hz, rfl⟩
          have hp := congrArg (recordedPolydisc ℓ) he
          change recordedPolydisc ℓ (T.lift (Section4.regularize O y)).2 =
            recordedPolydisc ℓ (T.lift (Section4.regularize O z)).2 at hp
          rw [Section4.recordedPolydisc_lift hrec hy₀,
            Section4.recordedPolydisc_lift hrec hz₀] at hp
          simp only [Centripetal.InLocus, hp]
        by_cases hcy : T.Collapsed (Section4.regularize O y)
        · have htag' := (hcol y).mp hcy
          simp only [N, he, show (f z).2 tag = rv O 2 from he ▸ htag', ite_true]
          exact hcEq
        · have hn : (f y).2 tag ≠ rv O 2 := mt (hcol y).mpr hcy
          have hn' : (f z).2 tag ≠ rv O 2 := he ▸ hn
          have hcz := mt (hcol z).mp hn'
          have hkeep : k ∈ J₁ (f y).2 := by simpa only [hfmask, ite_eq_right hcy] using hk
          have hN₁ := hN₁eq _ (hyf y hy) _ (hyf z hz) hkeep hr hv
          have hshift (w : Point[n, r]) (hw : ¬ T.Collapsed (Section4.regularize O w)) :
              w.1 k - (f w).1 k =
                if T.InLocus (Section4.regularize O w) then c 0 w else 0 := by
            have hcoord' : T.coord = k := rfl
            simp only [f, Function.comp_apply, ← hcoord', Centripetal.lift, Function.update_self,
              ite_eq_right hw]
            rw [show (Section4.regularize O w).1 T.coord = w.1 T.coord from rfl, sub_sub_cancel]
            change (if T.InLocus (Section4.regularize O w) then
              regularizedCenter c 0 (Section4.regularize O w) else 0) = _
            rw [Section4.regularizedCenter_apply]
          simp only [N, ite_eq_right hn, ite_eq_right hn', hN₁, hshift y hcy, hshift z hcz,
            hlEq, hcEq]

end IntegrationTCVF.Section4
