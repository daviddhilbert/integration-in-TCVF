module

public import TCVFSection4.PaperSpecialPrepared

import all TCVFSection4.Proposition413Core

/-!
# Transport of centers for Proposition 4.13

Moving a source point inside its invariance polydisc leaves the displacement labels unchanged
when the precision controls the variation of the centers. This permits transferring centers
using a representative of the projected branch.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L} {n r s M : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" r "]" => ((Fin (n + 1) → K) × (Fin r → RV0 O))

attribute [local instance] Preorder.topology

set_option linter.unusedVariables false in
/-- **Proposition 4.13.** Replacing a center by another point of its invariance disc
preserves the truncated displacement label. -/
theorem truncRV_sub_center_eq {S : SortedSubstructure M₀}
    {d a c c' : K} (h : O.valuation (c' - c) < O.valuation d) :
    truncRV O d (a - c') = truncRV O d (a - c) := by
  have he : a - c' = (a - c) + (c - c') := by ring
  rw [he, Section4.truncRV_add_of_lt ((O.valuation.map_sub_swap c c') ▸ h)]

/-- **Proposition 4.13.** Agreement of the transported centers within the truncation
radius suffices for the head-pattern test on the image of a frozen tail chain. -/
theorem frozen_image_isCenterPullback_of_close {S : SortedSubstructure M₀}
    {H B : Set Pt[r]} (k : Fin (n + 1)) {d : K}
    {𝒞 : Set (Set Pt[r])} {f : Pt[r] → Pt[s]}
    (hf : IsSpecialCovariantFor S .proper (FrozenGood (k.val + 1)) H 𝒞 f)
    (hB : B ⊆ H) {c : Fin M → Pt[r] → K} {ĉ : Fin M → Pt[s] → K}
    (hclose : ∀ y ∈ H, ∀ j, O.valuation (ĉ j (f y) - c j y) < O.valuation d)
    (hdecide : ∀ (y : Pt[r]), y ∈ H → ∀ x x',
      (∀ j, truncRV O d (x - c j y) = truncRV O d (x' - c j y)) →
      ((Function.update y.1 k x, y.2) ∈ B ↔ (Function.update y.1 k x', y.2) ∈ B))
    (hpattern : ∀ ℓ : Fin M → RV0 O × RV0 O,
      rvHull O (f '' {y ∈ H | ∃ x, (Function.update y.1 k x, y.2) ∈ B ∧
        ∀ j, truncRV O d (x - c j y) = ℓ j}) =
      f '' {y ∈ H | ∃ x, (Function.update y.1 k x, y.2) ∈ B ∧
        ∀ j, truncRV O d (x - c j y) = ℓ j}) :
    IsCenterPullback k d ĉ (f '' B) := by
  rintro _ ⟨p, hp, rfl⟩ q' hpoly hlab
  let ℓ j := truncRV O d (p.1 k - c j p)
  have hpH := hB hp
  have hkeep y (hy : y ∈ H) : (f y).1 k = y.1 k :=
    (Section4.IsSpecialCovariantFor.frozen_agree hf).1 y hy k (Nat.lt_succ_self _)
  obtain ⟨q, ⟨hqH, x, hx, hxlab⟩, rfl⟩ := (hpattern ℓ).le
    ⟨f p, ⟨p, ⟨hpH, p.1 k, by simpa only [Function.update_eq_self, Prod.eta] using hp,
      fun _ => rfl⟩, rfl⟩, hpoly.symm⟩
  have hqx j : truncRV O d (q.1 k - c j q) = truncRV O d (x - c j q) := by
    rw [hxlab j]
    simpa only [hkeep _ hqH, hkeep _ hpH,
      Section4.truncRV_sub_center_eq (S := S) (hclose q hqH j),
      Section4.truncRV_sub_center_eq (S := S) (hclose p hpH j)] using hlab j
  refine ⟨q, ?_, rfl⟩
  simpa only [Function.update_eq_self, Prod.eta] using (hdecide q hqH (q.1 k) x hqx).mpr hx

set_option linter.unusedVariables false in
/-- **Proposition 4.13.** If image fibers of the original truncated center labels are
RV-pullbacks, centers transported within the truncation radius have the same label constancy. -/
theorem centersRVConst_of_close {S : SortedSubstructure M₀}
    {H : Set Pt[r]} {f : Pt[r] → Pt[s]} {d : K}
    {c : Fin M → Pt[r] → K} {ĉ : Fin M → Pt[s] → K}
    (hf : InjOn f H) (hclose : ∀ y ∈ H, ∀ j, O.valuation (ĉ j (f y) - c j y) < O.valuation d)
    (hpair : ∀ i j ℓ, rvHull O (f '' {y ∈ H | truncRV O d (c i y - c j y) = ℓ}) =
      f '' {y ∈ H | truncRV O d (c i y - c j y) = ℓ})
    (hzero : ∀ i ℓ, rvHull O (f '' {y ∈ H | truncRV O d (c i y) = ℓ}) =
      f '' {y ∈ H | truncRV O d (c i y) = ℓ}) :
    CentersRVConst d ĉ (f '' H) := by
  have h₁ y (hy : y ∈ H) i j :
      truncRV O d (ĉ i (f y) - ĉ j (f y)) = truncRV O d (c i y - c j y) := by
    have he : ĉ i (f y) - ĉ j (f y) =
        (c i y - c j y) + ((ĉ i (f y) - c i y) - (ĉ j (f y) - c j y)) := by ring
    rw [he, Section4.truncRV_add_of_lt (O.valuation.map_sub_lt (hclose y hy i) (hclose y hy j))]
  have h₂ y (hy : y ∈ H) i : truncRV O d (ĉ i (f y)) = truncRV O d (c i y) := by
    have he : ĉ i (f y) = c i y + (ĉ i (f y) - c i y) := by ring
    rw [he, Section4.truncRV_add_of_lt (hclose y hy i)]
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hpoly i j
  rw [h₁ y hy, h₁ z hz, h₂ y hy, h₂ z hz]
  exact ⟨label_eq_of_image_rvHull hf (hpair i j) hy hz hpoly,
    label_eq_of_image_rvHull hf (hzero i) hy hz hpoly⟩

/-- **Proposition 4.13.** A field-valued focus defined on fibers of a projection can be
extended by zero off the projected domain. -/
private theorem exists_projected_focus {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ} {A : Set Pt[r]}
    {c : Pt[r] → K}
    (hc : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
      (fun v t => (v ∘ Sum.inl, t) ∈ A ∧ v (Sum.inr ()) = c (v ∘ Sum.inl, t)))
    (he : ∀ y ∈ A, ∀ z ∈ A, y.2 = z.2 →
      (∀ i : Fin (n + 1), k ≤ i.val → y.1 i = z.1 i) → c y = c z) :
    ∃ d : Pt[r] → K, EqOn d c A ∧
      MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
        (fun v t => v (Sum.inr ()) = d (v ∘ Sum.inl, t)) ∧
      (∀ y z, y.2 = z.2 →
        (∀ i : Fin (n + 1), k ≤ i.val → y.1 i = z.1 i) → d y = d z) := by
  classical
  let rel (y : Pt[r]) (a : Fin (n + 1) → K) :=
    (a, y.2) ∈ A ∧ ∀ i : Fin (n + 1), k ≤ i.val → a i = y.1 i
  let d (y : Pt[r]) : K :=
    if h : ∃ a, rel y a then c (h.choose, y.2) else 0
  have hd y a (ha : rel y a) : d y = c (a, y.2) := by
    have hex : ∃ a, rel y a := ⟨a, ha⟩
    simp only [d, dite_eq_left hex]
    exact he _ hex.choose_spec.1 _ ha.1 rfl fun i hi =>
      (hex.choose_spec.2 i hi).trans (ha.2 i hi).symm
  have hrel : MixedPred (O := O) (J := L) (P := P) S
      (I := (Fin (n + 1) ⊕ Unit) ⊕ Fin (n + 1))
      (R := Fin r)
      (fun v t => rel (v ∘ Sum.inl ∘ Sum.inl, t) (v ∘ Sum.inr) ∧
        v (.inl (.inr ())) = c (v ∘ Sum.inr, t)) := by
    refine ((hc.comap (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) id).and
      (MixedPred.iInter fun i : {i : Fin (n + 1) // k ≤ i.val} =>
        MixedPred.eq_vf (Sum.inr i.val) (Sum.inl (Sum.inl i.val)))).congr ?_
    exact fun _ _ =>
      ⟨fun ⟨⟨ha, hc⟩, hb⟩ => ⟨⟨ha, fun i hi => hb ⟨i, hi⟩⟩, hc⟩,
        fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hc⟩, fun i => hb i.1 i.2⟩⟩
  have hgraph := hrel.exists_vf
  have hex : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1)) (R := Fin r) (fun v t => ∃ a, rel (v, t) a) :=
    hgraph.exists_vf.congr fun v t => by
      exact ⟨fun ⟨_, a, ha, _⟩ => ⟨a, ha⟩,
        fun ⟨a, ha⟩ => ⟨fun _ => c (a, t), a, ha, rfl⟩⟩
  refine ⟨d, fun y hy => hd y y.1 ⟨hy, fun _ _ => rfl⟩, ?_, ?_⟩
  · refine (hgraph.or ((hex.comap Sum.inl id).not.and
      (MixedPred.eq_zero hF (Sum.inr ())))).congr fun v t => ?_
    let y : Pt[r] := (v ∘ Sum.inl, t)
    by_cases h : ∃ a, rel y a
    · exact ⟨fun hw => by
        rcases hw with ⟨a, ha, hv⟩ | ⟨hn, _⟩
        · exact hv.trans (hd y a ha).symm
        · exact (hn h).elim,
        fun hv => Or.inl ⟨h.choose, h.choose_spec, hv.trans (hd y _ h.choose_spec)⟩⟩
    · have hz : d y = 0 := dite_eq_right h
      change (∃ a, rel y a ∧ v (.inr ()) = c (a, t)) ∨
        ((¬ ∃ a, rel y a) ∧ v (.inr ()) = 0) ↔ v (.inr ()) = d y
      rw [hz]
      refine ⟨fun hw => ?_, fun hv => Or.inr ⟨h, hv⟩⟩
      rcases hw with ⟨a, ha, _⟩ | ⟨_, hv⟩
      · exact (h ⟨a, ha⟩).elim
      · exact hv
  · intro y z ht hv
    have hr : rel y = rel z := funext fun a => propext <| by
      simp only [rel, ht]
      exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
        rw [hv i hi]
    simp only [d, hr, ht]

/-- **Proposition 4.13.** A definable representative of each projected tail, in the prescribed
source invariance class, gives continuous transported centers. -/
theorem exists_paper_transported_centers (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : Fin (n + 1)} {H : Set Pt[r]} {f : Pt[r] → Pt[s]}
    {𝒞 : Set (Set Pt[r])} {d : K}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hHi : IsProperInvariant O H) (hHdb : IsDoublyBoundedVF O (Prod.fst '' H))
    (hHpb : rvHull O H = H)
    (hf : IsSpecialCovariantFor S .proper (FrozenGood (k.val + 1)) H 𝒞 f)
    (hτ : ∃ τ : {i : Fin (n + 1) // i.val < k.val + 1} → Fin s, ∀ y ∈ H, ∀ i,
      (f y).2 (τ i) = rv O (y.1 i.1))
    {J : (Fin r → RV0 O) → Finset (Fin (n + 1))}
    {J' : (Fin s → RV0 O) → Finset (Fin (n + 1))}
    {N : Pt[r] → (Fin (n + 1) → K)}
    (hN : ∀ i, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
      (fun v t => (v ∘ Sum.inl, t) ∈ H ∧ v (Sum.inr ()) = N (v ∘ Sum.inl, t) i))
    (hNc : ∀ t, ContinuousOn (fun a => N (a, t)) (vfFiber H t))
    (hNmem : ∀ y ∈ H, (N y, y.2) ∈ H)
    (hNsync : ∀ y ∈ H, ∀ z ∈ H, (f y).2 = (f z).2 →
      (∀ i ∈ J' (f y).2, k < i → (f y).1 i = (f z).1 i) →
      ∀ i ∈ J y.2, k < i → N y i = N z i)
    {c : Fin M → Pt[r] → K}
    (hc : ∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
      (fun v t => v (Sum.inr ()) = c j (v ∘ Sum.inl, t)))
    (htail : ∀ j (y z : Pt[r]), y.2 = z.2 →
      (∀ i ∈ J y.2, k < i → y.1 i = z.1 i) → c j y = c j z)
    (hcont : ∀ j t, ContinuousOn (fun a => c j (a, t)) (vfFiber H t))
    (hclose : ∀ y ∈ H, ∀ j, O.valuation (c j (N y, y.2) - c j y) < O.valuation d) :
    ∃ ĉ : Fin M → Pt[s] → K,
      (∀ y ∈ H, ∀ j, ĉ j (f y) = c j (N y, y.2)) ∧
      (∀ y ∈ H, ∀ j, O.valuation (ĉ j (f y) - c j y) < O.valuation d) ∧
      (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin s)
        (fun v t => v (Sum.inr ()) = ĉ j (v ∘ Sum.inl, t))) ∧
      (∀ j (y z : Pt[s]), y.2 = z.2 →
        (∀ i : Fin (n + 1), k < i → y.1 i = z.1 i) → ĉ j y = ĉ j z) ∧
      (∀ j, ∀ y ∈ f '' H, ∀ z ∈ f '' H, y.2 = z.2 →
        (∀ i ∈ J' y.2, k < i → y.1 i = z.1 i) → ĉ j y = ĉ j z) ∧
      ∀ j t, ContinuousOn (fun a => ĉ j (a, t)) (vfFiber (f '' H) t) := by
  have hF := I.section2.terms
  obtain ⟨G, hGleft, _, hGdef, hGcont⟩ :=
    Section4.exists_tailInverse I hH hHi hHdb hHpb hf hτ
  obtain ⟨σ, hσ⟩ := Section4.IsSpecialCovariantFor.exists_rvIndex hf
  let R (y : Pt[s]) : Pt[r] := (G y, y.2 ∘ σ)
  have hR y (hy : y ∈ H) : R (f y) = y := Prod.ext (hGleft y hy) (hσ y hy)
  let a (j : Fin M) (y : Pt[s]) : K := c j (N (R y), (R y).2)
  have ha j y (hy : y ∈ H) : a j (f y) = c j (N y, y.2) := by simp only [a, hR y hy]
  have heq j : ∀ y ∈ f '' H, ∀ z ∈ f '' H, y.2 = z.2 →
      (∀ i ∈ J' y.2, k < i → y.1 i = z.1 i) → a j y = a j z := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hlabel hv
    rw [ha j y hy, ha j z hz]
    exact htail j _ _ (by rw [← hσ y hy, ← hσ z hz, hlabel]) (hNsync y hy z hz hlabel hv)
  have hac j t : ContinuousOn (fun v => a j (v, t)) (vfFiber (f '' H) t) := by
    have hmap : MapsTo (fun v => G (v, t)) (vfFiber (f '' H) t) (vfFiber H (t ∘ σ)) := by
      rintro v ⟨y, hy, he⟩
      change R (v, t) ∈ H
      rwa [← he, hR y hy]
    have hmap' : MapsTo (fun v => N (v, t ∘ σ)) (vfFiber H (t ∘ σ)) (vfFiber H (t ∘ σ)) :=
      fun v hv => hNmem (v, t ∘ σ) hv
    exact ((hcont j (t ∘ σ)).comp (hNc _) hmap').comp (hGcont t) hmap
  let V := Fin (n + 1) ⊕ Unit
  let W := (V ⊕ Fin (n + 1)) ⊕ Fin (n + 1)
  have hag j : MixedPred (O := O) (J := L) (P := P) S (I := V) (R := Fin s)
      (fun v t => (v ∘ Sum.inl, t) ∈ f '' H ∧ v (Sum.inr ()) = a j (v ∘ Sum.inl, t)) := by
    have hg : MixedPred (O := O) (J := L) (P := P) S (I := W) (R := Fin s) _ :=
      hGdef.comap (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) id
    have hn : MixedPred (O := O) (J := L) (P := P) S (I := W) (R := Fin s) _ :=
      MixedPred.iInter fun i => (hN i).comap
        (Sum.elim (Sum.inl ∘ Sum.inr) (fun _ => Sum.inr i)) σ
    have hfdef := Section4.IsSpecialCovariant.mixedPred_graph hF
      (Section4.IsSpecialCovariantFor.toSpecial hf) hH
    have himg := (Section4.mixedPred_image hfdef).comap (Sum.inl : Fin (n + 1) → V) id
    have hcx : MixedPred (O := O) (J := L) (P := P) S (I := W) (R := Fin s) _ :=
      (hc j).comap (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)) σ
    refine (himg.and ((hg.and (hn.and hcx)).exists_vf.exists_vf)).congr fun v t => ?_
    constructor
    · rintro ⟨himg, b, w, hg, hn, hv⟩
      change G (v ∘ Sum.inl, t) = b at hg
      change v (.inr ()) = c j (w, t ∘ σ) at hv
      have he : w = N (b, t ∘ σ) := funext fun i => (hn i).2
      rw [he, ← hg] at hv
      exact ⟨himg, hv⟩
    · rintro ⟨hv, he⟩
      let y := (v ∘ Sum.inl, t)
      have hm : R y ∈ H := by
        rcases hv with ⟨z, hz, hzy⟩
        change f z = y at hzy
        rwa [← hzy, hR z hz]
      exact ⟨hv, G y, N (R y), rfl, fun i => ⟨hm, rfl⟩, he⟩
  choose ĉ hĉ hĉdef hĉtail using fun j => exists_projected_focus hF (hag j)
    (k := k.val + 1) (fun y hy z hz ht hv => heq j y hy z hz ht
      (fun i _ hi => hv i (Nat.succ_le_of_lt hi)))
  have hleft y (hy : y ∈ H) j : ĉ j (f y) = c j (N y, y.2) :=
    (hĉ j (mem_image_of_mem _ hy)).trans (ha j y hy)
  refine ⟨ĉ, hleft, fun y hy j => hleft y hy j ▸ hclose y hy j, hĉdef, ?_, ?_, ?_⟩
  · exact fun j y z ht hv => hĉtail j y z ht (fun i hi => hv i (Nat.lt_of_succ_le hi))
  · intro j y hy z hz ht hv
    rw [hĉ j hy, hĉ j hz]
    exact heq j y hy z hz ht hv
  · exact fun j t => (hac j t).congr fun v hv => hĉ j hv

end IntegrationTCVF.Section4
