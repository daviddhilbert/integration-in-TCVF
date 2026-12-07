module

public import TCVFSection4.Proposition413PaperCenters
public import TCVFSection4.Proposition413PaperTargets
public import TCVFSection4.Proposition413PaperTransport
public import TCVFSection4.Proposition413PaperUnary

import all TCVFSection4.Proposition413Core
import all TCVFSection4.CenterPreparation
import all TCVFSection4.ChainContinuity

/-!
# The descending induction for Proposition 4.13

The induction prepares the coordinates from the last to the first. It transports the
invariance classes and keeps a representative of each projected branch close enough to the
original input to retain all the head-pattern tests.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L} {n r s : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" r "]" => ((Fin (n + 1) → K) × (Fin r → RV0 O))
local notation "Mask[" r "]" => ((Fin r → RV0 O) → Finset (Fin (n + 1)))

attribute [local instance] Preorder.topology

/-- **Proposition 4.13.** A descending certificate with a stronger step condition also
certifies the same chain with a weaker condition. -/
theorem IsDescendingSpecialOfLength.mono_good {S : SortedSubstructure M₀}
    {good good' : ∀ {t}, Centripetal O n t → Set Pt[t] → Prop}
    {ℓ : ℕ} {A : Set Pt[r]} {J : Pt[r] → Finset (Fin (n + 1))}
    {f : Pt[r] → Pt[s]} {J' : Pt[s] → Finset (Fin (n + 1))}
    (h : IsDescendingSpecialOfLength S .proper (@good) ℓ A J f J')
    (hle : ∀ {t} (T : Centripetal O n t) (B : Set Pt[t]), good T B → good' T B) :
    IsDescendingSpecialOfLength S .proper (@good') ℓ A J f J' := by
  induction h with
  | id B hB hj => exact .id B hB hj
  | regularize B hB hj => exact .regularize B hB hj
  | centripetal B T hT hdef hB hgood hd hj =>
    exact .centripetal B T hT hdef hB (hle T B hgood) hd hj
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | congr _ he hj ih => exact .congr ih he hj

private theorem mixedPred_paper_representative_comp {S : SortedSubstructure M₀}
    {A : Set Pt[r]} {f : Pt[r] → Pt[s]} {N : Pt[s] → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hN : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin s)
      (fun v t => (v ∘ Sum.inl, t) ∈ f '' A ∧ v (.inr ()) = N (v ∘ Sum.inl, t))) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
      (fun v t => (v ∘ Sum.inl, t) ∈ A ∧ v (.inr ()) = N (f (v ∘ Sum.inl, t))) := by
  refine ((hf.comap (Sum.map Sum.inl id) id).and
    (hN.comap (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) Sum.inr)).exists_mixed.congr ?_
  intro v t
  exact ⟨fun ⟨a, u, ⟨hy, he⟩, _, h⟩ => ⟨hy, he.symm ▸ h⟩,
    fun ⟨hy, h⟩ => ⟨(f (v ∘ Sum.inl, t)).1, (f (v ∘ Sum.inl, t)).2,
      ⟨hy, rfl⟩, ⟨_, hy, rfl⟩, h⟩⟩

open Classical in
/-- **Proposition 4.13.** On the prepared domain, the same descending map prepares each
target and restricts to every definable subset in the supplied invariance class. -/
theorem exists_paper_frozen_chain (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    (pts : BaseVFPoints S) {H : Set Pt[r]} {b : K} (hb : b ∈ S.carrier .vf)
    (tag : Fin (n + 1) → Fin r)
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hHi : IsProperInvariant O H) (hHdb : IsDoublyBoundedVF O (Prod.fst '' H))
    (hHpb : rvHull O H = H) :
    let J : Mask[r] := fun t => Finset.univ.filter (fun i => t (tag i) = rv O 1)
    (∀ y ∈ H, ∀ i ∉ J y.2, rv O (y.1 i) = rv O b) →
    ∀ j k : ℕ, j + k = n + 1 → ∀ ρ : K, ρ ∈ S.carrier .vf → ρ ≠ 0 →
      (∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber H t)) →
      (∀ y ∈ H, ∀ i, O.valuation ρ ≤ O.valuation (y.1 i)) →
      ∀ {ι : Type} [Finite ι] {p : ι → ℕ}
      (𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set Pt[r]),
      (∀ l, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r ⊕ Fin (p l))
        (fun v t => (v, t ∘ Sum.inl) ∈ 𝒜 l (t ∘ Sum.inr))) →
      (∀ l w, 𝒜 l w ∈ invClass O (O.valuation ρ) H) →
      (∀ l w y, y ∈ 𝒜 l w → ∀ z, polydiscRVMap O z = polydiscRVMap O y →
        (∀ i ∈ J y.2, k ≤ i.val → z.1 i = y.1 i) → z ∈ 𝒜 l w) →
      ∃ (s ℓ : ℕ) (f : Pt[r] → Pt[s]) (J' : Mask[s]) (ρ' : K)
      (N : Pt[r] → (Fin (n + 1) → K)),
        ρ' ∈ S.carrier .vf ∧ ρ' ≠ 0 ∧ O.valuation ρ' ≤ O.valuation ρ ∧
        IsSpecialCovariantFor S .proper (FrozenGood k) H (invClass O (O.valuation ρ) H) f ∧
        (∀ B ∈ invClass O (O.valuation ρ) H,
          MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B) →
          SpecialKind.Domain O .proper B →
          IsDescendingSpecialOfLength S .proper (fun {t} T A => FrozenGood k t A T)
            ℓ B (J ∘ Prod.snd) f (J' ∘ Prod.snd)) ∧
        (∀ B ∈ invClass O (O.valuation ρ) H, f '' B ∈ invClass O (O.valuation ρ') (f '' H)) ∧
        (∀ y ∈ f '' H, ∀ i, O.valuation ρ' ≤ O.valuation (y.1 i)) ∧
        rvHull O (f '' H) = f '' H ∧ (∀ l w, rvHull O (f '' 𝒜 l w) = f '' 𝒜 l w) ∧
        (∃ τ : {i : Fin (n + 1) // i.val < k} → Fin s, ∀ y ∈ H, ∀ i,
          (f y).2 (τ i) = rv O (y.1 i.1)) ∧
        (∀ y ∈ H, J' (f y).2 ⊆ J y.2 ∧
          ∀ i, i.val < k → (i ∈ J' (f y).2 ↔ i ∈ J y.2)) ∧
        (∀ i, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
          (fun v t => (v ∘ Sum.inl, t) ∈ H ∧ v (.inr ()) = N (v ∘ Sum.inl, t) i)) ∧
        (∀ t, ContinuousOn (fun a => N (a, t)) (vfFiber H t)) ∧
        (∀ y ∈ H, ∀ i, O.valuation (N y i - y.1 i) < O.valuation ρ) ∧
        (∀ y ∈ H, ∀ z ∈ H, (f y).2 = (f z).2 →
          (∀ i ∈ J' (f y).2, k ≤ i.val → (f y).1 i = (f z).1 i) →
          ∀ i ∈ J y.2, k ≤ i.val → N y i = N z i) := by
  classical
  have hF := I.section2.terms
  dsimp only
  let J : Mask[r] := fun t => Finset.univ.filter (fun i => t (tag i) = rv O 1)
  intro hdead j
  induction j with
  | zero =>
    intro k hk ρ hρ hρ0 _ hval ι _ p 𝒜 _ _ hC
    have he : k = n + 1 := by omega
    subst k
    have hρv : O.valuation ρ ≠ 0 := by simpa using hρ0
    refine ⟨_, 0, Section4.regularize O, J ∘ (· ∘ Fin.natAdd (n + 1)), ρ, Prod.fst,
      hρ, hρ0, le_rfl, .regularize _ _ ⟨hHi, hHdb, hHi.doublyBounded⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, fun _ => continuous_id.continuousOn, ?_, ?_⟩
    · intro B _ _ hB
      exact .regularize B hB (fun _ _ => by simp [J, Function.comp_def, Section4.regularize])
    · exact fun B hB => regularize_mem_invClass hρv hval hB
    · rintro _ ⟨y, hy, rfl⟩ i
      exact hval y hy i
    · exact Section4.rvHull_regularize hHpb
    · intro l w
      apply Section4.rvHull_regularize
      refine le_antisymm ?_ (subset_rvHull O _)
      rintro z ⟨y, hy, hp⟩
      exact hC l w y hy z hp.symm fun i _ hi => (not_le_of_gt i.isLt hi).elim
    · exact ⟨fun i => Fin.castAdd r i.1, fun _ _ i => Fin.append_left _ _ i.1⟩
    · intro y _
      simp [J, Function.comp_def, Section4.regularize]
    · exact fun i => (hH.comap Sum.inl id).and (MixedPred.eq_vf (Sum.inr ()) (Sum.inl i))
    · intro y _ i
      simpa using (zero_lt_iff.mpr hρv)
    · intro _ _ _ _ _ _ i _ hi
      exact (not_le_of_gt i.isLt hi).elim
  | succ j ih =>
    intro k hk ρ hρ hρ0 hInv hVal ι _ p 𝒜 h𝒜 h𝒜Inv h𝒜Cyl
    let kk : Fin (n + 1) := ⟨k, by omega⟩
    obtain ⟨M, c, hc, hcCont, hcTail, hcDead, hDecide⟩ :=
      Section4.exists_paper_frozen_centers I Pin (k := kk) hρ hρ0 hb tag hH hHpb hInv hVal
        hdead 𝒜 h𝒜 h𝒜Inv h𝒜Cyl
    obtain ⟨ρ₁, hρ₁, hρ₁0, hρ₁le, hClose⟩ :=
      Section4.exists_paper_frozen_center_radius I pts hH hHi hρ hρ0 hInv hc hcCont
    have hH₁ : H ∈ invClass O (O.valuation ρ₁) H :=
      Section4.invClass_mono_radius hρ₁le ⟨Subset.rfl, hInv⟩
    obtain ⟨s, l, f, J₁, ρ₂, N₁, hρ₂, hρ₂0, hρ₂le, hf, hfDesc, hfMap,
      hfVal, _, hfNew, hτ,
      hfMask, hN₁, hN₁c, hN₁close, hN₁sync⟩ :=
      ih (k + 1) (by omega) ρ₁ hρ₁ hρ₁0 hH₁.2 (fun y hy i => hρ₁le.trans (hVal y hy i))
        (Section4.paperFrozenTarget (S := S) O kk ρ H c 𝒜)
        (Section4.paperFrozenTarget_definable hF hH hρ hc h𝒜)
        (Section4.paperFrozenTarget_invariant hInv h𝒜Inv hρ0 hρ₁0 hρ₁le hClose)
        (fun l w y hy z hp hv => Section4.paperFrozenTarget_cylindrical
          (S := S) (J := J) (k := kk) (𝒜 := 𝒜) hHpb
          (fun i y z hr hv => hcTail i y z hv hr) h𝒜Cyl l w y hy z hp
          (fun i hi hik => hv i hi (Nat.succ_le_of_lt hik)))
    obtain ⟨hfPb, hLabels, hPattern⟩ := Section4.paperFrozenTarget_image_pullbacks f hfNew
    have hZero i a : rvHull O (f '' {y ∈ H | truncRV O ρ (c i y) = a}) =
        f '' {y ∈ H | truncRV O ρ (c i y) = a} := by
      simpa only [Section4.paperFrozenLabelTarget, Option.elim_none, sub_zero] using
        hLabels i none a
    have hN₁mem y (hy : y ∈ H) : (N₁ y, y.2) ∈ H :=
      (Section4.isInvariant_const_iff ((map_ne_zero _).mpr hρ₁0)).mp (hH₁.2 y.2) y.1 hy
        (mem_openPolydisc.mpr (hN₁close y hy))
    obtain ⟨ĉ, hĉleft, hĉclose, hĉ, hĉTail, hĉLive, hĉCont⟩ :=
      Section4.exists_paper_transported_centers I (k := kk) hH hHi hHdb hHpb hf hτ
        (J := J) (J' := J₁) hN₁ hN₁c hN₁mem
        (fun y hy z hz hr h i hi hik => hN₁sync y hy z hz hr
          (fun u hu huk => h u hu (Nat.lt_of_succ_le huk)) i hi (Nat.succ_le_of_lt hik))
        hc (fun i y z hr hv => hcTail i y z hv hr) hcCont
        (fun y hy i => (sameClass_iff ((map_ne_zero _).mpr hρ0)).mp
          (hClose y hy _ (hN₁mem y hy) (hN₁close y hy) i).symm)
    let A := f '' H
    have hfSpec := Section4.IsSpecialCovariantFor.toSpecial hf
    have hfGraph := Section4.IsSpecialCovariant.mixedPred_graph hF hfSpec hH
    have hA := Section4.mixedPred_image hfGraph
    obtain ⟨hAi, hAdb⟩ := Section4.IsSpecialCovariant.isProperInvariant_image I hfSpec hHi hHdb
    have hĉLabels := Section4.centersRVConst_of_close (S := S)
      (Section4.IsSpecialCovariant.injOn hfSpec) hĉclose (fun i j => hLabels i (some j)) hZero
    have hAPullback l w : IsCenterPullback kk ρ ĉ (f '' 𝒜 l w) :=
      Section4.frozen_image_isCenterPullback_of_close kk hf (h𝒜Inv l w).1 hĉclose
        (hDecide l w) (hPattern l w)
    have hĉDead : ∀ y ∈ A, kk ∉ J₁ y.2 →
        O.valuation (y.1 kk) < O.valuation ρ ∨ ∀ j, ĉ j y = 0 := by
      rintro _ ⟨y, hy, rfl⟩ hm
      have hl := (hfMask y hy).2 kk (Nat.lt_succ_self _)
      exact Or.inr (fun j => (hĉleft y hy j).trans (hcDead j _ (fun hj => hm (hl.mpr hj))))
    obtain ⟨t, m, g, J', ρ₃, hg, hgDesc, hρ₃, hρ₃0, hρ₃le, hgMap, hgVal,
      hgPb, hgTarget, hgFixed, hgMask, N₂, hN₂, hN₂c, hN₂close, hN₂sync⟩ :=
      Section4.exists_paper_center_chain I pts kk hρ hρ0 M A ρ₂ ĉ J₁ hA hAi hAdb hfPb
        hρ₂ hρ₂0 (hρ₂le.trans hρ₁le) (hfMap H hH₁).2 hfVal hĉ
        (fun i y z hv hr => hĉTail i y z hr hv) hĉCont hĉLabels hĉLive hĉDead
    obtain ⟨hgf, hgfMap, hgfτ⟩ := frozen_chain_comp hρ₁le hf hg hfMap hgMap hτ
    let N (y : Pt[r]) (i : Fin (n + 1)) := if i = kk then N₂ (f y) else N₁ y i
    have hkeep y (hy : y ∈ H) : (f y).1 kk = y.1 kk :=
      (Section4.IsSpecialCovariantFor.frozen_agree hf).1 y hy kk (Nat.lt_succ_self _)
    refine ⟨t, l + m, g ∘ f, J', ρ₃, N, hρ₃, hρ₃0, hρ₃le.trans (hρ₂le.trans hρ₁le),
      hgf, ?_, hgfMap, ?_, ?_, ?_, hgfτ, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB hBd hBdom
      have hB₁ := invClass_mono_radius hρ₁le hB
      have hfB := hfDesc B hB₁ hBd hBdom
      have hFB := Section4.mixedPred_image (Section4.IsSpecialCovariant.mixedPred_graph hF
        ⟨l, Section4.IsDescendingSpecialOfLength.toOfLength hfB⟩ hBd)
      obtain ⟨hBi, hBdb, _⟩ := hBdom
      obtain ⟨hfBi, hfBdb⟩ := Section4.IsSpecialCovariant.isProperInvariant_image I
        ⟨l, Section4.IsDescendingSpecialOfLength.toOfLength hfB⟩ hBi hBdb
      exact .comp (Section4.IsDescendingSpecialOfLength.mono_good hfB
        (fun _ _ h => ⟨Section4.Centripetal.FrozenBelow.mono h.1, h.2⟩))
        (hgDesc (f '' B) (hfMap B hB₁) hFB ⟨hfBi, hfBdb, hfBi.doublyBounded⟩)
    · simpa only [Set.image_comp] using hgVal
    · simpa only [Set.image_comp] using hgPb
    · intro u w
      simpa only [Set.image_comp] using
        hgTarget _ (image_mono (h𝒜Inv u w).1) (hAPullback u w)
    · intro y hy
      have hyA : f y ∈ A := ⟨y, hy, rfl⟩
      refine ⟨(hgMask _ hyA).1.trans (hfMask y hy).1, fun i hi => ?_⟩
      exact ((hgMask _ hyA).2 i (fun he => (not_lt_of_ge he.ge) hi)).trans
        ((hfMask y hy).2 i (Nat.lt_succ_of_lt hi))
    · intro i
      by_cases hi : i = kk
      · simpa only [N, ite_eq_left hi] using mixedPred_paper_representative_comp hfGraph hN₂
      · simpa only [N, ite_eq_right hi] using hN₁ i
    · intro u
      have hfcont := Section4.IsContSpecialCovariant.continuousOn_fiber I
        (Section4.IsSpecialCovariantFor.toCont hf fun _ _ _ h => h.2) hHi hHdb u
      let R (y : Pt[s]) : (Unit → K) × (Fin s → RV0 O) := (fun _ => N₂ y, y.2)
      have hgcont v : ContinuousOn (fun x => (R (x, v)).1) (vfFiber A v) ∧
          ∀ x ∈ vfFiber A v, ∀ᶠ x' in 𝓝[vfFiber A v] x, (R (x', v)).2 = (R (x, v)).2 :=
        ⟨continuousOn_pi.mpr fun _ => hN₂c v, fun _ _ => Eventually.of_forall fun _ => rfl⟩
      have hcomp := continuousOn_pi.mp (Section4.fiber_components_comp
        (g := R) hfcont hgcont).1 ()
      refine continuousOn_pi.mpr fun i => ?_
      by_cases hi : i = kk
      · simpa only [N, ite_eq_left hi, Function.comp_apply, R] using hcomp
      · simpa only [N, ite_eq_right hi] using (continuousOn_pi.mp (hN₁c u) i)
    · intro y hy i
      by_cases hi : i = kk
      · subst i
        simpa only [N, ite_eq_left rfl, ← hkeep y hy] using
          (hN₂close (f y) ⟨y, hy, rfl⟩).trans_le (hρ₂le.trans hρ₁le)
      · simpa only [N, ite_eq_right hi] using (hN₁close y hy i).trans_le hρ₁le
    · intro y hy z hz hlabel hlive i hi hik
      have hyA : f y ∈ A := ⟨y, hy, rfl⟩
      have hzA : f z ∈ A := ⟨z, hz, rfl⟩
      by_cases hie : i = kk
      · subst i
        simpa only [N, ite_eq_left rfl] using
          hN₂sync _ hyA _ hzA ((hfMask y hy).2 _ (Nat.lt_succ_self _)|>.mpr hi)
            hlabel (fun j hj hjk => hlive j hj hjk)
      · obtain ⟨σ, hσ⟩ := Section4.IsSpecialCovariantFor.exists_rvIndex hg
        have hmid : (f y).2 = (f z).2 := by
          rw [← hσ _ hyA, ← hσ _ hzA]
          exact congrArg (· ∘ σ) hlabel
        have ht : k + 1 ≤ i.val := Nat.succ_le_of_lt (lt_of_le_of_ne hik
          (fun he => hie (Fin.ext he.symm)))
        suffices N₁ y i = N₁ z i by simpa only [N, ite_eq_right hie]
        refine hN₁sync y hy z hz hmid (fun j hj hjk => ?_) i hi ht
        have hne : j ≠ kk := fun he => by subst j; exact (Nat.not_succ_le_self _ hjk)
        rw [← hgFixed _ hyA j hne, ← hgFixed _ hzA j hne]
        exact hlive j ((hgMask _ hyA).2 j hne |>.mpr hj) (Nat.le_of_succ_le hjk)

end IntegrationTCVF.Section4
