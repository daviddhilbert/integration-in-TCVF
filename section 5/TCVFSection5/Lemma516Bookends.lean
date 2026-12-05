module

public import TCVFSection5.Lemma516Slices
public import Section5.NestedGeneratedBases

/-! The initial fibers and the endpoints of the measured contraction-run comparison. -/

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
attribute [local instance] Preorder.topology

variable {n m l k r s : ℕ}

private theorem mem_top_degree_iff (Q : RVLeObject M₀ S k) {t : Fin Q.arity → RV0 O} :
    t ∈ Q.degreeSet k ↔ ∃ h : t ∈ Q.carrier, ∀ i, Q.label ⟨t, h⟩ i ≠ 0 := by
  constructor
  · rintro ⟨h, hc⟩
    have he := (RVLeObject.support (Q.label ⟨t, h⟩)).eq_univ_of_card
      (hc.trans (Fintype.card_fin k).symm)
    exact ⟨h, fun i => RVLeObject.mem_support.mp (he.symm ▸ Finset.mem_univ i)⟩
  · rintro ⟨h, hn⟩
    exact ⟨h, by rw [RVLeObject.support_eq_univ hn, Finset.card_univ, Fintype.card_fin]⟩

private theorem top_label_eq (Q : RVLeObject M₀ S k) (x : (Q.component k).carrier) :
    (Q.component k).label x = Q.label ⟨x.val, x.property.1⟩ := by
  have hcard := x.property.2
  have hs := (RVLeObject.support (Q.label ⟨x.val, x.property.1⟩)).eq_univ_of_card
    (hcard.trans (Fintype.card_fin k).symm)
  have he := Finset.orderEmbOfFin_unique (f := id) hcard
    (fun i => hs.symm ▸ Finset.mem_univ i) strictMono_id
  exact congrArg (fun e : Fin k → Fin k => Q.label ⟨x.val, x.property.1⟩ ∘ e) he.symm

/-- Renumbering auxiliary tags leaves the top measured fiber isomorphic. -/
theorem retainedFiberComponent_reindex (A : Fam n k) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) (e : Fin r ≃ A.tags) (e' : Fin s ≃ A.tags)
    (j : A.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    (retainedFiberComponent A a e j nz k).Isomorphic (retainedFiberComponent A a e' j nz k) := by
  let U := retainedFiberLe A a e
  let V := retainedFiberLe A a e'
  let τ := e'.trans e.symm
  have he (t : Fin r → RV0 O) : (t ∘ τ) ∘ e'.symm = t ∘ e.symm := by
    funext z
    simp [τ]
  have hmem (t : Fin r → RV0 O) : t ∈ U.degreeSet k ↔ t ∘ τ ∈ V.degreeSet k := by
    refine (mem_top_degree_iff U).trans (Iff.trans ?_ (mem_top_degree_iff V).symm)
    change (∃ _ : (a, t ∘ e.symm) ∈ A.carrier, ∀ i, t (e.symm (A.select i)) ≠ 0) ↔
      ∃ _ : (a, (t ∘ τ) ∘ e'.symm) ∈ A.carrier, ∀ i, ((t ∘ τ) ∘ e'.symm) (A.select i) ≠ 0
    rw [he t]
    rfl
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ τ hmem 1 (fun x => ?_) (fun x => ?_)
  · let y : (V.component k).carrier := ⟨x.val ∘ τ, (hmem _).mp x.property⟩
    exact (top_label_eq V y).trans
      ((congrArg (· ∘ A.select) (he x.val)).trans (top_label_eq U x).symm)
  · rw [residueRV_sign_one]
    change x.val (e.symm j) = ((x.val ∘ τ) (e'.symm j)) * 1
    exact (congrFun (he x.val) j).symm.trans (mul_one (_ : RV0 O)).symm

private theorem fiberComponent_empty_of_notMem_projection (A : ContractionPair S n m k)
    {a : Fin n → K} (h : a ∉ Prod.fst '' A.carrier) :
    (A.fiberComponent a k).carrier = ∅ := by
  refine eq_empty_of_forall_notMem fun t ht => h ?_
  have hf : (a, t) ∈ A.graphFamily.carrier := ht.1
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨p, hp, congrArg Prod.fst he⟩

namespace ContractionPair

/-- Put the original pointwise comparison in the format used by the contraction-run induction. -/
theorem retainedFieldwiseComparison_of_fibers (A : ContractionPair S n m k) (B : ContractionPair S n l k)
    (kind : SpecialKind) (Ia : ∀ a : Fin n → K, ContractionComparisonInputs (baseAt S a))
    (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier,
      retainedRVComparison kind (A.fiberComponent a k) (B.fiberComponent a k))
    (dbA : kind = .proper → IsDoublyBoundedRV O (Prod.snd '' A.graphFamily.carrier))
    (dbB : kind = .proper → IsDoublyBoundedRV O (Prod.snd '' B.graphFamily.carrier)) :
    retainedFieldwiseComparison kind A.graphFamily B.graphFamily (Fin.last m) (Fin.last l)
      (fun _ hp => A.graphFamily_form_ne_zero hp) (fun _ hp => B.graphFamily_form_ne_zero hp) := by
  intro a r s eA eB
  let U := retainedFiberComponent A.graphFamily a eA (Fin.last m)
    (fun _ hp => A.graphFamily_form_ne_zero hp) k
  let V := retainedFiberComponent B.graphFamily a eB (Fin.last l)
    (fun _ hp => B.graphFamily_form_ne_zero hp) k
  let I := (Ia a).algebra
  have isoA : (A.fiberComponent a k).Isomorphic U := by
    rw [A.fiberComponent_eq_retainedFiberComponent]
    exact retainedFiberComponent_reindex A.graphFamily a I (Equiv.refl _) eA _ _
  have isoB : (B.fiberComponent a k).Isomorphic V := by
    rw [B.fiberComponent_eq_retainedFiberComponent]
    exact retainedFiberComponent_reindex B.graphFamily a I (Equiv.refl _) eB _ _
  have insert {W X : MuRVObject M₀ (baseAt S a) k} (iso : W.Isomorphic X) : Isp W X :=
    ⟨W, X, 0, 0, rfl, rfl, iso⟩
  cases kind with
  | pseudo =>
    have h : Isp (A.fiberComponent a k) (B.fiberComponent a k) := by
      by_cases ha : a ∈ Prod.fst '' A.carrier
      · exact fibers a ha
      · exact insert (isomorphic_of_empty (fiberComponent_empty_of_notMem_projection A ha)
          (fiberComponent_empty_of_notMem_projection B (projection ▸ ha)))
    exact corollary_5_7 I (GradedScissors.lpcls_eq_of_iso isoA)
      (GradedScissors.lpcls_eq_of_iso isoB) h
  | proper =>
    have hU : U.IsDoublyBounded := retainedFiberComponent_doublyBounded A.graphFamily a eA (Fin.last m)
      (fun _ hp => A.graphFamily_form_ne_zero hp) k (dbA rfl)
    have hV : V.IsDoublyBounded := retainedFiberComponent_doublyBounded B.graphFamily a eB (Fin.last l)
      (fun _ hp => B.graphFamily_form_ne_zero hp) k (dbB rfl)
    have hsA : (A.fiberComponent a k).IsDoublyBounded := by
      rw [A.fiberComponent_eq_retainedFiberComponent]
      exact retainedFiberComponent_doublyBounded A.graphFamily a (Equiv.refl _) (Fin.last m) _ k (dbA rfl)
    have hsB : (B.fiberComponent a k).IsDoublyBounded := by
      rw [B.fiberComponent_eq_retainedFiberComponent]
      exact retainedFiberComponent_doublyBounded B.graphFamily a (Equiv.refl _) (Fin.last l) _ k (dbB rfl)
    have h : IspDb ⟨A.fiberComponent a k, hsA⟩ ⟨B.fiberComponent a k, hsB⟩ := by
      by_cases ha : a ∈ Prod.fst '' A.carrier
      · obtain ⟨_, _, h⟩ := fibers a ha
        exact h
      · exact ⟨_, _, 0, 0, rfl, rfl, isomorphic_of_empty
          (fiberComponent_empty_of_notMem_projection A ha)
          (fiberComponent_empty_of_notMem_projection B (projection ▸ ha))⟩
    refine ⟨hU, hV, corollary_5_7_db I ?_ ?_ h⟩
    · exact GradedScissors.lpcls_eq_of_iso isoA
    · exact GradedScissors.lpcls_eq_of_iso isoB

end ContractionPair

end IntegrationTCVF.Section5
