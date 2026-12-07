module

public import TCVFSection4.LiftFactorizationPaperRecursion
import all TCVFSection4.DiamondIsoLift
import TCVFSection4.LiftRegularLocus

/-!
# Lemma 4.24 · Affine lifts over lower-dimensional RV sets

An injective coordinate projection supplies the active field coordinates. Affine
updates in the remaining coordinates achieve the prescribed Jacobian wherever the
active lift and the affine coefficients are regular. The excluded RV tags have
dimension strictly below the number of active coordinates.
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

local notation "FieldGraph(" S ", " f ")" =>
  MixedPred (O := O) (J := L) (P := P) S (R := Empty)
    (fun v _ => v ∘ Sum.inr = f (v ∘ Sum.inl))

local notation "MixedOver(" S ")" => MixedPred (O := O) (J := L) (P := P) S

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.24**, projected case. The affine lift with the prescribed Jacobian factors
into differentiable relatively unary paths on the complement of a smaller set of RV tags. -/
theorem exists_paper_projected_lift {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {J : Type} [Finite J] (D : Set (J → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (J → O.ValueGroupˣ) × (J → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    (hregular : IntegrationTCVF.Section4.PointwiseRegularPieceProperty (S := S) (k := k)) :
    IntegrationTCVF.Section4.PointwiseProjectedPathProperty (S := S) (k := k) := by
  classical
  intro d m e f j₀ U V hU hV hUnz hVnz hp hq Φ hΦb hΦ ω σ hωnz hσnz hω hσ hΓ
  let p (u : Fin k → RV0 O) := u ∘ e ∘ Sum.inl
  let q (v : Fin k → RV0 O) := v ∘ f ∘ Sum.inl
  let A := p '' U
  let C := q '' V
  let pu := hp.bijOn_image.equiv p
  let iu (x : Fin d → RV0 O) : Fin k → RV0 O :=
    if h : x ∈ A then (pu.symm ⟨x, h⟩).val else 0
  have hiu : LeftInvOn iu p U := fun u hu => by
    rw [show iu (p u) = (pu.symm ⟨p u, mem_image_of_mem p hu⟩).val from
      dite_eq_left (mem_image_of_mem p hu)]
    exact congrArg Subtype.val (pu.symm_apply_apply ⟨u, hu⟩)
  let Ψ := q ∘ Φ ∘ iu
  have hΨu (u) (hu : u ∈ U) : Ψ (p u) = q (Φ u) := by simp [Ψ, hiu hu]
  have hΨ :=
    IntegrationTCVF.Section4.projected_tuple_graph hΦ (e ∘ Sum.inl)
      (Sum.inr ∘ f ∘ Sum.inl) Ψ hΨu
  have hip : LeftInvOn p iu A := by
    rintro _ ⟨u, hu, rfl⟩
    exact congrArg p (hiu hu)
  have hΨb : BijOn Ψ A C :=
    hq.bijOn_image.comp (hΦb.comp (hp.bijOn_image.symm ⟨hip, hiu⟩))
  have hA : isRVSet M₀ S A :=
    isRVSet_image_of_graph (IntegrationTCVF.Section4.isoLift_projection_graph _ hU)
  have hC : isRVSet M₀ S C :=
    isRVSet_image_of_graph (IntegrationTCVF.Section4.isoLift_projection_graph _ hV)
  have hAnz : ∀ x ∈ A, ∀ i, x i ≠ 0 :=
    fun _ ⟨u, hu, he⟩ i => he ▸ hUnz u hu (e (.inl i))
  have hCnz : ∀ x ∈ C, ∀ i, x i ≠ 0 :=
    fun _ ⟨v, hv, he⟩ i => he ▸ hVnz v hv (f (.inl i))
  have hΨdef :=
    (IntegrationTCVF.Section4.definable_tuple_graph
      (fun x : A => (hΨb.equiv Ψ x).val) Ψ (fun _ => rfl)).mpr hΨ
  obtain ⟨g, hg, hgl, hgb⟩ :=
    IntegrationTCVF.Section4.exists_definable_lift Lin Pin.minusOne Pin.fieldTerms hA hC hAnz
      hCnz (hΨb.equiv Ψ) hΨdef
  obtain ⟨B', hB', hB'd, N, hN, hNd, hγ⟩ :=
    IntegrationTCVF.Section4.exists_gammaJacobian_eq Idim laws tsmooth T separate rdi hF
      hA hC hAnz hCnz hΨb hΨ hg hgb (fun a ha => hgl a ha)

  let r₀ (x : Fin d → RV0 O) : Fin m → RV0 O := iu x ∘ e ∘ Sum.inr
  let s₀ (x : Fin d → RV0 O) : Fin m → RV0 O := Φ (iu x) ∘ f ∘ Sum.inr
  have hr₀ (u : Fin k → RV0 O) (hu : u ∈ U) :
      r₀ (p u) = u ∘ e ∘ Sum.inr := by simp only [r₀, hiu hu]
  have hs₀ (u : Fin k → RV0 O) (hu : u ∈ U) :
      s₀ (p u) = Φ u ∘ f ∘ Sum.inr := by simp only [s₀, hiu hu]
  obtain ⟨r, hr, hrrv⟩ := IntegrationTCVF.Section4.exists_definable_completion Lin hA r₀
    (IntegrationTCVF.Section4.projected_tuple_graph hΦ (e ∘ Sum.inl)
      (Sum.inl ∘ e ∘ Sum.inr) r₀ hr₀)
  obtain ⟨s, hs, hsrv⟩ := IntegrationTCVF.Section4.exists_definable_completion Lin hA s₀
    (IntegrationTCVF.Section4.projected_tuple_graph hΦ (e ∘ Sum.inl)
      (Sum.inr ∘ f ∘ Sum.inr) s₀ hs₀)
  have hrep {a : Fin d → K} {u : Fin k → RV0 O} (hu : u ∈ U) (ha : rv O ∘ a = p u) :
      (∀ j, rv O (r a j) = u (e (.inr j))) ∧
      (∀ j, rv O (s a j) = Φ u (f (.inr j))) := by
    have h : rv O ∘ a ∈ A := ha.symm ▸ mem_image_of_mem p hu
    exact ⟨fun j => congrFun (show rv O ∘ r a = u ∘ e ∘ Sum.inr by
      rw [hrrv a h, ha, hr₀ u hu]) j,
      fun j => congrFun (show rv O ∘ s a = Φ u ∘ f ∘ Sum.inr by
        rw [hsrv a h, ha, hs₀ u hu]) j⟩
  let sg := Equiv.Perm.sign (f.symm.trans e)
  let ε : K := ((sg : ℤ) : K)
  obtain ⟨hεbase, hεval, hεnz⟩ := IntegrationTCVF.Section4.isoLift_sign_spec Pin sg
  let weight (u : Fin k → RV0 O) : RV0 O :=
    (ω u * ∏ i, u (e (.inr i))) / (σ (Φ u) * ∏ i, Φ u (f (.inr i))) / rv O ε
  let w (x : Fin d → RV0 O) : Fin 1 → RV0 O := fun _ => weight (iu x)
  have hw (u : Fin k → RV0 O) (hu : u ∈ U) : w (p u) 0 = weight u := by
    simp only [w, hiu hu]
  have hwnz (u : Fin k → RV0 O) (hu : u ∈ U) : weight u ≠ 0 :=
    IntegrationTCVF.Section4.isoLift_adjusted_ne_zero e f u (Φ u) (hUnz u hu)
      (hVnz _ (hΦb.mapsTo hu)) (hωnz u hu) (hσnz _ (hΦb.mapsTo hu)) hεnz
  obtain ⟨Ew, hEw, hEwrv⟩ := IntegrationTCVF.Section4.exists_definable_completion Lin hA w
    (IntegrationTCVF.Section4.projected_weight_graph hΦ hΦb.mapsTo hω hσ e f hεbase w hw)
  obtain ⟨c₀, hc₀, hval₀, hcor⟩ :=
    IntegrationTCVF.Section4.exists_definable_unitSlope hF hg hEw
  let c (x : Fin d → K) (j : Fin m) := (s x j / r x j) * (if j = j₀ then c₀ x else 1)
  let b (x : Fin d → K) (j : Fin m) := s x j - c x j * r x j
  have hc : FieldGraph(S, c) :=
    IntegrationTCVF.Section4.mixedPred_correctedSlope hF j₀ hr hs hc₀
  have hb : FieldGraph(S, b) :=
    IntegrationTCVF.Section4.mixedPred_affineIntercept hF hr hs (c := c) hc
  have hscale (x : Fin d → K) (hx : rv O ∘ x ∈ A) (j : Fin m) :
      O.valuation (c x j) * O.valuation (r x j) = O.valuation (s x j) := by
    obtain ⟨u, hu, he⟩ := hx
    have hn : r x j ≠ 0 := (map_ne_zero (rv O)).mp ((hrep hu he.symm).1 j ▸ hUnz u hu _)
    have hv : O.valuation (r x j) ≠ 0 := (map_ne_zero O.valuation).mpr hn
    dsimp only [c]
    rw [map_mul, map_div₀, show O.valuation (if j = j₀ then c₀ x else 1) = 1 by
      split <;> simp [hval₀], mul_one, div_mul_cancel₀ _ hv]
  obtain ⟨hGb, hGrv⟩ :=
    IntegrationTCVF.Section4.affineLift_bijOn e f rfl rfl hq hUnz hVnz hΦb.mapsTo hgb
      (fun x u hu ha => (hgl x (ha.symm ▸ mem_image_of_mem p hu)).trans
        ((congrArg Ψ ha).trans (hΨu u hu)))
      r s c (fun _ _ hu ha => (hrep hu ha).1) (fun _ _ hu ha => (hrep hu ha).2) hscale

  obtain ⟨cval, hc0, hcval⟩ := IntegrationTCVF.Section4.exists_small_of_vfRegularity Idim.reg
  obtain ⟨Nc, hcdef, hcsmall, hcreg⟩ :=
    IntegrationTCVF.Section4.exists_pureField_smoothLocus Idim hF hc
  obtain ⟨Nb, hbdef, hbsmall, hbreg⟩ :=
    IntegrationTCVF.Section4.exists_pureField_smoothLocus Idim hF hb
  let N₀ : Set (Fin d → K) := {a | mixedPoint a (rv O ∘ a) ∈ N}
  let Ns : Fin 3 → Set (Fin d → K) := ![N₀, Nc, Nb]
  have hNs (j : Fin 3) : MixedOver(S) (fun a (_ : Empty → RV0 O) => a ∈ Ns j) := by
    fin_cases j <;>
      first | exact IntegrationTCVF.Section4.mixedPred_rv_diagonal hN | exact hcdef | exact hbdef
  have hNsi (j : Fin 3) : interior (Ns j) = ∅ := by
    fin_cases j <;>
      first | exact IntegrationTCVF.Section4.interior_rv_diagonal_eq_empty_of_vfDimLT hc0 hcval hNd
            | exact hcsmall | exact hbsmall
  obtain ⟨Y, hY, _, hYd, hYgood⟩ :=
    IntegrationTCVF.Section4.exists_rv_exception_of_field_family Lin laws hc0 hcval hA hAnz hB' hB'd
      Ns hNs hNsi
  obtain ⟨X, hX, _, hXd, n, Q, hQ, _, hQdisj, hQcover, hpath⟩ :=
    IntegrationTCVF.Section4.exists_regularPureUnary_lift_partition Idim Pin Lin laws hc0 hcval hA
      hAnz hg hgb
  let B : Set (Fin k → RV0 O) := {u | u ∈ U ∧ p u ∈ X ∪ Y}
  have hB : isRVSet M₀ S B := isRVSet_inter hU (isRVSet_precomp _ (hX.union hY))
  have hBd : RVDimLT O B d :=
    IntegrationTCVF.Section4.isoLift_projection_preimage_dim laws (e ∘ Sum.inl) hU
      (hX.union hY) hp (rvDimLT_union laws hX hY hXd hYd)
  let W := U \ B
  let Z := Φ '' W
  have hW : isRVSet M₀ S W := isRVSet_inter hU (isRVSet_compl hB)
  have hWΦ := IntegrationTCVF.Section4.restrict_tuple_graph hΦ hW sdiff_subset
  have hZ : isRVSet M₀ S Z := isRVSet_image_of_graph hWΦ
  have hZV : Z ⊆ V := (hΦb.mapsTo.mono_left sdiff_subset).image_subset
  refine ⟨B, hB, inter_subset_left, hBd, hW, hZ, ?_⟩
  let R (i : Fin n) := W ∩ p ⁻¹' Q i
  have hR i : isRVSet M₀ S (R i) := isRVSet_inter hW (isRVSet_precomp (e ∘ Sum.inl) (hQ i))
  have hRW (i) : R i ⊆ W := inter_subset_left
  have hRdisj : Pairwise fun i j => Disjoint (R i) (R j) := fun _ _ hij =>
    ((hQdisj hij).preimage p).mono inter_subset_right inter_subset_right
  have hPY (u : Fin k → RV0 O) (hu : u ∈ W) : p u ∈ A \ Y :=
    ⟨mem_image_of_mem p hu.1, fun h => hu.2 ⟨hu.1, Or.inr h⟩⟩
  have hRcover : ⋃ i, R i = W := by
    rw [show (⋃ i, R i) = W ∩ p ⁻¹' (⋃ i, Q i) by simp [R, preimage_iUnion, inter_iUnion],
      hQcover]
    exact inter_eq_left.mpr fun u hu => ⟨(hPY u hu).1, fun hx => hu.2 ⟨hu.1, Or.inl hx⟩⟩
  have hRΦ i := IntegrationTCVF.Section4.restrict_tuple_graph hWΦ (hR i) (hRW i)
  have hRi i := isRVSet_image_of_graph (hRΦ i)
  have hRZ (i) : Φ '' R i ⊆ Z := image_mono (hRW i)
  refine IntegrationTCVF.Section4.PointwiseLiftPartition.glue R hR hRW hRi hRZ hRdisj hRcover
    fun i => ?_
  have hRU : R i ⊆ U := (hRW i).trans sdiff_subset
  have hRV := (hRZ i).trans hZV
  have hpa (a : Fin k → K) (ha : rv O ∘ a ∈ R i) : rv O ∘ a ∘ e ∘ Sum.inl ∈ A \ Y :=
    hPY _ ha.1
  obtain ⟨Q', hQ', hQ'e⟩ := hpath i
  have hcnz (a : Fin k → K) (ha : rv O ∘ a ∈ R i) (j : Fin m) :
      c (a ∘ e ∘ Sum.inl) j ≠ 0 := by
    have hs0 : s (a ∘ e ∘ Sum.inl) j ≠ 0 :=
      (map_ne_zero (rv O)).mp ((hrep (hRU ha) rfl).2 j ▸ hVnz _ (hΦb.mapsTo (hRU ha)) _)
    intro hzero
    have hv := hscale (a ∘ e ∘ Sum.inl) (hpa a ha).1 j
    rw [hzero, map_zero, zero_mul] at hv
    exact (map_ne_zero O.valuation).mpr hs0 hv.symm
  obtain ⟨R', hR', he⟩ :=
    IntegrationTCVF.Section4.diamond_projected_path hF Pin e f (D := {a | rv O ∘ a ∈ R i})
      hQ' (fun _ ha => ha.2) hQ'e hc hb hcnz (fun a ha => by
        have hh := (hYgood (a ∘ e ∘ Sum.inl) (hpa a ha)).2
        obtain ⟨Dc, hDc⟩ := hcreg (a ∘ e ∘ Sum.inl) (hh 1)
        obtain ⟨Db, hDb⟩ := hbreg (a ∘ e ∘ Sum.inl) (hh 2)
        exact ⟨Dc, Db, hDc, hDb⟩)
  refine hregular (hR i) (hRi i)
    (fun u hu => hUnz u (hRU hu)) (fun v hv => hVnz v (hRV hv))
    (fun u hu => hωnz u (hRU hu)) (fun v hv => hσnz v (hRV hv))
    (IntegrationTCVF.Section4.restrict_volume_graph hω (hR i) hRU)
    (IntegrationTCVF.Section4.restrict_volume_graph hσ (hRi i) hRV)
    (hΦb.injOn.mono hRU).bijOn_image (hRΦ i)
    (IntegrationTCVF.Section4.bijOn_lift_image hΦb hGb hGrv hRU)
    (fun a ha => hGrv a (hRU ha)) ?_ hR' he
  intro a ha J hJ
  let x := a ∘ e ∘ Sum.inl
  let u := rv O ∘ a
  have hx := (hpa a ha).1
  have hYN := hYgood x (hpa a ha)
  obtain ⟨j, hj, hdet⟩ := IntegrationTCVF.Section4.hasVFJacobianAt_affineLift e f g c b a hJ
  have hE : rv O (Ew x 0) = weight u := (congrFun (hEwrv x hx) 0).trans (hw u (hRU ha))
  have heval : O.valuation (Ew x 0) = absGammaJacobian O (p u) (q (Φ u)) := by
    rw [← unsignedValue_rv, hE]
    exact IntegrationTCVF.Section4.isoLift_unsignedValue_adjusted e f u (Φ u) (hUnz u (hRU ha))
      (hVnz _ (hΦb.mapsTo (hRU ha))) (hσnz _ (hΦb.mapsTo (hRU ha)))
      ((unsignedValue_rv O ε).trans hεval) (hΓ u (hRU ha))
  have hjval := hγ x hx hYN.1 (hYN.2 0) j hj
  change unsignedValue O (rv O j) = absGammaJacobian O (p u) (Ψ (p u)) at hjval
  rw [unsignedValue_rv, hΨu u (hRU ha)] at hjval
  have hce := hcor x j hj ((map_ne_zero (rv O)).mp (hE.symm ▸ hwnz u (hRU ha)))
    (hjval.trans heval.symm)
  have ⟨hrv, hsv⟩ := hrep (a := x) (u := u) (hRU ha) rfl
  refine IntegrationTCVF.Section4.correctedJacobian_weight j₀ (r x) (s x)
    (fun j => hrv j ▸ hUnz u (hRU ha) _) (fun j => hsv j ▸ hVnz _ (hΦb.mapsTo (hRU ha)) _)
    (hσnz _ (hΦb.mapsTo (hRU ha))) hεnz
    hdet hce (hE.trans ?_)
  simp only [weight, hrv, hsv]
  rfl

end IntegrationTCVF.Section4
