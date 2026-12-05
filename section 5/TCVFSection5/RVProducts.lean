module

public import TCVFSection3.PlusProductLevels
public import TCVFSection3.ExchangeRV
public import TCVFSection3.DoublyBoundedRV
import TCVFSection3.DegreeZeroCategories

/-!
# Products in the semigroups `K₊ μRV[k]`

The product of objects of `μRV` (Section 3's `MuRVObject.prod`) is compatible with isomorphisms,
cuts, empty objects, units and the product relation, in `μRV` and in `μRV^db`
(`muRVPlusProducts`, `muRVdbPlusProducts`). With Section 3's `GradedScissors.PlusProducts` this
identifies `K₊ μRV[*]` with `⊕_k K₊ μRV[k]`, which is how Section 5 reads `μI_sp[*] = ⊕_k μI_sp[k]`
(Definition 5.8, Lemma 5.9). These are the `RV`-valued counterparts of Section 3's
`muGammaRVPlusProducts` and `muGammaRVdbPlusProducts`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set
open Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language} [L.Structure K] [L.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rvJacobian_combine {k l : ℕ} (a c : Fin k → RV0 O) (b d : Fin l → RV0 O)
    (J J' : Residue O) :
    rvJacobian O (combine a b) (combine c d) (J * J') =
      rvJacobian O a c J * rvJacobian O b d J' := by
  simp only [rvJacobian, Fin.prod_univ_add, combine_castAdd, combine_natAdd,
    residueRV_mul]
  rw [mul_inv (α := RV0 O)]
  simp only [mul_assoc (G := RV0 O), mul_left_comm (G := RV0 O), mul_comm (G := RV0 O)]

/-! ### Products of morphisms -/

/-- **Products of isomorphisms.** Isomorphisms `F : U → U'` and `G : V → V'` of `μRV` give an
isomorphism `U × V → U' × V'`. -/
theorem MuRVObject.isomorphic_prod
    (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := L) O hO.out P))
    (sat : RVCountableSaturation S) {k l : ℕ} {U U' : MuRVObject M₀ S k}
    {V V' : MuRVObject M₀ S l} (F : FormedSet.RVHom M₀ S U.data U'.data)
    (G : FormedSet.RVHom M₀ S V.data V'.data) : (U.prod V).Isomorphic (U'.prod V') := by
  classical
  let Fe : U.carrier ≃ U'.carrier := F.toEquiv
  let Ge : V.carrier ≃ V'.carrier := G.toEquiv
  let H : (U.prod V).carrier ≃ (U'.prod V').carrier :=
    prodEquiv (U := U.toGamma) (U' := U'.toGamma) (V := V.toGamma) (V' := V'.toGamma) Fe Ge
  have hleft (x : (U.prod V).carrier) :
      RVObject.productLeft U'.toRVObject V'.toRVObject (H x) =
        Fe (RVObject.productLeft U.toRVObject V.toRVObject x) :=
    prodPoint_left (U := U.toGamma) (U' := U'.toGamma) (V := V.toGamma) (V' := V'.toGamma) Fe Ge x
  have hright (x : (U.prod V).carrier) :
      RVObject.productRight U'.toRVObject V'.toRVObject (H x) =
        Ge (RVObject.productRight U.toRVObject V.toRVObject x) :=
    prodPoint_right (U := U.toGamma) (U' := U'.toGamma) (V := V.toGamma) (V' := V'.toGamma) Fe Ge x
  have hlabel (x : (U.prod V).carrier) : (U'.prod V').label (H x) =
      combine (U'.label (Fe (RVObject.productLeft U.toRVObject V.toRVObject x)))
        (V'.label (Ge (RVObject.productRight U.toRVObject V.toRVObject x))) :=
    congrArg₂ combine (congrArg U'.label (hleft x)) (congrArg V'.label (hright x))
  -- the graph of `F × G`
  have hH : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : (U.prod V).carrier => (H x).val) := by
    have hFg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin U'.arity → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ (Fe x).val = w ∘ Sum.inr} := F.definable
    have hGg : isRVSet M₀ S {w : Fin V.arity ⊕ Fin V'.arity → RV0 O | ∃ x : V.carrier,
        x.val = w ∘ Sum.inl ∧ (Ge x).val = w ∘ Sum.inr} := G.definable
    let pF : Fin U.arity ⊕ Fin U'.arity → Fin (U.prod V).arity ⊕ Fin (U'.prod V').arity :=
      Sum.map (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
    let pG : Fin V.arity ⊕ Fin V'.arity → Fin (U.prod V).arity ⊕ Fin (U'.prod V').arity :=
      Sum.map (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) pF hFg)
      (isRVSet_precomp (M := M₀) (S := S) pG hGg)
    unfold isRVSet at h
    convert h using 1
    ext a
    change (∃ x : (U.prod V).carrier, x.val = a .rv ∘ Sum.inl ∧
        (H x).val = a .rv ∘ Sum.inr) ↔
      (∃ x : U.carrier, x.val = (a .rv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl ∧
        (Fe x).val = (a .rv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl) ∧
      (∃ y : V.carrier, y.val = (a .rv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr ∧
        (Ge y).val = (a .rv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr)
    constructor
    · rintro ⟨x, hx, hHx⟩
      refine ⟨⟨RVObject.productLeft U.toRVObject V.toRVObject x, ?_, ?_⟩,
        ⟨RVObject.productRight U.toRVObject V.toRVObject x, ?_, ?_⟩⟩
      · change x.val ∘ finSumFinEquiv ∘ Sum.inl = _
        rw [hx]
      · rw [← hHx, ← hleft x]
        rfl
      · change x.val ∘ finSumFinEquiv ∘ Sum.inr = _
        rw [hx]
      · rw [← hHx, ← hright x]
        rfl
    · rintro ⟨⟨x1, hx1, hF1⟩, ⟨y1, hy1, hG1⟩⟩
      have hmem : a .rv ∘ Sum.inl ∈ (U.prod V).carrier := ⟨hx1 ▸ x1.property, hy1 ▸ y1.property⟩
      refine ⟨⟨_, hmem⟩, rfl, ?_⟩
      have e1 : RVObject.productLeft U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩ = x1 :=
        Subtype.ext hx1.symm
      have e2 : RVObject.productRight U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩ = y1 :=
        Subtype.ext hy1.symm
      change combine (Fe (RVObject.productLeft U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩)).val
        (Ge (RVObject.productRight U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩)).val =
          a .rv ∘ Sum.inr
      rw [e1, e2, hF1, hG1]
      exact combine_split _
  -- the exceptional set
  obtain ⟨BF, hBF, hBFk, hgenF⟩ := F.generic
  obtain ⟨BG, hBG, hBGk, hgenG⟩ := G.generic
  let WF := restrictRVObject U.toRVObject (BF ∩ U.carrier) (isRVSet_inter hBF U.definable)
    inter_subset_right
  let WG := restrictRVObject V.toRVObject (BG ∩ V.carrier) (isRVSet_inter hBG V.definable)
    inter_subset_right
  let ImF : Set (Fin k → RV0 O) := range fun y : WF.carrier => (WF.label y : Fin k → RV0 O)
  let ImG : Set (Fin l → RV0 O) := range fun y : WG.carrier => (WG.label y : Fin l → RV0 O)
  have hImF : isRVSet M₀ S ImF := definable_range_of_rvGraph WF.label WF.graph
  have hImG : isRVSet M₀ S ImG := definable_range_of_rvGraph WG.label WG.graph
  have hImFk : RVDimLT O ImF k :=
    rvDimLT_label_range laws sat WF (RVDimLT.mono O hBFk inter_subset_left)
  have hImGk : RVDimLT O ImG l :=
    rvDimLT_label_range laws sat WG (RVDimLT.mono O hBGk inter_subset_left)
  let Z1 : Set (Fin (k + l) → RV0 O) := {s | s ∘ finSumFinEquiv ∘ Sum.inl ∈ ImF}
  let Z2 : Set (Fin (k + l) → RV0 O) := {s | s ∘ finSumFinEquiv ∘ Sum.inr ∈ ImG}
  have hZ1 : isRVSet M₀ S Z1 := isRVSet_precomp (M := M₀) (S := S) _ hImF
  have hZ2 : isRVSet M₀ S Z2 := isRVSet_precomp (M := M₀) (S := S) _ hImG
  have hZ1k : RVDimLT O Z1 (k + l) := rvDimLT_of_interior_eq_empty
    (interior_cylinder_left_eq_empty (interior_eq_empty_of_rvDimLT hImFk))
  have hZ2k : RVDimLT O Z2 (k + l) := rvDimLT_of_interior_eq_empty
    (interior_cylinder_right_eq_empty (interior_eq_empty_of_rvDimLT hImGk))
  have hZ : isRVSet M₀ S (Z1 ∪ Z2) := SortedDefinableOver.union hZ1 hZ2
  have hB := isRVSet_label_preimage (U.prod V).toRVObject hZ
  have hBk := rvDimLT_label_preimage_small laws sat (U.prod V).toRVObject hZ
    (rvDimLT_union laws hZ1 hZ2 hZ1k hZ2k)
  refine ⟨⟨H, hH, ⟨_, hB, hBk, fun (x : (U.prod V).carrier) hx => ?_⟩,
    fun (x : (U.prod V).carrier) => ?_⟩⟩
  · let xL := RVObject.productLeft U.toRVObject V.toRVObject x
    let xR := RVObject.productRight U.toRVObject V.toRVObject x
    have hlab : ((U.prod V).label x : Fin (k + l) → RV0 O) = combine (U.label xL) (V.label xR) :=
      rfl
    have hxL : xL.val ∉ BF := fun h => hx ⟨x.property, Or.inl (by
      change (U.prod V).label x ∘ finSumFinEquiv ∘ Sum.inl ∈ ImF
      rw [hlab, combine_comp_inl]
      exact ⟨⟨xL.val, h, xL.property⟩, rfl⟩)⟩
    have hxR : xR.val ∉ BG := fun h => hx ⟨x.property, Or.inr (by
      change (U.prod V).label x ∘ finSumFinEquiv ∘ Sum.inr ∈ ImG
      rw [hlab, combine_comp_inr]
      exact ⟨⟨xR.val, h, xR.property⟩, rfl⟩)⟩
    obtain ⟨JF, ⟨φ, DF, ⟨U0, V0, hU0, hV0, hu0, hv0, hmaps, hiff⟩, hpartF, hdetF⟩, hformF⟩ :=
      hgenF xL hxL
    obtain ⟨JG, ⟨ψ, DG, ⟨U1, V1, hU1, hV1, hu1, hv1, hmaps', hiff'⟩, hpartG, hdetG⟩, hformG⟩ :=
      hgenG xR hxR
    have hcL : Continuous fun s : Fin (k + l) → RV0 O => s ∘ finSumFinEquiv ∘ Sum.inl :=
      continuous_pi fun _ => continuous_apply _
    have hcR : Continuous fun s : Fin (k + l) → RV0 O => s ∘ finSumFinEquiv ∘ Sum.inr :=
      continuous_pi fun _ => continuous_apply _
    refine ⟨JF * JG, ⟨fun s => combine (φ (s ∘ finSumFinEquiv ∘ Sum.inl))
      (ψ (s ∘ finSumFinEquiv ∘ Sum.inr)),
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks DF 0 0 DG),
      ⟨{s | s ∘ finSumFinEquiv ∘ Sum.inl ∈ U0 ∧ s ∘ finSumFinEquiv ∘ Sum.inr ∈ U1},
        {t | t ∘ finSumFinEquiv ∘ Sum.inl ∈ V0 ∧ t ∘ finSumFinEquiv ∘ Sum.inr ∈ V1},
        (hU0.preimage hcL).inter (hU1.preimage hcR), (hV0.preimage hcL).inter (hV1.preimage hcR),
        ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · change (U.prod V).label x ∘ finSumFinEquiv ∘ Sum.inl ∈ U0 ∧
        (U.prod V).label x ∘ finSumFinEquiv ∘ Sum.inr ∈ U1
      rw [hlab, combine_comp_inl, combine_comp_inr]
      exact ⟨hu0, hu1⟩
    · change (U'.prod V').label (H x) ∘ finSumFinEquiv ∘ Sum.inl ∈ V0 ∧
        (U'.prod V').label (H x) ∘ finSumFinEquiv ∘ Sum.inr ∈ V1
      rw [hlabel, combine_comp_inl, combine_comp_inr]
      exact ⟨hv0, hv1⟩
    · intro s hs
      change combine (φ (s ∘ finSumFinEquiv ∘ Sum.inl)) (ψ (s ∘ finSumFinEquiv ∘ Sum.inr)) ∘
          finSumFinEquiv ∘ Sum.inl ∈ V0 ∧
        combine (φ (s ∘ finSumFinEquiv ∘ Sum.inl)) (ψ (s ∘ finSumFinEquiv ∘ Sum.inr)) ∘
          finSumFinEquiv ∘ Sum.inr ∈ V1
      rw [combine_comp_inl, combine_comp_inr]
      exact ⟨hmaps hs.1, hmaps' hs.2⟩
    · intro s hs t ht
      constructor
      · rintro ⟨z, hz⟩
        have hs' : (U.prod V).label z = s := congrArg Prod.fst hz
        have ht' : combine (U'.label (Fe (RVObject.productLeft U.toRVObject V.toRVObject z)))
            (V'.label (Ge (RVObject.productRight U.toRVObject V.toRVObject z))) = t :=
          (hlabel z).symm.trans (congrArg Prod.snd hz)
        have hzl : ((U.prod V).label z : Fin (k + l) → RV0 O) =
            combine (U.label (RVObject.productLeft U.toRVObject V.toRVObject z))
              (V.label (RVObject.productRight U.toRVObject V.toRVObject z)) := rfl
        rw [hzl] at hs'
        have h1 : t ∘ finSumFinEquiv ∘ Sum.inl = φ (s ∘ finSumFinEquiv ∘ Sum.inl) :=
          (hiff _ hs.1 _ ht.1).mp ⟨RVObject.productLeft U.toRVObject V.toRVObject z,
            Prod.ext (by rw [← hs', combine_comp_inl]; rfl)
              (by rw [← ht', combine_comp_inl]; rfl)⟩
        have h2 : t ∘ finSumFinEquiv ∘ Sum.inr = ψ (s ∘ finSumFinEquiv ∘ Sum.inr) :=
          (hiff' _ hs.2 _ ht.2).mp ⟨RVObject.productRight U.toRVObject V.toRVObject z,
            Prod.ext (by rw [← hs', combine_comp_inr]; rfl)
              (by rw [← ht', combine_comp_inr]; rfl)⟩
        rw [← combine_split t, h1, h2]
      · intro ht'
        obtain ⟨a, ha⟩ := (hiff _ hs.1 _ (hmaps hs.1)).mpr rfl
        obtain ⟨b, hb⟩ := (hiff' _ hs.2 _ (hmaps' hs.2)).mpr rfl
        let z : (U.prod V).carrier :=
          ⟨combine a.val b.val, combine_mem_productCarrier a.property b.property⟩
        have ezl : RVObject.productLeft U.toRVObject V.toRVObject z = a :=
          Subtype.ext (combine_comp_inl _ _)
        have ezr : RVObject.productRight U.toRVObject V.toRVObject z = b :=
          Subtype.ext (combine_comp_inr _ _)
        refine ⟨z, Prod.ext ?_ ?_⟩
        · change combine (U.label (RVObject.productLeft U.toRVObject V.toRVObject z))
            (V.label (RVObject.productRight U.toRVObject V.toRVObject z)) = s
          rw [ezl, ezr]
          have e1 : U.label a = s ∘ finSumFinEquiv ∘ Sum.inl := congrArg Prod.fst ha
          have e2 : V.label b = s ∘ finSumFinEquiv ∘ Sum.inr := congrArg Prod.fst hb
          rw [e1, e2, combine_split]
        · have e1 : U'.label (Fe a) = φ (s ∘ finSumFinEquiv ∘ Sum.inl) := congrArg Prod.snd ha
          have e2 : V'.label (Ge b) = ψ (s ∘ finSumFinEquiv ∘ Sum.inr) := congrArg Prod.snd hb
          refine (hlabel z).trans ?_
          rw [ezl, ezr, e1, e2]
          exact ht'.symm
    · change HasNormalizedPartials O _ (combine (U.label xL) (V.label xR)) _
      exact hasNormalizedPartials_combine hpartF hpartG
    · rw [det_blockDiag_reindex, hdetF, hdetG]
    · change U.form xL * V.form xR =
        (U'.prod V').form (H x) * rvJacobian O ((U.prod V).label x) ((U'.prod V').label (H x))
          (JF * JG)
      have hform : (U'.prod V').form (H x) = U'.form (Fe xL) * V'.form (Ge xR) :=
        congrArg₂ (· * ·) (congrArg U'.form (hleft x)) (congrArg V'.form (hright x))
      change U.form xL = U'.form (Fe xL) * rvJacobian O (U.label xL) (U'.label (Fe xL)) JF
        at hformF
      change V.form xR = V'.form (Ge xR) * rvJacobian O (V.label xR) (V'.label (Ge xR)) JG
        at hformG
      rw [hform, hlab, hlabel, rvJacobian_combine, hformF, hformG]
      exact mul_mul_mul_comm (G := RV0 O) _ _ _ _
  · let xL := RVObject.productLeft U.toRVObject V.toRVObject x
    let xR := RVObject.productRight U.toRVObject V.toRVObject x
    change unsignedValue O (U.form xL * V.form xR) =
      unsignedValue O (U'.form (RVObject.productLeft U'.toRVObject V'.toRVObject (H x)) *
        V'.form (RVObject.productRight U'.toRVObject V'.toRVObject (H x))) *
        absGammaJacobian O (combine (U.label xL) (V.label xR)) ((U'.prod V').label (H x))
    have hF : unsignedValue O (U.form xL) =
        unsignedValue O (U'.form (Fe xL)) * absGammaJacobian O (U.label xL) (U'.label (Fe xL)) :=
      F.everywhere xL
    have hG : unsignedValue O (V.form xR) =
        unsignedValue O (V'.form (Ge xR)) * absGammaJacobian O (V.label xR) (V'.label (Ge xR)) :=
      G.everywhere xR
    rw [hleft, hright, hlabel, absGammaJacobian_combine, map_mul, map_mul, hF, hG,
      mul_mul_mul_comm]

/-! ### Empty products and the unit -/

/-- The point with the volume form `1`. -/
@[expose]
def rvOnePoint : MuRVObject M₀ S 0 :=
  MuRVObject.point 1 one_mem_base rv_one_ne_zero

theorem rvOnePoint_isUnit : (muRV M₀ S).IsUnit (rvOnePoint (S := S)) :=
  ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun _ _ => funext fun i => i.elim0⟩,
    fun _ => rfl⟩

theorem prod_carrier_eq_empty_left {k l : ℕ} {U : MuRVObject M₀ S k}
    (V : MuRVObject M₀ S l) (h : U.carrier = ∅) : (U.prod V).carrier = ∅ :=
  eq_empty_of_forall_notMem fun w hw => by
    have h1 : w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.carrier := hw.1
    rw [h] at h1
    exact h1

theorem prod_carrier_eq_empty_right {k l : ℕ} (U : MuRVObject M₀ S k)
    {V : MuRVObject M₀ S l} (h : V.carrier = ∅) : (U.prod V).carrier = ∅ :=
  eq_empty_of_forall_notMem fun w hw => by
    have h2 : w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.carrier := hw.2
    rw [h] at h2
    exact h2

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := L) O hO.out P))
  (sat : RVCountableSaturation S)
include laws sat

/-! ### Cuts of products -/

/-- A cut of the second factor cuts the product. -/
theorem isCut_prod_right {k l : ℕ} (U : MuRVObject M₀ S k)
    {V V₁ V₂ : MuRVObject M₀ S l} (h : (muRV M₀ S).IsCut V V₁ V₂) :
    (muRV M₀ S).IsCut (U.prod V) (U.prod V₁) (U.prod V₂) := by
  obtain ⟨A, B, hA, hB, hAV, hBV, hAB, hcover, ⟨F⟩, ⟨G⟩⟩ := h
  obtain ⟨I⟩ := U.isomorphic_refl laws sat
  let VA := U.prod (V.restrict A hA hAV)
  let VB := U.prod (V.restrict B hB hBV)
  refine ⟨VA.carrier, VB.carrier, VA.definable, VB.definable,
    fun _ hw => ⟨hw.1, hAV hw.2⟩, fun _ hw => ⟨hw.1, hBV hw.2⟩, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ hwA hwB => Set.disjoint_left.mp hAB hwA.2 hwB.2
  · ext w
    change ((w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.carrier ∧ _ ∈ A) ∨
      (w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.carrier ∧ _ ∈ B)) ↔
      (w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.carrier ∧ _ ∈ V.carrier)
    rw [← hcover, Set.mem_union]
    tauto
  · exact MuRVObject.isomorphic_prod laws sat I F
  · exact MuRVObject.isomorphic_prod laws sat I G

/-- A cut of the first factor cuts the product. -/
theorem isCut_prod_left {k l : ℕ} {U U₁ U₂ : MuRVObject M₀ S k}
    (V : MuRVObject M₀ S l) (h : (muRV M₀ S).IsCut U U₁ U₂) :
    (muRV M₀ S).IsCut (U.prod V) (U₁.prod V) (U₂.prod V) := by
  obtain ⟨A, B, hA, hB, hAU, hBU, hAB, hcover, ⟨F⟩, ⟨G⟩⟩ := h
  obtain ⟨I⟩ := V.isomorphic_refl laws sat
  let UA := (U.restrict A hA hAU).prod V
  let UB := (U.restrict B hB hBU).prod V
  refine ⟨UA.carrier, UB.carrier, UA.definable, UB.definable,
    fun _ hw => ⟨hAU hw.1, hw.2⟩, fun _ hw => ⟨hBU hw.1, hw.2⟩, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ hwA hwB => Set.disjoint_left.mp hAB hwA.1 hwB.1
  · ext w
    change ((_ ∈ A ∧ w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.carrier) ∨
      (_ ∈ B ∧ w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.carrier)) ↔
      (_ ∈ U.carrier ∧ w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.carrier)
    rw [← hcover, Set.mem_union]
    tauto
  · exact MuRVObject.isomorphic_prod laws sat F I
  · exact MuRVObject.isomorphic_prod laws sat G I

/-! ### Units -/

omit laws sat in
/-- Every unit object is isomorphic to the point with the volume form `1`. -/
theorem isomorphic_rvOnePoint {U : MuRVObject M₀ S 0}
    (hU : (muRV M₀ S).IsUnit U) : U.Isomorphic (rvOnePoint (S := S)) := by
  obtain ⟨x, hx, hform⟩ := hU
  have hxU : x ∈ U.carrier := by
    rw [hx]
    rfl
  let F : U.carrier ≃ (rvOnePoint (S := S)).carrier :=
    { toFun := fun _ => ⟨Fin.elim0, mem_univ _⟩
      invFun := fun _ => ⟨x, hxU⟩
      left_inv := fun y => Subtype.ext (by
        have : y.val ∈ ({x} : Set _) := hx ▸ y.property
        exact this.symm)
      right_inv := fun y => Subtype.ext (funext fun i => i.elim0) }
  have hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun y : U.carrier => (F y).val) := by
    have h := isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin (rvOnePoint (S := S)).arity) U.definable
    unfold isRVSet at h
    convert h using 1
    ext a
    constructor
    · rintro ⟨y, hy, -⟩
      show a .rv ∘ Sum.inl ∈ U.carrier
      rw [← hy]
      exact y.property
    · intro ha
      exact ⟨⟨_, ha⟩, rfl, funext fun i => i.elim0⟩
  exact MuRVObject.isomorphic_zero_iff.mpr ⟨F, hF, hform⟩

/-- The product `E × V` with the point `E` with the volume form `1` is isomorphic to `V`. -/
theorem isomorphic_rvOnePoint_prod {l : ℕ} (V : MuRVObject M₀ S l) :
    (((rvOnePoint (S := S)).prod V).relabel (finCongr (Nat.zero_add l))).Isomorphic V := by
  let τ : Fin V.arity ≃ Fin (0 + V.arity) := finCongr (Nat.zero_add _).symm
  have hcoord (x : Fin (0 + V.arity) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inr = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    all_goals (ext; simp [τ])
  refine MuRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ V.carrier) (hcoord x)
    exact ⟨fun h => e.mp h.2, fun h => ⟨mem_univ _, e.mpr h⟩⟩
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ : V.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.2⟩ := Subtype.ext (hcoord x.val)
    funext i
    change V.label ⟨x.val ∘ τ, _⟩ i = Sum.elim (fun j : Fin 0 => j.elim0)
      (V.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩)
      (finSumFinEquiv.symm ((finCongr (Nat.zero_add l)).symm i))
    rw [finSumFinEquiv_symm_zero_add, Equiv.apply_symm_apply, Sum.elim_inr, hx]
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ : V.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.2⟩ := Subtype.ext (hcoord x.val)
    change (1 : RV0 O) * V.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ =
      V.form ⟨x.val ∘ τ, _⟩ * residueRV O (((Equiv.Perm.sign 1 : ℤˣ) : ℤ) : Residue O)
    rw [hx, residueRV_sign_one, one_mul (_ : RV0 O), mul_one (_ : RV0 O)]

/-- The product `V × E` with the point `E` with the volume form `1` is isomorphic to `V`. -/
theorem isomorphic_prod_rvOnePoint {k : ℕ} (U : MuRVObject M₀ S k) :
    ((U.prod (rvOnePoint (S := S))).relabel (finCongr (Nat.add_zero k))).Isomorphic U := by
  let τ : Fin U.arity ≃ Fin (U.arity + 0) := finCongr (Nat.add_zero _).symm
  have hcoord (x : Fin (U.arity + 0) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inl = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
  refine MuRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ U.carrier) (hcoord x)
    exact ⟨fun h => e.mp h.1, fun h => ⟨e.mpr h, mem_univ _⟩⟩
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ : U.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.1⟩ := Subtype.ext (hcoord x.val)
    funext i
    change U.label ⟨x.val ∘ τ, _⟩ i = Sum.elim
      (U.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩) (fun j : Fin 0 => j.elim0)
      (finSumFinEquiv.symm ((finCongr (Nat.add_zero k)).symm i))
    rw [finSumFinEquiv_symm_add_zero, Sum.elim_inl, hx]
    rfl
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ : U.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.1⟩ := Subtype.ext (hcoord x.val)
    change U.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ * (1 : RV0 O) =
      U.form ⟨x.val ∘ τ, _⟩ * residueRV O (((Equiv.Perm.sign 1 : ℤˣ) : ℤ) : Residue O)
    rw [hx, residueRV_sign_one, mul_one (_ : RV0 O)]

/-! ### Associativity -/

/-- `(U × V) × X` is isomorphic to `U × (V × X)`. -/
theorem isomorphic_prod_assoc {k l m : ℕ} (U : MuRVObject M₀ S k)
    (V : MuRVObject M₀ S l) (X : MuRVObject M₀ S m) :
    (((U.prod V).prod X).relabel (finCongr (Nat.add_assoc k l m))).Isomorphic
      (U.prod (V.prod X)) := by
  let τ : Fin (U.arity + (V.arity + X.arity)) ≃ Fin (U.arity + V.arity + X.arity) :=
    finCongr (Nat.add_assoc _ _ _).symm
  have h1 (x : Fin (U.arity + V.arity + X.arity) → RV0 O) :
      (x ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl =
        (x ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl := by
    funext i
    simp only [Function.comp_apply]
    congr 1
  have h2 (x : Fin (U.arity + V.arity + X.arity) → RV0 O) :
      ((x ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl =
        (x ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr := by
    funext i
    simp only [Function.comp_apply]
    congr 1
  have h3 (x : Fin (U.arity + V.arity + X.arity) → RV0 O) :
      ((x ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr =
        x ∘ finSumFinEquiv ∘ Sum.inr := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    all_goals (ext; simp [τ, Nat.add_assoc])
  refine MuRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · constructor
    · rintro ⟨⟨hU, hV⟩, hX⟩
      exact ⟨(h1 x).symm ▸ hU, (h2 x).symm ▸ hV, (h3 x).symm ▸ hX⟩
    · rintro ⟨hU, hV, hX⟩
      exact ⟨⟨h1 x ▸ hU, h2 x ▸ hV⟩, h3 x ▸ hX⟩
  · have eU : (⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, (h1 x.val).symm ▸ x.property.1.1⟩ :
        U.carrier) = ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl,
          x.property.1.1⟩ := Subtype.ext (h1 x.val)
    have eV : (⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl,
        (h2 x.val).symm ▸ x.property.1.2⟩ : V.carrier) =
        ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr, x.property.1.2⟩ :=
      Subtype.ext (h2 x.val)
    have eX : (⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr,
        (h3 x.val).symm ▸ x.property.2⟩ : X.carrier) =
        ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ := Subtype.ext (h3 x.val)
    funext i
    change combine (U.label ⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, _⟩)
        (combine (V.label ⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl, _⟩)
          (X.label ⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr, _⟩)) i =
      combine (combine
          (U.label ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl,
            x.property.1.1⟩)
          (V.label ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr,
            x.property.1.2⟩))
        (X.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩)
        ((finCongr (Nat.add_assoc k l m)).symm i)
    rw [combine_assoc, eU, eV, eX]
  · have eU : (⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, (h1 x.val).symm ▸ x.property.1.1⟩ :
        U.carrier) = ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl,
          x.property.1.1⟩ := Subtype.ext (h1 x.val)
    have eV : (⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl,
        (h2 x.val).symm ▸ x.property.1.2⟩ : V.carrier) =
        ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr, x.property.1.2⟩ :=
      Subtype.ext (h2 x.val)
    have eX : (⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr,
        (h3 x.val).symm ▸ x.property.2⟩ : X.carrier) =
        ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ := Subtype.ext (h3 x.val)
    change U.form ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl,
          x.property.1.1⟩ *
        V.form ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr, x.property.1.2⟩ *
        X.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ =
      U.form ⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, _⟩ *
        (V.form ⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl, _⟩ *
          X.form ⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr, _⟩) *
        residueRV O (((Equiv.Perm.sign 1 : ℤˣ) : ℤ) : Residue O)
    rw [eU, eV, eX, residueRV_sign_one, mul_one (_ : RV0 O), mul_assoc (G := RV0 O)]

omit laws sat in
/-- In `μRV`, an object moved to an equal degree is isomorphic to every object to which the
object with its label composed with the cast is isomorphic. -/
theorem iso_objCast_muRV {m n : ℕ} (h : m = n) (W : (muRV M₀ S).Obj m)
    (V : (muRV M₀ S).Obj n) (hW : (W.relabel (finCongr h)).Isomorphic V) :
    (muRV M₀ S).Iso (GradedScissors.objCast h W) V := by
  subst h
  exact hW

omit laws sat in
/-- The products of `μRV`, for the semigroups `K₊ μRV[k]`. -/
@[expose]
def muRVPlusProducts (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S) :
    (muRV M₀ S).PlusProducts where
  prod U V := U.prod V
  isProduct U V := MuRVObject.isomorphic_refl laws sat (U.prod V)
  unit := rvOnePoint
  isUnit := rvOnePoint_isUnit
  iso_left V h := by
    obtain ⟨F⟩ := h
    obtain ⟨G⟩ := MuRVObject.isomorphic_refl laws sat V
    exact GradedScissors.lpcls_eq_of_iso (MuRVObject.isomorphic_prod laws sat F G)
  iso_right {k l} U {V V'} h := by
    obtain ⟨F⟩ := MuRVObject.isomorphic_refl laws sat U
    obtain ⟨G⟩ := h
    exact GradedScissors.lpcls_eq_of_iso (MuRVObject.isomorphic_prod laws sat F G)
  cut_left V h := GradedScissors.lpcls_eq_add (isCut_prod_left laws sat V h)
  cut_right {k l} U {V V₁ V₂} h := GradedScissors.lpcls_eq_add (isCut_prod_right laws sat U h)
  empty_left V h := GradedScissors.lpcls_eq_zero (prod_carrier_eq_empty_left V h)
  empty_right {k l} U {V} h :=
    GradedScissors.lpcls_eq_zero (prod_carrier_eq_empty_right U h)
  unit_left {l E} V hE := by
    obtain ⟨F⟩ := isomorphic_rvOnePoint hE
    obtain ⟨I⟩ := MuRVObject.isomorphic_refl laws sat V
    have h1 : (muRV M₀ S).Iso (GradedScissors.objCast (Nat.zero_add l) (E.prod V))
        (GradedScissors.objCast (Nat.zero_add l) (rvOnePoint.prod V)) :=
      GradedScissors.iso_objCast (C := muRV M₀ S) _
        (MuRVObject.isomorphic_prod laws sat F I)
    have h2 : (muRV M₀ S).Iso (GradedScissors.objCast (Nat.zero_add l) (rvOnePoint.prod V)) V :=
      iso_objCast_muRV _ _ V (isomorphic_rvOnePoint_prod laws sat V)
    exact (GradedScissors.lpcls_eq_of_iso h1).trans (GradedScissors.lpcls_eq_of_iso h2)
  unit_right {k} U :=
    GradedScissors.lpcls_eq_of_iso
      (iso_objCast_muRV _ _ U (isomorphic_prod_rvOnePoint laws sat U))
  assoc {k l m U V W} X h := by
    obtain ⟨F⟩ := h
    obtain ⟨I⟩ := MuRVObject.isomorphic_refl laws sat X
    have h1 : (muRV M₀ S).Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ((U.prod V).prod X))
        (GradedScissors.objCast (Nat.add_assoc k l m) (W.prod X)) :=
      GradedScissors.iso_objCast (C := muRV M₀ S) _
        (MuRVObject.isomorphic_prod laws sat F I)
    have h2 : (muRV M₀ S).Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ((U.prod V).prod X)) (U.prod (V.prod X)) :=
      iso_objCast_muRV _ _ _ (isomorphic_prod_assoc laws sat U V X)
    exact (GradedScissors.lpcls_eq_of_iso h1).symm.trans (GradedScissors.lpcls_eq_of_iso h2)

omit laws sat in
theorem iso_objCast_muRV_full
    (Q : ∀ {k : ℕ}, MuRVObject M₀ S k → Prop)
    {m n : ℕ} (h : m = n) (W : ((muRV M₀ S).full Q).Obj m)
    (V : ((muRV M₀ S).full Q).Obj n) (hW : (W.1.relabel (finCongr h)).Isomorphic V.1) :
    ((muRV M₀ S).full Q).Iso (GradedScissors.objCast h W) V := by
  subst h
  exact hW

/-- The products for the semigroups `K₊` of a full subcategory of `μRV` that is closed under
products and contains the point with the volume form `1`. -/
@[expose]
def muRVFullPlusProducts
    (Q : ∀ {k : ℕ}, MuRVObject (canonicalStructure (L := L) O hO.out P) S k → Prop)
    (hprod : ∀ {k l : ℕ} {U : MuRVObject M₀ S k} {V : MuRVObject M₀ S l},
      Q U → Q V → Q (U.prod V))
    (hone : Q (rvOnePoint (S := S))) : ((muRV M₀ S).full Q).PlusProducts where
  prod U V := ⟨U.1.prod V.1, hprod U.2 V.2⟩
  isProduct U V := MuRVObject.isomorphic_refl laws sat (U.1.prod V.1)
  unit := ⟨rvOnePoint, hone⟩
  isUnit := rvOnePoint_isUnit
  iso_left V h := by
    obtain ⟨F⟩ := h
    obtain ⟨G⟩ := MuRVObject.isomorphic_refl laws sat V.1
    exact GradedScissors.lpcls_eq_of_iso (MuRVObject.isomorphic_prod laws sat F G)
  iso_right {k l} U {V V'} h := by
    obtain ⟨F⟩ := MuRVObject.isomorphic_refl laws sat U.1
    obtain ⟨G⟩ := h
    exact GradedScissors.lpcls_eq_of_iso (MuRVObject.isomorphic_prod laws sat F G)
  cut_left V h := GradedScissors.lpcls_eq_add (isCut_prod_left laws sat V.1 h)
  cut_right {k l} U {V V₁ V₂} h := GradedScissors.lpcls_eq_add (isCut_prod_right laws sat U.1 h)
  empty_left V h :=
    GradedScissors.lpcls_eq_zero (prod_carrier_eq_empty_left V.1 h)
  empty_right {k l} U {V} h :=
    GradedScissors.lpcls_eq_zero (prod_carrier_eq_empty_right U.1 h)
  unit_left {l E} V hE := by
    let C := (muRV M₀ S).full Q
    obtain ⟨F⟩ := isomorphic_rvOnePoint hE
    obtain ⟨I⟩ := MuRVObject.isomorphic_refl laws sat V.1
    have h1 : C.Iso (GradedScissors.objCast (Nat.zero_add l) ⟨E.1.prod V.1, hprod E.2 V.2⟩)
        (GradedScissors.objCast (Nat.zero_add l) ⟨rvOnePoint.prod V.1, hprod hone V.2⟩) :=
      GradedScissors.iso_objCast (C := C) _ (MuRVObject.isomorphic_prod laws sat F I)
    have h2 : C.Iso (GradedScissors.objCast (Nat.zero_add l) ⟨rvOnePoint.prod V.1, hprod hone V.2⟩)
        V :=
      iso_objCast_muRV_full Q _ ⟨rvOnePoint.prod V.1, hprod hone V.2⟩ V
        (isomorphic_rvOnePoint_prod laws sat V.1)
    exact (GradedScissors.lpcls_eq_of_iso h1).trans (GradedScissors.lpcls_eq_of_iso h2)
  unit_right {k} U :=
    GradedScissors.lpcls_eq_of_iso (iso_objCast_muRV_full Q _ ⟨U.1.prod rvOnePoint, hprod U.2 hone⟩ U
      (isomorphic_prod_rvOnePoint laws sat U.1))
  assoc {k l m U V W} X h := by
    let C := (muRV M₀ S).full Q
    obtain ⟨F⟩ := h
    obtain ⟨I⟩ := MuRVObject.isomorphic_refl laws sat X.1
    have h1 : C.Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩)
        (GradedScissors.objCast (Nat.add_assoc k l m) ⟨W.1.prod X.1, hprod W.2 X.2⟩) :=
      GradedScissors.iso_objCast (C := C) _ (MuRVObject.isomorphic_prod laws sat F I)
    have h2 : C.Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩)
        ⟨U.1.prod (V.1.prod X.1), hprod U.2 (hprod V.2 X.2)⟩ :=
      iso_objCast_muRV_full Q _ ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩
        ⟨U.1.prod (V.1.prod X.1), hprod U.2 (hprod V.2 X.2)⟩
        (isomorphic_prod_assoc laws sat U.1 V.1 X.1)
    exact (GradedScissors.lpcls_eq_of_iso h1).symm.trans (GradedScissors.lpcls_eq_of_iso h2)

omit laws sat in
/-- The products of `μRV^db`, for the semigroups `K₊ μRV^db[k]`. -/
@[expose]
def muRVdbPlusProducts (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S) :
    (muRVdb M₀ S).PlusProducts :=
  muRVFullPlusProducts laws sat (fun U => U.IsDoublyBounded)
    (fun {_ _ U V} hU hV => MuGammaRVObject.prod_isDoublyBounded
      (U := U.toGamma) (V := V.toGamma) hU hV)
    ⟨0, fun _ j => j.elim0⟩

end IntegrationTCVF.Section5
