module

public import TCVFSection5.RVMorphisms
public import TCVFSection5.Blowups
public import TCVFSection5.Realization
public import TCVFSection4.NormalizedJacobianChain

/-!
# Composition and inverse of morphisms of `μRV[k]`; equal classes and isomorphic objects

The composite and the inverse of morphisms of `μRV[k]` are morphisms, by the chain and inverse
rules of normalized Jacobians (Section 4's `NormalizedJacobianChain`, off a definable set of smaller
`RV`-dimension). With the tagged sums of `Blowups.lean` and the gluing of `RVMorphisms.lean`, two
objects of `μRV[k]` (or of `μRV^db[k]`) have the same class in `K₊ μRV[k]` (or `K₊ μRV^db[k]`)
exactly when they are isomorphic.
-/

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
local notation "RV" => RV0 O

variable (S) in
/-- The hypotheses of the chain and inverse rules of normalized Jacobians (Section 4's
`rvDimLT_normalizedJacobianFailure`): those of `RVRegularityInputs`, Section 4's
`ResidueDifferentialInputs` (the first paper's Corollary 3.32), Section 3's one-variable mean
value theorem for the residue field, and interpreted ordered-field terms (Section 2's
`Section2Inputs.terms`), which Section 4 uses to define the exceptional sets. -/
structure RVAlgebraInputs extends RVRegularityInputs S where
  rdi : ResidueDifferentialInputs (L := L) O P
  pure : ResidueUnaryCalculus (L := L) O
  terms : OrderedFieldTerms L
  interpret : InterpretsOrderedFieldTerms (A := K) terms

private theorem isRVSet_jacobianChain {n : ℕ} {A B C : (Fin n → RV) → RV → Prop}
    (hA : isRVSet M₀ S {w : Fin n ⊕ Unit → RV | A (w ∘ Sum.inl) (w (.inr ()))})
    (hB : isRVSet M₀ S {w : Fin n ⊕ Unit → RV | B (w ∘ Sum.inl) (w (.inr ()))})
    (hC : isRVSet M₀ S {w : Fin n ⊕ Unit → RV | C (w ∘ Sum.inl) (w (.inr ()))}) :
    isRVSet M₀ S {x | ∃ a b, ∀ c, (A x c ↔ c = a) ∧ (B x c ↔ c = b) ∧
      (C x c ↔ c = b * a)} := by
  let J := (Fin n ⊕ Bool) ⊕ Unit
  let a : J := .inl (.inr false)
  let b : J := .inl (.inr true)
  let c : J := .inr ()
  let p : Fin n ⊕ Unit → J := Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => c)
  have iff_def {Q R : (J → RV) → Prop}
      (hQ : isRVSet M₀ S {w | Q w}) (hR : isRVSet M₀ S {w | R w}) :
      isRVSet M₀ S {w | Q w ↔ R w} := by
    convert isRVSet_inter (isRVSet_imp hQ hR) (isRVSet_imp hR hQ) using 1
    ext w
    exact ⟨fun h => ⟨h.mp, h.mpr⟩, fun h => ⟨h.1, h.2⟩⟩
  have h := isRVSet_project (I := Fin n) (J := Bool) <|
    isRVSet_forall (J := Unit) <|
      isRVSet_inter (iff_def (isRVSet_precomp p hA) (isRVSet_eq c a))
        (isRVSet_inter (iff_def (isRVSet_precomp p hB) (isRVSet_eq c b))
          (iff_def (isRVSet_precomp p hC) (isRVSet_mul b a c)))
  convert h using 1
  ext x
  change (∃ a b, ∀ c, (A x c ↔ c = a) ∧ (B x c ↔ c = b) ∧ (C x c ↔ c = b * a)) ↔
    ∃ z : Bool → RV, ∀ t : Unit → RV, (A x (t ()) ↔ t () = z false) ∧
      (B x (t ()) ↔ t () = z true) ∧ (C x (t ()) ↔ t () = z true * z false)
  exact ⟨fun ⟨a, b, h⟩ => ⟨fun i => if i then b else a, fun t => h (t ())⟩,
    fun ⟨z, h⟩ => ⟨z false, z true, fun c => h (fun _ => c)⟩⟩

/-- Away from a small definable set, the two normalized Jacobians and their composite are
uniquely determined and obey the chain rule. -/
theorem exists_small_normalizedJacobianChain (I : RVAlgebraInputs S)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T)
    {k : ℕ} {U V W : RVObject M₀ S k} (e : U.carrier ≃ V.carrier) (d : V.carrier ≃ W.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hd : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (d x).val)) :
    ∃ N : Set (Fin U.arity → RV), isRVSet M₀ S N ∧ RVDimLT O N k ∧
      ∀ x : U.carrier, x.val ∉ N → ∃ a b : Residue O, ∀ J,
        (HasNormalizedJacobian O (rvCorrespondence U V e) (U.label x) (V.label (e x)) J ↔ J = a) ∧
        (HasNormalizedJacobian O (rvCorrespondence V W d) (V.label (e x))
          (W.label (d (e x))) J ↔ J = b) ∧
        (HasNormalizedJacobian O (rvCorrespondence U W (d ∘ e)) (U.label x)
          (W.label (d (e x))) J ↔ J = b * a) := by
  let g := e.trans d
  have hg := definable_rvGraph_comp e d he hd
  let C₁ := rvCorrespondence U V e
  let C₂ := rvCorrespondence V W d
  let C₃ := rvCorrespondence U W g
  let A (z : Fin U.arity → RV) (t : RV) :=
    ∃ x : U.carrier, x.val = z ∧ NormalizedRVDet C₁ (U.label x) (V.label (e x)) t
  let B (z : Fin U.arity → RV) (t : RV) :=
    ∃ x : U.carrier, x.val = z ∧ NormalizedRVDet C₂ (V.label (e x)) (W.label (g x)) t
  let C (z : Fin U.arity → RV) (t : RV) :=
    ∃ x : U.carrier, x.val = z ∧ NormalizedRVDet C₃ (U.label x) (W.label (g x)) t
  have hA := isRVSet_on_equiv_label_comp U V e he
    (isRVSet_normalizedRVDet (isRVSet_rvCorrespondence U V e he) hT)
  have hB := isRVSet_on_equiv_label_comp (relabelBy U V e he) W g hg
    (isRVSet_normalizedRVDet (isRVSet_rvCorrespondence V W d hd) hT)
  have hC := isRVSet_on_equiv_label_comp U W g hg
    (isRVSet_normalizedRVDet (isRVSet_rvCorrespondence U W g hg) hT)
  let G := {x | ∃ a b, ∀ c, (A x c ↔ c = a) ∧ (B x c ↔ c = b) ∧ (C x c ↔ c = b * a)}
  have hG : isRVSet M₀ S G := isRVSet_jacobianChain hA hB hC
  let N := U.carrier \ G
  have hN : isRVSet M₀ S N := U.definable.inter (isRVSet_compl hG)
  have atTag (Q : U.carrier → Prop) (x : U.carrier) :
      (∃ y : U.carrier, y.val = x.val ∧ Q y) ↔ Q x :=
    ⟨fun ⟨y, hy, h⟩ => (Subtype.ext hy : y = x) ▸ h, fun h => ⟨x, rfl, h⟩⟩
  have hNdim : RVDimLT O N k := by
    apply rvDimLT_normalizedJacobianFailure I.laws I.sat I.tsmooth I.section_ I.separate
      I.rdi I.pure e d he hd hN inter_subset_left
    intro x hx D E hf hi hj _
    have det {u v : Fin k → RV} {X : Set ((Fin k → RV) × (Fin k → RV))} {M}
        (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (h : (u, v) ∈ X)
        (f : NormalizedRVLocalMap X u v M) (t : RV) :
        NormalizedRVDet X u v t ↔ t = residueRV O M.det := by
      rw [normalizedRVDet_iff_of_local hu hv h f.localGraph f.continuous]
      simp only [normalizedJacobian_iff_of_strict hu f.continuous f.center f.localGraph f.strict,
        exists_eq_right]
    apply hx.2
    refine ⟨residueRV O D.det, residueRV O E.det, fun t => ⟨?_, ?_, ?_⟩⟩
    · exact (atTag _ x).trans (det (X := C₁) (U.nonzero x) (V.nonzero (e x)) ⟨x, rfl⟩ hf t)
    · exact (atTag _ x).trans (det (X := C₂) (V.nonzero (e x)) (W.nonzero (g x)) ⟨e x, rfl⟩ hi t)
    · exact (atTag _ x).trans (by
        rw [det (X := C₃) (U.nonzero x) (W.nonzero (g x)) ⟨x, rfl⟩ hj t, Matrix.det_mul,
          residueRV_mul])
  obtain ⟨N₁, hN₁, hd₁, hloc₁⟩ := rvCorrespondence_isLocalBijectionAt
    I.laws I.sat I.tsmooth I.section_ I.separate U V e he
  obtain ⟨N₂, hN₂, hd₂, hloc₂⟩ := rvCorrespondence_isLocalBijectionAt
    I.laws I.sat I.tsmooth I.section_ I.separate V W d hd
  obtain ⟨N₃, hN₃, hd₃, hloc₃⟩ := rvCorrespondence_isLocalBijectionAt
    I.laws I.sat I.tsmooth I.section_ I.separate U W g hg
  let N₂' := {x | ∃ y : V.carrier, y.val ∈ N₂ ∧ (e.symm y).val = x}
  obtain ⟨hN₂', hd₂'⟩ := smallRVPreimage I.laws e he hN₂ hd₂
  have h₂₃ := hN₂'.union hN₃
  refine ⟨N ∪ (N₁ ∪ (N₂' ∪ N₃)), hN.union (hN₁.union h₂₃),
    rvDimLT_union I.laws hN (hN₁.union h₂₃) hNdim
      (rvDimLT_union I.laws hN₁ h₂₃ hd₁ (rvDimLT_union I.laws hN₂' hN₃ hd₂' hd₃)), ?_⟩
  intro x hx
  have hxG : x.val ∈ G := not_not.mp fun h => hx (Or.inl ⟨x.property, h⟩)
  obtain ⟨a, b, h⟩ := hxG
  have det {u v : Fin k → RV} {X : Set ((Fin k → RV) × (Fin k → RV))}
      (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (h : (u, v) ∈ X)
      (hloc : IsLocalBijectionAt X u v) (t : RV) :
      NormalizedRVDet X u v t ↔ ∃ J, t = residueRV O J ∧ HasNormalizedJacobian O X u v J := by
    obtain ⟨A, B, f, -, oA, oB, huA, hvB, hf, -, -, hfc, -, hg⟩ := hloc
    exact normalizedRVDet_iff_of_local hu hv h ⟨A, B, oA, oB, huA, hvB, hf, hg⟩
      (hfc.continuousAt (oA.mem_nhds huA)) t
  have h₁ := det (U.nonzero x) (V.nonzero (e x)) (X := C₁) ⟨x, rfl⟩
    (hloc₁ x fun h => hx (Or.inr (Or.inl h)))
  have h₂ := det (V.nonzero (e x)) (W.nonzero (g x)) (X := C₂) ⟨e x, rfl⟩
    (hloc₂ (e x) fun h => hx (Or.inr (Or.inr (Or.inl ⟨e x, h, by simp⟩))))
  have h₃ := det (U.nonzero x) (W.nonzero (g x)) (X := C₃) ⟨x, rfl⟩
    (hloc₃ x fun h => hx (Or.inr (Or.inr (Or.inr h))))
  have hAx (t : RV) : A x.val t ↔ _ :=
    (atTag (fun y => NormalizedRVDet C₁ (U.label y) (V.label (e y)) t) x).trans (h₁ t)
  have hBx (t : RV) : B x.val t ↔ _ :=
    (atTag (fun y => NormalizedRVDet C₂ (V.label (e y)) (W.label (g y)) t) x).trans (h₂ t)
  have hCx (t : RV) : C x.val t ↔ _ :=
    (atTag (fun y => NormalizedRVDet C₃ (U.label y) (W.label (g y)) t) x).trans (h₃ t)
  obtain ⟨A', ha, -⟩ := (hAx a).mp ((h a).1.mpr rfl)
  obtain ⟨B', hb, -⟩ := (hBx b).mp ((h b).2.1.mpr rfl)
  refine ⟨A', B', fun J => ⟨?_, ?_, ?_⟩⟩
  · simpa only [(residueRV_injective O).eq_iff, exists_eq_left'] using
      ((hAx (residueRV O J)).symm.trans ((h (residueRV O J)).1.trans (by rw [ha, (residueRV_injective O).eq_iff])))
  · change HasNormalizedJacobian O C₂ (V.label (e x)) (W.label (g x)) J ↔ J = B'
    simpa only [(residueRV_injective O).eq_iff, exists_eq_left'] using
      ((hBx (residueRV O J)).symm.trans ((h (residueRV O J)).2.1.trans (by rw [hb, (residueRV_injective O).eq_iff])))
  · change HasNormalizedJacobian O C₃ (U.label x) (W.label (g x)) J ↔ J = B' * A'
    simpa only [(residueRV_injective O).eq_iff, exists_eq_left'] using
      ((hCx (residueRV O J)).symm.trans ((h (residueRV O J)).2.2.trans
        (by rw [ha, hb, ← residueRV_mul, (residueRV_injective O).eq_iff])))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem absGammaJacobian_comp {k : ℕ} (u v w : Fin k → RV) (hv : ∀ i, v i ≠ 0) :
    absGammaJacobian O u w = absGammaJacobian O u v * absGammaJacobian O v w := by
  have hv' : (∏ i, v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv i
  simp only [Section4.absGammaJacobian_eq, ← map_mul]
  exact congrArg (unsignedValue O) (div_mul_div_cancel₀' hv' (∏ i, u i) (∏ i, w i)).symm

/-- Composition of measured RV morphisms using interpreted ordered-field terms to define
the exceptional locus. -/
theorem exists_comp_rvHom_of_terms (I : RVAlgebraInputs S)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T)
    {k : ℕ} {U V W : MuRVObject M₀ S k} (F : U.Hom V) (G : V.Hom W) :
    ∃ H : U.Hom W, ∀ x, H.toEquiv x = G.toEquiv (F.toEquiv x) := by
  let e : U.carrier ≃ V.carrier := F.toEquiv
  let d : V.carrier ≃ W.carrier := G.toEquiv
  let g := e.trans d
  obtain ⟨A, hA, hdA, hF⟩ := F.generic
  obtain ⟨B, hB, hdB, hG⟩ := G.generic
  obtain ⟨C, hC, hdC, hchain⟩ := exists_small_normalizedJacobianChain I hT
    (U := U.toRVObject) (V := V.toRVObject) (W := W.toRVObject) e d F.definable G.definable
  let B' := {z | ∃ y : V.carrier, y.val ∈ B ∧ (e.symm y).val = z}
  obtain ⟨hB', hdB'⟩ := smallRVPreimage I.laws (U := U.toRVObject) (V := V.toRVObject)
    e F.definable hB hdB
  refine ⟨⟨g, definable_rvGraph_comp e d F.definable G.definable, ⟨C ∪ (A ∪ B'),
    hC.union (hA.union hB'), rvDimLT_union I.laws hC (hA.union hB') hdC
      (rvDimLT_union I.laws hA hB' hdA hdB'), ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro x hx
    obtain ⟨a, b, h⟩ := hchain x (fun h => hx (Or.inl h))
    obtain ⟨a₀, ha₀, hω⟩ := hF x (fun h => hx (Or.inr (Or.inl h)))
    obtain ⟨b₀, hb₀, hσ⟩ := hG (e x) fun h =>
      hx (Or.inr (Or.inr ⟨e x, h, congrArg (fun y : U.carrier => y.val) (e.symm_apply_apply x)⟩))
    have ha : a₀ = a := (h a₀).1.mp ha₀
    have hb : b₀ = b := (h b₀).2.1.mp hb₀
    refine ⟨b * a, (h _).2.2.mpr rfl, ?_⟩
    change U.form x = W.form (g x) * rvJacobian O (U.label x) (W.label (g x)) (b * a)
    change U.form x = V.form (e x) * rvJacobian O (U.label x) (V.label (e x)) a₀ at hω
    change V.form (e x) = W.form (g x) * rvJacobian O (V.label (e x)) (W.label (g x)) b₀ at hσ
    rw [hω, hσ, ha, hb, rvJacobian_chain _ _ _ (V.nonzero (e x)), mul_assoc (G := RV),
      mul_comm (G := RV) (rvJacobian O (V.label (e x)) (W.label (g x)) b)]
  · intro x
    have hω := F.everywhere x
    have hσ := G.everywhere (e x)
    change unsignedValue O (U.form x) = unsignedValue O (W.form (g x)) *
      absGammaJacobian O (U.label x) (W.label (g x))
    change unsignedValue O (U.form x) = unsignedValue O (V.form (e x)) *
      absGammaJacobian O (U.label x) (V.label (e x)) at hω
    change unsignedValue O (V.form (e x)) = unsignedValue O (W.form (g x)) *
      absGammaJacobian O (V.label (e x)) (W.label (g x)) at hσ
    rw [hω, hσ, absGammaJacobian_comp (U.label x) (V.label (e x)) (W.label (g x)) (V.nonzero (e x)),
      mul_assoc, mul_comm (absGammaJacobian O (V.label (e x)) (W.label (g x)))]

/-- Inversion of a measured RV morphism using interpreted ordered-field terms to define
the exceptional locus. -/
theorem exists_symm_rvHom_of_terms (I : RVAlgebraInputs S)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T)
    {k : ℕ} {U V : MuRVObject M₀ S k} (F : U.Hom V) :
    ∃ G : V.Hom U, ∀ y, G.toEquiv y = F.toEquiv.symm y := by
  let e : U.carrier ≃ V.carrier := F.toEquiv
  have he := F.definable
  have hd := definable_rvGraph_inverse e he
  obtain ⟨A, hA, hdA, hF⟩ := F.generic
  obtain ⟨B, hB, hdB, hchain⟩ := exists_small_normalizedJacobianChain I hT
    (U := U.toRVObject) (V := V.toRVObject) (W := U.toRVObject) e e.symm he hd
  let C := A ∪ (B ∪ labelBoundary U.toRVObject)
  have h₀ := isRVSet_labelBoundary U.toRVObject
  have hd₀ := rvDimLT_labelBoundary I.laws I.sat U.toRVObject
  have hC : isRVSet M₀ S C := hA.union (hB.union h₀)
  have hdC : RVDimLT O C k := rvDimLT_union I.laws hA (hB.union h₀) hdA
    (rvDimLT_union I.laws hB h₀ hdB hd₀)
  obtain ⟨hD, hdD⟩ := smallRVPreimage I.laws (U := V.toRVObject) (V := U.toRVObject) e.symm hd hC hdC
  refine ⟨⟨e.symm, hd, ⟨_, hD, hdD, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x.val ∉ C := fun h => hy ⟨x, h, rfl⟩
    obtain ⟨a, b, h⟩ := hchain x (fun h => hx (Or.inr (Or.inl h)))
    obtain ⟨a₀, ha₀, hω⟩ := hF x (fun h => hx (Or.inl h))
    have ha : a₀ = a := (h a₀).1.mp ha₀
    have hJ : HasNormalizedJacobian O (rvCorrespondence U.toRVObject U.toRVObject (e.symm ∘ e))
        (U.label x) (U.label (e.symm (e x))) 1 := by
      have hlabel (z : U.carrier) : U.label (e.symm (e z)) = U.label z ∘ (1 : Equiv.Perm (Fin k)) := by
        rw [e.symm_apply_apply]
        rfl
      have hlabelInt := label_mem_interior U.toRVObject x (fun hm => hx (Or.inr (Or.inr hm)))
      have hsign : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin k)) : ℤ) : Residue O) = 1 := by simp
      simpa only [hsign, rvCorrespondence, Function.comp_apply] using
        hasNormalizedJacobian_perm U.label (fun z => U.label (e.symm (e z))) 1
          hlabel x (U.nonzero x) hlabelInt
    have hab : 1 = b * a := (h 1).2.2.mp hJ
    refine ⟨b, (h b).2.1.mpr rfl, ?_⟩
    change V.form (e x) = U.form (e.symm (e x)) *
      rvJacobian O (V.label (e x)) (U.label (e.symm (e x))) b
    change U.form x = V.form (e x) * rvJacobian O (U.label x) (V.label (e x)) a₀ at hω
    rw [ha] at hω
    rw [e.symm_apply_apply, hω, mul_assoc (G := RV),
      ← rvJacobian_chain _ _ _ (V.nonzero (e x)), ← hab]
    have hn : (∏ i, (U.label x i : RV)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => U.nonzero x i
    rw [rvJacobian, residueRV_one, inv_mul_cancel₀ (G₀ := RV) hn, mul_one (M := RV), mul_one (M := RV)]
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change unsignedValue O (V.form (e x)) = unsignedValue O (U.form (e.symm (e x))) *
      absGammaJacobian O (V.label (e x)) (U.label (e.symm (e x)))
    have hω := F.everywhere x
    change unsignedValue O (U.form x) = unsignedValue O (V.form (e x)) *
      absGammaJacobian O (U.label x) (V.label (e x)) at hω
    rw [e.symm_apply_apply, hω, mul_assoc, ← absGammaJacobian_comp _ _ _ (V.nonzero (e x))]
    have hn : (∏ i, (U.label x i : RV)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => U.nonzero x i
    rw [Section4.absGammaJacobian_eq, div_self (G₀ := RV) hn, map_one, mul_one]

/-- **The composite of two morphisms of `μRV[k]` is a morphism.** -/
theorem exists_comp_rvHom (I : RVAlgebraInputs S) {k : ℕ} {U V W : MuRVObject M₀ S k}
    (F : U.Hom V) (G : V.Hom W) :
    ∃ H : U.Hom W, ∀ x, H.toEquiv x = G.toEquiv (F.toEquiv x) :=
  exists_comp_rvHom_of_terms I I.interpret F G

/-- **The inverse of a morphism of `μRV[k]` is a morphism.** -/
theorem exists_symm_rvHom (I : RVAlgebraInputs S) {k : ℕ} {U V : MuRVObject M₀ S k}
    (F : U.Hom V) : ∃ G : V.Hom U, ∀ y, G.toEquiv y = F.toEquiv.symm y :=
  exists_symm_rvHom_of_terms I I.interpret F

theorem MuRVObject.isomorphic_trans' (I : RVAlgebraInputs S) {k : ℕ} {U V W : MuRVObject M₀ S k}
    (h : U.Isomorphic V) (h' : V.Isomorphic W) : U.Isomorphic W := by
  obtain ⟨F⟩ := h
  obtain ⟨G⟩ := h'
  obtain ⟨H, -⟩ := exists_comp_rvHom I F G
  exact ⟨H⟩

theorem MuRVObject.isomorphic_symm' (I : RVAlgebraInputs S) {k : ℕ} {U V : MuRVObject M₀ S k}
    (h : U.Isomorphic V) : V.Isomorphic U := by
  obtain ⟨F⟩ := h
  obtain ⟨G, -⟩ := exists_symm_rvHom I F
  exact ⟨G⟩

/-- The graph of a map with empty domain is definable. -/
theorem definable_empty_rvGraph {m n : ℕ} {A : Set (Fin m → RV0 O)}
    [IsEmpty A] (f : A → Fin n → RV0 O) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f) := by
  have he : rvGraph (X := CanonicalSort O) f = ∅ := by
    ext a
    change (∃ x : A, x.val = a .rv ∘ Sum.inl ∧ f x = a .rv ∘ Sum.inr) ↔ False
    constructor
    · rintro ⟨x, -, -⟩
      exact isEmptyElim x
    · exact False.elim
  rw [he]
  exact ⟨.falsum, fun _ => Iff.rfl⟩

/-- An empty object of `μRV[k]`. -/
@[expose]
def emptyObj (k : ℕ) : MuRVObject M₀ S k where
  arity := 0
  carrier := ∅
  definable := isRVSet_empty'
  label x := x.property.elim
  graph := definable_empty_rvGraph _
  nonzero x := x.property.elim
  finiteFibers _ := Set.toFinite _
  form x := x.property.elim
  form_ne_zero x := x.property.elim
  form_graph := definable_empty_rvGraph _

theorem emptyObj_carrier (k : ℕ) : (emptyObj (S := S) k).carrier = ∅ := rfl

/-- Empty objects of the same degree are isomorphic. -/
theorem isomorphic_of_empty {k : ℕ} {U V : MuRVObject M₀ S k}
    (hU : U.carrier = ∅) (hV : V.carrier = ∅) : U.Isomorphic V := by
  haveI : IsEmpty U.carrier := ⟨fun x => by simpa [hU] using x.property⟩
  haveI : IsEmpty V.carrier := ⟨fun x => by simpa [hV] using x.property⟩
  let e : U.carrier ≃ V.carrier := Equiv.equivOfIsEmpty _ _
  have hnone (x : U.carrier) : False := isEmptyElim x
  have he := definable_empty_rvGraph (S := S) (A := U.carrier) (fun x => (e x).val)
  exact ⟨⟨e, he,
    ⟨∅, isRVSet_empty', rvDimLT_empty O k, fun x _ => (hnone x).elim⟩,
    fun x => (hnone x).elim⟩⟩

private theorem restrict_self {k : ℕ} (U : MuRVObject M₀ S k) :
    U.restrict U.carrier U.definable (Subset.refl _) = U := by
  rcases U with ⟨⟨a, C, hC, f, hf, hnz, hfin⟩, ω, hω, hωdef⟩
  rfl

private theorem restrict_eq_of_carrier {k : ℕ} (U : MuRVObject M₀ S k)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier)
    (h : A = U.carrier) : U.restrict A hA hAU = U := by
  subst A
  exact restrict_self U

private theorem isomorphic_glue (I : RVAlgebraInputs S) {k : ℕ} {U V : MuRVObject M₀ S k}
    {A B : Set (Fin U.arity → RV0 O)} {A' B' : Set (Fin V.arity → RV0 O)}
    {hA : isRVSet M₀ S A} {hB : isRVSet M₀ S B}
    {hA' : isRVSet M₀ S A'} {hB' : isRVSet M₀ S B'}
    {hAU : A ⊆ U.carrier} {hBU : B ⊆ U.carrier}
    {hA'V : A' ⊆ V.carrier} {hB'V : B' ⊆ V.carrier}
    (hd : Disjoint A B) (hc : A ∪ B = U.carrier)
    (hd' : Disjoint A' B') (hc' : A' ∪ B' = V.carrier)
    (h₁ : (U.restrict A hA hAU).Isomorphic (V.restrict A' hA' hA'V))
    (h₂ : (U.restrict B hB hBU).Isomorphic (V.restrict B' hB' hB'V)) :
    U.Isomorphic V := by
  obtain ⟨F⟩ := h₁
  obtain ⟨G⟩ := h₂
  obtain ⟨H, -, -⟩ :=
    exists_glue_rvHom I.toRVRegularityInputs hA hB hAU hBU hd hc hA' hB' hA'V hB'V hd' hc' F G
  exact ⟨H⟩

private theorem iUnion_fin_succ_eq {α : Type*} {n : ℕ} (A : Fin (n + 1) → Set α) :
    ⋃ i, A i = A 0 ∪ ⋃ i : Fin n, A i.succ := by
  ext x
  simp [Fin.exists_fin_succ]

/-- Isomorphisms on a finite definable partition glue to an isomorphism of the objects. -/
theorem isomorphic_of_partition (I : RVAlgebraInputs S) {k n : ℕ}
    {U V : MuRVObject M₀ S k}
    (A : Fin n → Set (Fin U.arity → RV0 O)) (B : Fin n → Set (Fin V.arity → RV0 O))
    (hA : ∀ i, isRVSet M₀ S (A i)) (hB : ∀ i, isRVSet M₀ S (B i))
    (hdA : Pairwise fun i j => Disjoint (A i) (A j))
    (hdB : Pairwise fun i j => Disjoint (B i) (B j))
    (hAU : ⋃ i, A i = U.carrier) (hBV : ⋃ i, B i = V.carrier)
    (h : ∀ i, (U.restrict (A i) (hA i) (hAU ▸ subset_iUnion A i)).Isomorphic
      (V.restrict (B i) (hB i) (hBV ▸ subset_iUnion B i))) :
    U.Isomorphic V := by
  induction n generalizing U V with
  | zero =>
    exact isomorphic_of_empty (hAU.symm.trans (iUnion_of_empty A))
      (hBV.symm.trans (iUnion_of_empty B))
  | succ n ih =>
    have hcA := (iUnion_fin_succ_eq A).symm.trans hAU
    have hcB := (iUnion_fin_succ_eq B).symm.trans hBV
    have hsA := isRVSet_iUnion fun i : Fin n => hA i.succ
    have hsB := isRVSet_iUnion fun i : Fin n => hB i.succ
    have hdAt := Set.disjoint_iUnion_right.mpr fun i : Fin n => hdA i.succ_ne_zero.symm
    have hdBt := Set.disjoint_iUnion_right.mpr fun i : Fin n => hdB i.succ_ne_zero.symm
    refine isomorphic_glue I (hB := hsA) (hB' := hsB) (hBU := hcA ▸ subset_union_right)
      (hB'V := hcB ▸ subset_union_right) hdAt hcA hdBt hcB (h 0) ?_
    exact ih (U := U.restrict _ hsA (hcA ▸ subset_union_right))
      (V := V.restrict _ hsB (hcB ▸ subset_union_right)) (fun i => A i.succ) (fun i => B i.succ)
      (fun i => hA i.succ) (fun i => hB i.succ)
      (fun _ _ hij => hdA (fun e => hij (Fin.succ_injective _ e)))
      (fun _ _ hij => hdB (fun e => hij (Fin.succ_injective _ e))) rfl rfl (fun i => h i.succ)

/-- A finite definable partition cuts the level class of a `μRV[k]` object. -/
theorem lpcls_rv_partition (I : RVAlgebraInputs S) {k n : ℕ}
    (U : MuRVObject M₀ S k) (A : Fin n → Set (Fin U.arity → RV0 O))
    (hA : ∀ i, isRVSet M₀ S (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hc : ⋃ i, A i = U.carrier) :
    (muRV M₀ S).lpcls U =
      ∑ i, (muRV M₀ S).lpcls (U.restrict (A i) (hA i) (hc ▸ subset_iUnion A i)) := by
  let P (B : Set (Fin U.arity → RV0 O)) := isRVSet M₀ S B ∧ B ⊆ U.carrier
  let obj (B) (h : P B) := U.restrict B h.1 h.2
  have h₀ : P ∅ := ⟨isRVSet_empty', empty_subset _⟩
  have hunion {B D} (hB : P B) (hD : P D) : P (B ∪ D) :=
    ⟨hB.1.union hD.1, union_subset hB.2 hD.2⟩
  have hcut (B D) (hB : P B) (hD : P D) (hBD : Disjoint B D) :
      (muRV M₀ S).IsCut (obj _ (hunion hB hD)) (obj B hB) (obj D hD) :=
    ⟨B, D, hB.1, hD.1, subset_union_left, subset_union_right, hBD, rfl,
      MuRVObject.isomorphic_refl I.laws I.sat _, MuRVObject.isomorphic_refl I.laws I.sat _⟩
  obtain ⟨h, he⟩ := finite_scissor_sum (fun B h => (muRV M₀ S).lpcls (obj B h)) h₀
    (GradedScissors.lpcls_eq_zero (C := muRV M₀ S) (U := obj ∅ h₀) rfl)
    @hunion (fun B D hB hD hBD => GradedScissors.lpcls_eq_add (hcut B D hB hD hBD))
    A (fun i => ⟨hA i, hc ▸ subset_iUnion A i⟩) hd
  exact (congrArg (muRV M₀ S).lpcls (restrict_eq_of_carrier U h.1 h.2 hc)).symm.trans he

/-- A finite definable partition cuts the level class of a doubly bounded object. -/
theorem lpcls_rvdb_partition (I : RVAlgebraInputs S) {k n : ℕ}
    (U : (muRVdb M₀ S).Obj k) (A : Fin n → Set (Fin U.1.arity → RV0 O))
    (hA : ∀ i, isRVSet M₀ S (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hc : ⋃ i, A i = U.1.carrier) :
    (muRVdb M₀ S).lpcls U = ∑ i, (muRVdb M₀ S).lpcls
      ⟨U.1.restrict (A i) (hA i) (hc ▸ subset_iUnion A i),
        MuRVObject.restrict_isDoublyBounded U.2 (A i) (hA i) (hc ▸ subset_iUnion A i)⟩ := by
  let P (B : Set (Fin U.1.arity → RV0 O)) := isRVSet M₀ S B ∧ B ⊆ U.1.carrier
  let obj (B) (h : P B) : (muRVdb M₀ S).Obj k :=
    ⟨U.1.restrict B h.1 h.2, MuRVObject.restrict_isDoublyBounded U.2 B h.1 h.2⟩
  have h₀ : P ∅ := ⟨isRVSet_empty', empty_subset _⟩
  have hunion {B D} (hB : P B) (hD : P D) : P (B ∪ D) :=
    ⟨hB.1.union hD.1, union_subset hB.2 hD.2⟩
  have hcut (B D) (hB : P B) (hD : P D) (hBD : Disjoint B D) :
      (muRVdb M₀ S).IsCut (obj _ (hunion hB hD)) (obj B hB) (obj D hD) :=
    ⟨B, D, hB.1, hD.1, subset_union_left, subset_union_right, hBD, rfl,
      MuRVObject.isomorphic_refl I.laws I.sat _, MuRVObject.isomorphic_refl I.laws I.sat _⟩
  obtain ⟨h, he⟩ := finite_scissor_sum (fun B h => (muRVdb M₀ S).lpcls (obj B h)) h₀
    (GradedScissors.lpcls_eq_zero (C := muRVdb M₀ S) (U := obj ∅ h₀) rfl)
    @hunion (fun B D hB hD hBD => GradedScissors.lpcls_eq_add (hcut B D hB hD hBD))
    A (fun i => ⟨hA i, hc ▸ subset_iUnion A i⟩) hd
  have hobj : obj _ h = U := Subtype.ext (restrict_eq_of_carrier U.1 h.1 h.2 hc)
  exact (congrArg (muRVdb M₀ S).lpcls hobj).symm.trans he

/-- The binary tagged sum of two `μRV[k]` objects. -/
@[expose]
def sumObj {k : ℕ} (U V : MuRVObject M₀ S k) : MuRVObject M₀ S k := tagSum ![U, V]

private theorem tagSum_two_cover {k : ℕ} (U : Fin 2 → MuRVObject M₀ S k) :
    tagSum.piece U 0 ∪ tagSum.piece U 1 = (tagSum U).carrier := by
  simpa only [iUnion_fin_succ_eq, iUnion_of_empty, union_empty, Fin.succ_zero_eq_one]
    using tagSum.iUnion_piece U

private theorem piece_iso (I : RVAlgebraInputs S) {k n : ℕ} (U : Fin n → MuRVObject M₀ S k)
    (i : Fin n) :
    ((tagSum U).restrict (tagSum.piece U i) (tagSum.isRVSet_piece U i)
      (tagSum.piece_subset U i)).Isomorphic (U i) :=
  tagSum.restrict_piece_isomorphic I.laws I.sat U i

private theorem isomorphic_tagSum_of_partition (I : RVAlgebraInputs S) {k n : ℕ}
    (U : MuRVObject M₀ S k) (V : Fin n → MuRVObject M₀ S k)
    (A : Fin n → Set (Fin U.arity → RV0 O)) (hA : ∀ i, isRVSet M₀ S (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hc : ⋃ i, A i = U.carrier)
    (h : ∀ i, (U.restrict (A i) (hA i) (hc ▸ subset_iUnion A i)).Isomorphic (V i)) :
    U.Isomorphic (tagSum V) :=
  isomorphic_of_partition I A (tagSum.piece V) hA (tagSum.isRVSet_piece V) hd
    (tagSum.pairwise_disjoint V) hc (tagSum.iUnion_piece V)
    (fun i => MuRVObject.isomorphic_trans' I (h i) (MuRVObject.isomorphic_symm' I (piece_iso I V i)))

/-- Isomorphisms of the summands give an isomorphism of their tagged sums. -/
theorem sumObj_iso (I : RVAlgebraInputs S) {k : ℕ} {U U' V V' : MuRVObject M₀ S k}
    (hU : U.Isomorphic U') (hV : V.Isomorphic V') :
    (sumObj U V).Isomorphic (sumObj U' V') := by
  refine isomorphic_tagSum_of_partition I (sumObj U V) ![U', V'] (tagSum.piece ![U, V])
    (tagSum.isRVSet_piece _) (tagSum.pairwise_disjoint _) (tagSum.iUnion_piece _) fun i => ?_
  apply MuRVObject.isomorphic_trans' I (piece_iso I ![U, V] i)
  fin_cases i <;> assumption

private theorem tagSum_iso_reindex (I : RVAlgebraInputs S) {k n : ℕ}
    (U V : Fin n → MuRVObject M₀ S k) (e : Fin n ≃ Fin n) (he : ∀ i, U (e i) = V i) :
    (tagSum U).Isomorphic (tagSum V) :=
  isomorphic_tagSum_of_partition I _ V (fun i => tagSum.piece U (e i))
    (fun i => tagSum.isRVSet_piece U (e i))
    (fun _ _ hij => tagSum.pairwise_disjoint U (fun h => hij (e.injective h)))
    ((e.surjective.iUnion_comp (tagSum.piece U)).trans (tagSum.iUnion_piece U))
    (fun i => he i ▸ piece_iso I U (e i))

/-- Exchanging the two tags is an isomorphism. -/
theorem sumObj_comm (I : RVAlgebraInputs S) {k : ℕ} (U V : MuRVObject M₀ S k) :
    (sumObj U V).Isomorphic (sumObj V U) := by
  refine tagSum_iso_reindex I ![U, V] ![V, U] (Equiv.swap 0 1) ?_
  intro i
  fin_cases i <;> simp

private theorem rvHomImage_disjoint {k : ℕ} {U V : MuRVObject M₀ S k}
    (F : U.Hom V) {A B : Set (Fin U.arity → RV0 O)} (h : Disjoint A B) :
    Disjoint (rvHomImage F A) (rvHomImage F B) := by
  rw [Set.disjoint_left] at h ⊢
  rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
  have he := F.toEquiv.injective (Subtype.ext (hxy.trans hzy.symm))
  exact h hx (he.symm ▸ hz)

private theorem rvHomImage_union_eq {k : ℕ} {U V : MuRVObject M₀ S k}
    (F : U.Hom V) {A B : Set (Fin U.arity → RV0 O)} (h : A ∪ B = U.carrier) :
    rvHomImage F A ∪ rvHomImage F B = V.carrier := by
  refine Subset.antisymm (Set.union_subset (rvHomImage_subset F A) (rvHomImage_subset F B)) ?_
  intro y hy
  let x := F.toEquiv.symm ⟨y, hy⟩
  have hxy : (F.toEquiv x).val = y :=
    congrArg Subtype.val (F.toEquiv.apply_symm_apply ⟨y, hy⟩)
  rcases h.ge x.property with hx | hx
  · exact Or.inl ⟨x, hx, hxy⟩
  · exact Or.inr ⟨x, hx, hxy⟩

private theorem sumObj_left_flat (I : RVAlgebraInputs S) {k : ℕ} (U V W : MuRVObject M₀ S k) :
    (sumObj (sumObj U V) W).Isomorphic (tagSum ![U, V, W]) := by
  let inner : Fin 2 → MuRVObject M₀ S k := ![U, V]
  let outer : Fin 2 → MuRVObject M₀ S k := ![tagSum inner, W]
  obtain ⟨F⟩ := MuRVObject.isomorphic_symm' I (piece_iso I outer 0)
  let A (i : Fin 2) : Set (Fin (tagSum outer).arity → RV0 O) :=
    rvHomImage (U := outer 0) (V := (tagSum outer).restrict (tagSum.piece outer 0)
      (tagSum.isRVSet_piece outer 0) (tagSum.piece_subset outer 0)) F (tagSum.piece inner i)
  have hA (i : Fin 2) : isRVSet M₀ S (A i) :=
    isRVSet_rvHomImage F (tagSum.isRVSet_piece inner i)
  have hsub (i : Fin 2) : A i ⊆ tagSum.piece outer 0 :=
    rvHomImage_subset F _
  let B := tagSum.piece outer 1
  have hB := tagSum.isRVSet_piece outer 1
  have hd0 : Disjoint (tagSum.piece outer 0) B := tagSum.pairwise_disjoint outer (by decide)
  have hd01 : Disjoint (A 0) (A 1) :=
    rvHomImage_disjoint F (tagSum.pairwise_disjoint inner (by decide))
  have hinner : A 0 ∪ A 1 = tagSum.piece outer 0 :=
    rvHomImage_union_eq F (tagSum_two_cover inner)
  have hc : ⋃ i, (![A 0, A 1, B] : Fin 3 → Set _) i = (tagSum outer).carrier := by
    simp only [iUnion_fin_succ_eq, iUnion_of_empty, union_empty, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    rw [← union_assoc, hinner]
    exact tagSum_two_cover outer
  have hiso (i : Fin 2) :
      ((tagSum outer).restrict (A i) (hA i)
        ((hsub i).trans (tagSum.piece_subset outer 0))).Isomorphic (inner i) := by
    obtain ⟨G, -⟩ := exists_restrict_rvHom I.toRVRegularityInputs F (tagSum.piece inner i)
      (tagSum.isRVSet_piece inner i) (tagSum.piece_subset inner i)
    have hG : ((tagSum inner).restrict (tagSum.piece inner i) (tagSum.isRVSet_piece inner i)
        (tagSum.piece_subset inner i)).Isomorphic
        ((tagSum outer).restrict (A i) (hA i) ((hsub i).trans (tagSum.piece_subset outer 0))) := ⟨G⟩
    exact MuRVObject.isomorphic_trans' I (MuRVObject.isomorphic_symm' I hG) (piece_iso I inner i)
  refine isomorphic_tagSum_of_partition I (tagSum outer) ![U, V, W] ![A 0, A 1, B] ?_ ?_ hc ?_
  · intro i
    fin_cases i
    · exact hA 0
    · exact hA 1
    · exact hB
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd01
    · exact hd0.mono_left (hsub 0)
    · exact hd01.symm
    · exact (hij rfl).elim
    · exact hd0.mono_left (hsub 1)
    · exact (hd0.mono_left (hsub 0)).symm
    · exact (hd0.mono_left (hsub 1)).symm
    · exact (hij rfl).elim
  · intro i
    fin_cases i
    · exact hiso 0
    · exact hiso 1
    · exact piece_iso I outer 1

/-- Regrouping a binary tagged sum preserves its isomorphism class. -/
theorem sumObj_assoc (I : RVAlgebraInputs S) {k : ℕ} (U V W : MuRVObject M₀ S k) :
    (sumObj (sumObj U V) W).Isomorphic (sumObj U (sumObj V W)) := by
  have hcycle : (tagSum ![U, V, W]).Isomorphic (tagSum ![V, W, U]) := by
    refine tagSum_iso_reindex I ![U, V, W] ![V, W, U]
      ((Equiv.swap 0 1).trans (Equiv.swap 0 2)) ?_
    intro i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  exact MuRVObject.isomorphic_trans' I (sumObj_left_flat I U V W) <|
    MuRVObject.isomorphic_trans' I hcycle <|
      MuRVObject.isomorphic_trans' I (MuRVObject.isomorphic_symm' I (sumObj_left_flat I V W U))
        (sumObj_comm I (sumObj V W) U)

/-- A right summand with empty carrier can be removed. -/
theorem sumObj_empty (I : RVAlgebraInputs S) {k : ℕ} (U : MuRVObject M₀ S k) :
    (sumObj U (emptyObj k)).Isomorphic U := by
  let A : Fin 2 → MuRVObject M₀ S k := ![U, emptyObj k]
  have h₁ : tagSum.piece A 1 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    exact (tagSum.pieceBase A 1 ⟨x, hx⟩).property
  have h₀ : tagSum.piece A 0 = (tagSum A).carrier := by
    simpa only [h₁, union_empty] using tagSum_two_cover A
  have heq : (tagSum A).restrict (tagSum.piece A 0) (tagSum.isRVSet_piece A 0)
      (tagSum.piece_subset A 0) = tagSum A := restrict_eq_of_carrier _ _ _ h₀
  change (tagSum A).Isomorphic U
  exact heq ▸ piece_iso I A 0

/-- An object is isomorphic to the tagged sum of a cut into two pieces. -/
theorem sumObj_cut (I : RVAlgebraInputs S) {k : ℕ} {U V W : MuRVObject M₀ S k}
    (h : (muRV M₀ S).IsCut U V W) : U.Isomorphic (sumObj V W) := by
  obtain ⟨A, B, hA, hB, hAU, hBU, hd, hc, hV, hW⟩ := h
  let D : Fin 2 → MuRVObject M₀ S k := ![V, W]
  change U.Isomorphic (tagSum D)
  exact isomorphic_glue I hd hc (tagSum.pairwise_disjoint D (by decide)) (tagSum_two_cover D)
    (MuRVObject.isomorphic_trans' I hV (MuRVObject.isomorphic_symm' I (piece_iso I D 0)))
    (MuRVObject.isomorphic_trans' I hW (MuRVObject.isomorphic_symm' I (piece_iso I D 1)))

/-- Binary tagged sums and the empty object make `μRV[k]` satisfy the hypotheses of
`lpcls_eq_iff`. -/
@[expose]
def muRVSumData (I : RVAlgebraInputs S) (k : ℕ) : SumData (muRV M₀ S) k where
  sum U V := tagSum ![U, V]
  empty := emptyObj k
  iso_refl := MuRVObject.isomorphic_refl I.laws I.sat
  iso_symm := MuRVObject.isomorphic_symm' I
  iso_trans := MuRVObject.isomorphic_trans' I
  iso_sum := sumObj_iso I
  sum_comm := sumObj_comm I
  sum_assoc := sumObj_assoc I
  sum_empty := sumObj_empty I
  iso_empty h := isomorphic_of_empty h (emptyObj_carrier k)
  iso_cut := sumObj_cut I

/-- The empty object satisfies the bounds vacuously. -/
theorem emptyObj_isDoublyBounded (k : ℕ) : (emptyObj (S := S) k).IsDoublyBounded :=
  ⟨0, fun x => x.property.elim⟩

/-- The same for `μRV^db[k]`. -/
@[expose]
def muRVdbSumData (I : RVAlgebraInputs S) (k : ℕ) : SumData (muRVdb M₀ S) k where
  sum U V := ⟨tagSum ![U.1, V.1], tagSum_isDoublyBounded (fun i => by
    fin_cases i
    · exact U.2
    · exact V.2)⟩
  empty := ⟨emptyObj k, emptyObj_isDoublyBounded k⟩
  iso_refl U := MuRVObject.isomorphic_refl I.laws I.sat U.1
  iso_symm h := MuRVObject.isomorphic_symm' I h
  iso_trans h₁ h₂ := MuRVObject.isomorphic_trans' I h₁ h₂
  iso_sum h₁ h₂ := sumObj_iso I h₁ h₂
  sum_comm U V := sumObj_comm I U.1 V.1
  sum_assoc U V W := sumObj_assoc I U.1 V.1 W.1
  sum_empty U := sumObj_empty I U.1
  iso_empty h := isomorphic_of_empty h (emptyObj_carrier k)
  iso_cut h := sumObj_cut I h

/-- **Equal classes in `K₊ μRV[k]` are isomorphic objects.** -/
theorem muRV_lpcls_eq_iff (I : RVAlgebraInputs S) {k : ℕ} {U V : MuRVObject M₀ S k} :
    (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V ↔ U.Isomorphic V :=
  lpcls_eq_iff (muRVSumData I k)

/-- **Equal classes in `K₊ μRV^db[k]` are isomorphic objects.** -/
theorem muRVdb_lpcls_eq_iff (I : RVAlgebraInputs S) {k : ℕ} {U V : (muRVdb M₀ S).Obj k} :
    (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls V ↔ U.1.Isomorphic V.1 :=
  lpcls_eq_iff (muRVdbSumData I k)

/-- The class of a tagged sum is the sum of the classes. -/
theorem lpcls_tagSum (I : RVAlgebraInputs S) {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) :
    (muRV M₀ S).lpcls (tagSum U) = ∑ i, (muRV M₀ S).lpcls (U i) := by
  rw [lpcls_rv_partition I (tagSum U) (tagSum.piece U) (tagSum.isRVSet_piece U)
    (tagSum.pairwise_disjoint U) (tagSum.iUnion_piece U)]
  exact Finset.sum_congr rfl fun i _ => GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) (piece_iso I U i)

/-- The level class of a doubly bounded tagged sum is the sum of its summands' classes. -/
theorem lpcls_tagSum_db (I : RVAlgebraInputs S) {k n : ℕ} (U : Fin n → (muRVdb M₀ S).Obj k) :
    (muRVdb M₀ S).lpcls
      ⟨tagSum (fun i => (U i).1), tagSum_isDoublyBounded (fun i => (U i).2)⟩ =
      ∑ i, (muRVdb M₀ S).lpcls (U i) := by
  let V (i) := (U i).1
  let W : (muRVdb M₀ S).Obj k := ⟨tagSum V, tagSum_isDoublyBounded (fun i => (U i).2)⟩
  change (muRVdb M₀ S).lpcls W = _
  rw [lpcls_rvdb_partition I W (tagSum.piece V) (tagSum.isRVSet_piece V)
    (tagSum.pairwise_disjoint V) (tagSum.iUnion_piece V)]
  exact Finset.sum_congr rfl fun i _ =>
    GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) (piece_iso I V i)

end IntegrationTCVF.Section5
