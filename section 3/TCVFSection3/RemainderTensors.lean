module

public import TCVFSection3.RemainderCharts
import all Section4.CanonicalChartMaps
import all Section4.PositiveRectangles
import all Section4.ResidueProducts
import all Section4.ResidueWeights
import all Section4.DefinableResidueMatrices
import all Section4.NormalRectangles
import all Section4.RectangleClasses
import all Section4.ValueStratification
import all Section4.ValueFrames
import all Section4.SignedRectangleFactors
import all Section4.SignedValueGeneration
import all Section4.ResidueGrading

/-!
# The tensor of a normalized remainder

A remainder of a weighted rectangle and its normalized remainder have the same tensor
(`remainder_tens`). The value set `B(D)` of the remainder has `Γ`-dimension less than its height,
so the bijection `B(z) ↦ ((1, …, 1), z)` with the point `(1, …, 1)` of `Γ^l` is an isomorphism of
`μΓ` as soon as it preserves the absolute volume forms (`MuValueObject.isomorphic_of_dimLT`); the
point is then exchanged with the residue object of all positive units of degree `l` across the
tensor product (the balance hypothesis `balPt`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### The point `(1, …, 1)` of `Γ^l` -/

section Ones

variable {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem ones_definable (l : ℕ) :
    A.Definable JS ({fun _ => 1} : Set (Fin l → SignedValueGroup O)) := by
  have h := Set.definable_iInter_of_finite fun i : Fin l =>
    (gdef_one (J := JS) (A := A) hmul).preimage_comp (fun _ : Fin 1 => i)
  convert h using 1
  ext v
  simp only [mem_singleton_iff, mem_iInter, mem_preimage, mem_ofPred_eq, Function.comp_apply]
  exact funext_iff

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem onesForm_definable (l : ℕ) :
    A.Definable JS {w : Fin (l + 1) → SignedValueGroup O |
      ∃ x : ({fun _ => 1} : Set (Fin l → SignedValueGroup O)), x.val = Fin.init w ∧
        w (Fin.last l) = (fun _ => (1 : SignedValueGroup O)) x} :=
  definable_constValueForm (ones_definable hmul l) 1 (gdef_one hmul)

/-- **The point `(1, …, 1)` of `Γ^l` with the volume form `1`**, an object of `μΓ[l]`. -/
@[expose]
def onesObj (l : ℕ) : MuValueObject (J := JS) A l :=
  MuValueObject.single {fun _ => 1} (ones_definable hmul l) (fun _ => 1) (onesForm_definable hmul l)

end Ones

/-! ### Isomorphisms between objects of lower dimension -/

section LowDimension

variable [Field F] [LinearOrder F] {JS : Language} [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)} [Module F (Additive O.ValueGroupˣ)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **A bijection between objects of `μΓ[h]` whose pieces have `Γ`-dimension less than `h` is an
isomorphism** as soon as its graph is definable and it preserves the absolute volume forms: the
condition on the signs is only required outside a set of lower dimension. -/
theorem MuValueObject.isomorphic_of_dimLT {h : ℕ} (U V : MuValueObject (J := JS) A h)
    (Φ : U.data.points ≃ V.data.points)
    (hgraph : ∀ i j, A.Definable JS {v : Fin h ⊕ Fin h → SignedValueGroup O |
      ∃ x : U.data.piece i, x.val = v ∘ Sum.inl ∧ ∃ y : V.data.piece j,
        y.val = v ∘ Sum.inr ∧ Φ ⟨i, x⟩ = ⟨j, y⟩})
    (hweight : ∀ p, (U.data.formAt p).2 = (V.data.formAt (Φ p)).2 *
      (valueJacobian O p.2.val (Φ p).2.val).2)
    (hdim : ∀ t, GammaDimLT O (U.piece t) h) : U.Isomorphic F V :=
  ⟨⟨Φ, hgraph, hweight, ⟨U.piece, U.isDefinable, hdim, fun p hp => (hp p.2.property).elim⟩⟩⟩

end LowDimension

/-! ### The value set of a remainder has lower dimension -/

section Dimension

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {G : Submodule F (Additive O.ValueGroupˣ)} {JG : Language} [JG.Structure O.ValueGroupˣ]

local instance dimAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] [IsStrictOrderedRing F] in
/-- The support of an affine piece of rank less than `r` contains no independent tuple. -/
theorem support_not_independent {r : ℕ} (p : DefinablePiece JG G r) (hrank : p.rank < r) :
    ∀ y ∈ p.support, ¬ LinearIndependent F (G.mkQ ∘ y) := by
  classical
  rintro _ ⟨z, -, rfl⟩ hli
  have hcard := complement_count p.frame.free
  have hpos : 0 < Fintype.card {i : Fin r // i ∉ Set.range p.frame.free} := by omega
  obtain ⟨⟨i0, hi0⟩⟩ := Fintype.card_pos_iff.mp hpos
  apply hli.notMem_span_image hi0
  have hval : (G.mkQ ∘ p.frame.eval z) i0 =
      ∑ j, p.frame.rows i0 j • (G.mkQ ∘ p.frame.eval z) (p.frame.free j) := by
    have hfree (j : Fin p.rank) : p.frame.eval z (p.frame.free j) = z j :=
      congrFun (p.frame.project_eval z) j
    simp only [Function.comp_apply, hfree]
    change G.mkQ (∑ j, p.frame.rows i0 j • z j + (p.frame.shift i0).val) = _
    have hsh : G.mkQ (p.frame.shift i0).val = 0 :=
      (Submodule.Quotient.mk_eq_zero G).mpr (p.frame.shift i0).property
    rw [map_add, map_sum, hsh, add_zero]
    exact Finset.sum_congr rfl fun j _ => map_smul G.mkQ _ _
  rw [hval]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨p.frame.free j, ⟨j, rfl⟩, rfl⟩)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive O.ValueGroupˣ)] in
/-- The positive signed values of a set of values with empty interior have empty interior. -/
theorem interior_signedSet_eq_empty {r : ℕ} {D : Set (Fin r → Additive O.ValueGroupˣ)}
    (h : @interior _ (@Pi.topologicalSpace (Fin r) _ fun _ => Preorder.topology
      (Additive O.ValueGroupˣ)) D = ∅) :
    @interior _ (@Pi.topologicalSpace (Fin r) _ fun _ => gammaTopology O) (signedSet D) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro α hα
  obtain ⟨γ, -, rfl⟩ := @interior_subset _
    (@Pi.topologicalSpace (Fin r) _ fun _ => gammaTopology O) (signedSet D) _ hα
  have hopen0 := @isOpen_interior _
    (@Pi.topologicalSpace (Fin r) _ fun _ => gammaTopology O) (signedSet D)
  have hopen := @IsOpen.preimage _ _
    (@Pi.topologicalSpace (Fin r) _ fun _ => Preorder.topology (Additive O.ValueGroupˣ))
    (@Pi.topologicalSpace (Fin r) _ fun _ => gammaTopology O) _
    (continuous_signInsert (O := O) (fun _ => (1 : SignTypeˣ))) _ hopen0
  have hsub : (fun z : Fin r → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) (fun _ => (1 : SignTypeˣ)) z :
        Fin r → SignedValueGroup O)) ⁻¹'
      @interior _ (@Pi.topologicalSpace (Fin r) _ fun _ => gammaTopology O) (signedSet D) ⊆ D := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := @interior_subset _
      (@Pi.topologicalSpace (Fin r) _ fun _ => gammaTopology O) (signedSet D) _ hz
    have e : y = z := funext fun i => congrArg Prod.snd (congrFun hyz i)
    rwa [← e]
  have hmem : γ ∈ @interior _ (@Pi.topologicalSpace (Fin r) _ fun _ => Preorder.topology
      (Additive O.ValueGroupˣ)) D :=
    @interior_maximal _ (@Pi.topologicalSpace (Fin r) _ fun _ => Preorder.topology
      (Additive O.ValueGroupˣ)) _ _ hsub hopen _ hα
  rw [h] at hmem
  exact hmem

variable [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **The positive signed values of the support of an affine piece of rank less than `r` have
`Γ`-dimension less than `r`.** -/
theorem gammaDimLT_signedSet_support
    (avoid : RealizesAffineAvoidance G (fun _ D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D))
    (lang : ValueLanguage (J := JG) G) {r : ℕ} (p : DefinablePiece JG G r) (hrank : p.rank < r) :
    GammaDimLT O (signedSet p.support) r := by
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  have _ : OrderTopology (Additive O.ValueGroupˣ) := ⟨rfl⟩
  have _ : DenselyOrdered (Additive O.ValueGroupˣ) := inferInstanceAs (DenselyOrdered O.ValueGroupˣ)
  have _ : Nontrivial (Additive O.ValueGroupˣ) := inferInstanceAs (Nontrivial O.ValueGroupˣ)
  exact gammaDimLT_of_interior_eq_empty (interior_signedSet_eq_empty
    (interior_eq_empty_of_no_independent G avoid (support_definable lang p)
      fun ⟨y, hy, hli⟩ => support_not_independent p hrank y hy hli))

end Dimension

/-! ### The tensor of a normalized remainder -/

section Tensor

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance tensAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance tensSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)

/-- **The residue object of all positive units of degree `l`**, with the volume form `1`. -/
@[expose]
def unitsObj (l : ℕ) : (muGammaRES M₀ S).Obj l :=
  posResObj (unitSet O v (Equiv.refl (Fin l)) univ) (unit_univ_definable O v hv hO.out P S _)
    (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i) (fun _ => 1)
    (isRVSet_unitForm (unit_univ_definable O v hv hO.out P S _))

variable {k : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
  (p : DefinablePiece JG G R.rect.r)
  (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (lang : ValueLanguage (J := JG) G)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat in
omit [IsStrictOrderedRing F] in
/-- The residue factor of the normalized remainder is the product of the residue factor of the
remainder and of the positive units of the eliminated coordinates. -/
theorem remUnitObj_cls (hsupp : R.rect.values = p.support) :
    (muGammaRES M₀ S).cls ((remWRect R p hv interpret hmul lang hsupp).unitObj hv hs) =
      (muGammaRES M₀ S).cls (R.unitObj hv hs) *
        (muGammaRES M₀ S).cls (unitsObj hv hs (remLost R p)) := by
  refine (GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S) ?_).trans
    (cls_res_prod laws sat _ _ (R.unitObj hv hs).2 (unitsObj hv hs (remLost R p)).2)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · change x ∈ unitSet O v (Equiv.refl _) (remUnits R p) ↔ _
    unfold remUnits
    rw [packedProduct_code]
    exact Iff.rfl
  · exact sumElim_comp_finSumFinEquiv (α := RV0 O) x.val
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    exact (mul_one _).symm

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem remLost_add : remLost R p + p.rank = R.rect.r :=
  Nat.sub_add_cancel (rank_le_height R p)

/-- The bijection `B(z) ↦ ((1, …, 1), z)`. -/
@[expose]
def remSplit (x : Fin R.rect.r → SignedValueGroup O) : Fin R.rect.r → SignedValueGroup O :=
  fun i => Sum.elim (fun _ => (1 : SignedValueGroup O)) (fun j => x (p.frame.free j))
    (finSumFinEquiv.symm ((finCongr (remLost_add R p)).symm i))

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem remSplit_comp (x : Fin R.rect.r → SignedValueGroup O) :
    remSplit R p x ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv =
      Sum.elim (fun _ => 1) (x ∘ p.frame.free) := by
  funext i
  show Sum.elim _ _ (finSumFinEquiv.symm ((finCongr (remLost_add R p)).symm
    (finCongr (remLost_add R p) (finSumFinEquiv i)))) = _
  simp only [Equiv.symm_apply_apply]
  rfl

/-- The inverse of `remSplit`. -/
@[expose]
def remJoin (w : Fin R.rect.r → SignedValueGroup O) : Fin R.rect.r → SignedValueGroup O :=
  remValues R p (w ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv ∘ Sum.inr)

/-- The points `((1, …, 1), z)` with `z ∈ D`. -/
@[expose]
def remOnesSet : Set (Fin R.rect.r → SignedValueGroup O) :=
  {w | (w ∘ finCongr (remLost_add R p)) ∘ finSumFinEquiv ∘ Sum.inl ∈
      ({fun _ => 1} : Set (Fin (remLost R p) → SignedValueGroup O)) ∧
    (w ∘ finCongr (remLost_add R p)) ∘ finSumFinEquiv ∘ Sum.inr ∈ signedSet p.domain}

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem remSplit_mem (hsupp : R.rect.values = p.support) {x : Fin R.rect.r → SignedValueGroup O}
    (hx : x ∈ signedSet R.rect.values) : remSplit R p x ∈ remOnesSet R p := by
  rw [hsupp] at hx
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
  have h := remSplit_comp R p (positiveValueLabel O ∘ p.frame.eval z)
  refine ⟨?_, ?_⟩
  · change (remSplit R p _ ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv) ∘ Sum.inl = _
    rw [h]
    rfl
  · change (remSplit R p _ ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv) ∘ Sum.inr ∈ _
    rw [h]
    refine ⟨z, hz, ?_⟩
    funext j
    change positiveValueLabel O (z j) = positiveValueLabel O (p.frame.eval z (p.frame.free j))
    rw [show p.frame.eval z (p.frame.free j) = z j from congrFun (p.frame.project_eval z) j]

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem remJoin_remSplit (hsupp : R.rect.values = p.support) {x : Fin R.rect.r → SignedValueGroup O}
    (hx : x ∈ signedSet R.rect.values) : remJoin R p (remSplit R p x) = x := by
  rw [hsupp] at hx
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
  unfold remJoin
  have h := remSplit_comp R p (positiveValueLabel O ∘ p.frame.eval z)
  have e : remSplit R p (positiveValueLabel O ∘ p.frame.eval z) ∘ finCongr (remLost_add R p) ∘
      finSumFinEquiv ∘ Sum.inr = positiveValueLabel O ∘ z := by
    change (remSplit R p _ ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv) ∘ Sum.inr = _
    rw [h]
    funext j
    change positiveValueLabel O (p.frame.eval z (p.frame.free j)) = positiveValueLabel O (z j)
    rw [show p.frame.eval z (p.frame.free j) = z j from congrFun (p.frame.project_eval z) j]
  rw [e, remValues_label]

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem remJoin_mem (hsupp : R.rect.values = p.support) {w : Fin R.rect.r → SignedValueGroup O}
    (hw : w ∈ remOnesSet R p) : remJoin R p w ∈ signedSet R.rect.values := by
  obtain ⟨-, ⟨z, hz, hzw⟩⟩ := hw
  unfold remJoin
  rw [show w ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv ∘ Sum.inr = positiveValueLabel O ∘ z from
    hzw.symm, remValues_label, hsupp]
  exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem remSplit_remJoin {w : Fin R.rect.r → SignedValueGroup O} (hw : w ∈ remOnesSet R p) :
    remSplit R p (remJoin R p w) = w := by
  obtain ⟨h1, ⟨z, hz, hzw⟩⟩ := hw
  have hc : Function.Bijective (finCongr (remLost_add R p) ∘ finSumFinEquiv) :=
    ((finCongr (remLost_add R p)).bijective.comp finSumFinEquiv.bijective)
  have key : remSplit R p (remJoin R p w) ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv =
      w ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv := by
    rw [remSplit_comp]
    funext i
    rcases i with a | j
    · exact (congrFun h1 a).symm
    · change remJoin R p w (p.frame.free j) = w (finCongr (remLost_add R p) (finSumFinEquiv (.inr j)))
      unfold remJoin
      rw [show w ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv ∘ Sum.inr = positiveValueLabel O ∘ z
        from hzw.symm, remValues_label]
      change positiveValueLabel O (p.frame.eval z (p.frame.free j)) = _
      rw [show p.frame.eval z (p.frame.free j) = z j from congrFun (p.frame.project_eval z) j]
      exact congrFun hzw j
  funext i
  obtain ⟨c, rfl⟩ := hc.2 i
  exact congrFun key c

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem prod_remSplit (x : Fin R.rect.r → SignedValueGroup O) :
    ∏ i, remSplit R p x i = ∏ j, x (p.frame.free j) := by
  rw [Fintype.prod_equiv (finSumFinEquiv.trans (finCongr (remLost_add R p))).symm
    (fun i => remSplit R p x i) (fun c => remSplit R p x (finCongr (remLost_add R p)
      (finSumFinEquiv c))) (fun i => by simp), Fintype.prod_sum_type]
  have e (c) : remSplit R p x (finCongr (remLost_add R p) (finSumFinEquiv c)) =
      Sum.elim (fun _ => 1) (x ∘ p.frame.free) c := congrFun (remSplit_comp R p x) c
  simp only [e, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Function.comp_apply]

include hmul in
omit [IsStrictOrderedRing F] [LinearOrder F] in
/-- The graph of `remSplit` is definable. -/
theorem remSplit_graph_definable :
    A.Definable JS {v : Fin R.rect.r ⊕ Fin R.rect.r → SignedValueGroup O |
      ∀ c, v (.inr c) = remSplit R p (v ∘ Sum.inl) c} := by
  rw [Set.ofPred_forall]
  refine Set.definable_iInter_of_finite fun c => ?_
  rcases hc : finSumFinEquiv.symm ((finCongr (remLost_add R p)).symm c) with a | j
  · convert (gdef_one (J := JS) (A := A) hmul).preimage_comp
      (fun _ : Fin 1 => (Sum.inr c : Fin R.rect.r ⊕ Fin R.rect.r)) using 1
    ext v
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, remSplit, hc, Sum.elim_inl]
  · convert gdef_eq (J := JS) (A := A) (Sum.inr c : Fin R.rect.r ⊕ Fin R.rect.r)
      (Sum.inl (p.frame.free j)) using 1
    ext v
    simp only [mem_ofPred_eq, remSplit, hc, Sum.elim_inr, Function.comp_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] [LinearOrder F] in
theorem fin_one_mul_eq (a b : Fin (1 * 1)) : a = b :=
  Fin.ext (by have := a.isLt; have := b.isLt; omega)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] [LinearOrder F] in
theorem svg_split_identity (a P X c : SignedValueGroup O) :
    1 * (a * (P⁻¹ * X) * c) * (X⁻¹ * P) = a * c := by
  calc 1 * (a * (P⁻¹ * X) * c) * (X⁻¹ * P) = a * c * (P⁻¹ * P) * (X * X⁻¹) := by
        rw [one_mul]; ac_rfl
    _ = a * c := by rw [inv_mul_cancel, mul_inv_cancel, mul_one, mul_one]

variable (avoid : RealizesAffineAvoidance G
    (fun _ D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D))
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ]

include interpret hmul lang avoid in
/-- The value factor of a remainder is the product of the point `(1, …, 1)` of degree `l` and of
the value factor of the normalized remainder. -/
theorem remValueObj_cls (hsupp : R.rect.values = p.support) (hrank : p.rank < R.rect.r) :
    (muGamma (J := JS) A F).cls (R.valueObj interpret) =
      (muGamma (J := JS) A F).cls (onesObj hmul (remLost R p)) *
        (muGamma (J := JS) A F).cls ((remWRect R p hv interpret hmul lang hsupp).valueObj interpret) := by
  rw [← cls_prod_gamma F hmul, ← cls_relabel_cast_gamma F (remLost_add R p)]
  apply GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
  let V := ((onesObj hmul (remLost R p)).prod hmul
    ((remWRect R p hv interpret hmul lang hsupp).valueObj interpret)).relabel
      (finCongr (remLost_add R p))
  let Φ : (R.valueObj interpret).data.points ≃ V.data.points :=
    { toFun := fun q => ⟨Fin.mk 0 (by show 0 < 1 * 1; omega),
        ⟨remSplit R p q.2.val, remSplit_mem R p hsupp q.2.property⟩⟩
      invFun := fun q => ⟨Fin.mk 0 (by show 0 < 1; omega),
        ⟨remJoin R p q.2.val, remJoin_mem R p hsupp q.2.property⟩⟩
      left_inv := fun q => Sigma.subtype_ext (Fin.subsingleton_one.elim _ _)
        (remJoin_remSplit R p hsupp q.2.property)
      right_inv := fun q => Sigma.subtype_ext (fin_one_mul_eq _ _)
        (remSplit_remJoin R p q.2.property) }
  refine MuValueObject.isomorphic_of_dimLT _ V Φ (fun i j => ?_) (fun q => ?_) (fun t => ?_)
  · have h := ((signedSet_definable interpret R.rect.valuesDef).preimage_comp
      (Sum.inl : Fin R.rect.r → Fin R.rect.r ⊕ Fin R.rect.r)).inter
        (remSplit_graph_definable R p hmul)
    convert h using 1
    ext v
    constructor
    · rintro ⟨x, hx, y, hy, hΦ⟩
      have e : remSplit R p x.val = y.val := congrArg (fun q : V.data.points => q.2.val) hΦ
      refine ⟨?_, fun c => ?_⟩
      · change v ∘ Sum.inl ∈ signedSet R.rect.values
        rw [← hx]
        exact x.property
      · rw [← hx]
        exact (congrFun hy c).symm.trans (congrFun e c).symm
    · rintro ⟨h1, h2⟩
      have e : v ∘ Sum.inr = remSplit R p (v ∘ Sum.inl) := funext h2
      refine ⟨⟨v ∘ Sum.inl, h1⟩, rfl, ⟨v ∘ Sum.inr, ?_⟩, rfl, ?_⟩
      · rw [e]
        exact remSplit_mem R p hsupp h1
      · exact Sigma.subtype_ext (fin_one_mul_eq _ _) e.symm
  · obtain ⟨t, x, hx⟩ := q
    have hx' := hx
    change x ∈ signedSet R.rect.values at hx'
    rw [hsupp] at hx'
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx'
    have hfree : (positiveValueLabel O ∘ p.frame.eval z) ∘ p.frame.free = positiveValueLabel O ∘ z :=
      funext fun j => by
        change positiveValueLabel O (p.frame.eval z (p.frame.free j)) = _
        rw [show p.frame.eval z (p.frame.free j) = z j from congrFun (p.frame.project_eval z) j]
        rfl
    have hinr : (remSplit R p (positiveValueLabel O ∘ p.frame.eval z) ∘
        finCongr (remLost_add R p)) ∘ finSumFinEquiv ∘ Sum.inr = positiveValueLabel O ∘ z := by
      change (remSplit R p _ ∘ finCongr (remLost_add R p) ∘ finSumFinEquiv) ∘ Sum.inr = _
      rw [remSplit_comp, ← hfree]
      rfl
    change (R.form (positiveValueLabel O ∘ p.frame.eval z)).2 =
      ((1 : SignedValueGroup O) * remForm R p ((remSplit R p (positiveValueLabel O ∘ p.frame.eval z) ∘
        finCongr (remLost_add R p)) ∘ finSumFinEquiv ∘ Sum.inr)).2 *
      (valueJacobian O (positiveValueLabel O ∘ p.frame.eval z)
        (remSplit R p (positiveValueLabel O ∘ p.frame.eval z))).2
    rw [hinr, ← Prod.snd_mul]
    unfold valueJacobian
    rw [prod_remSplit, show (fun j => (positiveValueLabel O ∘ p.frame.eval z) (p.frame.free j)) =
      positiveValueLabel O ∘ z from hfree]
    unfold remForm
    rw [remValues_label, svg_split_identity, Prod.snd_mul]
    exact (mul_one _).symm
  · change GammaDimLT O (signedSet R.rect.values) R.rect.r
    rw [hsupp]
    exact gammaDimLT_signedSet_support avoid lang p hrank

include laws sat interpret hmul lang avoid in
/-- **A remainder and its normalized remainder have the same tensor**, in any semiring receiving
the residue semiring and the value semiring in which the residue object of the positive units of
degree `l` balances the point `(1, …, 1)` of `Γ^l`. -/
theorem remainder_tens (hsupp : R.rect.values = p.support) (hrank : p.rank < R.rect.r)
    {Tg : Type*} [Semiring Tg] (res : (muGammaRES M₀ S).Semiring →+* Tg)
    (val : (muGamma (J := JS) A F).Semiring →+* Tg)
    (balPt : ∀ l, res ((muGammaRES M₀ S).cls (unitsObj hv hs l)) =
      val ((muGamma (J := JS) A F).cls (onesObj hmul l))) :
    R.tens interpret hv hs res val =
      (remWRect R p hv interpret hmul lang hsupp).tens interpret hv hs res val := by
  unfold WRect.tens
  rw [remUnitObj_cls hv hs R p interpret hmul lang laws sat hsupp,
    remValueObj_cls hv R p interpret hmul lang avoid hsupp hrank, map_mul, map_mul,
    ← balPt, mul_assoc]

end Tensor

end IntegrationTCVF.Section3
