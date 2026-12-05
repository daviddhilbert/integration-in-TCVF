module

public import TCVFSection3.ResidueRays

/-!
# Remark 3.24 · Ring maps killing `P` square `[H^♯]` and `[1]` to zero

`remark_3_24`: if a ring homomorphism `D` out of `K μΓRV[*]` sends `P = [1] - [RV°°]` (`Pclass`,
unit volume forms) to `0`, then `D [H^♯]` and `D [1]` both square to `0`. No grading on `D` is
needed. Only these two images are treated here; that the target `B / I` of `𝔼` vanishes in
degrees at least two is part of Proposition 3.23 (`prop_3_23_vanish`).

The ingredients, with `a = D [H^♯]`, `u = D [1]` and `c = D [-1]` (`minusOnePoint`):

* `relation_H_sq` together with `[K^+] = -[1]` (`rcls_Tobj_add_one`) gives `a² = a u`;
* `RV°°` splits as `H^♯` and its negative, and the negation `negMap` turns the latter into
  `[-1][H^♯]` (`cls_Hneg`, `rcls_RVoo`), so `u = (1 + c) a`;
* combining the two gives `c a² = 0`; since `c² = 1` (`cls_minusOnePoint_sq`) and `c` commutes
  with `a` (`cls_point_mul_comm`), `a² = 0`, and then `u² = (1 + c)² a² = 0`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder
open FirstOrder.Language Set Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Negation in `RV` -/

section Negation

theorem rv_neg_one_mul_pos {t : RV0 O} (ht : t ≠ 0) (hp : ¬ IsPositiveRV O t) :
    IsPositiveRV O (rv O (-1) * t) := by
  obtain ⟨y, rfl⟩ := rv_surjective O t
  have hy : y ≠ 0 := fun h => ht (by rw [h, map_zero])
  rw [isPositiveRV_rv_iff O hO.out, not_lt] at hp
  rw [← map_mul, isPositiveRV_rv_iff O hO.out]
  have : y < 0 := lt_of_le_of_ne hp hy
  linarith

theorem not_pos_rv_neg_one_mul {t : RV0 O} (hp : IsPositiveRV O t) :
    ¬ IsPositiveRV O (rv O (-1) * t) := by
  obtain ⟨y, rfl⟩ := rv_surjective O t
  rw [isPositiveRV_rv_iff O hO.out] at hp
  rw [← map_mul, isPositiveRV_rv_iff O hO.out]
  intro h
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rv_neg_one_mul_mul (t : RV0 O) : rv O (-1) * (rv O (-1) * t) = t := by
  obtain ⟨y, rfl⟩ := rv_surjective O t
  rw [← map_mul, ← map_mul, neg_one_mul, neg_one_mul, neg_neg]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem unsignedValue_rv_neg_one_mul (t : RV0 O) :
    unsignedValue O (rv O (-1) * t) = unsignedValue O t := by
  rw [map_mul, unsignedValue_rv]
  simp

theorem commGroup_mul_mul_div_aux {G : Type*} [CommGroup G] (c a r : G) :
    c * (a * r) / (c * a) = r := by
  rw [div_eq_iff_eq_mul]
  ac_rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rv_mul_mul_div_aux {c a r : RV0 O} (hc : c ≠ 0) (ha : a ≠ 0) (hr : r ≠ 0) :
    c * (a * r) / (c * a) = r := by
  obtain ⟨c', rfl⟩ := WithZero.ne_zero_iff_exists.mp hc
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨r', rfl⟩ := WithZero.ne_zero_iff_exists.mp hr
  simp only [← WithZero.coe_mul, ← WithZero.coe_div]
  exact congrArg _ (commGroup_mul_mul_div_aux c' a' r')

end Negation

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The base contains `0`. -/
theorem zero_mem_base : (0 : RV0 O) ∈ S.carrier .rv :=
  S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)

/-- The image of a class of `K₊ μΓRV` in `K μΓRV`. -/
theorem toRing_cls_eq {k : ℕ} (U : MuGammaRVObject M₀ S k) :
    (muGammaRV M₀ S).toRing ((muGammaRV M₀ S).cls U) = (muGammaRV M₀ S).rcls U :=
  GradedScissors.toRing_cls (C := muGammaRV M₀ S) U

/-! ### Multiplying by a point -/

/-- `[t] · [(A, ω)] = [(A, vrv(t) ω)]` for a point `t` of degree `0`. -/
theorem cls_point_mul_ofSet (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) {n : ℕ} {A : Set (Fin n → RV0 O)}
    (hA : isRVSet M₀ S A) (hnz : ∀ x ∈ A, ∀ i, x i ≠ 0)
    (ω ω' : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hω' : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω' (w ∘ Sum.inl)})
    (hωω' : ∀ x, ω' x = signedLabel O hO.out t * ω x) :
    (muGammaRV M₀ S).cls (MuGammaRVObject.point t ht ht0) *
      (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet A hA hnz ω hω) =
      (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet A hA hnz ω' hω') := by
  rw [← cls_prod laws sat, ← cls_relabel_cast laws sat (Nat.zero_add n)
    ((MuGammaRVObject.point t ht ht0).prod (MuGammaRVObject.ofSet A hA hnz ω hω))]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
  let τ : Fin n ≃ Fin (0 + n) := finCongr (Nat.zero_add n).symm
  have hcoord (x : Fin (0 + n) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inr = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp [τ]
  have hmem (y : Fin (0 + n) → RV0 O) :
      (y ∘ finSumFinEquiv ∘ Sum.inl ∈ (univ : Set (Fin 0 → RV0 O)) ∧
        y ∘ finSumFinEquiv ∘ Sum.inr ∈ A) ↔ y ∘ τ ∈ A := by
    rw [hcoord]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => hmem x) 1
    (fun x => ?_) (fun x => ?_)
  · obtain ⟨y', _⟩ := x
    let y : Fin (0 + n) → RV0 O := y'
    funext i
    change y (τ i) = Sum.elim (fun j : Fin 0 => j.elim0)
      (fun j => y (finSumFinEquiv (Sum.inr j)))
      (finSumFinEquiv.symm ((finCongr (Nat.zero_add n)).symm i))
    rw [finSumFinEquiv_symm_zero_add, Sum.elim_inr, Equiv.apply_symm_apply]
    exact congrFun (hcoord y).symm i
  · obtain ⟨y', _⟩ := x
    let y : Fin (0 + n) → RV0 O := y'
    change signedLabel O hO.out t * ω (y ∘ finSumFinEquiv ∘ Sum.inr) =
      ω' (y ∘ τ) * signElement O (Equiv.Perm.sign 1)
    rw [hcoord, hωω', Equiv.Perm.sign_one, map_one, mul_one]

/-! ### `RV°° = H^♯ ⊔ (-H)^♯` -/

variable (O) in
/-- `(-H)^♯`: negative leading terms of unsigned value less than `1`. -/
@[expose]
def Hneg : Set (Fin 1 → RV0 O) :=
  {x | x 0 ≠ 0 ∧ ¬ IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1}

variable (O) in
/-- `RV°° = rv(𝔪 ∖ 0)`: nonzero leading terms of unsigned value less than `1`. -/
@[expose]
def RVoo : Set (Fin 1 → RV0 O) := {x | x 0 ≠ 0 ∧ unsignedValue O (x 0) < 1}

omit [IsStrictOrderedRing K] hO in
theorem RVoo_eq : RVoo O = Hset O ∪ Hneg O := by
  ext x
  change (x 0 ≠ 0 ∧ unsignedValue O (x 0) < 1) ↔
    (IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1) ∨
      (x 0 ≠ 0 ∧ ¬ IsPositiveRV O (x 0) ∧ unsignedValue O (x 0) < 1)
  constructor
  · rintro ⟨h0, h1⟩
    by_cases hp : IsPositiveRV O (x 0)
    · exact Or.inl ⟨hp, h1⟩
    · exact Or.inr ⟨h0, hp, h1⟩
  · rintro (⟨hp, h1⟩ | ⟨h0, _, h1⟩)
    · exact ⟨hp.ne_zero, h1⟩
    · exact ⟨h0, h1⟩

omit [IsStrictOrderedRing K] hO in
theorem disjoint_Hset_Hneg : Disjoint (Hset O) (Hneg O) :=
  Set.disjoint_left.mpr fun _ hx hx' => hx'.2.1 hx.1

omit [IsStrictOrderedRing K] hO in
theorem Hneg_ne_zero : ∀ x ∈ Hneg O, ∀ i, x i ≠ 0 := fun x hx i => by
  rw [Fin.fin_one_eq_zero i]
  exact hx.1

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem RVoo_ne_zero : ∀ x ∈ RVoo O, ∀ i, x i ≠ 0 := fun x hx i => by
  rw [Fin.fin_one_eq_zero i]
  exact hx.1

variable (neg : rv O (-1) ∈ S.carrier .rv)

include neg in
theorem isRVSet_Hneg : isRVSet M₀ S (Hneg O) := by
  have h := isRVSet_inter (isRVSet_compl (isRVSet_eq_param (S := S) (0 : Fin 1) 0 zero_mem_base))
    (isRVSet_inter (isRVSet_compl (isRVSet_pos (S := S) (0 : Fin 1)))
      (isRVSet_small (S := S) neg (0 : Fin 1)))
  exact h

include neg in
theorem isRVSet_RVoo : isRVSet M₀ S (RVoo O) := by
  have h := isRVSet_inter (isRVSet_compl (isRVSet_eq_param (S := S) (0 : Fin 1) 0 zero_mem_base))
    (isRVSet_small (S := S) neg (0 : Fin 1))
  exact h

/-! ### The map `s ↦ -s` -/

/-- `s ↦ rv(-1) s`. -/
@[expose]
def negMap (y : Fin 1 → RV0 O) : Fin 1 → RV0 O := fun _ => rv O (-1) * y 0

theorem negMap_mem_Hset {x : Fin 1 → RV0 O} (hx : x ∈ Hneg O) : negMap x ∈ Hset O := by
  refine ⟨rv_neg_one_mul_pos hx.1 hx.2.1, ?_⟩
  change unsignedValue O (rv O (-1) * x 0) < 1
  rw [unsignedValue_rv_neg_one_mul]
  exact hx.2.2

theorem negMap_mem_Hneg {y : Fin 1 → RV0 O} (hy : y ∈ Hset O) : negMap y ∈ Hneg O := by
  refine ⟨mul_ne_zero rv_neg_one_ne_zero hy.1.ne_zero, not_pos_rv_neg_one_mul hy.1, ?_⟩
  change unsignedValue O (rv O (-1) * y 0) < 1
  rw [unsignedValue_rv_neg_one_mul]
  exact hy.2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem negMap_negMap (y : Fin 1 → RV0 O) : negMap (negMap y) = y := by
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact rv_neg_one_mul_mul (y 0)

theorem negMap_partials {a : Fin 1 → RV0 O} (ha' : a ∈ Hneg O) :
    HasNormalizedPartials O negMap a !![1] := by
  have ha : a 0 ≠ 0 := ha'.1
  refine hasNormalizedPartials_of_eventually _ a (fun _ _ s => s) (fun i j => ?_) _
    (fun i j => ?_)
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    filter_upwards [eventually_ne_nhds (one_ne_zero (α := Residue O))] with s hs
    have hι : residueRV O s ≠ 0 := residueRV_ne_zero hs
    change rvResidue O (rv O (-1) * (a 0 * residueRV O
      (Function.update (1 : Fin 1 → Residue O) 0 s 0)) / (rv O (-1) * a 0)) = s
    rw [Function.update_self, rv_mul_mul_div_aux rv_neg_one_ne_zero ha hι, rvResidue_residueRV]
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    exact hasOrderDerivAt_id' 1

include neg in
theorem definable_negMap_graph :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : Hneg O => (negMap x.val : Fin 1 → RV0 O)) := by
  have hD : isRVSet M₀ S
      ({w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → RV0 O | w ∘ (Sum.inl ∘ Sum.inl) ∈ Hneg O} ∩
        ({w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → RV0 O | w (.inr 0) = rv O (-1)} ∩
          {w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → RV0 O |
            w (.inl (.inr 0)) = w (.inr 0) * w (.inl (.inl 0))})) :=
    isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) (Sum.inl ∘ Sum.inl) (isRVSet_Hneg neg))
      (isRVSet_inter (isRVSet_eq_param (S := S) _ _ neg) (isRVSet_mul (S := S) _ _ _))
  have h := isRVSet_project (M := M₀) (S := S) hD
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ x : Hneg O, x.val = a .rv ∘ Sum.inl ∧ negMap x.val = a .rv ∘ Sum.inr) ↔
    ∃ y : Fin 1 → RV0 O, a .rv ∘ Sum.inl ∈ Hneg O ∧ y 0 = rv O (-1) ∧
      a .rv (.inr 0) = y 0 * a .rv (.inl 0)
  constructor
  · rintro ⟨⟨x, hx⟩, hxa, hmap⟩
    refine ⟨fun _ => rv O (-1), hxa ▸ hx, rfl, ?_⟩
    have h1 : rv O (-1) * x 0 = a .rv (.inr 0) := congrFun hmap 0
    have h2 : x 0 = a .rv (.inl 0) := congrFun hxa 0
    rw [← h1, h2]
  · rintro ⟨y, hx, hy, hmul⟩
    refine ⟨⟨_, hx⟩, rfl, funext fun j => ?_⟩
    rw [Fin.fin_one_eq_zero j]
    change rv O (-1) * a .rv (.inl 0) = a .rv (.inr 0)
    rw [hmul, hy]

/-- `(-H)^♯` with the volume form `1`. -/
abbrev HnegObj : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet (Hneg O) (isRVSet_Hneg neg) Hneg_ne_zero (fun _ => 1)
    (isRVSet_unitForm (isRVSet_Hneg neg))

/-- `H^♯` with the volume form `-1`. -/
abbrev HsignObj : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet (Hset O) (isRVSet_Hset neg) Hset_ne_zero
    (fun _ => signedLabel O hO.out (rv O (((-1 : ℤˣ) : ℤ) : K)))
    (isRVSet_constForm (isRVSet_Hset neg) (signRep_mem neg (-1)) (signRep_ne_zero (-1)))

/-- `RV°°` with the volume form `1`. -/
abbrev RVooObj : MuGammaRVObject M₀ S 1 :=
  MuGammaRVObject.ofSet (RVoo O) (isRVSet_RVoo neg) RVoo_ne_zero (fun _ => 1)
    (isRVSet_unitForm (isRVSet_RVoo neg))

/-- `s ↦ -s` is an isomorphism from `((-H)^♯, 1)` onto `(H^♯, -1)`: its `RV`-Jacobian is `-1`. -/
theorem Hneg_isomorphic (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S) :
    (HnegObj (S := S) neg).Isomorphic (HsignObj neg) := by
  let F : (Hneg O) ≃ (Hset O) :=
    { toFun := fun x => ⟨negMap x.val, negMap_mem_Hset x.property⟩
      invFun := fun y => ⟨negMap y.val, negMap_mem_Hneg y.property⟩
      left_inv := fun x => Subtype.ext (negMap_negMap x.val)
      right_inv := fun y => Subtype.ext (negMap_negMap y.val) }
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ F (definable_negMap_graph neg) negMap
    (fun _ => rfl) (fun _ => !![1]) (fun _ => 1) (fun x _ => negMap_partials x.property)
    (fun x _ => ?_) (fun x => ?_)
  · simp only [Matrix.det_fin_one_of, residueRV_one, map_one, WithZero.coe_one]
  · obtain ⟨y', hy⟩ := x
    let y : Fin 1 → RV0 O := y'
    change (1 : SignedValueGroup O) = signedLabel O hO.out (rv O (((-1 : ℤˣ) : ℤ) : K)) *
      valueJacobian O (fun i => signedLabel O hO.out (y i))
        (fun i => signedLabel O hO.out (rv O (-1) * y 0)) * signElement O 1
    have hy0 : y 0 ≠ 0 := hy.1
    simp only [valueJacobian, Fin.prod_univ_one]
    rw [signedLabel_mul' rv_neg_one_ne_zero hy0, signedLabel_rv_neg_one, signedLabel_signRep,
      map_one, mul_one, mul_comm (signElement O (-1)) (signedLabel O hO.out (y 0)),
      inv_mul_cancel_left, signElement_mul_self]

/-- `[(-H)^♯] = [-1][H^♯]` in the total semiring `K₊ μΓRV[*]`, with `[-1]` of degree `0` and the
other two classes of degree one. -/
theorem cls_Hneg (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S) :
    (muGammaRV M₀ S).cls (HnegObj (S := S) neg) =
      (muGammaRV M₀ S).cls (minusOnePoint neg) * (muGammaRV M₀ S).cls (Hobj (S := S) neg) := by
  rw [GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S) (Hneg_isomorphic neg laws sat),
    cls_point_mul_ofSet laws sat _ _ (isRVSet_Hset neg) Hset_ne_zero (fun _ => 1)
      (fun _ => signedLabel O hO.out (rv O (((-1 : ℤˣ) : ℤ) : K)))
      (isRVSet_unitForm (isRVSet_Hset neg))
      (isRVSet_constForm (isRVSet_Hset neg) (signRep_mem neg (-1)) (signRep_ne_zero (-1)))
      (fun _ => (mul_one _).symm)]

/-- `[RV°°] = [H^♯] + [-1][H^♯]` in the ring `K μΓRV[*]`, on classes of degree one. -/
theorem rcls_RVoo (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S) :
    (muGammaRV M₀ S).rcls (RVooObj (S := S) neg) =
      (muGammaRV M₀ S).rcls (Hobj (S := S) neg) +
        (muGammaRV M₀ S).rcls (minusOnePoint neg) * (muGammaRV M₀ S).rcls (Hobj (S := S) neg) := by
  have hcut := cls_ofSet_union laws sat (isRVSet_RVoo neg) (isRVSet_Hset neg) (isRVSet_Hneg neg)
    RVoo_ne_zero disjoint_Hset_Hneg RVoo_eq.symm (fun _ => 1)
    (isRVSet_unitForm (isRVSet_RVoo neg)) (isRVSet_unitForm (isRVSet_Hset neg))
    (isRVSet_unitForm (isRVSet_Hneg neg))
  have h := congrArg (muGammaRV M₀ S).toRing (hcut.trans (congrArg (_ + ·) (cls_Hneg neg laws sat)))
  simp only [map_add, map_mul] at h
  rw [← toRing_cls_eq, ← toRing_cls_eq, ← toRing_cls_eq]
  exact h

/-- `P = [1] - [RV°°]`, a degree-one element of the ring `K μΓRV[*]`, both classes with the volume
form `1`. -/
@[expose]
def Pclass : (muGammaRV M₀ S).Ring :=
  (muGammaRV M₀ S).rcls (oneObj (S := S)) - (muGammaRV M₀ S).rcls (RVooObj (S := S) neg)

/-- **Remark 3.24.** For a ring homomorphism `D` on `K μΓRV[*]` that kills `P`, the images of
`[H^♯]` and `[1]` have square `0`. -/
theorem remark_3_24 (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (hres : ResidueFieldQE O L) {R : Type*} [Ring R] (D : (muGammaRV M₀ S).Ring →+* R)
    (hP : D (Pclass (S := S) neg) = 0) :
    D ((muGammaRV M₀ S).rcls (Hobj (S := S) neg)) ^ 2 = 0 ∧
      D ((muGammaRV M₀ S).rcls (oneObj (S := S))) ^ 2 = 0 := by
  set a := D ((muGammaRV M₀ S).rcls (Hobj (S := S) neg))
  set u := D ((muGammaRV M₀ S).rcls (oneObj (S := S)))
  set c := D ((muGammaRV M₀ S).rcls (minusOnePoint (S := S) neg))
  set t := D ((muGammaRV M₀ S).rcls (Tobj (S := S)))
  have h1 : a * a + a * t = 0 := by
    have := congrArg D (relation_H_sq laws sat neg)
    simpa only [map_add, map_mul, map_zero] using this
  have h2 : t + u = 0 := by
    have := congrArg D (rcls_Tobj_add_one laws sat hres)
    simpa only [map_add, map_zero] using this
  have h3 : u = a + c * a := by
    have hP' : u = D ((muGammaRV M₀ S).rcls (RVooObj (S := S) neg)) := by
      rw [Pclass, map_sub] at hP
      exact sub_eq_zero.mp hP
    rw [hP', rcls_RVoo neg laws sat, map_add, map_mul]
  have hc2 : c * c = 1 := by
    have := congrArg (fun x => D ((muGammaRV M₀ S).toRing x)) (cls_minusOnePoint_sq laws sat neg)
    simp only [map_pow, map_one, toRing_cls_eq] at this
    rw [← sq]
    exact this
  have hca : c * a = a * c := by
    have := congrArg (fun x => D ((muGammaRV M₀ S).toRing x))
      (cls_point_mul_comm laws sat (signRep_mem neg (-1)) (signRep_ne_zero (-1)) (Hobj (S := S) neg))
    simp only [map_mul, toRing_cls_eq] at this
    exact this
  have ht : t = -u := eq_neg_of_add_eq_zero_left h2
  have haa : a * a = a * u := by
    rw [ht, mul_neg, ← sub_eq_add_neg] at h1
    exact sub_eq_zero.mp h1
  have hcaa : c * (a * a) = 0 := by
    have e : a * u = a * a + c * (a * a) := by
      rw [h3, mul_add, ← mul_assoc, ← hca, mul_assoc]
    exact add_eq_left.mp (haa.trans e).symm
  have hA : a * a = 0 :=
    calc a * a = c * c * (a * a) := by rw [hc2, one_mul]
      _ = c * (c * (a * a)) := by rw [mul_assoc]
      _ = 0 := by rw [hcaa, mul_zero]
  have hac : a * (1 + c) = (1 + c) * a := by rw [mul_add, add_mul, mul_one, one_mul, hca]
  refine ⟨by rw [sq]; exact hA, ?_⟩
  have hu : u = (1 + c) * a := by rw [h3, add_mul, one_mul]
  rw [sq, hu]
  calc (1 + c) * a * ((1 + c) * a) = (1 + c) * (a * (1 + c)) * a := by simp only [mul_assoc]
    _ = (1 + c) * ((1 + c) * a) * a := by rw [hac]
    _ = (1 + c) * (1 + c) * (a * a) := by simp only [mul_assoc]
    _ = 0 := by rw [hA, mul_zero]

end Canonical

end IntegrationTCVF.Section3
