module

public import TCVFSection3.NegOneTrivial
public import TCVFSection3.FiniteValueRing

/-!
# `K₊ μΓRES[*]` is commutative

The exchange rule `[A][B] = [-1]^{kl}[B][A]` holds in `K₊ μΓRES[*]`, since the isomorphism of the
exchange is one between residue objects. When `kl` is odd both degrees are positive, and `[-1]`
acts as the identity on the class of `B × A` (`cls_res_minusOne_mul_eq`). So the classes commute,
and `K₊ μΓRES[*]` is a commutative semiring (`residueCommSemiring`), as needed for the tensor
product of Remark 3.18.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 FirstOrder FirstOrder.Language Set

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Products

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

theorem MuGammaRVObject.point_isResidue (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (MuGammaRVObject.point (S := S) t ht ht0).IsResidue :=
  (rvObject_isResidue_iff _ _ _ (MuGammaRVObject.point (S := S) t ht ht0).toRVObject).mpr
    (Set.Subsingleton.finite fun _ _ _ _ => funext fun i => i.elim0)

theorem MuGammaRVObject.relabel_isResidue {m n : ℕ}
    {U : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S m} (e : Fin m ≃ Fin n)
    (hU : U.IsResidue) : (U.relabel e).IsResidue :=
  (rvObject_isResidue_iff _ _ _ (U.relabel e).toRVObject).mpr
    ((rvObject_isResidue_iff _ _ _ U.toRVObject).mp hU)

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat in
/-- The class of a product of residue objects in `K₊ μΓRES[*]`. -/
theorem cls_res_prod {k l : ℕ} (U : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k)
    (V : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S l) (hU : U.IsResidue)
    (hV : V.IsResidue) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨U.prod V, MuGammaRVObject.prod_isResidue hU hV⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (k + l)) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
          (⟨U, hU⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) *
        (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
          (⟨V, hV⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj l) :=
  GradedScissors.cls_eq_mul (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
    (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) (W := ⟨U.prod V, MuGammaRVObject.prod_isResidue hU hV⟩)
    (MuGammaRVObject.isomorphic_refl laws sat (U.prod V))

variable (neg : rv O (-1) ∈ S.carrier .rv)

include laws sat in
/-- `U × [-1] ≅ (U, -ω)`, after identifying `k + 0` with `k`. -/
theorem prod_minusOnePoint_isomorphic {k : ℕ}
    (X : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) :
    ((X.prod (minusOnePoint neg)).relabel (finCongr (Nat.add_zero k))).Isomorphic
      (X.negForm neg) := by
  let τ : Fin X.arity ≃ Fin (X.arity + 0) := finCongr (Nat.add_zero X.arity).symm
  have hcoord (x : Fin (X.arity + 0) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inl = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ X.carrier) (hcoord x)
    exact ⟨fun h => e.mp h.1, fun h => ⟨e.mpr h, mem_univ _⟩⟩
  · have hx : (⟨x.val ∘ τ, by exact (congrArg (· ∈ X.carrier) (hcoord x.val)).mp x.property.1⟩ :
        X.carrier) = ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ :=
      Subtype.ext (hcoord x.val).symm
    funext i
    change X.label ⟨x.val ∘ τ, _⟩ i = Sum.elim (X.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, _⟩)
      (fun j : Fin 0 => j.elim0)
      (finSumFinEquiv.symm ((finCongr (Nat.add_zero k)).symm ((1 : Equiv.Perm (Fin k)) i)))
    rw [Equiv.Perm.one_apply, finSumFinEquiv_symm_add_zero, Sum.elim_inl, hx]
    rfl
  · have hx : (⟨x.val ∘ τ, by exact (congrArg (· ∈ X.carrier) (hcoord x.val)).mp x.property.1⟩ :
        X.carrier) = ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ :=
      Subtype.ext (hcoord x.val).symm
    change X.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, _⟩ *
        signedLabel O hO.out (rv O (((-1 : ℤˣ) : ℤ) : K)) =
      X.form ⟨x.val ∘ τ, _⟩ * signElement O (-1) * signElement O (Equiv.Perm.sign 1)
    rw [hx, Equiv.Perm.sign_one, map_one, mul_one, signedLabel_signRep]

include laws sat in
/-- `[(U, ω)] · [-1] = [(U, -ω)]` in `K₊ μΓRES[*]`. -/
theorem cls_res_mul_minusOne {k : ℕ}
    (X : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (hX : X.IsResidue) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨X, hX⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) *
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj 0) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨X.negForm neg, hX⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) := by
  have hprod : (X.prod (minusOnePoint neg)).IsResidue :=
    MuGammaRVObject.prod_isResidue hX (MuGammaRVObject.minusOnePoint_isResidue neg)
  rw [← cls_res_prod laws sat X (minusOnePoint neg) hX (MuGammaRVObject.minusOnePoint_isResidue neg),
    ← cls_res_relabel_cast laws sat (Nat.add_zero k) _ hprod hprod]
  exact GradedScissors.cls_eq_of_iso (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
    (prod_minusOnePoint_isomorphic laws sat neg X)

end Products

section Commutative

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include laws sat hres trace cells smooth separate witness in
/-- `[(U, -ω)] = [(U, ω)]` in `K₊ μΓRES[k]` for every `k > 0`. -/
theorem cls_res_negForm_pos {k : ℕ} (hk : 0 < k)
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (hW : W.IsResidue) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨W.negForm neg, hW⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨W, hW⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact cls_res_negForm laws sat neg hres trace cells smooth T separate witness W hW

include laws sat neg hres trace cells smooth separate witness in
/-- **The classes of `K₊ μΓRES[*]` commute**: the exchange rule, and `[-1]` acts as the identity
in positive degree. -/
theorem cls_res_mul_comm {k l : ℕ}
    (U : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k)
    (V : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj l) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls U *
        (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls V =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls V *
        (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls U := by
  obtain ⟨U, hU⟩ := U
  obtain ⟨V, hV⟩ := V
  have hVU : (V.prod U).IsResidue := MuGammaRVObject.prod_isResidue hV hU
  rw [← cls_res_prod laws sat U V hU hV, ← cls_res_prod laws sat V U hV hU]
  rcases Nat.even_or_odd (k * l) with he | ho
  · have hts : signedLabel O hO.out (rv O ((((1 : ℤˣ)) : ℤ) : K)) =
        signElement O (Equiv.Perm.sign (blockSwap k l)) := by
      rw [sign_blockSwap, he.neg_one_pow, signedLabel_signRep]
    have iso := exchange_isomorphic laws sat (signRep_mem neg 1) (signRep_ne_zero 1) hts U V
    have hpt := MuGammaRVObject.point_isResidue (S := S) _ (signRep_mem neg 1) (signRep_ne_zero 1)
    have hres1 := MuGammaRVObject.prod_isResidue hVU hpt
    rw [GradedScissors.cls_eq_of_iso (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
      (U := ⟨U.prod V, MuGammaRVObject.prod_isResidue hU hV⟩)
      (V := ⟨_, MuGammaRVObject.relabel_isResidue _ hres1⟩) iso,
      cls_res_relabel_cast laws sat _ _ hres1 (MuGammaRVObject.relabel_isResidue _ hres1), cls_res_prod laws sat _ _ hVU hpt,
      GradedScissors.cls_eq_one (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
        (U := ⟨_, hpt⟩) ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr
          ⟨mem_univ _, fun _ _ => funext fun i => i.elim0⟩,
          fun _ => (signedLabel_signRep (O := O) 1).trans (map_one _)⟩, mul_one]
  · have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at ho
    have hl : 0 < l := Nat.pos_of_ne_zero fun h => by simp [h] at ho
    have hts : signedLabel O hO.out (rv O ((((-1 : ℤˣ)) : ℤ) : K)) =
        signElement O (Equiv.Perm.sign (blockSwap k l)) := by
      rw [sign_blockSwap, ho.neg_one_pow, signedLabel_signRep]
    have iso := exchange_isomorphic laws sat (signRep_mem neg (-1)) (signRep_ne_zero (-1)) hts U V
    have hpt := MuGammaRVObject.minusOnePoint_isResidue (S := S) neg
    have hres1 := MuGammaRVObject.prod_isResidue hVU hpt
    rw [GradedScissors.cls_eq_of_iso (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
      (U := ⟨U.prod V, MuGammaRVObject.prod_isResidue hU hV⟩)
      (V := ⟨_, MuGammaRVObject.relabel_isResidue _ hres1⟩) iso,
      cls_res_relabel_cast laws sat _ _ hres1 (MuGammaRVObject.relabel_isResidue _ hres1), cls_res_prod laws sat _ _ hVU hpt,
      cls_res_mul_minusOne laws sat neg _ hVU,
      cls_res_negForm_pos laws sat neg hres trace cells smooth T separate witness (by omega) _ hVU]

/-- `K₊ μΓRES[*]` as a commutative semiring. -/
@[expose, instance_reducible]
def residueCommSemiring :
    CommSemiring (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  { (inferInstance : Semiring (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring) with
    mul_comm := GradedScissors.semiring_mul_comm _ fun U V =>
      cls_res_mul_comm laws sat neg hres trace cells smooth T separate witness U V }

end Commutative

end IntegrationTCVF.Section3
