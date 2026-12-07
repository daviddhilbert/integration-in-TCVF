module

public import TCVFSection5.Lemma516FinalGluing
public import TCVFSection5.StandardContractionFacts
import all TCVFSection5.Lemma516FinalGluing
import all TCVFSection5.BlowupOrdinary

/-!
# Definition 5.2 and Remark 5.3

Definition 5.2 allows two kinds of aperture for an elementary blowup of `U`: a definable constant
`t ∈ RV₀` (read as a constant function), or, when `U` is doubly bounded, a definable function
`U → RV`, which takes no zero value. `Aperture.IsAdmissible` expresses this, and
`BlowupData.IsAdmissible` asks it of every elementary blowup of a blowup.

Remark 5.3 restricts the blowups that are used: in `μRV[k]` all elementary blowups have aperture
`(∞, 0)` (`BlowupData.IsOrdinary`), and in `μRV^db[k]` all are annular with doubly bounded sources
(`BlowupData.IsAnnular`). Both kinds are admissible, so the blowup relations `BlowupStep` and
`DbBlowupStep` are exactly the admissible blowups of these two kinds
(`blowupStep_iff_admissible`, `dbBlowupStep_iff_admissible`). The remark's other assertions:
an elementary blowup forces `dim_RV U < k` (`finiteDelete_rvDim_lt`), there is at most one aperture
`(∞, 0)` (`Aperture.eq_of_point_eq_zero`), and a blowup of a doubly bounded object by annular
elementary blowups of doubly bounded sources is doubly bounded
(`BlowupData.result_isDoublyBounded`). The last uses only countable saturation of `RV` over the
base and Lemma 2.31 (`Aperture.annular_lower_bound_of_value_bound`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set
open scoped IntegrationTCVF.Section3

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
local notation "RV" => RV0 O

/-! ### Definition 5.2 -/

/-- **Definition 5.2**, the apertures of an elementary blowup of `U`: a definable constant
`t ∈ RV₀`, or, when `U` is doubly bounded, a definable function `t : U → RV` (with no zero value).
In both cases `τ = |vrv ∘ t|` is nonnegative (`Aperture.nonneg`). -/
@[expose]
def Aperture.IsAdmissible {k : ℕ} {U : MuRVObject M₀ S k} (t : Aperture U) : Prop :=
  (∃ c : RV, ∀ x, t.point x = c) ∨ (U.IsDoublyBounded ∧ t.IsAnnular)

/-- **Definition 5.2**: a blowup all of whose elementary blowups have admissible apertures. -/
@[expose]
def BlowupData.IsAdmissible {d : ℕ} {V : MuRVObject M₀ S (d + 1)} (D : BlowupData V) : Prop :=
  ∀ i, (D.aperture i).IsAdmissible

theorem Aperture.isAdmissible_zero {k : ℕ} (U : MuRVObject M₀ S k) :
    (Aperture.zero U).IsAdmissible :=
  Or.inl ⟨0, fun _ => rfl⟩

theorem BlowupData.IsOrdinary.isAdmissible {d : ℕ} {V : MuRVObject M₀ S (d + 1)}
    {D : BlowupData V} (h : D.IsOrdinary) : D.IsAdmissible :=
  fun i => Or.inl ⟨0, h i⟩

theorem BlowupData.IsAnnular.isAdmissible {d : ℕ} {V : MuRVObject M₀ S (d + 1)}
    {D : BlowupData V} (h : D.IsAnnular) : D.IsAdmissible :=
  fun i => Or.inr ⟨(h i).2, (h i).1⟩

/-! ### Remark 5.3 -/

/-- **Remark 5.3**: the blowups of `μRV[k]` are the admissible blowups whose elementary blowups
all have aperture `(∞, 0)`. -/
theorem blowupStep_iff_admissible {d : ℕ} (V W : MuRVObject M₀ S (d + 1)) :
    BlowupStep V W ↔ ∃ D : BlowupData V, D.IsAdmissible ∧ D.IsOrdinary ∧ W = D.result :=
  ⟨fun ⟨D, hD, hW⟩ => ⟨D, hD.isAdmissible, hD, hW⟩, fun ⟨D, _, hD, hW⟩ => ⟨D, hD, hW⟩⟩

/-- **Remark 5.3**: the blowups of `μRV^db[k]` are the admissible blowups whose elementary
blowups are all annular with doubly bounded sources. -/
theorem dbBlowupStep_iff_admissible {d : ℕ} (V W : (muRVdb M₀ S).Obj (d + 1)) :
    DbBlowupStep V W ↔ ∃ D : BlowupData V.1, D.IsAdmissible ∧ D.IsAnnular ∧ W.1 = D.result :=
  ⟨fun ⟨D, hD, hW⟩ => ⟨D, hD.isAdmissible, hD, hW⟩, fun ⟨D, _, hD, hW⟩ => ⟨D, hD, hW⟩⟩

/-- **Remark 5.3**: there is at most one aperture `(∞, 0)` on `U`, so at most one elementary
blowup of aperture `(∞, 0)` in a given coordinate. -/
theorem Aperture.eq_of_point_eq_zero {k : ℕ} {U : MuRVObject M₀ S k} {t t' : Aperture U}
    (ht : ∀ x, t.point x = 0) (ht' : ∀ x, t'.point x = 0) : t = t' := by
  obtain ⟨p, g, n⟩ := t
  obtain ⟨p', g', n'⟩ := t'
  obtain rfl : p = p' := funext fun x => (ht x).trans (ht' x).symm
  rfl

/-- A nonzero `RV`-valued function with definable graph has doubly bounded values on a doubly
bounded object, from countable saturation of `RV` over the base and Lemma 2.31. -/
theorem values_doublyBounded_of_value_bound (sat : RVCountableSaturation S)
    (value_bound : ∀ {k : ℕ} (U : Set (Fin k → RV0 O)) (g : (Fin k → RV0 O) → O.ValueGroup),
      IsDoublyBoundedRV O U → (∀ t ∈ U, g t ≠ 0) → ValueGraphDefinable (L := L) O P U g →
        IsDoublyValueBounded ((fun t (_ : Unit) => g t) '' U))
    {k : ℕ} {U : MuRVObject M₀ S k} (hU : U.IsDoublyBounded)
    (f : U.carrier → RV) (hf : ∀ x, f x ≠ 0)
    (defF : SortedDefinableOver M₀ S.carrier (rvGraph (X := Z) (fun x (_ : Fin 1) => f x))) :
    IsDoublyValueBounded (range fun x : U.carrier => fun _ : Unit => unsignedValue O (f x)) := by
  classical
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin U.arity → RV) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  let A := U.toRVObject
  obtain ⟨N, _, cover⟩ := A.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  let Q (i : Fin N) := A.tagPiece lt i.val
  have hQ (i : Fin N) : isRVSet M₀ S (Q i) := A.tagPiece_definable lt hlt i.val
  let X (i : Fin N) := U.restrict (Q i) (hQ i) (fun _ hx => hx.1)
  let val (i : Fin N) (x : (X i).carrier) := f ⟨x.val, x.property.1⟩
  let V (i : Fin N) := range (X i).label
  let Y (i : Fin N) := range fun x : (X i).carrier => fun _ : Unit => unsignedValue O (val i x)
  have bounds (i : Fin N) : IsDoublyValueBounded (Y i) := by
    have inj : Function.Injective (X i).label := by
      intro a b he
      have e := A.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
        (fun a b hne => lt_or_gt_of_ne (fun h => hne (toLex.injective h))) i.val
        (a₁ := a) (a₂ := b) he
      exact e
    let e : (X i).carrier ≃ V i := Equiv.ofInjective _ inj
    let g (t : Fin k → RV) := if ht : t ∈ V i then unsignedValue O (val i (e.symm ⟨t, ht⟩)) else 1
    have gr (x : (X i).carrier) : g ((X i).label x) = unsignedValue O (val i x) := by
      have h : (X i).label x ∈ V i := mem_range_self x
      rw [show g ((X i).label x) = unsignedValue O (val i (e.symm (e x))) from dite_eq_left h]
      rw [e.symm_apply_apply]
    have defVal : SortedDefinableOver M₀ S.carrier
        (rvGraph (X := Z) (fun x : (X i).carrier => fun _ : Fin 1 => val i x)) :=
      rvGraph_restrict (fun _ hx => hx.1) _ defF (hQ i)
    have hLabel : IsDoublyBoundedRV O (V i) := isDoublyBoundedRV_mono (label_range_doublyBounded hU)
      (by rintro _ ⟨x, rfl⟩; exact mem_range_self (⟨x.val, x.property.1⟩ : U.carrier))
    let p : Fin U.arity ⊕ Fin k → Fin (k + 1) ⊕ Fin U.arity :=
      Sum.elim Sum.inr (Sum.inl ∘ Fin.castSucc)
    let q : Fin U.arity ⊕ Fin 1 → (Fin (k + 1) ⊕ Fin U.arity) ⊕ Fin 1 :=
      Sum.map Sum.inr id
    have hG : ValueGraphDefinable (L := L) O P (V i) g := by
      have hp' : isRVSet M₀ S {s : Fin U.arity ⊕ Fin k → RV |
          ∃ x : (X i).carrier, x.val = s ∘ Sum.inl ∧ (X i).label x = s ∘ Sum.inr} := (X i).graph
      have hq' : isRVSet M₀ S {s : Fin U.arity ⊕ Fin 1 → RV |
          ∃ x : (X i).carrier, x.val = s ∘ Sum.inl ∧ (fun _ : Fin 1 => val i x) = s ∘ Sum.inr} := defVal
      have hp := isRVSet_precomp p hp'
      have hq := isRVSet_precomp q hq'
      have hv := isRVSet_unsignedValue_eq (S := S) (.inr 0 : (Fin (k + 1) ⊕ Fin U.arity) ⊕ Fin 1)
        (.inl (.inl (Fin.last k)))
      have hd := isRVSet_project (isRVSet_inter hp (isRVSet_project (isRVSet_inter hq hv)))
      unfold ValueGraphDefinable
      convert (SortedDefinableOver.mono hd fun _ => subset_univ _) using 1
      ext z
      symm
      let a := z .rv
      change (∃ t : Fin U.arity → RV,
        (∃ x : (X i).carrier, x.val = t ∧ (X i).label x = Fin.init a) ∧
        ∃ v : Fin 1 → RV, (∃ x : (X i).carrier, x.val = t ∧ (fun _ : Fin 1 => val i x) = v) ∧
          unsignedValue O (v 0) = unsignedValue O (a (Fin.last k))) ↔
        Fin.init a ∈ V i ∧ unsignedValue O (a (Fin.last k)) = g (Fin.init a)
      constructor
      · rintro ⟨t, ⟨x, hx, hl⟩, v, ⟨y, hy, hv'⟩, he⟩
        have hxy : y = x := Subtype.ext (hy.trans hx.symm)
        subst y
        refine ⟨⟨x, hl⟩, ?_⟩
        exact he.symm.trans ((congrArg (unsignedValue O) (congrFun hv' 0).symm).trans
          ((gr x).symm.trans (congrArg g hl)))
      · rintro ⟨⟨x, hx⟩, he⟩
        exact ⟨x.val, ⟨x, rfl, hx⟩, (fun _ => val i x), ⟨x, rfl, rfl⟩,
          (he.trans ((congrArg g hx).symm.trans (gr x))).symm⟩
    have hn (t : Fin k → RV) (ht : t ∈ V i) : g t ≠ 0 := by
      obtain ⟨x, rfl⟩ := ht
      rw [gr]
      exact unsignedValue_ne_zero O (hf _)
    have := value_bound (V i) g hLabel hn hG
    apply this.subset
    rintro _ ⟨x, rfl⟩
    exact ⟨(X i).label x, mem_range_self x, funext fun _ => gr x⟩
  apply (isDoublyValueBounded_iUnion bounds).subset
  rintro _ ⟨x, rfl⟩
  have hx : x.val ∈ ⋃ i : Fin N, Q i := cover.symm ▸ x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, ⟨⟨x.val, hi⟩, rfl⟩⟩

/-- **Remark 5.3**: an annular aperture on a doubly bounded object has a positive uniform lower
value bound, from countable saturation of `RV` over the base and Lemma 2.31. -/
theorem Aperture.annular_lower_bound_of_value_bound (sat : RVCountableSaturation S)
    (value_bound : ∀ {k : ℕ} (U : Set (Fin k → RV0 O)) (g : (Fin k → RV0 O) → O.ValueGroup),
      IsDoublyBoundedRV O U → (∀ t ∈ U, g t ≠ 0) → ValueGraphDefinable (L := L) O P U g →
        IsDoublyValueBounded ((fun t (_ : Unit) => g t) '' U))
    {k : ℕ} {U : MuRVObject M₀ S k} (hU : U.IsDoublyBounded) (t : Aperture U) (ht : t.IsAnnular) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x, γ ≤ unsignedValue O (t.point x) := by
  obtain ⟨γ, hγ, hb⟩ := values_doublyBounded_of_value_bound sat value_bound hU t.point ht t.graph
  exact ⟨γ, hγ, fun x => (hb _ (mem_range_self x) ()).1⟩

/-- **Remark 5.3**: an annular elementary blowup of a doubly bounded object is doubly bounded. -/
theorem elementaryBlowup_isDoublyBounded_of_value_bound (sat : RVCountableSaturation S)
    (value_bound : ∀ {k : ℕ} (U : Set (Fin k → RV0 O)) (g : (Fin k → RV0 O) → O.ValueGroup),
      IsDoublyBoundedRV O U → (∀ t ∈ U, g t ≠ 0) → ValueGraphDefinable (L := L) O P U g →
        IsDoublyValueBounded ((fun t (_ : Unit) => g t) '' U))
    {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (hU : U.IsDoublyBounded) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) (ht : t.IsAnnular) :
    (elementaryBlowup U j hj t).IsDoublyBounded :=
  elementaryBlowup_isDoublyBounded hU j hj t ht
    (Aperture.annular_lower_bound_of_value_bound sat value_bound hU t ht)

/-- **Remark 5.3**: a blowup of a doubly bounded object whose elementary blowups are annular with
doubly bounded sources is doubly bounded. -/
theorem BlowupData.result_isDoublyBounded (sat : RVCountableSaturation S)
    (value_bound : ∀ {k : ℕ} (U : Set (Fin k → RV0 O)) (g : (Fin k → RV0 O) → O.ValueGroup),
      IsDoublyBoundedRV O U → (∀ t ∈ U, g t ≠ 0) → ValueGraphDefinable (L := L) O P U g →
        IsDoublyValueBounded ((fun t (_ : Unit) => g t) '' U))
    {d : ℕ} {V : MuRVObject M₀ S (d + 1)} (hV : V.IsDoublyBounded) (D : BlowupData V)
    (hD : D.IsAnnular) : D.result.IsDoublyBounded := by
  apply tagSum_isDoublyBounded
  refine Fin.cases ?_ (fun i => ?_)
  · exact (D.remainingDb (U := ⟨V, hV⟩)).2
  · exact elementaryBlowup_isDoublyBounded_of_value_bound sat value_bound (hD i).2 (D.coord i)
      (D.finiteDelete i) (D.aperture i) (hD i).1

end IntegrationTCVF.Section5
