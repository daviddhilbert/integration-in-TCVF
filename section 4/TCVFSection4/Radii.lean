module

public import TCVFSection4.Inputs
public import TCVFSection3.GenericVFRegularity
public import Section5.CanonicalAtomicTuples

/-!
# Definable `𝔬`-partitions by maximal radii

Lemmas 4.3 and 4.5 use `exists_definable_oPartition` to choose the largest good radius at
each point of a definable set of positive field arity. For each `RV` index `t`, the test
`Φ t` is a predicate on all subsets of the field tuple space. If `Φ t D` holds, it holds
for every subset `D' ⊆ D`. It also holds for unions of good open polydiscs with a common
center. The test on open polydiscs is definable with ambient parameters in the center,
a field representative of the radius, and `t`. Each point `(a, t)` must have a good open
polydisc of nonzero radius centered at `a`, and every good set `D` containing `a` must
lie in the bounded ambient set `B t`.

Holly normal form and `value_cells_of_holly` express the good radii as a finite union of points
and intervals. For a densely ordered value group, `exists_isGreatest_radiiSet` gives a largest
radius from this description, nonemptiness, boundedness, and closure under the indicated unions.
The choices give a definable `𝔬`-partition to which Lemma 2.35 can be applied.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder FirstOrder.Language Set

universe u

/-! ### Suprema of finite unions of cells -/

section Cells

variable {Γ : Type*} [LinearOrder Γ] [DenselyOrdered Γ]

/-- A nonempty unary cell that is bounded above has a least upper bound. -/
theorem IsUnaryCell.exists_isLUB {T : Set Γ} (hT : IsUnaryCell T) (hne : T.Nonempty)
    (hbdd : BddAbove T) : ∃ s, IsLUB T s := by
  obtain ⟨b, hb⟩ := hbdd
  rcases hT with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, c, rfl⟩
  · exact ⟨b, hb, fun x hx => hx (mem_univ b)⟩
  · exact ⟨a, isLUB_singleton⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨a, isLUB_Iio⟩
  · obtain ⟨x, hx⟩ := hne
    have hab : a < b := lt_of_lt_of_le hx (hb hx)
    exact ⟨b, hb, fun y hy => hy hab⟩
  · exact ⟨c, isLUB_Ioo (nonempty_Ioo.mp hne)⟩

/-- A nonempty finite union of unary cells that is bounded above has a least upper bound. -/
theorem exists_isLUB_of_cells {B : Set Γ}
    (hc : ∃ C : Finset (Set Γ), (∀ T ∈ C, IsUnaryCell T) ∧ B = ⋃ T ∈ C, T)
    (hne : B.Nonempty) (hbdd : BddAbove B) : ∃ s, IsLUB B s := by
  classical
  obtain ⟨C, hC, rfl⟩ := hc
  induction C using Finset.induction_on with
  | empty => simp at hne
  | insert T C hTC ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at hC hne hbdd ⊢
    by_cases hT : T.Nonempty
    · obtain ⟨s, hs⟩ :=
        IsUnaryCell.exists_isLUB (hC T (Or.inl rfl)) hT (hbdd.mono subset_union_left)
      by_cases hR : (⋃ x ∈ C, x).Nonempty
      · obtain ⟨r, hr⟩ := ih (fun T' hT' => hC T' (Or.inr hT')) hR (hbdd.mono subset_union_right)
        exact ⟨max s r, hs.union hr⟩
      · rw [not_nonempty_iff_eq_empty.mp hR, union_empty]
        exact ⟨s, hs⟩
    · rw [not_nonempty_iff_eq_empty.mp hT, empty_union] at hne hbdd ⊢
      exact ih (fun T' hT' => hC T' (Or.inr hT')) hne hbdd

end Cells

/-! ### Radii of polydiscs with a hereditary property -/

section Radii

variable {K : Type*} [Field K] {O : ValuationSubring K} {n : Type*}

variable (O) in
/-- The radii `γ ∈ |Γ|` such that the open polydisc `𝔬(a, γ)` has the property `Φ`. -/
@[expose]
def radiiSet (Φ : Set (n → K) → Prop) (a : n → K) : Set O.ValueGroup :=
  IntegrationTCVF.Section2.goodRadii (O := O) univ Φ a

variable {Φ : Set (n → K) → Prop}

/-- Moving the center inside a good polydisc does not change the good radii. -/
theorem radiiSet_eq_of_mem (hΦ : ∀ D D', Φ D → D' ⊆ D → Φ D') {a b : n → K} {γ : O.ValueGroup}
    (hγ : γ ∈ radiiSet O Φ a) (hb : b ∈ openPolydisc O a γ) :
    radiiSet O Φ b = radiiSet O Φ a :=
  IntegrationTCVF.Section2.goodRadii_eq (fun _ _ _ _ h hsub => hΦ _ _ h hsub) hγ hb

/-- If every good polydisc around `a` lies in a bounded set, the good radii are bounded above. -/
theorem bddAbove_radiiSet [DenselyOrdered O.ValueGroup] (i₀ : n) {B : Set (n → K)}
    (hB : IsBoundedVF O B) {a : n → K} (hΦ : ∀ γ ∈ radiiSet O Φ a, openPolydisc O a γ ⊆ B) :
    BddAbove (radiiSet O Φ a) := by
  classical
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff B).mp hB
  refine ⟨max β (O.valuation (a i₀)), fun γ hγ => ?_⟩
  by_contra! hlt
  obtain ⟨δ, hδ1, hδ2⟩ := exists_between hlt
  obtain ⟨c, hc⟩ := O.valuation_surjective δ
  have hβδ : β < δ := lt_of_le_of_lt (le_max_left _ _) hδ1
  have haδ : O.valuation (a i₀) < δ := lt_of_le_of_lt (le_max_right _ _) hδ1
  let x : n → K := Function.update a i₀ (a i₀ + c)
  have hx : x ∈ openPolydisc O a γ := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [x, Function.update_self, add_sub_cancel_left, hc]
      exact hδ2
    · simp only [x, Function.update_of_ne hi, sub_self, map_zero]
      exact zero_lt_iff.mpr hγ.1
  have hxi : O.valuation (x i₀) = δ := by
    simp only [x, Function.update_self]
    rw [Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact haδ), hc]
  have := hb x (hΦ γ hγ hx) i₀
  rw [hxi] at this
  exact (lt_of_lt_of_le hβδ this).false

/-- The largest good radius exists when the good radii form a nonempty bounded finite union of
cells and the property passes to unions of good polydiscs around `a`. -/
theorem exists_isGreatest_radiiSet [DenselyOrdered O.ValueGroup] [Finite n]
    (hΦ : ∀ D D', Φ D → D' ⊆ D → Φ D') {a : n → K}
    (hΦu : ∀ G : Set O.ValueGroup, (∀ γ ∈ G, Φ (openPolydisc O a γ)) →
      Φ (⋃ γ ∈ G, openPolydisc O a γ))
    (hc : ∃ C : Finset (Set O.ValueGroup), (∀ T ∈ C, IsUnaryCell T) ∧ radiiSet O Φ a = ⋃ T ∈ C, T)
    (hne : (radiiSet O Φ a).Nonempty) (hbdd : BddAbove (radiiSet O Φ a)) :
    ∃ γ, IsGreatest (radiiSet O Φ a) γ := by
  obtain ⟨s, hs⟩ := exists_isLUB_of_cells hc hne hbdd
  refine ⟨s, ?_, hs.1⟩
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hγ₀.1) (hs.1 hγ₀))
  -- every point of `𝔬(a, s)` lies in a good polydisc of radius below `s`
  have hunion : openPolydisc O a s ⊆ ⋃ γ ∈ radiiSet O Φ a, openPolydisc O a γ := by
    intro x hx
    classical
    cases isEmpty_or_nonempty n with
    | inl _ => exact mem_biUnion hγ₀ (fun i => isEmptyElim i)
    | inr _ =>
      have : Fintype n := Fintype.ofFinite n
      let μ := Finset.univ.sup' Finset.univ_nonempty (fun i => O.valuation (x i - a i))
      have hμ : μ < s := (Finset.sup'_lt_iff _).mpr fun i _ => hx i
      have hnot : ¬ μ ∈ upperBounds (radiiSet O Φ a) := fun h => (hs.2 h).not_gt hμ
      simp only [mem_upperBounds, not_forall, not_le, exists_prop] at hnot
      obtain ⟨γ, hγ, hμγ⟩ := hnot
      exact mem_biUnion hγ fun i =>
        lt_of_le_of_lt (Finset.le_sup' (fun i => O.valuation (x i - a i)) (Finset.mem_univ i)) hμγ
  exact ⟨hs0, subset_univ _, hΦ _ _ (hΦu _ fun γ hγ => hγ.2.2) hunion⟩

end Radii

/-! ### Definability with parameters -/

section Definable

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- A set of field tuples definable in the one-sorted valued field with parameters `Q` from the
base is definable over the base. -/
theorem mixedPredS_of_convex {S : SortedSubstructure M₀} {Q : Set K} (hQ : Q ⊆ S.carrier .vf)
    {k : ℕ} {D : Set (Fin k → K)}
    (hD : letI := convexStructure O L; Q.Definable (convexLanguage L) D) {I R : Type}
    (e : Fin k → I) :
    MixedPred (O := O) (J := L) (P := P) S (fun (v : I → K) (_ : R → RV0 O) => v ∘ e ∈ D) := by
  have h := sortedDefinable_of_convexDefinable (hO := hO.out) (power := P) F.minusOne
    hF.realize_minusOne hD S.carrier hQ
  let ρ : ∀ s, MixedVariables k Empty s → VRVars I R s
    | .vf => e
    | .rv => Empty.elim
  exact SortedDefinableOver.pullback_relabel h ρ

/-- A set of field tuples definable in the one-sorted valued field (with parameters) gives a
definable relation in the canonical structure. -/
theorem mixedPred_of_convex {k : ℕ} {D : Set (Fin k → K)}
    (hD : letI := convexStructure O L; (univ : Set K).Definable (convexLanguage L) D)
    {I R : Type} (e : Fin k → I) :
    MixedPred ⊤ₛ (fun (v : I → K) (_ : R → RV0 O) => v ∘ e ∈ D) :=
  IntegrationTCVF.Section4.mixedPredS_of_convex hF (S := ⊤ₛ) (fun _ _ => Set.mem_univ _) hD e

open Term in
/-- `v(x_i - x_j) < v(x_l)` is definable over the base. -/
theorem mixedPredS_val_sub_lt_val {S : SortedSubstructure M₀} {I R : Type} (i j l : I) :
    MixedPred (O := O) (J := L) (P := P) S (I := I) (R := R)
      (fun v _ => O.valuation (v i - v j) < O.valuation (v l)) := by
  let := convexStructure O L
  let F' := fieldTermsToConvex F.toFieldTerms
  have hD : (∅ : Set K).Definable (convexLanguage L)
      {w : Fin 3 → K | O.valuation (w 0 - w 1) < O.valuation (w 2)} := by
    refine definable_iff_exists_formula_sum.mpr
      ⟨discMemberFormula F' false (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)), ?_⟩
    ext w
    simpa [F', openDisc] using
      (realize_discMemberFormula O (interpretsFieldTerms_toConvex hF.toInterpretsFieldTerms O)
        false (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))
        (Sum.elim (↑) w : (∅ : Set K) ⊕ Fin 3 → K)).symm
  exact (IntegrationTCVF.Section4.mixedPredS_of_convex hF (empty_subset _) hD
    ![i, j, l]).congr fun _ _ => Iff.rfl

/-- The order of values `v(x_i - x_j) < v(x_k)` is definable. -/
theorem mixedPred_val_sub_lt_val
    (_H : letI := convexStructure O L; CurveInputs K (convexLanguage L)) {I R : Type} (i j k : I) :
    MixedPred ⊤ₛ (fun (v : I → K) (_ : R → RV0 O) =>
      O.valuation (v i - v j) < O.valuation (v k)) :=
  IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF i j k

/-- The order of values `v(x_i) < v(x_k)` is definable. -/
theorem mixedPred_val_lt {I R : Type} (i k : I) :
    MixedPred ⊤ₛ (fun (v : I → K) (_ : R → RV0 O) => O.valuation (v i) < O.valuation (v k)) := by
  let := convexStructure O L
  have hv := def_valuation_lt F.toFieldTerms hF.toInterpretsFieldTerms O
  exact (mixedPred_of_convex hF hv (R := R) ![i, k]).congr fun _ _ => Iff.rfl

omit hF in
/-- Fixing all coordinates but one field coordinate of a relation definable with parameters gives
a set of `VF` definable with parameters. -/
theorem mixedPred_fix {Y R : Type} {Q : (Y ⊕ Unit → K) → (R → RV0 O) → Prop}
    (h : MixedPred ⊤ₛ Q) (y : Y → K) (t : R → RV0 O) :
    SortedDefinableOver M₀ (fun _ => univ)
      {v : ∀ s, MixedVariables 1 Empty s → CanonicalSort O s |
        Q (Sum.elim y (fun _ => v .vf 0)) t} := by
  let ρ : ∀ s, VRVars (Y ⊕ Unit) R s → (MixedVariables 1 Empty s ⊕ VRVars Y R s)
    | .vf => Sum.elim Sum.inr (fun _ => Sum.inl 0)
    | .rv => Sum.inr
  have h1 := SortedDefinableOver.pullback_relabel h ρ
  have h2 := (h1.fix_right (vrPoint y t)).mono (fun _ => subset_univ _)
  convert h2 using 1
  ext v
  change Q _ _ ↔ Q _ _
  exact Iff.of_eq (congrArg₂ Q (funext fun i => by rcases i with i | i <;> rfl) rfl)

/-- **Definable `𝔬`-partitions by maximal radii.** For each `t`, the test `Φ t` on all subsets
of `VF^n` is closed under arbitrary subsets of good sets and under unions of good open
polydiscs with a common center. On open polydiscs the test is definable with ambient
parameters in the center, a field representative of the radius, and `t`. At every
`(a, t) ∈ A` there is a good open polydisc of nonzero radius centered at `a`, and every
good set `D` containing `a` lies in the bounded set `B t`. Choosing the largest good radius
at each point gives an `𝔬`-partition of the definable set `A` with a definable graph. -/
theorem exists_definable_oPartition [DenselyOrdered O.ValueGroup] {n m : ℕ} [NeZero n]
    (holly : ∀ U : Set K, SortedDefinableOver M₀ (fun _ => univ)
      {v : ∀ s, MixedVariables 1 Empty s → CanonicalSort O s | v .vf 0 ∈ U} →
        UnaryValuativeSet O U)
    (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A))
    (Φ : (Fin m → RV0 O) → Set (Fin n → K) → Prop)
    (hanti : ∀ t D D', Φ t D → D' ⊆ D → Φ t D')
    (hunion : ∀ t a (G : Set O.ValueGroup), (∀ γ ∈ G, Φ t (openPolydisc O a γ)) →
      Φ t (⋃ γ ∈ G, openPolydisc O a γ))
    (hdef : MixedPred ⊤ₛ (I := Fin n ⊕ Unit) (fun v t =>
      Φ t (openPolydisc O (v ∘ Sum.inl) (O.valuation (v (Sum.inr ()))))))
    (hloc : ∀ x ∈ A, ∃ γ ≠ 0, Φ x.2 (openPolydisc O x.1 γ))
    {B : (Fin m → RV0 O) → Set (Fin n → K)} (hB : ∀ t, IsBoundedVF O (B t))
    (hΦB : ∀ x ∈ A, ∀ D, Φ x.2 D → x.1 ∈ D → D ⊆ B x.2) :
    ∃ p, IsOPartition O A p ∧ MixedValueGraphDefinable (L := L) O P A p ∧
      ∀ x ∈ A, IsGreatest (radiiSet O (Φ x.2) x.1) (p x) := by
  classical
  -- the good radii are a finite union of cells
  have hcells : ∀ x : (Fin n → K) × (Fin m → RV0 O), ∃ C : Finset (Set O.ValueGroup),
      (∀ T ∈ C, IsUnaryCell T) ∧ radiiSet O (Φ x.2) x.1 = ⋃ T ∈ C, T := by
    intro x
    refine value_cells_of_holly O hO.out _ (holly _ ?_)
    have h0 : MixedPred ⊤ₛ (I := Fin n ⊕ Unit) (R := Fin m)
        (fun v _ => ¬ v (Sum.inr ()) = 0) := (MixedPred.eq_zero hF _).not
    have h := mixedPred_fix (h0.and hdef) x.1 x.2
    convert h using 1
    ext v
    simp only [radiiSet, IntegrationTCVF.Section2.goodRadii, mem_ofPred_eq,
      subset_univ, true_and]
    show (O.valuation (v .vf 0) ≠ 0 ∧ _) ↔ (¬ v .vf 0 = 0 ∧ _)
    exact and_congr (map_ne_zero _) Iff.rfl
  have hgreat : ∀ x ∈ A, ∃ γ, IsGreatest (radiiSet O (Φ x.2) x.1) γ := by
    intro x hx
    obtain ⟨γ, hγ, hΦ⟩ := hloc x hx
    exact IntegrationTCVF.Section4.exists_isGreatest_radiiSet (hanti x.2) (hunion x.2 x.1)
      (hcells x) ⟨γ, hγ, subset_univ _, hΦ⟩
      (bddAbove_radiiSet 0 (hB x.2) fun γ hγ =>
        hΦB x hx _ hγ.2.2 (mem_openPolydisc_self hγ.1 x.1))
  let p : (Fin n → K) × (Fin m → RV0 O) → O.ValueGroup := fun x =>
    if h : ∃ γ, IsGreatest (radiiSet O (Φ x.2) x.1) γ then h.choose else 1
  have hp : ∀ x ∈ A, IsGreatest (radiiSet O (Φ x.2) x.1) (p x) := by
    intro x hx
    simp only [p, dite_eq_left (hgreat x hx)]
    exact (hgreat x hx).choose_spec
  refine ⟨p, ⟨fun x hx => (hp x hx).1.1, fun x hx y hy hyx hxy => ?_⟩, ?_, hp⟩
  · have hrad := radiiSet_eq_of_mem (hanti x.2) (hp x hx).1 hxy
    have hy' := hp y hy
    rw [hyx, hrad] at hy'
    exact hy'.unique (hp x hx)
  · -- the graph of `p`
    have hgood : MixedPred ⊤ₛ (I := Fin (n + 1)) (R := Fin m) (fun v t =>
        ¬ v (Fin.last n) = 0 ∧ Φ t (openPolydisc O (v ∘ Fin.castSucc)
          (O.valuation (v (Fin.last n))))) :=
      (MixedPred.eq_zero hF _).not.and
        (hdef.comap (Sum.elim Fin.castSucc fun _ => Fin.last n) id)
    have hall : MixedPred ⊤ₛ (I := Fin (n + 1)) (R := Fin m) (fun v t =>
        ∀ y : Unit → K, (¬ y () = 0 ∧ Φ t (openPolydisc O (v ∘ Fin.castSucc)
          (O.valuation (y ())))) → ¬ O.valuation (v (Fin.last n)) < O.valuation (y ())) := by
      have h1 : MixedPred ⊤ₛ (I := Fin (n + 1) ⊕ Unit) (R := Fin m) (fun v t =>
          (¬ v (Sum.inr ()) = 0 ∧ Φ t (openPolydisc O (v ∘ Sum.inl ∘ Fin.castSucc)
            (O.valuation (v (Sum.inr ()))))) →
          ¬ O.valuation (v (Sum.inl (Fin.last n))) < O.valuation (v (Sum.inr ()))) :=
        ((MixedPred.eq_zero hF _).not.and
          (hdef.comap (Sum.elim (Sum.inl ∘ Fin.castSucc) fun _ => Sum.inr ()) id)).imp
          (mixedPred_val_lt hF _ _).not
      exact h1.forall_vf.congr fun v t => Iff.rfl
    have hgraph := ((hA.comap Fin.castSucc id).and (hgood.and hall)).to_set
    unfold MixedValueGraphDefinable
    convert hgraph using 1
    all_goals try rfl
    refine Set.ext fun x => ?_
    refine and_congr_right fun (hxA : (Fin.init (x .vf), x .rv) ∈ A) => ?_
    have hx := hp _ hxA
    constructor
    · intro hpx
      rw [← hpx] at hx
      refine ⟨⟨(map_ne_zero _).mp hx.1.1, hx.1.2.2⟩, fun y hy hlt => ?_⟩
      exact (hx.2 ⟨(map_ne_zero _).mpr hy.1, subset_univ _, hy.2⟩).not_gt hlt
    · rintro ⟨⟨hz, hΦz⟩, hmax⟩
      have hg : IsGreatest (radiiSet O (Φ (x .rv)) (Fin.init (x .vf)))
          (O.valuation (x .vf (Fin.last n))) := by
        refine ⟨⟨(map_ne_zero _).mpr hz, subset_univ _, hΦz⟩, fun γ hγ => ?_⟩
        obtain ⟨c, rfl⟩ := O.valuation_surjective γ
        exact not_lt.mp (hmax (fun _ => c) ⟨(map_ne_zero _).mp hγ.1, hγ.2.2⟩)
      exact hg.unique hx

end Definable

end IntegrationTCVF.Section4
