module

public import TCVFSection5.BlowupCongruence
public import TCVFSection4
public import TCVFSection3.ZeroPatterns

/-!
# Lifts of blowups (Lemma 5.12)

**Lemma 5.12.** The lift of a blowup of `U` has the class of the lift of `U`, in `K₊ μVF[k]`, and
in `K₊ μVF^◇[k]` for objects of `μRV^db[k]`. In the doubly bounded case the class of the lift is
taken on an isomorphic representative with doubly bounded coordinates (Section 4's
`exists_diamond_recoding`), on which the lift is a proper invariant object (`diamondLiftClass`).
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

attribute [local instance] Preorder.topology

local instance liftBlowupsOrderTopology : OrderTopology K := ⟨rfl⟩

open scoped Classical

/-! ### Lemma 5.12 -/

/-- The class in `K₊ μVF^◇[k]` of the lift of an object `U` of `μRV^db[k]`, computed on an
isomorphic representative with doubly bounded coordinates (Section 4's `exists_diamond_recoding`),
whose lift is a proper invariant object. -/
@[expose]
def diamondLiftClass (I : RVAlgebraInputs S) (Icov : CovarianceInputs (L := L) O P I.terms)
    {k : ℕ} (U : (muRVdb M₀ S).Obj k) : (muVFDiamondLevels O L P S).LevelPlus k :=
  let h := exists_diamond_recoding I.interpret I.laws I.sat U.1 U.2
  (muVFDiamondLevels O L P S).lpcls
    ⟨MuRVObject.lift h.choose,
      MuRVObject.isProperInvariantObject_lift Icov h.choose h.choose_spec.choose_spec.1
        h.choose_spec.choose_spec.2.1⟩

theorem diamondLiftClass_eq (I : RVAlgebraInputs S) (Icov : CovarianceInputs (L := L) O P I.terms)
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    {k : ℕ} (U : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O U.1.carrier) :
    diamondLiftClass I Icov U = (muVFDiamondLevels O L P S).lpcls
      ⟨MuRVObject.lift U.1, MuRVObject.isProperInvariantObject_lift Icov U.1 U.2 hc⟩ := by
  let h := exists_diamond_recoding I.interpret I.laws I.sat U.1 U.2
  exact (MuRVObject.diamond_lpcls_lift_eq Icov Idim Pin Lin I.laws I.tsmooth I.section_
    I.separate I.rdi U.1 h.choose U.2 h.choose_spec.choose_spec.1 hc
    h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2.2.2.2).symm

private theorem exists_diamondLiftClass_hom (I : RVAlgebraInputs S)
    (Icov : CovarianceInputs (L := L) O P I.terms) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S) (k : ℕ) :
    ∃ f : (muRVdb M₀ S).LevelPlus k →+ (muVFDiamondLevels O L P S).LevelPlus k,
      ∀ U, f ((muRVdb M₀ S).lpcls U) = diamondLiftClass I Icov U := by
  obtain ⟨f, hf, -⟩ := corollary_4_28_diamond Icov Idim Pin Lin I.laws I.tsmooth I.section_
    I.separate I.rdi k
  refine ⟨f, fun U => ?_⟩
  let h := exists_diamond_recoding I.interpret I.laws I.sat U.1 U.2
  let V : (muRVdb M₀ S).Obj k := ⟨h.choose, h.choose_spec.choose_spec.1⟩
  have he : (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls V :=
    GradedScissors.lpcls_eq_of_iso h.choose_spec.choose_spec.2.2.2.2.2
  exact (congrArg f he).trans (hf V h.choose_spec.choose_spec.2.1)

/-! ### Cuts and tagged sums -/

private theorem blowup_locus_partition {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (D : BlowupData U) :
    let A := Fin.cons (U.carrier \ D.locusUnion) D.locus
    (∀ i, isRVSet M₀ S (A i)) ∧ (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ⋃ i, A i = U.carrier := by
  dsimp only
  refine ⟨Fin.cases D.isRVSet_compl D.definable, ?_, ?_⟩
  · have hdisj (i : Fin D.n) : Disjoint (U.carrier \ D.locusUnion) (D.locus i) :=
      Set.disjoint_left.mpr fun _ hx hy => hx.2 (mem_iUnion.mpr ⟨i, hy⟩)
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      exact Fin.cases (fun h => (h rfl).elim) (fun s _ => hdisj s) j
    · intro j
      exact Fin.cases (fun _ => (hdisj i).symm)
        (fun j hj => D.disjoint (fun he => hj (congrArg Fin.succ he))) j
  · ext x
    simp only [mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact h.1
      · exact D.subset i hi
    · intro h
      by_cases hx : x ∈ D.locusUnion
      · exact Or.inr (mem_iUnion.mp hx)
      · exact Or.inl ⟨h, hx⟩

private theorem map_blowup_result {A : Type*} [AddCommMonoid A] (I : RVAlgebraInputs S)
    {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (f : (muRV M₀ S).LevelPlus (d + 1) →+ A)
    (h : ∀ i, f ((muRV M₀ S).lpcls
      (elementaryBlowup (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i))) =
      f ((muRV M₀ S).lpcls (D.source i))) :
    f ((muRV M₀ S).lpcls D.result) = f ((muRV M₀ S).lpcls U) := by
  obtain ⟨hdef, hd, hc⟩ := blowup_locus_partition D
  rw [lpcls_rv_partition I U _ hdef hd hc, BlowupData.result, lpcls_tagSum I, map_sum, map_sum,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => (h i).trans ?_)
  exact congrArg f (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) ⟨D.hom i⟩)

private theorem map_dbBlowup_result {A : Type*} [AddCommMonoid A] (I : RVAlgebraInputs S)
    {d : ℕ} {U : (muRVdb M₀ S).Obj (d + 1)} (D : BlowupData U.1) (hD : D.IsAnnular)
    (hb : ∀ i, (elementaryBlowup (D.source i) (D.coord i) (D.finiteDelete i)
      (D.aperture i)).IsDoublyBounded)
    (f : (muRVdb M₀ S).LevelPlus (d + 1) →+ A)
    (h : ∀ i, f ((muRVdb M₀ S).lpcls ⟨_, hb i⟩) =
      f ((muRVdb M₀ S).lpcls ⟨D.source i, (hD i).2⟩)) :
    f ((muRVdb M₀ S).lpcls ⟨D.result, by
      apply tagSum_isDoublyBounded
      exact Fin.cases (MuRVObject.restrict_isDoublyBounded U.2 _ _ _) hb⟩) =
    f ((muRVdb M₀ S).lpcls U) := by
  obtain ⟨hdef, hd, hc⟩ := blowup_locus_partition D
  let W : Fin (D.n + 1) → (muRVdb M₀ S).Obj (d + 1) := Fin.cons
    ⟨U.1.restrict _ D.isRVSet_compl sdiff_subset, MuRVObject.restrict_isDoublyBounded U.2 _ _ _⟩
    (fun i => ⟨_, hb i⟩)
  have e : D.result = tagSum (fun i => (W i).1) := by
    unfold BlowupData.result
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  refine (congrArg (fun V : (muRVdb M₀ S).Obj (d + 1) => f ((muRVdb M₀ S).lpcls V))
    (Subtype.ext e : (⟨D.result, _⟩ : (muRVdb M₀ S).Obj (d + 1)) =
      ⟨_, tagSum_isDoublyBounded (fun i => (W i).2)⟩)).trans ?_
  rw [lpcls_tagSum_db I W, lpcls_rvdb_partition I U _ hdef hd hc, map_sum, map_sum,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => (h i).trans ?_)
  exact congrArg f (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) ⟨D.hom i⟩)

/-! ### The inverse of an elementary blowup on lifts -/

private abbrev FocusGraph {d r : ℕ} (T : Set (Fin r → RV0 O))
    (f : (Fin d → K) → (Fin r → RV0 O) → K) :=
  MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin 1) (R := Fin r)
    (fun v t => t ∈ T ∧ v (.inr 0) = f (v ∘ Sum.inl) t)

private theorem exists_blowup_focus (I : RVAlgebraInputs S) (Idim : MuVFInputs S)
    (Lin : LiftInputs S) {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (g : U.carrier → Fin 1 → RV0 O)
    (hg : SortedDefinableOver M₀ S.carrier (rvGraph g)) :
    ∃ f : (Fin d → K) → (Fin U.arity → RV0 O) → K, FocusGraph (S := S) U.carrier f ∧
      ∀ (u : U.carrier) a, rv O ∘ a = U.label u ∘ j.succAbove →
        rv O (f a u.val) = g u 0 ∧ ContinuousAt (fun b => f b u.val) a := by
  classical
  obtain ⟨n, A, hA, hd, hc, hi⟩ := exists_delete_partition I.toRVRegularityInputs U j hj
  let p (x : U.carrier) := U.label x ∘ j.succAbove
  let D (i : Fin n) := p '' {x : U.carrier | x.val ∈ A i}
  have hsub (i : Fin n) : A i ⊆ U.carrier := hc ▸ subset_iUnion A i
  have graph (i : Fin n) : isRVSet M₀ S {w : Fin d ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val ∈ A i ∧ p x = w ∘ Sum.inl ∧ g x = w ∘ Sum.inr} := by
    let J := (Fin d ⊕ Fin 1) ⊕ (Fin U.arity ⊕ Fin (d + 1))
    have hLabel : isRVSet M₀ S {w : Fin U.arity ⊕ Fin (d + 1) → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
    have hFun : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ g x = w ∘ Sum.inr} := hg
    have hL := isRVSet_precomp (Sum.inr : Fin U.arity ⊕ Fin (d + 1) → J) hLabel
    have hG := isRVSet_precomp (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr) :
      Fin U.arity ⊕ Fin 1 → J) hFun
    have hR := isRVSet_precomp (Sum.inr ∘ Sum.inl : Fin U.arity → J) (hA i)
    have hE := isRVSet_iInter (fun l : Fin d => isRVSet_eq (S := S) (I := J)
      (.inl (.inl l)) (.inr (.inr (j.succAbove l))))
    have h := isRVSet_project (isRVSet_inter (isRVSet_inter hL hG) (isRVSet_inter hR hE))
    convert h using 1
    congr 1
    ext w
    symm
    constructor
    · rintro ⟨v, ⟨⟨x, hx, hl⟩, y, hy, hgy⟩, ha, he⟩
      change x.val = v ∘ Sum.inl at hx
      change y.val = v ∘ Sum.inl at hy
      have hxy : y = x := Subtype.ext (hy.trans hx.symm)
      subst y
      refine ⟨x, hx.symm ▸ ha, funext fun l => ?_, hgy⟩
      exact (congrFun hl (j.succAbove l)).trans ((mem_iInter.mp he l).symm)
    · rintro ⟨x, hx, hp, hG⟩
      refine ⟨Sum.elim x.val (U.label x), ⟨⟨x, rfl, rfl⟩, x, rfl, hG⟩, hx,
        mem_iInter.mpr fun l => ?_⟩
      exact (congrFun hp l).symm
  have hD (i : Fin n) : isRVSet M₀ S (D i) := by
    convert isRVSet_project (graph i) using 1
    ext w
    symm
    constructor
    · rintro ⟨_, x, hx, hp, -⟩
      exact ⟨x, hx, hp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g x, x, hx, rfl, rfl⟩
  let r (i : Fin n) (v : Fin d → RV0 O) : Fin 1 → RV0 O :=
    if h : v ∈ D i then g h.choose else 0
  have hr (i : Fin n) (x : U.carrier) (hx : x.val ∈ A i) : r i (p x) = g x := by
    have h : p x ∈ D i := ⟨x, hx, rfl⟩
    dsimp only [r]
    rw [dite_eq_left h, hi i _ _ h.choose_spec.1 hx h.choose_spec.2]
  have hgraph (i : Fin n) : isRVSet M₀ S {w : Fin d ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ D i ∧ w ∘ Sum.inr = r i (w ∘ Sum.inl)} := by
    convert graph i using 1
    congr 1
    ext w
    symm
    constructor
    · rintro ⟨x, hx, hp, hg⟩
      exact ⟨⟨x, hx, hp⟩, hg.symm.trans (hp ▸ (hr i x hx).symm)⟩
    · rintro ⟨hw, he⟩
      obtain ⟨x, hx, hp⟩ := hw
      exact ⟨x, hx, hp, (hp ▸ (hr i x hx).symm).trans he.symm⟩
  choose b hb hbr hbc using fun i => exists_strict_completion Lin Idim (hD i)
    (fun _ ⟨x, _, he⟩ l => he ▸ U.nonzero x (j.succAbove l)) (r i) (hgraph i)
  let f (a : Fin d → K) (s : Fin U.arity → RV0 O) : K :=
    if h : ∃ i, s ∈ A i then b h.choose a 0 else 0
  have hf (i : Fin n) {s : Fin U.arity → RV0 O} (hs : s ∈ A i) (a : Fin d → K) :
      f a s = b i a 0 := by
    have h : ∃ i, s ∈ A i := ⟨i, hs⟩
    dsimp only [f]
    rw [dite_eq_left h]
    congr 1
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) h.choose_spec hs
  refine ⟨f, ?_, ?_⟩
  · have hCase (i : Fin n) : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin 1)
        (R := Fin U.arity) (fun v s => s ∈ A i ∧ v (.inr 0) = b i (v ∘ Sum.inl) 0) :=
      ((mixedPred_of_isRVSet (hA i) id).and ((hb i).comap id Empty.elim)).congr
        fun v s => and_congr Iff.rfl ⟨fun he => congrFun he 0, fun he =>
          funext fun l => by rw [Fin.fin_one_eq_zero l]; exact he⟩
    refine ((MixedPred.iInter fun i => (hCase i).not).not).congr fun v s => ?_
    rw [not_forall_not]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨hsub i hi, he.trans (hf i hi _).symm⟩
    · rintro ⟨hs, he⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.symm ▸ hs)
      exact ⟨i, hi, he.trans (hf i hi _)⟩
  · intro x a ha
    have hx : x.val ∈ ⋃ i, A i := by rw [hc]; exact x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have h : rv O ∘ a ∈ D i := ⟨x, hi, ha.symm⟩
    have hv := congrFun (hbr i a h) 0
    rw [ha, hr i x hi] at hv
    obtain ⟨_, hs⟩ := hbc i a h
    have he : (fun b => f b x.val) = fun a => b i a 0 := funext (hf i hi)
    refine ⟨by rwa [hf i hi], ?_⟩
    rw [he]
    exact (continuous_apply 0).continuousAt.comp hs.continuousAt

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem multiplier_shell {t s : RV0 O} : (s, 1) ∈ multiplierSet O t ↔
    s ≠ 0 ∧ unsignedValue O t ≤ unsignedValue O s ∧ unsignedValue O s < 1 := by
  by_cases ht : t = 0
  · simp [multiplierSet, ht, zero_le]
  · simp [multiplierSet, ht, (show (1 : RV0 O) ≠ 0 from rv_one_ne_zero)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem multiplier_mark {t s : RV0 O} : (s, 0) ∈ multiplierSet O t ↔
    t ≠ 0 ∧ s = markedPoint O t := by
  by_cases ht : t = 0 <;> simp [multiplierSet, ht, (show (0 : RV0 O) ≠ 1 from rv_one_ne_zero.symm)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem multiplier_cases {t s e : RV0 O} (h : (s, e) ∈ multiplierSet O t) :
    e = 1 ∨ e = 0 := by
  unfold multiplierSet at h
  split at h
  · exact Or.inl h.2.2
  · exact h.elim (fun h => Or.inl h.2.2.2) (fun h => Or.inr h.2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem marked_value (t : RV0 O) : unsignedValue O (markedPoint O t) = unsignedValue O t := by
  unfold markedPoint
  split <;> simp_all

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem blowup_shift_fiber {t s e : RV0 O} {b c x : K}
    (hb : b ≠ 0) (ht : unsignedValue O t ≤ 1) (hc : rv O c = markedPoint O t * rv O b)
    (hm : (s, e) ∈ multiplierSet O t) :
    rv O (x - b + (if e = 0 then c else 0)) = s * rv O b ↔
      rv O x = rv O b ∧
        (if e = 0 then O.valuation (x - b) < unsignedValue O t * O.valuation b
         else rv O (x - b) = s * rv O b) := by
  have hbv : 0 < O.valuation b := pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hb)
  rcases multiplier_cases hm with rfl | rfl
  · obtain ⟨-, -, hs⟩ := multiplier_shell.mp hm
    have h1 : (1 : RV0 O) ≠ 0 := rv_one_ne_zero
    simp only [h1, ite_false, add_zero, iff_and_self]
    intro h
    refine (rv_eq_rv_iff_valuation O hb).mpr ?_
    have he := congrArg (unsignedValue O) h
    rw [unsignedValue_rv, map_mul, unsignedValue_rv] at he
    rw [he]
    simpa using mul_lt_mul_of_pos_right hs hbv
  · obtain ⟨ht0, rfl⟩ := multiplier_mark.mp hm
    have htpos : 0 < unsignedValue O t := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ht0)
    have hcv : O.valuation c = unsignedValue O t * O.valuation b := by
      simpa only [unsignedValue_rv, map_mul, marked_value] using congrArg (unsignedValue O) hc
    have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hcv; exact (mul_pos htpos hbv).ne hcv
    simp only [ite_true, ← hc, rv_eq_rv_iff_valuation O hc0, add_sub_cancel_right, ← hcv]
    exact ⟨fun hx => ⟨(rv_eq_rv_iff_valuation O hb).mpr (hx.trans_le (by
      rw [hcv]; simpa using mul_le_mul_of_nonneg_right ht hbv.le)), hx⟩, And.right⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem exists_unique_blowup_multiplier {t : RV0 O} {b c x : K}
    (hb : b ≠ 0) (ht : unsignedValue O t ≤ 1) (hc : rv O c = markedPoint O t * rv O b)
    (hx : rv O x = rv O b) (h : t ≠ 0 ∨ x ≠ b) :
    ∃! p : RV0 O × RV0 O, p ∈ multiplierSet O t ∧
      rv O (x - b + (if p.2 = 0 then c else 0)) = p.1 * rv O b := by
  let v := rv O (x - b)
  let z := rv O b
  have hz : z ≠ 0 := (rv_eq_zero_iff O).not.mpr hb
  have hzv : 0 < O.valuation b := pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hb)
  have hxv := (rv_eq_rv_iff_valuation O hb).mp hx
  by_cases hlt : O.valuation (x - b) < unsignedValue O t * O.valuation b
  · have ht0 : t ≠ 0 := fun he => by simp [he, not_lt_zero] at hlt
    have hm := (multiplier_mark (s := markedPoint O t)).mpr ⟨ht0, rfl⟩
    refine ⟨(markedPoint O t, 0), ⟨hm, (blowup_shift_fiber hb ht hc hm).mpr ⟨hx, hlt⟩⟩, ?_⟩
    rintro ⟨s, e⟩ ⟨hs, he⟩
    rcases multiplier_cases hs with rfl | rfl
    · obtain ⟨-, hts, -⟩ := multiplier_shell.mp hs
      have he' := ((blowup_shift_fiber hb ht hc hs).mp he).2
      simp only [rv_one_ne_zero, ite_false] at he'
      have hval := congrArg (unsignedValue O) he'
      rw [unsignedValue_rv, map_mul, unsignedValue_rv] at hval
      exact (hlt.not_ge (hval ▸ mul_le_mul_of_nonneg_right hts hzv.le)).elim
    · exact Prod.ext (multiplier_mark.mp hs).2 rfl
  · let s := v / z
    have hsz : s * z = v := div_mul_cancel₀ v hz
    have hv : v ≠ 0 := by
      intro hv
      have hxb : x = b := sub_eq_zero.mp ((rv_eq_zero_iff O).mp hv)
      have ht0 := h.resolve_right (fun hn => hn hxb)
      have htpos : 0 < unsignedValue O t := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ht0)
      exact hlt (by simpa [hxb] using mul_pos htpos hzv)
    have hz0 : (0 : RV0 O) * z = 0 := by simp
    have hs0 : s ≠ 0 := fun h0 => hv (by rw [← hsz, h0]; exact hz0)
    have he := congrArg (unsignedValue O) hsz
    change unsignedValue O (s * rv O b) = unsignedValue O (rv O (x - b)) at he
    rw [map_mul, unsignedValue_rv, unsignedValue_rv] at he
    have hm := multiplier_shell.mpr ⟨hs0, (mul_le_mul_iff_left₀ hzv).mp (he ▸ le_of_not_gt hlt),
      (mul_lt_mul_iff_left₀ hzv).mp (by simpa only [he, one_mul] using hxv)⟩
    refine ⟨(s, 1), ⟨hm, (blowup_shift_fiber hb ht hc hm).mpr ⟨hx, by
      simpa only [rv_one_ne_zero, ite_false] using hsz.symm⟩⟩, ?_⟩
    rintro ⟨s', e⟩ ⟨hm', he'⟩
    rcases multiplier_cases hm' with rfl | rfl
    · have he'' := ((blowup_shift_fiber hb ht hc hm').mp he').2
      simp only [rv_one_ne_zero, ite_false] at he''
      have heq : s' * z = s * z := he''.symm.trans hsz.symm
      rw [mul_comm (G := RV0 O) s' z, mul_comm (G := RV0 O) s z] at heq
      exact Prod.ext (rv_mul_left_cancel O hz heq) rfl
    · exact (hlt ((blowup_shift_fiber hb ht hc hm').mp he').2).elim

private abbrev liftPairs {k : ℕ} (U : MuRVObject M₀ S k) :=
  fromSorted (MuRVObject.lift U).carrier

private theorem mem_liftPairs {k : ℕ} (U : MuRVObject M₀ S k) (a : Fin k → K)
    (s : Fin U.arity → RV0 O) : (a, s) ∈ liftPairs U ↔
      ∃ h : s ∈ U.carrier, U.label ⟨s, h⟩ = rv O ∘ a :=
  MuRVObject.mem_lift_iff U (mixedPoint a s)

/-- The multiplier tag selects the translation in the blown-up field coordinate. -/
private def blowupInverse {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (b c : (Fin d → K) → (Fin U.arity → RV0 O) → K)
    (x : (Fin (d + 1) → K) × (Fin (U.arity + 2) → RV0 O)) :
    (Fin (d + 1) → K) × (Fin U.arity → RV0 O) :=
  let s := x.2 ∘ Fin.castAdd 2
  let a := x.1 ∘ j.succAbove
  (Function.update x.1 j (x.1 j + (b a s -
    (if x.2 (Fin.natAdd U.arity (1 : Fin 2)) = 0 then c a s else 0))), s)

private def blowupRange {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (t : Aperture U) (b : (Fin d → K) → (Fin U.arity → RV0 O) → K) :
    Set ((Fin (d + 1) → K) × (Fin U.arity → RV0 O)) :=
  {x | ∃ h : x.2 ∈ U.carrier, U.label ⟨x.2, h⟩ = rv O ∘ x.1 ∧
    (t.point ⟨x.2, h⟩ ≠ 0 ∨ x.1 j ≠ b (x.1 ∘ j.succAbove) x.2)}

private theorem bijOn_blowupInverse {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) (b c : (Fin d → K) → (Fin U.arity → RV0 O) → K)
    (hb : ∀ (u : U.carrier) a, rv O ∘ a = U.label u ∘ j.succAbove →
      rv O (b a u.val) = U.label u j)
    (hc : ∀ (u : U.carrier) a, rv O ∘ a = U.label u ∘ j.succAbove →
      rv O (c a u.val) = markedPoint O (t.point u) * U.label u j) :
    BijOn (blowupInverse U j b c) (liftPairs (elementaryBlowup U j hj t)) (blowupRange U j t b) := by
  let B := elementaryBlowup U j hj t
  let f := blowupInverse U j b c
  let X := (Fin (d + 1) → K) × (Fin (U.arity + 2) → RV0 O)
  change BijOn f (show Set X from liftPairs B) (blowupRange U j t b)
  let M := fun w : Fin (U.arity + 2) → RV0 O => w (Fin.natAdd U.arity (0 : Fin 2))
  let T := fun w : Fin (U.arity + 2) → RV0 O => w (Fin.natAdd U.arity (1 : Fin 2))
  have data {x : X} (hx : x ∈ liftPairs B) : ∃ h : x.2 ∈ B.carrier,
      let u := blowupBase U t ⟨x.2, h⟩
      u.val = (f x).2 ∧ (M x.2, T x.2) ∈ multiplierSet O (t.point u) ∧
        rv O ∘ (x.1 ∘ j.succAbove) = U.label u ∘ j.succAbove ∧
        rv O (x.1 j) = M x.2 * U.label u j := by
    obtain ⟨h, hl⟩ := (mem_liftPairs B x.1 x.2).mp hx
    refine ⟨h, blowupBase_val U t ⟨x.2, h⟩, h.choose_spec.2, funext fun l => ?_, ?_⟩
    · simpa [B, elementaryBlowup, Function.update_of_ne (Fin.succAbove_ne j l)] using
        (congrFun hl (j.succAbove l)).symm
    · simpa [B, elementaryBlowup, M] using (congrFun hl j).symm
  have updates {x : (Fin (d + 1) → K) × (Fin (U.arity + 2) → RV0 O)} :
      (f x).1 ∘ j.succAbove = x.1 ∘ j.succAbove := by
    funext l
    exact Function.update_of_ne (Fin.succAbove_ne j l) _ _
  have coordinate (x : (Fin (d + 1) → K) × (Fin (U.arity + 2) → RV0 O)) :
      (f x).1 j - b ((f x).1 ∘ j.succAbove) (f x).2 +
        (if T x.2 = 0 then c ((f x).1 ∘ j.succAbove) (f x).2 else 0) = x.1 j := by
    rw [updates]
    simp only [f, blowupInverse, T, Function.update_self]
    ring
  have properties {x : X} (hx : x ∈ liftPairs B) :
      ∃ h : (f x).2 ∈ U.carrier,
        let u : U.carrier := ⟨(f x).2, h⟩
        U.label u = rv O ∘ (f x).1 ∧
        (t.point u ≠ 0 ∨ (f x).1 j ≠ b ((f x).1 ∘ j.succAbove) (f x).2) ∧
        (M x.2, T x.2) ∈ multiplierSet O (t.point u) ∧
        rv O (x.1 j) = M x.2 * U.label u j := by
    obtain ⟨h, ht, hm, hr, hval⟩ := data hx
    let u := blowupBase U t ⟨x.2, h⟩
    have he : u = ⟨(f x).2, ht ▸ u.property⟩ := Subtype.ext ht
    have hbr := hb u (x.1 ∘ j.succAbove) hr
    have hcr := hc u (x.1 ∘ j.succAbove) hr
    have hb0 := (rv_eq_zero_iff O).not.mp (hbr ▸ U.nonzero u j)
    have hco : rv O ((f x).1 j - b (x.1 ∘ j.succAbove) u.val +
        (if T x.2 = 0 then c (x.1 ∘ j.succAbove) u.val else 0)) = M x.2 * rv O (b (x.1 ∘ j.succAbove) u.val) := by
      rw [hbr, ht, ← updates (x := x), coordinate x]
      exact hval
    have hxj := (blowup_shift_fiber hb0 (t.nonneg u) (hbr.symm ▸ hcr) hm).mp hco
    refine ⟨ht ▸ u.property, ?_⟩
    rw [← he]
    have hl (l : Fin d) : U.label u (j.succAbove l) = (rv O ∘ (f x).1) (j.succAbove l) :=
      (congrFun hr l).symm.trans (congrArg (rv O) (congrFun (updates (x := x)) l)).symm
    refine ⟨funext (Fin.succAboveCases j (hbr.symm.trans hxj.1.symm) hl), ?_, hm, hval⟩
    · by_cases hn : t.point u = 0
      · have hT : T x.2 = 1 := (multiplier_cases hm).resolve_right fun h0 =>
          (multiplier_mark.mp (h0 ▸ hm)).1 hn
        have hM := (multiplier_shell.mp (hT ▸ hm)).1
        have hp := hxj.2
        rw [hT, ite_eq_right rv_one_ne_zero] at hp
        refine Or.inr fun e => mul_ne_zero hM (U.nonzero u j) ?_
        rw [← hbr, ← hp, ht, ← updates (x := x), e, sub_self, map_zero]
      · exact Or.inl hn
  refine ⟨fun x hx => ?_, fun x hx y hy he => ?_, fun x hx => ?_⟩
  · obtain ⟨h, hl, ha, -⟩ := properties hx
    exact ⟨h, hl, ha⟩
  · obtain ⟨h, hl, ha, hm, hv⟩ := properties hx
    obtain ⟨h', hl', _, hm', hv'⟩ := properties hy
    change f x = f y at he
    let u : U.carrier := ⟨(f x).2, h⟩
    let a := (f x).1 ∘ j.succAbove
    have ha' : rv O ∘ a = U.label u ∘ j.succAbove := by rw [hl]; rfl
    have hbr := hb u a ha'
    have hcr := hc u a ha'
    have hb0 := (rv_eq_zero_iff O).not.mp (hbr ▸ U.nonzero u j)
    have hr : rv O ((f x).1 j) = rv O (b a u.val) := (congrFun hl j).symm.trans hbr.symm
    obtain ⟨p, _, hp⟩ := exists_unique_blowup_multiplier hb0 (t.nonneg u) (hbr.symm ▸ hcr) hr ha
    have px : (M x.2, T x.2) = p := hp _ ⟨hm, by
      change rv O ((f x).1 j - b a u.val + (if T x.2 = 0 then c a u.val else 0)) = _
      rw [hbr, coordinate x, hv]⟩
    let u' : U.carrier := ⟨(f y).2, h'⟩
    have hu : u = u' := Subtype.ext (congrArg Prod.snd he)
    have py : (M y.2, T y.2) = p := hp _ (by
      refine ⟨hu.symm ▸ hm', ?_⟩
      change rv O ((f x).1 j - b a u.val + (if T y.2 = 0 then c a u.val else 0)) = _
      rw [hbr, show u.val = (f x).2 from rfl, show a = (f x).1 ∘ j.succAbove from rfl,
        he, coordinate y]
      exact hv'.trans (congrArg (fun u => M y.2 * U.label u j) hu.symm))
    have tags : x.2 = y.2 := by
      refine funext (Fin.addCases (fun l => congrFun (congrArg Prod.snd he) l)
        (Fin.cases (congrArg Prod.fst (px.trans py.symm)) fun l => ?_))
      rw [Fin.fin_one_eq_zero l]
      exact congrArg Prod.snd (px.trans py.symm)
    refine Prod.ext (funext (Fin.succAboveCases j ?_ (fun l => ?_))) tags
    · rw [← coordinate x, ← coordinate y, he, tags]
    · exact (congrFun (updates (x := x)) l).symm.trans
        ((congrFun (congrArg (fun z => z.1 ∘ j.succAbove) he) l).trans (congrFun updates l))
  · obtain ⟨h, hl, ha⟩ := hx
    let u : U.carrier := ⟨x.2, h⟩
    let a := x.1 ∘ j.succAbove
    have hr : rv O ∘ a = U.label u ∘ j.succAbove := by rw [hl]; rfl
    have hbr := hb u a hr
    have hcr := hc u a hr
    have hb0 := (rv_eq_zero_iff O).not.mp (hbr ▸ U.nonzero u j)
    obtain ⟨⟨s, e⟩, ⟨hm, hval⟩, -⟩ := exists_unique_blowup_multiplier hb0 (t.nonneg u)
      (hbr.symm ▸ hcr) ((congrFun hl j).symm.trans hbr.symm) ha
    let y := (Function.update x.1 j (x.1 j - b a x.2 + (if e = 0 then c a x.2 else 0)),
      Fin.append x.2 (![s, e] : Fin 2 → RV0 O))
    have htag : y.2 ∘ Fin.castAdd 2 = x.2 := funext (Fin.append_left _ _)
    have hy : y.2 ∈ B.carrier := ⟨u, htag.symm, by simpa [y] using hm⟩
    have hbase : blowupBase U t ⟨y.2, hy⟩ = u := Subtype.ext (by
      rw [blowupBase_val]; exact htag)
    have hya : y.1 ∘ j.succAbove = a := funext fun l =>
      Function.update_of_ne (Fin.succAbove_ne j l) _ _
    refine ⟨y, (mem_liftPairs B _ _).mpr ⟨hy, ?_⟩, ?_⟩
    · change Function.update (U.label (blowupBase U t ⟨y.2, hy⟩)) j
        (M y.2 * U.label (blowupBase U t ⟨y.2, hy⟩) j) = rv O ∘ y.1
      rw [hbase]
      refine funext (Fin.succAboveCases j ?_ (fun l => ?_))
      · simpa [y, M, hbr] using hval.symm
      · rw [Function.update_of_ne (Fin.succAbove_ne j l)]
        exact (congrFun hr l).symm.trans (congrArg (rv O) (congrFun hya l)).symm
    · refine Prod.ext (funext (Fin.succAboveCases j ?_ (fun l => ?_))) htag
      · simp only [f, blowupInverse, htag, hya, Function.update_self]
        simp only [y, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_self]
        ring
      · exact (congrFun (updates (x := y)) l).trans (congrFun hya l)

private theorem fieldTerm_eq {I R : Type} (i : I)
    (τ : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars I R s) .vf) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t =>
      v i = τ.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint v t s))) := by
  unfold MixedPred
  convert SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars I R) .vf i τ using 1
  exact Set.ext fun x => by
    change (x .vf i = τ.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint (x .vf) (x .rv) s))) ↔ _
    rw [vrPoint_eta]
    rfl

private theorem blowupInverse_graph (I : RVAlgebraInputs S) {d : ℕ}
    (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U)
    {b c : (Fin d → K) → (Fin U.arity → RV0 O) → K}
    (hb : FocusGraph (S := S) U.carrier b) (hc : FocusGraph (S := S) U.carrier c) :
    MixedPred (O := O) (J := L) (P := P) S
      (GraphOn (liftPairs (elementaryBlowup U j hj t)) (blowupInverse U j b c)) := by
  let J := Fin (d + 1) ⊕ Fin (d + 1)
  let R := Fin (U.arity + 2) ⊕ Fin U.arity
  let x (i : Fin (d + 1)) : J ⊕ Bool := .inl (.inl i)
  let y (i : Fin (d + 1)) : J ⊕ Bool := .inl (.inr i)
  let s (i : Fin (U.arity + 2)) : R := .inl i
  let z (i : Fin U.arity) : R := .inr i
  let m := s (Fin.natAdd U.arity (1 : Fin 2))
  let τ (i : J ⊕ Bool) : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars (J ⊕ Bool) R s) .vf :=
    .var (.inr i)
  let p (e : Bool) : Fin d ⊕ Fin 1 → J ⊕ Bool := Sum.elim (x ∘ j.succAbove) (fun _ => .inr e)
  have hsrc := ((MixedPred.of_set (MuRVObject.lift (elementaryBlowup U j hj t)).definable).comap x s)
  have hother := MixedPred.iInter fun i : Fin d =>
    fieldTerm_eq (R := R) (y (j.succAbove i)) (τ (x (j.succAbove i)))
  have htags := mixedPred_of_isRVSet (I := J ⊕ Bool) (isRVSet_iInter fun i : Fin U.arity =>
    isRVSet_eq (S := S) (z i) (s (Fin.castAdd 2 i))) id
  have hmark := mixedPred_rv_eq_param (I := J ⊕ Bool) (S := S) m (0 : RV0 O) zero_mem_base
  have h1 := fieldTerm_eq (R := R) (y j) (vfAddTerm I.terms (τ (x j))
    (vfSubTerm I.terms (τ (.inr false)) (τ (.inr true))))
  have h2 := fieldTerm_eq (R := R) (y j) (vfAddTerm I.terms (τ (x j)) (τ (.inr false)))
  have h := (((hsrc.and hother).and htags).and ((hb.comap (p false) (s ∘ Fin.castAdd 2)).and
    ((hc.comap (p true) (s ∘ Fin.castAdd 2)).and ((hmark.and h1).or (hmark.not.and h2)))))
  refine ((h.comap id Sum.inl).exists_mixed (I := J) (R := R) (Y := Bool) (Z := Empty)).congr fun v r => ?_
  let w := r ∘ (Sum.inl : Fin (U.arity + 2) → R)
  have hs : w ∈ (elementaryBlowup U j hj t).carrier → w ∘ Fin.castAdd 2 ∈ U.carrier := by
    rintro ⟨u, hu, _⟩
    exact hu ▸ u.property
  simp only [GraphOn, blowupInverse, Prod.mk.injEq, Set.mem_iInter, Set.mem_ofPred_eq,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, id, τ, p, x, y, s, z, m,
    SortedTerm.realize, vrPoint, realize_vfAddTerm O hO.out P I.interpret,
    realize_vfSubTerm O hO.out P I.interpret]
  constructor
  · rintro ⟨u, _, ⟨⟨ha, he⟩, ht⟩, ⟨-, ub⟩, ⟨-, uc⟩, h⟩
    change u false = b ((v ∘ Sum.inl) ∘ j.succAbove) (w ∘ Fin.castAdd 2) at ub
    change u true = c ((v ∘ Sum.inl) ∘ j.succAbove) (w ∘ Fin.castAdd 2) at uc
    refine ⟨ha, funext (Fin.succAboveCases j ?_ (fun i => ?_)), funext fun i => (ht i).symm⟩
    · rw [Function.update_self]
      change v (.inl j) + (b ((v ∘ Sum.inl) ∘ j.succAbove) (w ∘ Fin.castAdd 2) -
        (if w (Fin.natAdd U.arity (1 : Fin 2)) = 0 then
          c ((v ∘ Sum.inl) ∘ j.succAbove) (w ∘ Fin.castAdd 2) else 0)) = v (.inr j)
      rcases h with ⟨hm, h⟩ | ⟨hm, h⟩
      · change w (Fin.natAdd U.arity (1 : Fin 2)) = 0 at hm
        rw [ite_eq_left hm, ← ub, ← uc]
        exact h.symm
      · change w (Fin.natAdd U.arity (1 : Fin 2)) ≠ 0 at hm
        rw [ite_eq_right hm, sub_zero, ← ub]
        exact h.symm
    · simpa only [Function.update_of_ne (Fin.succAbove_ne j i), Function.comp_apply] using (he i).symm
  · rintro ⟨ha, he, ht⟩
    have hs' := hs ((mem_liftPairs (elementaryBlowup U j hj t) _ _).mp ha).choose
    refine ⟨fun i => cond i (c ((v ∘ Sum.inl) ∘ j.succAbove) (w ∘ Fin.castAdd 2))
      (b ((v ∘ Sum.inl) ∘ j.succAbove) (w ∘ Fin.castAdd 2)),
      Empty.elim, ⟨⟨ha, fun i => ?_⟩, fun i => (congrFun ht i).symm⟩, ⟨hs', rfl⟩,
      ⟨hs', rfl⟩, ?_⟩
    · simpa only [Function.update_of_ne (Fin.succAbove_ne j i), Function.comp_apply] using
        (congrFun he (j.succAbove i)).symm
    · have h : v (.inr j) = v (.inl j) + (b ((v ∘ Sum.inl) ∘ j.succAbove) (w ∘ Fin.castAdd 2) -
          (if w (Fin.natAdd U.arity (1 : Fin 2)) = 0 then
            c ((v ∘ Sum.inl) ∘ j.succAbove) (w ∘ Fin.castAdd 2) else 0)) := by
        have h := (congrFun he j).symm
        rw [Function.update_self] at h
        exact h
      by_cases hm : w (Fin.natAdd U.arity (1 : Fin 2)) = 0
      · exact Or.inl ⟨hm, by rw [ite_eq_left hm] at h; exact h⟩
      · exact Or.inr ⟨hm, by rw [ite_eq_right hm, sub_zero] at h; exact h⟩

private theorem blowupInverse_jacobian {d : ℕ} (U : MuRVObject M₀ S (d + 1))
    (j : Fin (d + 1)) (b c : (Fin d → K) → (Fin U.arity → RV0 O) → K)
    (a : Fin (d + 1) → K) (s : Fin (U.arity + 2) → RV0 O) {J : K}
    (hJ : HasVFJacobianAt (fun a' => (blowupInverse U j b c (a', s)).1) a J) : J = 1 := by
  let φ (v : Fin (d + 1) → K) :=
    (if s (Fin.natAdd U.arity (1 : Fin 2)) = 0 then c (v ∘ j.succAbove) (s ∘ Fin.castAdd 2) else 0) -
      b (v ∘ j.succAbove) (s ∘ Fin.castAdd 2)
  refine jacobian_eq_one_of_shear isOpen_univ (mem_univ a) j φ (fun x => ?_) (fun v _ => ?_) hJ
  · have he : Function.update a j x ∘ j.succAbove = a ∘ j.succAbove :=
      funext fun l => Function.update_of_ne (Fin.succAbove_ne j l) _ _
    simp only [φ, he]
  · simp only [blowupInverse, φ]
    congr 1
    ring

private theorem marked_product_graph {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (t : Aperture U) : SortedDefinableOver M₀ S.carrier
      (rvGraph (fun x : U.carrier => fun _ : Fin 1 => markedPoint O (t.point x) * U.label x j)) := by
  let I := Fin U.arity ⊕ Fin 1
  let label : I ⊕ Bool := .inr false
  let ap : I ⊕ Bool := .inr true
  let out : I ⊕ Bool := .inl (.inr 0)
  have hL : isRVSet M₀ S {w : I → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => U.label x j) = w ∘ Sum.inr} :=
    rvGraph_comp_coords U.label U.graph (fun _ => j)
  have hT : isRVSet M₀ S {w : I → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => t.point x) = w ∘ Sum.inr} := t.graph
  let p (i : I ⊕ Bool) : I → I ⊕ Bool := Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => i)
  have hMul : isRVSet M₀ S ({v : I ⊕ Bool → RV0 O |
      unsignedValue O (v ap) = 1 ∧ v out = v label} ∪
      {v | unsignedValue O (v ap) ≠ 1 ∧ v out = v ap * v label}) :=
    (isRVSet_inter (isRVSet_unit (S := S) ap) (isRVSet_eq out label)).union
      (isRVSet_inter (Section3.isRVSet_compl (isRVSet_unit (S := S) ap)) (isRVSet_mul ap label out))
  have h := isRVSet_project (isRVSet_inter (isRVSet_inter (isRVSet_precomp (p label) hL)
    (isRVSet_precomp (p ap) hT)) hMul)
  show isRVSet M₀ S {w : I → RV0 O | ∃ x : U.carrier,
    x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => markedPoint O (t.point x) * U.label x j) = w ∘ Sum.inr}
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hr⟩
    refine ⟨fun i => cond i (t.point x) (U.label x j), ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, ?_⟩
    by_cases hu : unsignedValue O (t.point x) = 1
    · refine Or.inl ⟨hu, ?_⟩
      change w (.inr 0) = U.label x j
      have he := (congrFun hr 0).symm
      rw [markedPoint, ite_eq_left hu, one_mul (M := RV0 O)] at he
      exact he
    · refine Or.inr ⟨hu, ?_⟩
      change w (.inr 0) = t.point x * U.label x j
      have he := (congrFun hr 0).symm
      rwa [markedPoint, ite_eq_right hu] at he
  · rintro ⟨q, ⟨⟨x, hx, hl⟩, ⟨y, hy, ht⟩⟩, hz⟩
    have he : y = x := Subtype.ext (hy.trans hx.symm)
    subst y
    have h1 : U.label x j = q false := congrFun hl 0
    have h2 : t.point x = q true := congrFun ht 0
    refine ⟨x, hx, funext fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i, h1, h2]
    rcases hz with ⟨hu, hz⟩ | ⟨hu, hz⟩
    · change unsignedValue O (q true) = 1 at hu
      rw [markedPoint, ite_eq_left hu, one_mul (M := RV0 O)]
      exact hz.symm
    · change unsignedValue O (q true) ≠ 1 at hu
      rw [markedPoint, ite_eq_right hu]
      exact hz.symm

private theorem blowupInverse_preserves_form {d : ℕ} (U : MuRVObject M₀ S (d + 1))
    (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U)
    (b c : (Fin d → K) → (Fin U.arity → RV0 O) → K)
    {x : (Fin (d + 1) → K) × (Fin (U.arity + 2) → RV0 O)}
    (hx : x ∈ liftPairs (elementaryBlowup U j hj t)) (hy : blowupInverse U j b c x ∈ liftPairs U) :
    MuVFObject.formExt (MuRVObject.lift (elementaryBlowup U j hj t)) x =
      MuVFObject.formExt (MuRVObject.lift U) (blowupInverse U j b c x) := by
  rcases x with ⟨a, s⟩
  let B := elementaryBlowup U j hj t
  change MuVFObject.formExt (MuRVObject.lift B) (a, s) =
    MuVFObject.formExt (MuRVObject.lift U) ((blowupInverse U j b c (a, s)).1,
      (blowupInverse U j b c (a, s)).2)
  refine (MuVFObject.formExt_of_mem (MuRVObject.lift B) hx).trans
    ((?_ : (MuRVObject.lift B).form ⟨_, hx⟩ = (MuRVObject.lift U).form ⟨_, hy⟩).trans
      (MuVFObject.formExt_of_mem (MuRVObject.lift U) hy).symm)
  apply congrArg U.form
  apply Subtype.ext
  exact (blowupBase_val U t _).trans ((congrArg (· ∘ Fin.castAdd 2)
    (ObjectLift.tag_val B.toRVObject ⟨_, hx⟩)).trans (ObjectLift.tag_val U.toRVObject ⟨_, hy⟩).symm)

/-! ### Ordinary blowups -/

private theorem ordinary_focus_small {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (t : Aperture U)
    (b : (Fin d → K) → (Fin U.arity → RV0 O) → K) :
    VFDimLT ((MuRVObject.lift U).carrier \ {x | (x .vf, x .rv) ∈ blowupRange U j t b}) (d + 1) := by
  apply vfDimLT_of_interior_fiber
  intro s
  by_contra hn
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hn
  let D := sortedFiber (mixedTuple '' ((MuRVObject.lift U).carrier \
    {x | (x .vf, x .rv) ∈ blowupRange U j t b})) s
  have he {v : Fin (d + 1) → K} (hv : v ∈ D) : v j = b (v ∘ j.succAbove) s := by
    obtain ⟨x, ⟨hx, hnot⟩, he⟩ := hv
    have hvf : x .vf = v := congrArg Prod.fst he
    have hrv : x .rv = s := congrArg Prod.snd he
    obtain ⟨h, hl⟩ := (MuRVObject.mem_lift_iff U x).mp hx
    by_contra hne
    exact hnot ⟨h, hl, Or.inr (by simpa only [hvf, hrv] using hne)⟩
  let g (z : K) := Function.update a j z
  have hg : Continuous g := continuous_const.update j continuous_id
  have hopen := (isOpen_interior.preimage hg).mem_nhds
    (show a j ∈ g ⁻¹' interior D from by simpa [g] using ha)
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
  obtain ⟨z, hz, hzr⟩ := exists_between hr
  have hz' := he (interior_subset (hsub ⟨hl.trans hz, hzr⟩))
  have he' : g z ∘ j.succAbove = a ∘ j.succAbove := funext fun i =>
    Function.update_of_ne (Fin.succAbove_ne j i) _ _
  rw [he', show g z j = z from Function.update_self _ _ _] at hz'
  exact hz.ne ((he (interior_subset ha)).trans hz'.symm)

private theorem ordinary_elementary_lift (I : RVAlgebraInputs S) (Idim : MuVFInputs S)
    (Lin : LiftInputs S) {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) (ht : ∀ x, t.point x = 0) :
    (muVFLevels O L P S).lpcls (MuRVObject.lift (elementaryBlowup U j hj t)) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift U) := by
  obtain ⟨b, hb, hbr⟩ := exists_blowup_focus I Idim Lin U j hj (fun u (_ : Fin 1) => U.label u j)
    (rvGraph_comp_coords U.label U.graph (fun _ => j))
  let c (_ : Fin d → K) (_ : Fin U.arity → RV0 O) : K := 0
  have hc : FocusGraph (S := S) U.carrier c := by
    have h0 := fieldTerm_eq (S := S) (R := Fin U.arity) (Sum.inr 0 : Fin d ⊕ Fin 1) (vfZeroTerm I.terms)
    exact ((mixedPred_of_isRVSet U.definable id).and h0).congr fun _ _ => by
      rw [realize_vfZeroTerm O hO.out P I.interpret]
      rfl
  have hcr (u : U.carrier) (a : Fin d → K) : rv O (c a u.val) = markedPoint O (t.point u) * U.label u j := by
    simp [c, ht u, markedPoint]
    have hz : (0 : RV0 O) * (U.label u j : RV0 O) = 0 := by simp
    exact hz.symm
  let B := MuRVObject.lift (elementaryBlowup U j hj t)
  let A := MuRVObject.lift U
  let f := blowupInverse U j b c
  have hf := blowupInverse_graph I U j hj t hb hc
  have hbij := bijOn_blowupInverse U j hj t b c (fun u a h => (hbr u a h).1) (fun u a _ => hcr u a)
  have himg : f '' fromSorted B.carrier = blowupRange U j t b := hbij.image_eq
  have hQ : MixedPred (O := O) (J := L) (P := P) S (fun v r => (v, r) ∈ blowupRange U j t b) :=
    himg ▸ mixedPred_image hf
  let Q := {x : SortedAssignment (CanonicalSort O) (MixedVariables (d + 1) (Fin U.arity)) |
    (x .vf, x .rv) ∈ blowupRange U j t b}
  have hQA : Q ⊆ A.carrier := by
    intro x hx
    obtain ⟨h, hl, _⟩ := hx
    exact (MuRVObject.mem_lift_iff U x).mpr ⟨h, hl⟩
  let C := IntegrationTCVF.Section4.MuVFObject.restrict A Q hQ.to_set hQA
  have he : f '' fromSorted B.carrier = fromSorted C.carrier := himg
  have hC (x : (Fin (d + 1) → K) × (Fin U.arity → RV0 O)) (hx : x ∈ fromSorted C.carrier) :
      MuVFObject.formExt C x = MuVFObject.formExt A x := by
    rcases x with ⟨a, r⟩
    exact (MuVFObject.formExt_of_mem C hx).trans (MuVFObject.formExt_of_mem A (hQA hx)).symm
  let F := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff B.definable C.definable
    hbij.injOn he hf
  have hjac : DiamondJacobianOn (S := S) (A := B.carrier) (f := f) (rv O)
      (MuVFObject.formExt B) (MuVFObject.formExt C) := by
    refine ⟨∅, sortedDefinableOver_empty, vfDimLT_empty _, fun x hx _ J hJ => ?_⟩
    have hx' : (x .vf, x .rv) ∈ fromSorted B.carrier := (mem_fromSorted_iff x).mp hx
    have hy : f (x .vf, x .rv) ∈ fromSorted C.carrier := he ▸ mem_image_of_mem f hx'
    rw [blowupInverse_jacobian U j b c _ _ hJ, map_one]
    calc
      _ = MuVFObject.formExt A (f (x .vf, x .rv)) :=
        blowupInverse_preserves_form U j hj t b c hx' (hQA hy)
      _ = _ := (hC _ hy).symm.trans (mul_one (M := RV0 O) _).symm
  have hpres := (diamond_jacobian_iff_preserves Idim (rv O) B.definable C.definable
    hbij.injOn he hf (MuVFObject.formExt B) (MuVFObject.formExt C)).mp hjac
  have Fh : B.Hom C := by
    refine ⟨F, ?_⟩
    obtain ⟨N, hN, hNk, hp⟩ := hpres
    refine ⟨N, hN, hNk, fun x hx => ?_⟩
    obtain ⟨J, hJ, h⟩ := hp x hx
    have h₁ := MuVFObject.formExt_eq B x.val (F.domain_subset x.property)
    have h₂ := MuVFObject.formExt_eq C (F.equiv x).val (F.range_subset (F.equiv x).property)
    exact ⟨J, hJ, h₁.symm.trans (h.trans (congrArg (· * rv O J) h₂))⟩
  exact (GradedScissors.lpcls_eq_of_iso (C := muVFLevels O L P S) ⟨Fh⟩).trans
    (GradedScissors.lpcls_eq_of_iso (C := muVFLevels O L P S)
      ⟨MuVFObject.restrictHom Idim.reg A Q hQ.to_set hQA (ordinary_focus_small U j t b)⟩).symm

/-! ### Annular blowups on proper invariant lifts -/

private def recodeLift {k : ℕ} {U V : MuRVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (x : (Fin k → K) × (Fin U.arity → RV0 O)) : (Fin k → K) × (Fin V.arity → RV0 O) :=
  (x.1, if h : x.2 ∈ U.carrier then (e ⟨_, h⟩).val else 0)

private theorem recodeLift_spec {k : ℕ} {U V : MuRVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hl : ∀ x, V.label (e x) = U.label x) (hf : ∀ x, V.form (e x) = U.form x) :
    BijOn (recodeLift e) (liftPairs U) (liftPairs V) ∧
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (liftPairs U) (recodeLift e)) ∧
    ∀ x ∈ liftPairs U, MuVFObject.formExt (MuRVObject.lift V) (recodeLift e x) =
      MuVFObject.formExt (MuRVObject.lift U) x := by
  have hm : MapsTo (recodeLift e) (liftPairs U) (liftPairs V) := by
    rintro ⟨a, s⟩ hx
    obtain ⟨h, hlabel⟩ := (mem_liftPairs U a s).mp hx
    change (a, if h' : s ∈ U.carrier then (e ⟨s, h'⟩).val else 0) ∈ liftPairs V
    rw [dite_eq_left h]
    exact (mem_liftPairs V _ _).mpr ⟨(e ⟨s, h⟩).property, (hl _).trans hlabel⟩
  refine ⟨⟨hm, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨a, s⟩ hx ⟨b, r⟩ hy hxy
    have hs := (mem_liftPairs U a s).mp hx |>.choose
    have hr := (mem_liftPairs U b r).mp hy |>.choose
    have h := congrArg Prod.snd hxy
    simp only [recodeLift, dite_eq_left hs, dite_eq_left hr] at h
    have h' := congrArg Prod.fst hxy
    exact Prod.ext h' (congrArg Subtype.val (e.injective (Subtype.ext h)))
  · rintro ⟨a, s⟩ hx
    obtain ⟨h, hv⟩ := (mem_liftPairs V a s).mp hx
    obtain ⟨z, hz⟩ := e.surjective ⟨s, h⟩
    exact ⟨(a, z.val), (mem_liftPairs U _ _).mpr ⟨z.property,
      (hl z).symm.trans ((congrArg V.label hz).trans hv)⟩,
      Prod.ext rfl ((dite_eq_left z.property).trans (congrArg Subtype.val hz))⟩
  · have hA : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin U.arity)
        (fun a s => (a, s) ∈ liftPairs U) :=
      mixedPred_of_sorted mem_fromSorted_iff (MuRVObject.lift U).definable
    have heq := MixedPred.iInter fun i : Fin k =>
      MixedPred.eq_vf (S := S) (R := Fin U.arity ⊕ Fin V.arity) (Sum.inl i) (Sum.inr i)
    have he' := mixedPred_of_isRVSet (I := Fin k ⊕ Fin k) (D := {t | ∃ x : U.carrier,
      x.val = t ∘ Sum.inl ∧ (e x).val = t ∘ Sum.inr}) he id
    refine ((hA.comap Sum.inl Sum.inl).and (heq.and he')).congr fun v t => ?_
    refine and_congr_right fun hx => ?_
    have h := (mem_liftPairs U _ _).mp hx |>.choose
    change (∀ i : Fin k, v (.inl i) = v (.inr i)) ∧
      (∃ z : U.carrier, z.val = t ∘ Sum.inl ∧ (e z).val = t ∘ Sum.inr) ↔
      (v ∘ Sum.inl, if h' : t ∘ Sum.inl ∈ U.carrier then (e ⟨_, h'⟩).val else 0) =
        (v ∘ Sum.inr, t ∘ Sum.inr)
    rw [dite_eq_left h]
    constructor
    · rintro ⟨hv, z, hz, hez⟩
      have hz' : z = ⟨_, h⟩ := Subtype.ext hz
      exact Prod.ext (funext hv) (hz' ▸ hez)
    · intro h'
      exact ⟨congrFun (congrArg Prod.fst h'), _, rfl, congrArg Prod.snd h'⟩
  · rintro ⟨a, s⟩ hx
    have hs := (mem_liftPairs U a s).mp hx |>.choose
    have hy := hm hx
    refine (MuVFObject.formExt_of_mem (MuRVObject.lift V) hy).trans
      ((?_ : (MuRVObject.lift V).form ⟨_, hy⟩ = (MuRVObject.lift U).form ⟨_, hx⟩).trans
        (MuVFObject.formExt_of_mem (MuRVObject.lift U) hx).symm)
    let x := ObjectLift.tag U.toRVObject ⟨mixedPoint a s, hx⟩
    let y := ObjectLift.tag V.toRVObject ⟨mixedPoint a (recodeLift e (a, s)).2, hy⟩
    change V.form y = U.form x
    have hx' : x = ⟨s, hs⟩ := Subtype.ext (ObjectLift.tag_val _ _)
    have hy' : y = e ⟨s, hs⟩ :=
      Subtype.ext ((ObjectLift.tag_val _ _).trans (dite_eq_left hs))
    rw [hx', hy', hf]

private theorem liftPairs_fiber_clopen (Idim : MuVFInputs S) {k : ℕ} (U : MuRVObject M₀ S k)
    (s : Fin U.arity → RV0 O) : IsClopen (vfFiber (liftPairs U) s) := by
  by_cases h : s ∈ U.carrier
  · obtain ⟨c, hc, hc'⟩ := exists_small_of_vfRegularity Idim.reg
    have he : vfFiber (liftPairs U) s = {a | rv O ∘ a = U.label ⟨s, h⟩} := by
      ext a
      exact ⟨fun ha => ((mem_liftPairs U a s).mp ha).choose_spec.symm,
        fun ha => (mem_liftPairs U a s).mpr ⟨h, ha.symm⟩⟩
    rw [he]
    exact isClopen_rv_tuple_fiber hc hc' (U.nonzero ⟨s, h⟩)
  · have he : vfFiber (liftPairs U) s = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
      h ((mem_liftPairs U a s).mp ha).choose
    rw [he]
    exact isClopen_empty

private theorem mapDefinable_extend_zero (I : RVAlgebraInputs S) {k r r' : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    {f : (Fin k → K) × (Fin r → RV0 O) → (Fin k → K) × (Fin r' → RV0 O)}
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    MapDefinable (L := L) (P := P) (fun x => if x ∈ A then f x else (0, 0)) := by
  have hA := mixedPred_graph_domain hg
  have hv (i : Fin k) := fieldTerm_eq (O := O) (P := P) (S := S) (R := Fin r ⊕ Fin r') (Sum.inr i : Fin k ⊕ Fin k)
    (vfZeroTerm I.terms)
  have hv0 : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Fin r ⊕ Fin r')
      (fun v _ => ∀ i, v (.inr i) = 0) :=
    MixedPred.iInter fun i => (hv i).congr fun _ _ => by
      rw [realize_vfZeroTerm O hO.out P I.interpret]
  have hr := MixedPred.iInter fun i : Fin r' => mixedPred_rv_eq_param (S := S) (I := Fin k ⊕ Fin k)
    (Sum.inr i : Fin r ⊕ Fin r') (0 : RV0 O) zero_mem_base
  have hh := IntegrationTCVF.Section4.MixedPred.toTop
    (hg.or (((hA.comap Sum.inl Sum.inl).not.and hv0).and hr))
  exact hh.congr fun v t => by
    by_cases h : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A
    · simp [GraphOn, h]
    · simp only [GraphOn, h, false_and, not_false_eq_true, true_and, false_or, ite_false, Prod.mk.injEq]
      exact and_congr (⟨fun he => (funext he).symm, fun he => congrFun he.symm⟩)
        (⟨fun he => (funext he).symm, fun he => congrFun he.symm⟩)

private theorem annular_elementary_lift (I : RVAlgebraInputs S)
    (Icov : CovarianceInputs (L := L) O P I.terms) (Idim : MuVFInputs S)
    (Pin : PreparationInputs S) (Lin : LiftInputs S) {d : ℕ} (U : MuRVObject M₀ S (d + 1))
    (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U) (ht : t.IsAnnular)
    (hU : U.IsDoublyBounded) (hB : (elementaryBlowup U j hj t).IsDoublyBounded) :
    diamondLiftClass I Icov ⟨elementaryBlowup U j hj t, hB⟩ = diamondLiftClass I Icov ⟨U, hU⟩ := by
  let B := elementaryBlowup U j hj t
  obtain ⟨U', e, hU', hcU', he, hel, hef, heiso⟩ := exists_diamond_recoding I.interpret I.laws I.sat U hU
  obtain ⟨B', g, hB', hcB', hg, hgl, hgf, hgiso⟩ := exists_diamond_recoding I.interpret I.laws I.sat B hB
  have eq_class (V W : (muRVdb M₀ S).Obj (d + 1)) (h : V.1.Isomorphic W.1) :
      diamondLiftClass I Icov V = diamondLiftClass I Icov W := by
    obtain ⟨φ, hφ⟩ := exists_diamondLiftClass_hom I Icov Idim Pin Lin (d + 1)
    exact (hφ V).symm.trans ((congrArg φ (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) h)).trans (hφ W))
  refine (eq_class ⟨B, hB⟩ ⟨B', hB'⟩ hgiso).trans (Eq.trans ?_
    (eq_class ⟨U, hU⟩ ⟨U', hU'⟩ heiso).symm)
  refine (diamondLiftClass_eq I Icov Idim Pin Lin ⟨B', hB'⟩ hcB').trans ?_
  refine Eq.trans ?_ (diamondLiftClass_eq I Icov Idim Pin Lin ⟨U', hU'⟩ hcU').symm
  obtain ⟨b, hb, hbr⟩ := exists_blowup_focus I Idim Lin U j hj (fun u (_ : Fin 1) => U.label u j)
    (rvGraph_comp_coords U.label U.graph (fun _ => j))
  obtain ⟨c, hc, hcr⟩ := exists_blowup_focus I Idim Lin U j hj _ (marked_product_graph U j t)
  let f := blowupInverse U j b c
  let f' := recodeLift e ∘ f ∘ recodeLift g.symm
  let A : Set ((Fin (d + 1) → K) × (Fin B'.arity → RV0 O)) := liftPairs B'
  let C : Set ((Fin (d + 1) → K) × (Fin U'.arity → RV0 O)) := liftPairs U'
  have hrange : blowupRange U j t b = liftPairs U := by
    ext ⟨a, s⟩
    exact ⟨fun ⟨h, hl, _⟩ => (mem_liftPairs U a s).mpr ⟨h, hl⟩, fun hx => by
      obtain ⟨h, hl⟩ := (mem_liftPairs U a s).mp hx
      exact ⟨h, hl, Or.inl (ht _)⟩⟩
  have hraw : BijOn f (liftPairs B) (liftPairs U) := hrange ▸
    bijOn_blowupInverse U j hj t b c (fun u a h => (hbr u a h).1) (fun u a h => (hcr u a h).1)
  have hfg := blowupInverse_graph I U j hj t hb hc
  obtain ⟨hginv, hgg, hgf'⟩ := recodeLift_spec g.symm (definable_rvGraph_inverse g hg)
    (fun x => (hgl (g.symm x)).symm.trans (congrArg B'.label (g.apply_symm_apply x)))
    (fun x => (hgf (g.symm x)).symm.trans (congrArg B'.form (g.apply_symm_apply x)))
  obtain ⟨hebij, heg, hef'⟩ := recodeLift_spec e he hel hef
  have hbij : BijOn f' A C := hebij.comp (hraw.comp hginv)
  have hcomp : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f') := by
    have h₁ := mixedPred_graph_comp hgg (hginv.image_eq.symm ▸ hfg)
    exact mixedPred_graph_comp h₁ ((hraw.comp hginv).image_eq.symm ▸ heg)
  let F (x : (Fin (d + 1) → K) × (Fin B'.arity → RV0 O)) := if x ∈ A then f' x else (0, 0)
  have hEq : EqOn F f' A := fun x hx => ite_eq_left hx
  have hFgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn A F) :=
    hcomp.congr fun v s => and_congr_right fun hx => by rw [hEq hx]
  have hFbij : BijOn F A C := hbij.congr hEq.symm
  let shift (w : Fin (U.arity + 2) → RV0 O) (a : Fin (d + 1) → K) :=
    b (a ∘ j.succAbove) (w ∘ Fin.castAdd 2) -
      (if w (Fin.natAdd U.arity (1 : Fin 2)) = 0 then c (a ∘ j.succAbove) (w ∘ Fin.castAdd 2) else 0)
  let w (s : Fin B'.arity → RV0 O) := (recodeLift g.symm (0, s)).2
  let D (s : Fin B'.arity → RV0 O) := vfFiber A s
  let back (s : Fin B'.arity → RV0 O) (a : Fin (d + 1) → K) := Function.update a j (a j - shift (w s) a)
  have hup (a : Fin (d + 1) → K) (z : K) :
      Function.update a j z ∘ j.succAbove = a ∘ j.succAbove :=
    funext fun i => Function.update_of_ne (Fin.succAbove_ne j i) _ _
  have hf' (s : Fin B'.arity → RV0 O) (a : Fin (d + 1) → K) :
      (f' (a, s)).1 = Function.update a j (a j + shift (w s) a) := rfl
  have hinv (s : Fin B'.arity → RV0 O) : Function.LeftInverse (back s) (fiberMap f' s) ∧
      Function.RightInverse (back s) (fiberMap f' s) := by
    constructor <;> intro a
    · simp only [fiberMap, hf', back, shift, hup, Function.update_self, add_sub_cancel_right,
        Function.update_idem, Function.update_eq_self]
    · simp only [fiberMap, hf', back, shift, hup, Function.update_self, sub_add_cancel,
        Function.update_idem, Function.update_eq_self]
  have hshift {s a} (hs : w s ∘ Fin.castAdd 2 ∈ U.carrier)
      (hdel : rv O ∘ (a ∘ j.succAbove) = U.label ⟨_, hs⟩ ∘ j.succAbove) :
      ContinuousAt (shift (w s)) a := by
    let π := fun a : Fin (d + 1) → K => a ∘ j.succAbove
    have hπ : Continuous π :=
      continuous_pi fun i => continuous_apply (j.succAbove i)
    have hbc := (hbr ⟨_, hs⟩ (π a) hdel).2.comp (f := π) (hπ.continuousAt (x := a))
    have hcc := (hcr ⟨_, hs⟩ (π a) hdel).2.comp (f := π) (hπ.continuousAt (x := a))
    unfold shift
    split
    · exact hbc.sub hcc
    · exact hbc.sub continuousAt_const
  have hshift_eq {s : Fin B'.arity → RV0 O} {a a' : Fin (d + 1) → K}
      (h : a ∘ j.succAbove = a' ∘ j.succAbove) : shift (w s) a = shift (w s) a' := by
    simp only [shift, h]
  have hrawmem {s a} (ha : a ∈ D s) : f (a, w s) ∈ liftPairs U :=
    hraw.mapsTo (hginv.mapsTo ha)
  have hDc (s : Fin B'.arity → RV0 O) : IsClopen (D s) := liftPairs_fiber_clopen Idim B' s
  have hcont (s : Fin B'.arity → RV0 O) : ContinuousOn (fiberMap f' s) (D s) := by
    intro a ha
    apply ContinuousAt.continuousWithinAt
    have heq : (fiberMap f' s a) ∘ j.succAbove = a ∘ j.succAbove := hup _ _
    obtain ⟨hs, hl⟩ := (mem_liftPairs U _ _).mp (hrawmem ha)
    have hd := (congrArg (fun v => rv O ∘ v) heq).symm.trans (congrArg (· ∘ j.succAbove) hl.symm)
    have hs' := hshift (s := s) hs hd
    exact (continuousAt_id.update j ((continuous_apply j).continuousAt.add hs') :
      ContinuousAt (fun a => Function.update a j (a j + shift (w s) a)) a)
  let r (s : Fin B'.arity → RV0 O) := (f' (0, s)).2
  have htag (s : Fin B'.arity → RV0 O) (a : Fin (d + 1) → K) : (f' (a, s)).2 = r s := rfl
  have hdom (s : Fin B'.arity → RV0 O) (r' : Fin U'.arity → RV0 O) :
      fiberDom A f' s r' = if r s = r' then D s else ∅ := by
    ext a
    change (a ∈ D s ∧ (f' (a, s)).2 = r') ↔ _
    rw [htag]
    by_cases h : r s = r' <;> simp [h]
  have hrang (s : Fin B'.arity → RV0 O) (r' : Fin U'.arity → RV0 O) : IsClopen (fiberRan A f' s r') := by
    by_cases heq : r s = r'
    · subst r'
      -- The inverse shear tests membership in the source fiber on the target fiber.
      have hE : fiberRan A f' s (r s) = vfFiber C (r s) ∩ back s ⁻¹' D s := by
        unfold fiberRan
        rw [hdom, ite_eq_left rfl]
        ext a
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(htag s x) ▸ hbij.mapsTo hx, ?_⟩
          change back s (fiberMap f' s x) ∈ D s
          rw [(hinv s).1 x]
          exact hx
        · exact fun ⟨_, hx⟩ => ⟨back s a, hx, (hinv s).2 a⟩
      by_cases hne : (D s).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hp : w s ∘ Fin.castAdd 2 ∈ U.carrier :=
          ((mem_liftPairs U _ _).mp (hrawmem hx)).choose
        have htagU : r s = (e ⟨_, hp⟩).val := dite_eq_left hp
        have hback : ContinuousOn (back s) (vfFiber C (r s)) := by
          intro a ha
          obtain ⟨hs, hl⟩ := (mem_liftPairs U' _ _).mp ha
          have he' : (⟨r s, hs⟩ : U'.carrier) = e ⟨_, hp⟩ := Subtype.ext htagU
          have ha' := (hel _).symm.trans ((congrArg U'.label he'.symm).trans hl)
          exact (continuousAt_id.update j ((continuous_apply j).continuousAt.sub
            (hshift (s := s) hp (congrArg (· ∘ j.succAbove) ha'.symm)))).continuousWithinAt
        rw [hE]
        exact hback.preimage_isClopen_of_isClopen (liftPairs_fiber_clopen Idim U' (r s)) (hDc s)
      · simp [fiberRan, hdom, Set.not_nonempty_iff_eq_empty.mp hne, isClopen_empty]
    · simp [fiberRan, hdom, heq, isClopen_empty]
  have hcovB : IsProperInvariant O A := (MuRVObject.isProperInvariant_lift B' hB' hcB').1
  have hcovU : IsProperInvariant O C := (MuRVObject.isProperInvariant_lift U' hU' hcU').1
  have hFib := fun s r => diamond_fiber_eqOn hEq s r
  have hFcont (s r) : ContinuousOn (fiberMap F s) (fiberDom A F s r) := by
    rw [(hFib s r).1]
    exact ((hcont s).mono (fun _ h => h.1)).congr (hFib s r).2.1
  have hFdom (s r) : IsOpen (fiberDom A F s r) := by
    rw [(hFib s r).1, hdom]
    split
    · exact (hDc s).2
    · exact isOpen_empty
  have hAdef : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A) :=
    mixedPred_graph_domain hcomp
  have hcov := isProperCovariant_of_continuous Icov (IntegrationTCVF.Section4.MixedPred.toTop hAdef)
    (mapDefinable_extend_zero I hcomp)
    hcovB hcovU hFbij.image_eq hFcont hFdom (fun s r => (hFib s r).2.2.symm ▸ hrang s r)
  refine GradedScissors.lpcls_eq_of_iso (C := muVFDiamondLevels O L P S) ⟨{
    map := F
    unary := Or.inl ⟨j, by
      rintro ⟨a, s⟩ hx i hi
      change (F (a, s)).1 i = a i
      exact (congrArg (fun q => q.1 i) (hEq hx)).trans (Function.update_of_ne hi _ _)⟩
    injOn := hFbij.injOn
    image := hFbij.image_eq
    graph := hFgraph
    cont := hFcont
    covariant := hcov
    jacobian := ⟨∅, sortedDefinableOver_empty, vfDimLT_empty _, fun x hx _ J hJ => ?_⟩ }⟩
  have ha : x .vf ∈ D (x .rv) := (mem_fromSorted_iff x).mp hx
  have hJ' : J = 1 := by
    refine jacobian_eq_one_of_shear (hDc _).2 ha j (fun a => -shift (w (x .rv)) a)
      (fun z => congrArg Neg.neg (hshift_eq (hup _ _))) (fun a ha' => ?_) hJ
    exact (congrArg Prod.fst (hEq ha')).trans ((hf' (x .rv) a).trans
      (congrArg (Function.update a j) (sub_neg_eq_add _ _).symm))
  let p : (Fin (d + 1) → K) × (Fin B'.arity → RV0 O) := (x .vf, x .rv)
  change MuVFObject.formExt (MuRVObject.lift B') p =
    MuVFObject.formExt (MuRVObject.lift U') (F p) * rv O J
  have hform := (hgf' p ha).symm.trans (blowupInverse_preserves_form U j hj t b c
    (hginv.mapsTo ha) (hrawmem ha))
  have hform' : MuVFObject.formExt (MuRVObject.lift B') p =
      MuVFObject.formExt (MuRVObject.lift U') (F p) :=
    hform.trans ((hef' _ (hrawmem ha)).symm.trans
      (congrArg (MuVFObject.formExt (MuRVObject.lift U')) (hEq ha).symm))
  rw [hJ', map_one]
  exact hform'.trans (mul_one (M := RV0 O) _).symm

/-- **Lemma 5.12**, in `μRV[k]`: the lift of a blowup of `U` of any length has the class of the
lift of `U` in `K₊ μVF[k]`. -/
theorem lemma_5_12 (I : RVAlgebraInputs S) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S) {k ℓ : ℕ}
    {U V : MuRVObject M₀ S k} (h : IsBlowupOfLength ℓ U V) :
    (muVFLevels O L P S).lpcls (MuRVObject.lift V) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift U) := by
  induction ℓ generalizing U with
  | zero =>
    change U = V at h
    subst U
    rfl
  | succ ℓ ih =>
    obtain ⟨W, hUW, hWV⟩ := h
    refine (ih hWV).trans ?_
    cases k with
    | zero => exact hUW.elim
    | succ d =>
      obtain ⟨D, hD, rfl⟩ := hUW
      obtain ⟨f, hf, -⟩ := corollary_4_28 Idim Pin Lin I.laws I.tsmooth I.section_ I.separate
        I.rdi I.interpret (d + 1)
      exact (hf D.result).symm.trans ((map_blowup_result I D f (fun i =>
        (hf _).trans ((ordinary_elementary_lift I Idim Lin _ _ _ _ (hD i)).trans (hf _).symm))).trans
        (hf U))

/-- **Lemma 5.12**, in `μRV^db[k]`: the lift of a blowup of `U` of any length has the class of
the lift of `U` in `K₊ μVF^◇[k]`. -/
theorem lemma_5_12_db (I : RVAlgebraInputs S) (Icov : CovarianceInputs (L := L) O P I.terms)
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    {k ℓ : ℕ} {U V : (muRVdb M₀ S).Obj k}
    (h : IsDbBlowupOfLength ℓ U V) : diamondLiftClass I Icov V = diamondLiftClass I Icov U := by
  induction ℓ generalizing U with
  | zero =>
    change U = V at h
    subst U
    rfl
  | succ ℓ ih =>
    obtain ⟨W, hUW, hWV⟩ := h
    refine (ih hWV).trans ?_
    cases k with
    | zero => exact hUW.elim
    | succ d =>
      obtain ⟨D, hD, hW⟩ := hUW
      let X : Fin (D.n + 1) → MuRVObject M₀ S (d + 1) := Fin.cons (U.1.restrict _ D.isRVSet_compl sdiff_subset)
        (fun i => elementaryBlowup (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i))
      have hdb : (tagSum X).IsDoublyBounded :=
        show D.result.IsDoublyBounded from hW ▸ W.2
      have hb (i : Fin D.n) : (X i.succ).IsDoublyBounded := by
        obtain ⟨γ, hγ⟩ := hdb
        refine ⟨γ, fun x j => ?_⟩
        let p := tagSum.pad X i.succ x
        let y : (tagSum X).carrier := ⟨p.val, tagSum.piece_subset X i.succ p.property⟩
        have hy := hγ y j
        change |Additive.ofMul (signedLabel O hO.out ((tagSum X).label y j)).2| ≤ γ at hy
        rw [tagSum.label_of_mem X i.succ y p.property, tagSum.base_pad] at hy
        exact hy
      obtain ⟨f, hf⟩ := exists_diamondLiftClass_hom I Icov Idim Pin Lin (d + 1)
      refine (hf W).symm.trans (Eq.trans ?_ (hf U))
      have hW' : W = ⟨D.result, hW ▸ W.2⟩ := Subtype.ext hW
      refine (congrArg (fun V : (muRVdb M₀ S).Obj (d + 1) => f ((muRVdb M₀ S).lpcls V)) hW').trans ?_
      exact map_dbBlowup_result I D hD hb f (fun i => (hf _).trans
        ((annular_elementary_lift I Icov Idim Pin Lin _ _ _ _ (hD i).1 (hD i).2 (hb i)).trans (hf _).symm))

end IntegrationTCVF.Section5
