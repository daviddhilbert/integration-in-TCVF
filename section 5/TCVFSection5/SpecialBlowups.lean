module

public import TCVFSection5.BlowupCongruence
public import TCVFSection4
import Section5.FocusDeletionFiniteness
import Section5.TaggedCenterFiniteness
import Section3.BoundaryInduction
import TCVFSection3.ZeroPatterns

/-!
# Special covariant bijections and blowups (Lemma 5.11)

**Lemma 5.11.** For a special covariant bijection `T` of length `ℓ` on the lift `L(U, f)`,
`lemma_5_11` in the pseudo case and `lemma_5_11_db` in the proper case supply an
`IsFormedPullback` on `topImage`, the part of `T(L(U, f))` where all `k` field coordinates are
nonzero. The resulting `RV` object `U_T`, given by `IsFormedPullback.object`, has carrier
`polydiscTuple '' topImage`, structural coordinates given by the field leading terms, and the
volume form induced by `ω`. It is isomorphic to a blowup of `U` of length `ℓ`, in `μRV[k]` for
the pseudo case and in `μRV^db[k]` for the proper case.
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

local notation "Pt[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

/-! ### The image of one polydisc -/

private def nonzeroPart {k r : ℕ} (A : Set Pt[k, r]) : Set Pt[k, r] :=
  A ∩ {y | ∀ i, y.1 i ≠ 0}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rv_val_congr {a b : K} (h : rv O a = rv O b) :
    O.valuation a = O.valuation b := by
  simpa only [unsignedValue_rv] using congrArg (unsignedValue O) h

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem lift_coord_of_ne {d r : ℕ} (T : Centripetal O d r) (x : Pt[d + 1, r])
    {i : Fin (d + 1)} (hi : i ≠ T.coord) : (T.lift x).1 i = x.1 i := by
  simp [Centripetal.lift, Function.update_of_ne hi]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem lift_nonzero_preimage {d r : ℕ} {A : Set Pt[d + 1, r]} {kind : SpecialKind}
    {T : Centripetal O d r} (hT : T.Valid kind A) {x : Pt[d + 1, r]} (hx : x ∈ A)
    (hn : ∀ i, (T.lift x).1 i ≠ 0) : ∀ i, x.1 i ≠ 0 := by
  classical
  intro i hi
  apply hn i
  by_cases hij : i = T.coord
  · subst i
    by_cases hl : T.InLocus x
    · have hf := hT.focus_rv x hx hl
      rw [hi, map_zero, rv_eq_zero_iff] at hf
      simp [Centripetal.lift, hl, hi, hf]
    · have hc : ¬ T.Collapsed x := fun h => hl h.1
      simp [Centripetal.lift, hl, hc, hi]
  · rwa [lift_coord_of_ne T x hij]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem collapsed_iff_lt {d r : ℕ} {T : Centripetal O d r} {x : Pt[d + 1, r]}
    (hx : x.1 T.coord ≠ 0) (hl : T.InLocus x) (hγ : T.aperture ≠ 0) :
    T.Collapsed x ↔ O.valuation (x.1 T.coord - T.focus x) < T.collapseRadius x := by
  unfold Centripetal.Collapsed
  rw [and_iff_right hl]
  exact sameClass_iff (mul_ne_zero ((map_ne_zero _).mpr hx) hγ)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem collapsed_label {d r : ℕ} {A : Set Pt[d + 1, r]} {kind : SpecialKind}
    {T : Centripetal O d r} (hT : T.Valid kind A) {x : Pt[d + 1, r]} (hx : x ∈ A)
    (hn : x.1 T.coord ≠ 0) (hc : T.Collapsed x) (hγ : T.aperture ≠ 0) :
    rv O ((T.lift x).1 T.coord) = T.center * rv O (x.1 T.coord) := by
  classical
  have hf := hT.focus_rv x hx hc.1
  have he : O.valuation T.liftPoint = T.aperture := by
    rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value]
  rw [← hT.liftPoint_rv, ← hf, mul_comm (G := RV0 O), ← map_mul]
  apply IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt
  rw [map_mul, rv_val_congr hf, he]
  simp only [Centripetal.lift, Function.update_self, ite_eq_left hc]
  have heq : x.1 T.coord - T.focus x * (1 - T.liftPoint) - T.focus x * T.liftPoint =
      x.1 T.coord - T.focus x := by ring
  rw [heq]
  exact (collapsed_iff_lt hn hc.1 hγ).mp hc

open Classical in
private def stepSlice {d r : ℕ} (T : Centripetal O d r) (p : Pt[d + 1, r])
    (z : Pt[d + 1, r + 1]) : Prop :=
  (∀ i ≠ T.coord, rv O (z.1 i) = rv O (p.1 i)) ∧
    ((¬ T.InLocus p ∧ rv O (z.1 T.coord) = rv O (p.1 T.coord) ∧
        z.2 = Fin.snoc p.2 (rv O 1)) ∨
      (T.InLocus p ∧
        ((T.collapseRadius p ≤ O.valuation (z.1 T.coord) ∧
            O.valuation (z.1 T.coord) < O.valuation (p.1 T.coord) ∧
            z.2 = Fin.snoc p.2 (rv O 1)) ∨
          (T.aperture ≠ 0 ∧ rv O (z.1 T.coord) = T.center * rv O (p.1 T.coord) ∧
            z.2 = Fin.snoc p.2 (rv O 2)))))

omit hO in
/-- The slice test describes the entire nonzero image of the input polydisc. -/
private theorem stepSlice_iff {d r : ℕ} {A : Set Pt[d + 1, r]} {kind : SpecialKind}
    {T : Centripetal O d r} (hT : T.Valid kind A)
    (hA : ∀ p ∈ nonzeroPart A, ∀ q : Pt[d + 1, r],
      polydiscRVMap O q = polydiscRVMap O p → q ∈ nonzeroPart A)
    {p : Pt[d + 1, r]} (hp : p ∈ nonzeroPart A) {z : Pt[d + 1, r + 1]}
    (hz : ∀ i, z.1 i ≠ 0) :
    stepSlice T p z ↔ ∃ x ∈ A, polydiscRVMap O x = polydiscRVMap O p ∧ T.lift x = z := by
  classical
  let j := T.coord
  let R := O.valuation (p.1 j)
  have hR : R ≠ 0 := (map_ne_zero _).mpr (hp.2 j)
  have hlt {a b : K} (hb : b ≠ 0) (he : rv O a = rv O b) :
      O.valuation (a - b) < O.valuation b := (rv_eq_rv_iff_valuation O hb).mp he
  constructor
  · rintro ⟨ho, hb | ⟨hl, hs⟩⟩
    · let x : Pt[d + 1, r] := (z.1, p.2)
      have he : polydiscRVMap O x = polydiscRVMap O p := Prod.ext
        (funext fun i => if hi : i = j then hi.symm ▸ hb.2.1 else ho i hi) rfl
      have hxl : ¬ T.InLocus x := by simpa only [Centripetal.InLocus, he] using hb.1
      have hxc : ¬ T.Collapsed x := fun h => hxl h.1
      exact ⟨x, (hA p hp x he).1, he, Prod.ext (by
        simp [Centripetal.lift, hxl, hxc, x]) (by
        simp [Centripetal.lift, hxc, x, hb.2.2])⟩
    · let x (a : K) : Pt[d + 1, r] := (Function.update z.1 j a, p.2)
      let μ := T.focus (z.1, p.2)
      have hkey (a : K) (ha : rv O a = rv O (p.1 j)) :
          polydiscRVMap O (x a) = polydiscRVMap O p := by
        refine Prod.ext (funext fun i => ?_) rfl
        rcases eq_or_ne i j with rfl | hi
        · simpa [polydiscRVMap, x] using ha
        · simpa [polydiscRVMap, x, Function.update_of_ne hi] using ho i hi
      have hin (a : K) (ha : rv O a = rv O (p.1 j)) : x a ∈ nonzeroPart A :=
        hA p hp _ (hkey a ha)
      have hloc (a : K) (ha : rv O a = rv O (p.1 j)) : T.InLocus (x a) :=
        by simpa only [Centripetal.InLocus, hkey a ha] using hl
      have hf (a : K) : T.focus (x a) = μ := hT.focus_update (z.1, p.2) a
      have hμ : rv O μ = rv O (p.1 j) := by
        have he := hT.focus_rv _ (hin _ rfl).1 (hloc _ rfl)
        simpa [hf, x, j] using he
      have hμv : O.valuation μ = R := rv_val_congr hμ
      have hrad (a : K) (ha : rv O a = rv O (p.1 j)) : T.collapseRadius (x a) = R * T.aperture := by
        simp [Centripetal.collapseRadius, x, j, R, rv_val_congr ha]
      have hfinish (a : K) (ha : rv O a = rv O (p.1 j))
          (hfield : (T.lift (x a)).1 j = z.1 j) (htags : (T.lift (x a)).2 = z.2) :
          ∃ q ∈ A, polydiscRVMap O q = polydiscRVMap O p ∧ T.lift q = z := by
        refine ⟨x a, (hin a ha).1, hkey a ha, Prod.ext (funext fun i => ?_) htags⟩
        rcases eq_or_ne i j with rfl | hi
        · exact hfield
        · rw [lift_coord_of_ne _ _ hi]
          exact Function.update_of_ne hi _ _
      rcases hs with hs | hm
      · let a := μ + z.1 j
        have ha : rv O a = rv O (p.1 j) := by
          rw [← hμ]
          apply IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt
          simpa [a, hμv] using hs.2.1
        have hc : ¬ T.Collapsed (x a) := by
          intro hc
          by_cases hγ : T.aperture = 0
          · have he := hc.2
            rw [hrad a ha, hγ, mul_zero, sameClass_zero] at he
            exact hz j (by simpa [x, j, hf, a] using he)
          · have he := (collapsed_iff_lt ((hin a ha).2 j) (hloc a ha) hγ).mp hc
            rw [hrad a ha] at he
            have hval : O.valuation (z.1 j) < R * T.aperture := by
              simpa [x, j, hf, a] using he
            exact (not_lt_of_ge hs.1) hval
        apply hfinish a ha
        · simp [Centripetal.lift, hc, hloc a ha, x, j, hf, a]
        · simp [Centripetal.lift, hc, x, hs.2.2]
      · have he : O.valuation T.liftPoint = T.aperture := by
          rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value]
        have hv : O.valuation (μ * T.liftPoint) = R * T.aperture := by rw [map_mul, hμv, he]
        have hne : μ * T.liftPoint ≠ 0 := (map_ne_zero O.valuation).mp (hv.trans_ne (mul_ne_zero hR hm.1))
        have hrv : rv O (z.1 j) = rv O (μ * T.liftPoint) := by
          rw [map_mul, hμ, hT.liftPoint_rv, mul_comm (G := RV0 O)]
          exact hm.2.1
        let a := μ + (z.1 j - μ * T.liftPoint)
        have hd : O.valuation (z.1 j - μ * T.liftPoint) < R * T.aperture := hv ▸ hlt hne hrv
        have ha : rv O a = rv O (p.1 j) := by
          rw [← hμ]
          apply IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt
          simpa [a, hμv] using hd.trans_le (mul_le_of_le_one_right' hT.aperture_le)
        have hc : T.Collapsed (x a) := by
          apply (collapsed_iff_lt ((hin a ha).2 j) (hloc a ha) hm.1).mpr
          simpa [Centripetal.collapseRadius, x, j, hf, a, rv_val_congr ha, R] using hd
        apply hfinish a ha
        · simp only [Centripetal.lift, j, Function.update_self, hc, ite_true, x, hf, a]
          ring
        · simp [Centripetal.lift, hc, x, hm.2.2]
  · rintro ⟨x, hx, hxp, rfl⟩
    have hr (i : Fin (d + 1)) : rv O (x.1 i) = rv O (p.1 i) :=
      congrFun (congrArg Prod.fst hxp) i
    have ht : x.2 = p.2 := congrArg (fun q => q.2) hxp
    have hrad : T.collapseRadius x = T.collapseRadius p := by
      simp [Centripetal.collapseRadius, rv_val_congr (hr j), j]
    have loc : T.InLocus x ↔ T.InLocus p := by simp [Centripetal.InLocus, hxp]
    refine ⟨fun i hi => by rw [lift_coord_of_ne _ _ hi, hr], ?_⟩
    by_cases hl : T.InLocus x
    · refine Or.inr ⟨loc.mp hl, ?_⟩
      have hn := lift_nonzero_preimage hT hx hz j
      by_cases hc : T.Collapsed x
      · have hγ : T.aperture ≠ 0 := by
          intro hγ
          have he := hc.2
          rw [Centripetal.collapseRadius, hγ, mul_zero, sameClass_zero] at he
          have hzero : T.liftPoint = 0 := (Valuation.zero_iff _).mp (by
            rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value, hγ])
          exact hz j (by simp [Centripetal.lift, hc, hzero, j, he])
        exact Or.inr ⟨hγ, (collapsed_label hT hx hn hc hγ).trans (by rw [hr]),
          by simp [Centripetal.lift, hc, ht]⟩
      · have hv : O.valuation (x.1 j - T.focus x) < O.valuation (x.1 j) := by
          rw [O.valuation.map_sub_swap]
          exact hlt hn (hT.focus_rv x hx hl)
        have hlo : T.collapseRadius x ≤ O.valuation (x.1 j - T.focus x) := by
          by_cases hγ : T.aperture = 0
          · simp [Centripetal.collapseRadius, hγ]
          · exact le_of_not_gt (mt (collapsed_iff_lt hn hl hγ).mpr hc)
        exact Or.inl ⟨by simpa [Centripetal.lift, hc, hl, j, hrad] using hlo,
          by simpa [Centripetal.lift, hc, hl, j, rv_val_congr (hr j)] using hv,
          by simp [Centripetal.lift, hc, ht]⟩
    · have hc : ¬ T.Collapsed x := fun h => hl h.1
      exact Or.inl ⟨mt loc.mpr hl, by simpa [Centripetal.lift, hc, hl, j] using hr j,
        by simp [Centripetal.lift, hc, ht]⟩

/-! ### Focus finiteness and formed pullbacks -/

private theorem focus_range_finite (Pin : PreparationInputs S) (Idim : MuVFInputs S)
    {d r : ℕ} {T : Centripetal O d r} (hdef : CentripetalDefinable S T) (a : Fin (d + 1) → K) :
    (range fun t : Fin r → RV0 O => T.focus (a, t)).Finite := by
  obtain ⟨eps, he, hs⟩ := exists_small_of_vfRegularity Idim.reg
  obtain ⟨m, hm⟩ := Pin.minusOne
  obtain ⟨F, hF⟩ := Pin.fieldTerms
  let H : HeadPreparationHypotheses O hO.out P S := ⟨m, hm, F, hF, Pin.sat, Pin.immediate⟩
  let ρ : ∀ s, VRVars (Fin (d + 1) ⊕ Unit) (Fin r) s →
      SumVariables (MixedVariables (d + 1) (Fin r)) (MixedVariables 1 Empty) s
    | .vf => Sum.map id (fun _ => 0)
    | .rv => Sum.inl
  have h : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables (d + 1) (Fin r)))
      (b : fieldAssignment 1 (CanonicalSort O)) => b .vf 0 = T.focus (a .vf, a .rv)) :=
    SortedDefinableOver.pullback_relabel hdef.focus ρ
  exact finite_tagged_center_range O hO.out P S H he hs
    (fun v t => T.focus (v, t)) (h.congr fun _ _ => eq_comm) a

private theorem polydisc_mem_lift {k : ℕ} (U : MuRVObject M₀ S k) (y : Pt[k, U.arity]) :
    y ∈ fromSorted (MuRVObject.lift U).carrier ↔
      ∃ w : U.carrier, rv O ∘ y.1 = U.label w ∧ y.2 = w.val := by
  change mixedPoint y.1 y.2 ∈ (MuRVObject.lift U).carrier ↔ _
  rw [MuRVObject.mem_lift_iff]
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨⟨_, h⟩, hl.symm, rfl⟩
  · rintro ⟨w, hl, hw⟩
    cases y
    dsimp at hw
    subst hw
    exact ⟨w.property, hl.symm⟩

/-- A definable, injective code of the polydiscs gives their formed pullback and the induced form. -/
private theorem formedPullback_of_code {k r : ℕ} {B : Set Pt[k, r]}
    (V : MuRVObject M₀ S k) (f : V.carrier → Fin (k + r) → RV0 O)
    (hf : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f))
    (hinj : Function.Injective f)
    (hfinite : ∀ a : Fin k → RV0 O, {x : V.carrier | f x ∘ Fin.castAdd r = a}.Finite)
    (hnz : ∀ x i, f x (Fin.castAdd r i) ≠ 0)
    (hB : ∀ y : Pt[k, r], y ∈ B ↔ ∃ x : V.carrier, f x = polydiscTuple y) :
    ∃ (σ : Pt[k, r] → RV0 O) (h : IsFormedPullback S B σ)
      (e : V.carrier ≃ h.object.carrier),
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
      (∀ x, (e x).val = f x) ∧
      (∀ x, h.object.form (e x) = V.form x) ∧
      ∀ x y, f x = polydiscTuple y → σ y = V.form x := by
  classical
  let σ (y : Pt[k, r]) := if h : y ∈ B then V.form (Classical.choose ((hB y).mp h)) else 0
  have hσ (x : V.carrier) (y : Pt[k, r]) (he : f x = polydiscTuple y) : σ y = V.form x := by
    have hy := (hB y).mpr ⟨x, he⟩
    dsimp only [σ]
    rw [dite_eq_left hy, hinj ((Classical.choose_spec ((hB y).mp hy)).trans he.symm)]
  have hgraph : isRVSet M₀ S {w : Fin V.arity ⊕ Fin (k + r) → RV0 O |
      ∃ x : V.carrier, x.val = w ∘ Sum.inl ∧ f x = w ∘ Sum.inr} := hf
  have hω : isRVSet M₀ S {w : Fin V.arity ⊕ Fin 1 → RV0 O |
      ∃ x : V.carrier, x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => V.form x) = w ∘ Sum.inr} :=
    V.form_graph
  let c (i : Fin (k + r)) : (Fin r ⊕ Fin 1) ⊕ (Fin V.arity ⊕ Fin k) :=
    Fin.addCases (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inl) i
  have hdef : MixedPred (J := L) S (I := Fin k)
      (R := (Fin r ⊕ Fin 1) ⊕ (Fin V.arity ⊕ Fin k)) (fun v t =>
        (∃ x : V.carrier, x.val = t ∘ Sum.inr ∘ Sum.inl ∧ f x = t ∘ c) ∧
        (∃ x : V.carrier, x.val = t ∘ Sum.inr ∘ Sum.inl ∧
          (fun _ : Fin 1 => V.form x) = t ∘ Sum.inl ∘ Sum.inr) ∧
        ∀ i, t (.inr (.inr i)) = rv O (v i)) :=
    ((mixedPred_of_isRVSet hgraph (Sum.elim (Sum.inr ∘ Sum.inl) c)).congr fun _ _ => Iff.rfl).and
      (((mixedPred_of_isRVSet hω (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr))).congr
        fun _ _ => Iff.rfl).and (MixedPred.iInter fun i => mixedPred_rv_eq i
          (Sum.inr (Sum.inr i) : (Fin r ⊕ Fin 1) ⊕ (Fin V.arity ⊕ Fin k))))
  have hform : MixedPred (J := L) S (I := Fin k) (R := Fin r ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ B ∧ t (.inr 0) = σ (v, t ∘ Sum.inl)) := by
    refine ((hdef.comap Sum.inl id).exists_mixed (Y := Empty)
      (Z := Fin V.arity ⊕ Fin k)).congr fun v t => ?_
    constructor
    · rintro ⟨_, s, ⟨x, hx, hf⟩, ⟨x', hx', hform⟩, hv⟩
      have he : f x = polydiscTuple (v, t ∘ Sum.inl) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [polydiscTuple_castAdd]
          exact (by simpa [c, Function.comp_def] using congrFun hf (Fin.castAdd r j) :
            f x (Fin.castAdd r j) = s (.inr j)).trans (hv j)
        · simpa [c, polydiscTuple_natAdd] using congrFun hf (Fin.natAdd k j)
      have hxx' : x = x' := Subtype.ext (hx.trans hx'.symm)
      exact ⟨(hB _).mpr ⟨x, he⟩, (congrFun hform 0).symm.trans (hxx' ▸ (hσ x _ he).symm)⟩
    · rintro ⟨hy, hωy⟩
      obtain ⟨x, hx⟩ := (hB _).mp hy
      refine ⟨Empty.elim, Sum.elim x.val (rv O ∘ v), ⟨x, rfl, ?_⟩,
        ⟨x, rfl, funext fun j => ?_⟩, fun _ => rfl⟩
      · rw [hx]
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [c, polydiscTuple]
      · simpa [Fin.fin_one_eq_zero j] using ((hσ x _ hx).symm.trans hωy.symm)
  have hd := (hform.comap (Sum.inl : Fin k → Fin k ⊕ Empty)
    (Sum.elim (Sum.inl : Fin r → Fin r ⊕ Unit) (fun _ => Sum.inr ()))).exists_mixed
      (Y := Empty) (Z := Unit)
  let h : IsFormedPullback S B σ := {
    definable := hd.congr fun v t => by
      exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨Empty.elim, fun _ => σ (v, t), hy, rfl⟩⟩
    pullback y hy z hv ht := (hB z).mpr (by
      obtain ⟨x, hx⟩ := (hB y).mp hy
      exact ⟨x, hx.trans ((polydiscTuple_eq_iff y z).mpr ⟨hv, ht⟩).symm⟩)
    nonzero y hy j := by
      obtain ⟨x, hx⟩ := (hB y).mp hy
      intro he
      exact hnz x j (by rw [hx, polydiscTuple_castAdd, he, map_zero])
    finite a := by
      refine ((hfinite (rv O ∘ a)).image (fun x => f x ∘ Fin.natAdd k)).subset ?_
      intro t ht
      obtain ⟨x, hx⟩ := (hB (a, t)).mp ht
      exact ⟨x, funext fun i => (congrFun hx (Fin.castAdd r i)).trans (polydiscTuple_castAdd (a, t) i),
        funext fun i => (congrFun hx (Fin.natAdd k i)).trans (polydiscTuple_natAdd (a, t) i)⟩
    form_graph := hform
    form_ne_zero y hy := by
      obtain ⟨x, hx⟩ := (hB y).mp hy
      rw [hσ x y hx]
      exact V.form_ne_zero x
    form_const y hy z hz hv ht := by
      obtain ⟨x, hx⟩ := (hB y).mp hy
      rw [hσ x y hx, hσ x z (hx.trans ((polydiscTuple_eq_iff y z).mpr ⟨hv, ht⟩).symm)] }
  let g (x : V.carrier) : h.object.carrier := ⟨f x, by
    choose a ha using fun i => rv_surjective O (f x (Fin.castAdd r i))
    let y : Pt[k, r] := (a, f x ∘ Fin.natAdd k)
    have he : polydiscTuple y = f x := funext (Fin.addCases (by simpa [polydiscTuple_castAdd, y] using ha)
      (fun i => polydiscTuple_natAdd y i))
    exact ⟨y, (hB y).mpr ⟨x, he.symm⟩, he⟩⟩
  let e := Equiv.ofBijective g ⟨fun _ _ hx => hinj (congrArg Subtype.val hx), by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨x, hx⟩ := (hB y).mp hy
    exact ⟨x, Subtype.ext hx⟩⟩
  exact ⟨σ, h, e, hf, fun _ => rfl,
    fun x => hσ x _ (Classical.choose_spec (g x).property).2.symm, hσ⟩

private theorem lift_finiteDelete (Pin : PreparationInputs S) (Idim : MuVFInputs S)
    {d r : ℕ} {A : Set Pt[d + 1, r]} {ω : Pt[d + 1, r] → RV0 O}
    (h : IsFormedPullback S (nonzeroPart A) ω) {kind : SpecialKind}
    {T : Centripetal O d r} (hT : T.Valid kind A) (hdef : CentripetalDefinable S T)
    {C : Set (Fin h.object.arity → RV0 O)} (hC : isRVSet M₀ S C) (hCU : C ⊆ h.object.carrier)
    (hloc : ∀ p ∈ nonzeroPart A, polydiscTuple p ∈ C → T.InLocus p) :
    FiniteDelete (h.object.restrict C hC hCU) T.coord := by
  classical
  let V := h.object.restrict C hC hCU
  let focus (a : Fin d → K) (w : V.carrier) :=
    T.focus (T.coord.insertNth 0 a, w.val ∘ Fin.natAdd (d + 1))
  apply finite_deletion_of_finite_focus_image O hO.out P S V.toRVObject T.coord focus
  · intro a w ha
    obtain ⟨p, hp, hw⟩ := hCU w.property
    have htag : w.val ∘ Fin.natAdd (d + 1) = p.2 := by
      funext i
      exact (congrFun hw (Fin.natAdd (d + 1) i)).symm.trans (polydiscTuple_natAdd p i)
    have hlab (i) : V.label w i = rv O (p.1 i) := by
      change w.val (Fin.castAdd r i) = _
      rw [← hw, polydiscTuple_castAdd]
    let q : Pt[d + 1, r] := (T.coord.insertNth (p.1 T.coord) a, p.2)
    have hqrv : rv O ∘ q.1 = rv O ∘ p.1 := by
      funext i
      rcases eq_or_ne i T.coord with rfl | hi
      · simp [q]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [q, ← hlab] using (congrFun ha j).symm
    have hq : q ∈ nonzeroPart A := h.pullback p hp q hqrv rfl
    have hl := hloc q hq (by rw [(polydiscTuple_eq_iff p q).mpr ⟨hqrv, rfl⟩, hw]; exact w.property)
    have hr := hT.focus_rv q hq.1 hl
    have hf : T.focus q = focus a w := by
      rw [← hT.focus_update q 0]
      congr 1
      refine Prod.ext (funext fun i => ?_) htag.symm
      rcases eq_or_ne i T.coord with rfl | hi
      · simp [q]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [q]
    rw [← hf, hr, hlab]
    exact congrFun hqrv _
  · intro a
    apply (focus_range_finite Pin Idim hdef (T.coord.insertNth 0 a)).subset
    rintro _ ⟨w, rfl⟩
    exact mem_range_self (w.val ∘ Fin.natAdd (d + 1))

/-! ### Definability of the RV coding -/

private theorem graph_from_coordinate_tests {m n : ℕ} {D : Set (Fin m → RV0 O)}
    (hD : isRVSet M₀ S D) (f : D → Fin n → RV0 O)
    (h : ∀ j : Fin n, ∃ R : Set (Fin m ⊕ Fin n → RV0 O), isRVSet M₀ S R ∧
      ∀ (x : D) (t : Fin n → RV0 O), Sum.elim x.val t ∈ R ↔ t j = f x j) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f) := by
  choose R hR htest using h
  have hdef := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) (Sum.inl : Fin m → Fin m ⊕ Fin n) hD)
    (isRVSet_iInter hR)
  unfold isRVSet at hdef
  convert hdef using 1
  ext a
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  change (∃ x : D, x.val = a .rv ∘ Sum.inl ∧ f x = a .rv ∘ Sum.inr) ↔
    a .rv ∘ Sum.inl ∈ D ∧ ∀ j, a .rv ∈ R j
  have hsum : Sum.elim (a .rv ∘ Sum.inl) (a .rv ∘ Sum.inr) = a .rv :=
    funext fun i => by cases i <;> rfl
  constructor
  · rintro ⟨x, hx, hf⟩
    refine ⟨hx ▸ x.property, fun j => ?_⟩
    rw [← hsum, ← hx]
    exact (htest j x _).mpr (congrFun hf j).symm
  · rintro ⟨hx, hh⟩
    exact ⟨⟨_, hx⟩, rfl, funext fun j => ((htest j ⟨_, hx⟩ _).mp (hsum.symm ▸ hh j)).symm⟩

private theorem coordinate_graph_test {m n l : ℕ} {D : Set (Fin m → RV0 O)}
    (f : D → Fin l → RV0 O) (hf : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f))
    (i : Fin l) (j : Fin n) :
    ∃ R : Set (Fin m ⊕ Fin n → RV0 O), isRVSet M₀ S R ∧
      ∀ (x : D) (t : Fin n → RV0 O), Sum.elim x.val t ∈ R ↔ t j = f x i := by
  let p : Fin m ⊕ Fin 1 → Fin m ⊕ Fin n := Sum.map id (fun _ => j)
  have hg := rvGraph_comp_coords f hf (fun _ : Fin 1 => i)
  let D' : Set (Fin m ⊕ Fin 1 → RV0 O) :=
    {s | ∃ x : D, x.val = s ∘ Sum.inl ∧ (fun _ : Fin 1 => f x i) = s ∘ Sum.inr}
  exact ⟨{s | s ∘ p ∈ D'}, isRVSet_precomp p hg, fun x t => by
    constructor
    · rintro ⟨y, hy, ht⟩
      have he : y = x := Subtype.ext hy
      subst y
      exact (congrFun ht 0).symm
    · intro ht
      exact ⟨x, rfl, funext fun _ => ht.symm⟩⟩

private theorem rv_two_mem_base (I : RVAlgebraInputs S) : rv O (2 : K) ∈ S.carrier .rv := by
  let B := subfieldOfFieldSubstructure I.terms I.interpret (vfReductOfSortedSubstructure O hO.out P S)
  have hb : (2 : K) ∈ S.carrier .vf := (mem_subfieldOfFieldSubstructure I.terms I.interpret _ _).mp
    (show (2 : K) ∈ B by norm_num)
  simpa only [canonicalStructure_rvMap] using S.rvMap_mem hb

private def constantAperture {k : ℕ} (V : MuRVObject M₀ S k) (t : RV0 O)
    (ht : t ∈ S.carrier .rv) (hv : unsignedValue O t ≤ 1) : Aperture V where
  point _ := t
  graph := graph_from_coordinate_tests V.definable _ fun j =>
    ⟨{w : Fin V.arity ⊕ Fin 1 → RV0 O | w (.inr j) = t},
      isRVSet_eq_param (Sum.inr j : Fin V.arity ⊕ Fin 1) t ht, fun _ _ => Iff.rfl⟩
  nonneg _ := hv

private theorem graph_append {k r m : ℕ} {D : Set (Fin m → RV0 O)}
    (hD : isRVSet M₀ S D) (f : D → Fin k → RV0 O) (g : D → Fin r → RV0 O)
    (hf : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f))
    (hg : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) g)) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => Fin.append (f x) (g x)) := by
  apply graph_from_coordinate_tests hD
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simpa only [Fin.append_left] using coordinate_graph_test f hf i (Fin.castAdd r i)
  · simpa only [Fin.append_right] using coordinate_graph_test g hg i (Fin.natAdd k i)

open Classical in
private def snocTag {r m : ℕ} (proj : Fin r → Fin m) (B : Set (Fin m → RV0 O))
    (t₀ t₁ : RV0 O) (x : Fin m → RV0 O) : Fin (r + 1) → RV0 O :=
  Fin.snoc (x ∘ proj) (if x ∈ B then t₁ else t₀)

private theorem graph_snoc_tags {r m : ℕ} {D : Set (Fin m → RV0 O)} (hD : isRVSet M₀ S D)
    (proj : Fin r → Fin m) (B : Set (Fin m → RV0 O)) (hB : isRVSet M₀ S B)
    (t₀ t₁ : RV0 O) (ht₀ : t₀ ∈ S.carrier .rv) (ht₁ : t₁ ∈ S.carrier .rv) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x : D =>
      snocTag proj B t₀ t₁ x.val) := by
  classical
  apply graph_from_coordinate_tests hD
  refine Fin.lastCases ?_ (fun i => ?_)
  · let Q := {w : Fin m ⊕ Fin (r + 1) → RV0 O | w ∘ Sum.inl ∈ B}
    have hQ : isRVSet M₀ S Q := isRVSet_precomp Sum.inl hB
    exact ⟨(Q ∩ {w | w (.inr (Fin.last r)) = t₁}) ∪
      (Qᶜ ∩ {w | w (.inr (Fin.last r)) = t₀}),
      (isRVSet_inter hQ (isRVSet_eq_param _ _ ht₁)).union
        (isRVSet_inter (isRVSet_compl hQ) (isRVSet_eq_param _ _ ht₀)), fun x t => by
        by_cases hx : x.val ∈ B <;> simp [snocTag, Q, hx]⟩
  · exact ⟨{w | w (.inr (Fin.castSucc i)) = w (.inl (proj i))}, isRVSet_eq _ _,
      fun x t => by simp [snocTag]⟩

open Classical in
private def scaleLabel {k : ℕ} (V : MuRVObject M₀ S k) (j : Fin k) (c : RV0 O)
    (B : Set (Fin V.arity → RV0 O)) (x : V.carrier) : Fin k → RV0 O :=
  Function.update (fun i => (V.label x i : RV0 O)) j ((if x.val ∈ B then c else 1) * V.label x j)

private theorem graph_scale_coord {k : ℕ} (V : MuRVObject M₀ S k)
    (j : Fin k) (c : RV0 O) (hc : c ∈ S.carrier .rv)
    (B : Set (Fin V.arity → RV0 O)) (hB : isRVSet M₀ S B) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) (scaleLabel V j c B)) := by
  classical
  apply graph_from_coordinate_tests V.definable
  intro i
  obtain ⟨R, hR, htest⟩ := coordinate_graph_test V.label V.graph i i
  by_cases hi : i = j
  · subst i
    let Q := {w : Fin V.arity ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ B}
    have hQ : isRVSet M₀ S Q := isRVSet_precomp Sum.inl hB
    let p : Fin V.arity ⊕ Fin k → (Fin V.arity ⊕ Fin k) ⊕ Fin 2 :=
      Sum.elim (Sum.inl ∘ Sum.inl) (fun a => if a = j then Sum.inr 0 else Sum.inl (Sum.inr a))
    let M : Set ((Fin V.arity ⊕ Fin k) ⊕ Fin 2 → RV0 O) := {w |
      w ∘ p ∈ R ∧ w (.inr 1) = c ∧ w (.inl (.inr j)) = w (.inr 1) * w (.inr 0)}
    have hM : isRVSet M₀ S M := isRVSet_inter (isRVSet_precomp p hR)
      (isRVSet_inter (isRVSet_eq_param _ _ hc) (isRVSet_mul _ _ _))
    let R' := {w : Fin V.arity ⊕ Fin k → RV0 O | ∃ a : Fin 2 → RV0 O, Sum.elim w a ∈ M}
    have hR' : isRVSet M₀ S R' := isRVSet_project hM
    refine ⟨(Q ∩ R') ∪ (Qᶜ ∩ R), (isRVSet_inter hQ hR').union
      (isRVSet_inter (isRVSet_compl hQ) hR), fun x t => ?_⟩
    have hp (a : Fin 2 → RV0 O) : Sum.elim (Sum.elim x.val t) a ∘ p =
        Sum.elim x.val (Function.update t j (a 0)) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => by_cases h : i = j <;> simp [p, h, Function.update]
    have h' : Sum.elim x.val t ∈ R' ↔ t j = c * V.label x j := by
      change (∃ a : Fin 2 → RV0 O, _ ∈ M) ↔ _
      simp only [M, mem_ofPred_eq, hp, htest, Function.update_self, Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun ⟨a, ha, hc, he⟩ => by rwa [hc, ha] at he,
        fun he => ⟨![V.label x j, c], rfl, rfl, he⟩⟩
    by_cases hx : x.val ∈ B <;> simp [Q, hx, h', htest, scaleLabel, one_mul (M := RV0 O)]
  · exact ⟨R, hR, fun x t => by simpa only [scaleLabel, Function.update_of_ne hi] using htest x t⟩

/-! ### Comparison with the elementary blowup -/

private def tagPoint {k n : ℕ} (F : Fin n → MuRVObject M₀ S k) (i : Fin n)
    (x : (F i).carrier) : (tagSum F).carrier :=
  ⟨(tagSum.pad F i x).val, mem_iUnion.mpr ⟨i, (tagSum.pad F i x).property⟩⟩

private theorem tagPoint_eval {k n : ℕ} {F : Fin n → MuRVObject M₀ S k} {X : Type*}
    (f : ∀ i, (F i).carrier → X) (i : Fin n) (x : (F i).carrier) :
    tagSum.eval f (tagPoint F i x) = f i x := by
  exact (tagSum.eval_eq f (tagPoint F i x) i (tagSum.pad F i x).property).trans
    (congrArg (f i) (tagSum.base_pad F i x))

private theorem exists_tagPoint {k n : ℕ} (F : Fin n → MuRVObject M₀ S k)
    (w : (tagSum F).carrier) : ∃ (i : Fin n) (x : (F i).carrier), w = tagPoint F i x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp w.property
  exact ⟨i, tagSum.pieceBase F i ⟨w.val, hi⟩, Subtype.ext
    (congrArg Subtype.val (tagSum.pad_base F i ⟨w.val, hi⟩)).symm⟩

private theorem finiteDelete_empty_interior {d : ℕ} {V : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} (h : FiniteDelete V j) : interior (range V.label) = ∅ := by
  let _ := rvLinearOrder O hO.out
  let _ : OrderTopology (RV0 O) := ⟨rfl⟩
  let _ := rv_denselyOrdered (O := O) hO.out
  let _ := (rv_noEndpoints (O := O) hO.out).1
  let _ := (rv_noEndpoints (O := O) hO.out).2
  let e : (Fin (d + 1) → RV0 O) ≃ₜ (Fin d → RV0 O) × RV0 O := {
    toFun x := (j.removeNth x, x j)
    invFun x := j.insertNth x.2 x.1
    left_inv := Fin.insertNth_self_removeNth j
    right_inv x := by simp
    continuous_toFun := (continuous_pi fun i => continuous_apply (j.succAbove i)).prodMk (continuous_apply j)
    continuous_invFun := Continuous.finInsertNth (A := fun _ => RV0 O) j continuous_snd continuous_fst }
  let B : Set ((Fin d → RV0 O) × RV0 O) := e '' range V.label
  have hfin (a : Fin d → RV0 O) : {b | (a, b) ∈ B}.Finite := by
    refine ((h a).image (fun z => z j)).subset ?_
    rintro b ⟨z, hz, he⟩
    exact ⟨z, ⟨hz, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩
  have hB := empty_interior_of_finite_last_fibers (A := B) hfin
  have he : e ⁻¹' B = range V.label := e.injective.preimage_image _
  rw [← he, ← e.preimage_interior, hB, preimage_empty]

private theorem isomorphic_of_code_small (I : RVAlgebraInputs S) {k : ℕ}
    {U V : MuRVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hform : ∀ x, V.form (e x) = U.form x)
    (hval : ∀ x j, unsignedValue O (V.label (e x) j) = unsignedValue O (U.label x j))
    {B : Set (Fin U.arity → RV0 O)} (hB : isRVSet M₀ S B) (hBU : B ⊆ U.carrier)
    (hsmall : RVDimLT O B k) (hlabel : ∀ x : U.carrier, x.val ∉ B → V.label (e x) = U.label x) :
    U.Isomorphic V := by
  classical
  let A := U.carrier \ B
  have hA : isRVSet M₀ S A := isRVSet_inter U.definable (isRVSet_compl hB)
  have hAU : A ⊆ U.carrier := sdiff_subset
  let image (D : Set (Fin U.arity → RV0 O)) (hDU : D ⊆ U.carrier) :=
    range fun x : D => (e ⟨x.val, hDU x.property⟩).val
  have hImage (D : Set (Fin U.arity → RV0 O)) (hDU : D ⊆ U.carrier)
      (hD : isRVSet M₀ S D) : isRVSet M₀ S (image D hDU) :=
    definable_range_of_rvGraph _ (rvGraph_restrict hDU _ he hD)
  have hsub (D : Set (Fin U.arity → RV0 O)) (hDU : D ⊆ U.carrier) :
      image D hDU ⊆ V.carrier := by rintro _ ⟨x, rfl⟩; exact (e ⟨x.val, hDU x.property⟩).property
  let eD (D : Set (Fin U.arity → RV0 O)) (hDU : D ⊆ U.carrier) : D ≃ image D hDU :=
    Equiv.ofInjective _ (fun x y h => Subtype.ext
      (congrArg (fun x : U.carrier => x.val) (e.injective (Subtype.ext h))))
  have hgood : (U.restrict A hA hAU).Isomorphic (V.restrict (image A hAU) (hImage A hAU hA) (hsub A hAU)) :=
    isomorphic_of_diamond_recoding I.laws I.sat (eD A hAU) (rvGraph_restrict hAU _ he hA)
      (fun x => hlabel ⟨x.val, hAU x.property⟩ x.property.2) (fun x => hform ⟨x.val, hAU x.property⟩)
  have hbad : (U.restrict B hB hBU).Isomorphic (V.restrict (image B hBU) (hImage B hBU hB) (hsub B hBU)) := by
    refine ⟨⟨eD B hBU, rvGraph_restrict hBU _ he hB,
      ⟨B, hB, hsmall, fun x hx => (hx x.property).elim⟩, fun x => ?_⟩⟩
    let z : U.carrier := ⟨x.val, hBU x.property⟩
    change unsignedValue O (U.form z) = unsignedValue O (V.form (e z)) *
      absGammaJacobian O (U.label z) (V.label (e z))
    have hprod : unsignedValue O (∏ i, V.label (e z) i) = unsignedValue O (∏ i, U.label z i) := by
      rw [map_prod, map_prod]
      exact Finset.prod_congr rfl fun i _ => hval z i
    have hp : (∏ i, (U.label z i : RV0 O)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => U.nonzero z i
    rw [hform, IntegrationTCVF.Section4.absGammaJacobian_eq,
      map_div₀ (G₀ := RV0 O) (G₀' := O.ValueGroup) (unsignedValue O), hprod,
      div_self (unsignedValue_ne_zero O hp), mul_one]
  have hcover : A ∪ B = U.carrier := sdiff_union_of_subset hBU
  have hd : Disjoint A B := disjoint_sdiff_left
  have hd' : Disjoint (image A hAU) (image B hBU) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hx : y.val = x.val := congrArg Subtype.val (e.injective (Subtype.ext hy))
    exact x.property.2 (hx ▸ y.property)
  have hc' : image A hAU ∪ image B hBU = V.carrier := by
    refine Subset.antisymm (union_subset (hsub A hAU) (hsub B hBU)) ?_
    intro w hw
    let z := e.symm ⟨w, hw⟩
    have hz : z.val ∈ A ∪ B := by rw [hcover]; exact z.property
    rcases hz with h | h
    · exact Or.inl ⟨⟨z.val, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩
    · exact Or.inr ⟨⟨z.val, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩
  obtain ⟨F⟩ := hgood
  obtain ⟨G⟩ := hbad
  obtain ⟨H, _, _⟩ := exists_glue_rvHom I.toRVRegularityInputs hA hB hAU hBU hd hcover
    (hImage A hAU hA) (hImage B hBU hB) (hsub A hAU) (hsub B hBU) hd' hc' F G
  exact ⟨H⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem polydisc_code_iff {k r : ℕ} {a : Fin k → RV0 O} {t : Fin r → RV0 O}
    {z : Pt[k, r]} : Fin.append a t = polydiscTuple z ↔ a = rv O ∘ z.1 ∧ t = z.2 := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa [polydiscTuple_castAdd] using congrFun h (Fin.castAdd r i),
      funext fun i => by simpa [polydiscTuple_natAdd] using congrFun h (Fin.natAdd k i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem multiplier_cases {t s e : RV0 O} :
    (s, e) ∈ multiplierSet O t ↔
      (s ≠ 0 ∧ unsignedValue O t ≤ unsignedValue O s ∧ unsignedValue O s < 1 ∧ e = 1) ∨
        (t ≠ 0 ∧ s = markedPoint O t ∧ e = 0) := by
  classical
  by_cases ht : t = 0 <;> simp [multiplierSet, ht]

private def multiplierPoint {k : ℕ} (V : MuRVObject M₀ S k) (t : Aperture V)
    (x : V.carrier) (s e : RV0 O) (hs : (s, e) ∈ multiplierSet O (t.point x)) : blowupCarrier V t :=
  ⟨Fin.append x.val ![s, e], x, funext fun j => (Fin.append_left _ _ j).symm, by
    simpa only [Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one] using hs⟩

private theorem multiplierPoint_base {k : ℕ} (V : MuRVObject M₀ S k) (t : Aperture V)
    (x : V.carrier) (s e : RV0 O) (hs : (s, e) ∈ multiplierSet O (t.point x)) :
    blowupBase V t (multiplierPoint V t x s e hs) = x := by
  apply Subtype.ext
  rw [blowupBase_val]
  exact funext fun j => Fin.append_left _ _ j

private theorem multiplierPoint_ext {k : ℕ} {V : MuRVObject M₀ S k} {t : Aperture V}
    {x y : blowupCarrier V t} (hb : blowupBase V t x = blowupBase V t y)
    (hm : x.val (Fin.natAdd V.arity 0) = y.val (Fin.natAdd V.arity 0))
    (he : x.val (Fin.natAdd V.arity 1) = y.val (Fin.natAdd V.arity 1)) : x = y := by
  apply Subtype.ext
  refine funext (Fin.addCases (fun i => ?_) (Fin.cases hm fun i => ?_))
  · have h := congrArg Subtype.val hb
    rw [blowupBase_val, blowupBase_val] at h
    exact congrFun h i
  · rw [Fin.fin_one_eq_zero i]
    exact he

private theorem code_finite_of_scaling {k r : ℕ} (V : MuRVObject M₀ S k)
    (f : V.carrier → Fin (k + r) → RV0 O)
    (scale : Fin k → RV0 O) (hscale : ∀ i, scale i ≠ 0)
    (hcode : ∀ x, f x ∘ Fin.castAdd r = V.label x ∨
      f x ∘ Fin.castAdd r = fun i => scale i * V.label x i) :
    ∀ a : Fin k → RV0 O, {x : V.carrier | f x ∘ Fin.castAdd r = a}.Finite := by
  intro a
  refine ((V.finiteFibers a).union (V.finiteFibers fun i => a i / scale i)).subset ?_
  intro x hx
  rcases hcode x with h | h
  · exact Or.inl (h.symm.trans hx)
  · refine Or.inr (funext fun i => ?_)
    have hi := congrFun (h.symm.trans hx) i
    change (V.label x i : RV0 O) = a i / scale i
    rw [← hi]
    exact (rv_mul_div_cancel_left O (hscale i) (V.label x i)).symm

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
open Classical in
private theorem step_on_locus {d r : ℕ} (T : Centripetal O d r) (p : Pt[d + 1, r])
    (hp : ∀ i, p.1 i ≠ 0) (hl : T.InLocus p) (hcv : unsignedValue O T.center = T.aperture)
    (z : Pt[d + 1, r + 1]) (hz : ∀ i, z.1 i ≠ 0) :
    stepSlice T p z ↔ ∃ (s e : RV0 O), (s, e) ∈ multiplierSet O T.center ∧
      rv O ∘ z.1 = Function.update (rv O ∘ p.1) T.coord
        ((if e = 0 then T.center else s) * rv O (p.1 T.coord)) ∧
      z.2 = Fin.snoc p.2 (if e = 0 then rv O 2 else rv O 1) := by
  classical
  let j := T.coord
  let b := rv O (p.1 j)
  let a := rv O (z.1 j)
  have hb : b ≠ 0 := (rv_eq_zero_iff O).not.mpr (hp j)
  have ha : a ≠ 0 := (rv_eq_zero_iff O).not.mpr (hz j)
  have hv : 0 < unsignedValue O b := pos_iff_ne_zero.mpr (unsignedValue_ne_zero O hb)
  have hc : T.center ≠ 0 ↔ T.aperture ≠ 0 := by
    rw [← hcv]
    exact ⟨unsignedValue_ne_zero O, fun h hzero => h (by rw [hzero, map_zero])⟩
  have hother (w : RV0 O) : (∀ i ≠ j, rv O (z.1 i) = rv O (p.1 i)) ∧ a = w ↔
      rv O ∘ z.1 = Function.update (rv O ∘ p.1) j w := by
    rw [funext_iff]
    constructor
    · rintro ⟨ho, hw⟩ i
      rcases eq_or_ne i j with rfl | hi
      · simpa using hw
      · simpa [Function.update_of_ne hi] using ho i hi
    · intro hh
      exact ⟨fun i hi => by simpa [Function.update_of_ne hi] using hh i, by simpa using hh j⟩
  have hbounds (s : RV0 O) (h : a = s * b) :
      (T.collapseRadius p ≤ O.valuation (z.1 j) ∧ O.valuation (z.1 j) < O.valuation (p.1 j)) ↔
        unsignedValue O T.center ≤ unsignedValue O s ∧ unsignedValue O s < 1 := by
    change (O.valuation (p.1 j) * T.aperture ≤ O.valuation (z.1 j) ∧ _ ) ↔ _
    rw [← unsignedValue_rv, ← unsignedValue_rv, ← hcv]
    change (unsignedValue O b * unsignedValue O T.center ≤ unsignedValue O a ∧
      unsignedValue O a < unsignedValue O b) ↔ _
    rw [h, map_mul, mul_comm (unsignedValue O b)]
    exact and_congr (mul_le_mul_iff_left₀ hv) (by
      simpa only [one_mul] using (mul_lt_mul_iff_left₀ hv :
        unsignedValue O s * unsignedValue O b < 1 * unsignedValue O b ↔ _))
  simp only [stepSlice, hl, not_true_eq_false, false_and, false_or, true_and]
  constructor
  · rintro ⟨ho, hs | hm⟩
    · let s := a / b
      have hprod : a = s * b := (div_mul_cancel₀ a hb).symm
      have hv := (hbounds s hprod).mp ⟨hs.1, hs.2.1⟩
      refine ⟨s, 1, multiplier_cases.mpr (Or.inl ⟨div_ne_zero (G₀ := RV0 O) ha hb, hv.1, hv.2, rfl⟩), ?_, ?_⟩
      · simpa only [ite_eq_right rv_one_ne_zero] using (hother _).mp ⟨ho, hprod⟩
      · simpa only [ite_eq_right rv_one_ne_zero] using hs.2.2
    · exact ⟨markedPoint O T.center, 0, multiplier_cases.mpr (Or.inr ⟨hc.mpr hm.1, rfl, rfl⟩),
        by simpa using (hother _).mp ⟨ho, hm.2.1⟩, by simpa using hm.2.2⟩
  · rintro ⟨s, e, hm, he, ht⟩
    rcases multiplier_cases.mp hm with hs | hs
    · obtain ⟨_, hlow, hhigh, rfl⟩ := hs
      simp only [ite_eq_right rv_one_ne_zero] at he ht
      obtain ⟨ho, he⟩ := (hother _).mpr he
      obtain ⟨hl, hu⟩ := (hbounds s he).mpr ⟨hlow, hhigh⟩
      exact ⟨ho, Or.inl ⟨hl, hu, ht⟩⟩
    · obtain ⟨hn, _, rfl⟩ := hs
      simp only at he ht
      obtain ⟨ho, he⟩ := (hother _).mpr he
      exact ⟨ho, Or.inr ⟨hc.mp hn, he, ht⟩⟩

private theorem db_of_equal_values {k : ℕ} {U V : MuRVObject M₀ S k}
    (e : U.carrier ≃ V.carrier) (h : U.IsDoublyBounded)
    (hv : ∀ x i, unsignedValue O (V.label (e x) i) = unsignedValue O (U.label x i)) :
    V.IsDoublyBounded := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ, fun y i => ?_⟩
  let x := e.symm y
  have hy : e x = y := e.apply_symm_apply y
  have hunit : (signedLabel O hO.out (V.label y i)).2 = (signedLabel O hO.out (U.label x i)).2 := by
    apply Units.ext
    rw [signedLabel_snd (V.nonzero y i), signedLabel_snd (U.nonzero x i), ← hy]
    exact hv x i
  change |Additive.ofMul (signedLabel O hO.out (V.label y i)).2| ≤ γ
  rw [hunit]
  exact hγ x i

/-- One centripetal step gives a blowup along the polydiscs of its locus. -/
private theorem formed_centripetal (I : RVAlgebraInputs S) (Idim : MuVFInputs S) (Pin : PreparationInputs S)
    {d r : ℕ} {kind : SpecialKind} {A : Set Pt[d + 1, r]} {ω : Pt[d + 1, r] → RV0 O}
    (h : IsFormedPullback S (nonzeroPart A) ω) {T : Centripetal O d r}
    (hT : T.Valid kind A) (hdef : CentripetalDefinable S T) :
    ∃ (σ : Pt[d + 1, r + 1] → RV0 O) (h' : IsFormedPullback S (nonzeroPart (T.lift '' A)) σ)
      (D : BlowupData h.object),
      (∀ p ∈ nonzeroPart A, T.lift p ∈ nonzeroPart (T.lift '' A) → σ (T.lift p) = ω p) ∧
      h'.object.Isomorphic D.result ∧
      (kind = .pseudo → D.IsOrdinary) ∧
      (kind = .proper → h.object.IsDoublyBounded → D.IsAnnular ∧
        D.result.IsDoublyBounded ∧ h'.object.IsDoublyBounded) := by
  classical
  let k := d + 1
  let V := h.object
  let C : Set (Fin V.arity → RV0 O) := V.carrier ∩ {w | Centripetal.splitRV w ∈ T.locus}
  have hC : isRVSet M₀ S C := isRVSet_inter V.definable (isRVSet_of_mixedPred
    (hdef.locus.comap id (Sum.elim (Fin.castAdd r) (Fin.natAdd k))))
  let Csub : C ⊆ V.carrier := inter_subset_left
  let Q := V.restrict C hC Csub
  have hCloc (p : Pt[k, r]) (hp : p ∈ nonzeroPart A) : polydiscTuple p ∈ C ↔ T.InLocus p := by
    change (polydiscTuple p ∈ V.carrier ∧ Centripetal.splitRV (polydiscTuple p) ∈ T.locus) ↔ _
    have he : Centripetal.splitRV (polydiscTuple p) = polydiscRVMap O p :=
      Centripetal.splitRV_joinRV (n := d) (r := r) (polydiscRVMap O p)
    rw [he, and_iff_right (show polydiscTuple p ∈ V.carrier from ⟨p, hp, rfl⟩)]
    rfl
  let j := T.coord
  have hdel : FiniteDelete Q j := lift_finiteDelete Pin Idim h hT hdef hC Csub
    (fun p hp => (hCloc p hp).mp)
  let t := constantAperture Q T.center hdef.center (hT.center_value.trans_le hT.aperture_le)
  let D : BlowupData V := {
    n := 1
    locus := fun _ => C
    definable := fun _ => hC
    subset := fun _ => Csub
    disjoint := fun i i' h => (h (Subsingleton.elim i i')).elim
    source := fun _ => Q
    hom := fun _ => Classical.choice (muRV_isomorphic_refl I.laws I.sat Q)
    coord := fun _ => j
    finiteDelete := fun _ => hdel
    aperture := fun _ => t }
  let F : Fin 2 → MuRVObject M₀ S k := Fin.cons
    (V.restrict (V.carrier \ D.locusUnion) D.isRVSet_compl sdiff_subset)
    (fun _ => elementaryBlowup Q j hdel t)
  let B₀ := F 0
  let B₁ := F 1
  let W := tagSum F
  have hCeq : D.locusUnion = C := by
    ext w
    simp [BlowupData.locusUnion, D]
  let m : Fin (Q.arity + 2) := Fin.natAdd Q.arity 0
  let e : Fin (Q.arity + 2) := Fin.natAdd Q.arity 1
  let base (x : B₁.carrier) : Q.carrier := blowupBase Q t x
  let Mark : Set (Fin B₁.arity → RV0 O) := {w | w e = 0}
  have hMark : isRVSet M₀ S Mark := isRVSet_eq_param e 0 zero_mem_base
  -- At aperture value one, the elementary blowup uses multiplier 1 on its marked piece.
  -- The lifted label there uses the center, so the coding rescales that coordinate.
  let UnitMark : Set (Fin B₁.arity → RV0 O) := if T.aperture = 1 then Mark else ∅
  have hUnitMark : isRVSet M₀ S UnitMark := by
    by_cases hv : T.aperture = 1 <;> simp only [UnitMark, hv, ite_true, ite_false]
    · exact hMark
    · exact isRVSet_empty'
  let f₀ (x : B₀.carrier) : Fin (k + (r + 1)) → RV0 O :=
    Fin.append (B₀.label x) (Fin.snoc (x.val ∘ Fin.natAdd k) (rv O 1))
  let f₁ (x : B₁.carrier) : Fin (k + (r + 1)) → RV0 O :=
    Fin.append (scaleLabel B₁ j T.center UnitMark x)
      (snocTag (Fin.castAdd 2 ∘ Fin.natAdd k) Mark (rv O 1) (rv O 2) x.val)
  let fFamily : ∀ i, (F i).carrier → Fin (k + (r + 1)) → RV0 O :=
    Fin.cases f₀ (Fin.cases f₁ (fun i => i.elim0))
  let f := tagSum.eval fFamily
  let oldFamily : ∀ i, (F i).carrier → Fin V.arity → RV0 O :=
    Fin.cases (fun x : B₀.carrier => x.val) (Fin.cases (fun x : B₁.carrier => (base x).val) (fun i => i.elim0))
  let old := tagSum.eval oldFamily
  have hf₀ : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f₀) := by
    refine graph_append B₀.definable _ _ B₀.graph ?_
    simpa [snocTag] using graph_snoc_tags B₀.definable (Fin.natAdd k) ∅ isRVSet_empty'
      (rv O 1) (rv O 1) (by simpa using (one_mem_base (S := S))) (by simpa using (one_mem_base (S := S)))
  have hf₁ : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f₁) :=
    graph_append B₁.definable _ _ (graph_scale_coord B₁ j T.center hdef.center UnitMark hUnitMark)
      (graph_snoc_tags B₁.definable (Fin.castAdd 2 ∘ Fin.natAdd k) Mark hMark
        (rv O 1) (rv O 2) (by simpa using (one_mem_base (S := S))) (rv_two_mem_base I))
  have hf : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f) :=
    tagSum.definable_eval_graph F fFamily (Fin.cases hf₀ (Fin.cases hf₁ (fun i => i.elim0)))
  have hm (x : B₁.carrier) : (x.val m, x.val e) ∈ multiplierSet O T.center := by
    exact (show (x.val m, x.val e) ∈ multiplierSet O (t.point (base x)) from x.property.choose_spec.2)
  have hmarked (x : B₁.carrier) : x.val e = 0 → T.center ≠ 0 ∧ x.val m = markedPoint O T.center := by
    intro he
    rcases multiplier_cases.mp (hm x) with hs | hs
    · exact (rv_one_ne_zero (hs.2.2.2.symm.trans he)).elim
    · exact ⟨hs.1, hs.2.1⟩
  have hb1 (x : B₁.carrier) : B₁.label x = Function.update (Q.label (base x)) j
      (x.val m * Q.label (base x) j) := rfl
  have hf1_eq (x : B₁.carrier) : f₁ x = Fin.append
      (Function.update (Q.label (base x)) j
        ((if x.val e = 0 then T.center else x.val m) * Q.label (base x) j))
      (Fin.snoc ((base x).val ∘ Fin.natAdd k) (if x.val e = 0 then rv O 2 else rv O 1)) := by
    unfold f₁ scaleLabel
    congr 1
    · rw [hb1]
      funext i
      by_cases hi : i = j
      · subst i
        simp only [Function.update_self]
        by_cases he : x.val e = 0
        · have hm := (hmarked x he).2
          simp only [hm, markedPoint, hT.center_value]
          by_cases hγ : T.aperture = 1 <;>
            simp [UnitMark, Mark, he, hγ, one_mul (M := RV0 O)]
        · simp [UnitMark, Mark, he, one_mul (M := RV0 O), (show x.val ∉ UnitMark by
            by_cases hγ : T.aperture = 1 <;> simp [UnitMark, Mark, hγ, he])]
      · simp only [Function.update_of_ne hi]
    · unfold snocTag
      congr 1
      · exact congrArg (fun a : Fin Q.arity → RV0 O => a ∘ Fin.natAdd k) (blowupBase_val Q t x).symm
      · change @ite (RV0 O) (x.val ∈ Mark) (Classical.propDecidable _) (rv O 2) (rv O 1) = _
        by_cases he : x.val e = 0
        · have hmem : x.val ∈ Mark := he
          simp only [ite_eq_left hmem, ite_eq_left he]
        · have hmem : x.val ∉ Mark := he
          simp only [ite_eq_right hmem, ite_eq_right he]
  have hold (w : W.carrier) : old w ∈ V.carrier := by
    obtain ⟨i, x, rfl⟩ := exists_tagPoint F w
    rw [show old (tagPoint F i x) = oldFamily i x from tagPoint_eval oldFamily i x]
    refine Fin.cases (fun x : B₀.carrier => x.property.1) (Fin.cases
      (fun x : B₁.carrier => (base x).property.1) (fun i => i.elim0)) i x
  have hform (w : W.carrier) : W.form w = V.form ⟨old w, hold w⟩ := by
    obtain ⟨i, x, rfl⟩ := exists_tagPoint F w
    change tagSum.eval (fun i => (F i).form) _ = _
    rw [tagPoint_eval]
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) i x
    · intro x
      exact congrArg V.form (Subtype.ext (tagPoint_eval oldFamily 0 x).symm)
    · intro x
      exact congrArg V.form (Subtype.ext (tagPoint_eval oldFamily 1 x).symm)
  have hcode (w : W.carrier) : f w ∘ Fin.castAdd (r + 1) = W.label w ∨
      (T.aperture = 1 ∧ W.label w ∈ range Q.label ∧
        f w ∘ Fin.castAdd (r + 1) = fun i => (if i = j then T.center else 1) * W.label w i) := by
    obtain ⟨i, x, rfl⟩ := exists_tagPoint F w
    have hfw : f (tagPoint F i x) = fFamily i x := tagPoint_eval fFamily i x
    have hlw : W.label (tagPoint F i x) = (F i).label x := tagPoint_eval (fun i => (F i).label) i x
    rw [hfw, hlw]
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) i x
    · intro x
      exact Or.inl (funext fun i => Fin.append_left _ _ i)
    · intro x
      change f₁ x ∘ _ = B₁.label x ∨ (_ ∧ B₁.label x ∈ range Q.label ∧ _)
      by_cases hx : x.val ∈ UnitMark
      · have hγ : T.aperture = 1 := by by_contra hh; simp [UnitMark, hh] at hx
        have he : x.val e = 0 := by
          have hh : x.val ∈ Mark := by simpa only [UnitMark, ite_eq_left hγ] using hx
          exact hh
        have hmul : x.val m = 1 := by rw [(hmarked x he).2, markedPoint, hT.center_value, ite_eq_left hγ]
        refine Or.inr ⟨hγ, ⟨base x, ?_⟩, funext fun i => ?_⟩
        · rw [hb1, hmul, one_mul (M := RV0 O), Function.update_eq_self]
        · change f₁ x (Fin.castAdd (r + 1) i) = (if i = j then T.center else 1) * B₁.label x i
          by_cases hi : i = j <;> simp [f₁, scaleLabel, hx, Function.update, hi, one_mul (M := RV0 O)]
      · exact Or.inl (funext fun i => by simp [f₁, scaleLabel, hx, one_mul (M := RV0 O), Function.update_eq_self])
  have hnz (w : W.carrier) (i : Fin k) : f w (Fin.castAdd (r + 1) i) ≠ 0 := by
    rcases hcode w with he | ⟨hγ, _, he⟩
    · exact (congrFun he i).trans_ne (W.nonzero w i)
    · have hc : T.center ≠ 0 := by
        intro he
        have hv := hT.center_value
        rw [he, map_zero] at hv
        exact zero_ne_one (hv.trans hγ)
      exact (congrFun he i).trans_ne (mul_ne_zero (by
        by_cases hi : i = j
        · simpa only [hi, ite_true] using hc
        · simpa only [ite_eq_right hi] using (rv_one_ne_zero (O := O))) (W.nonzero w i))
  have hkey (p : Pt[k, r]) (u : V.carrier) (he : u.val = polydiscTuple p) :
      V.label u = rv O ∘ p.1 ∧ u.val ∘ Fin.natAdd k = p.2 :=
    ⟨funext fun i => (congrFun he (Fin.castAdd r i)).trans (polydiscTuple_castAdd p i),
      funext fun i => (congrFun he (Fin.natAdd k i)).trans (polydiscTuple_natAdd p i)⟩
  have hcodes₀ (x : B₀.carrier) (z : Pt[k, r + 1]) :
      f (tagPoint F 0 x) = polydiscTuple z ↔
        B₀.label x = rv O ∘ z.1 ∧ z.2 = Fin.snoc (x.val ∘ Fin.natAdd k) (rv O 1) := by
    rw [show f (tagPoint F 0 x) = f₀ x from tagPoint_eval fFamily 0 x]
    exact (polydisc_code_iff (z := z)).trans (and_congr_right fun _ => eq_comm)
  have hcodes₁ (x : B₁.carrier) (z : Pt[k, r + 1]) :
      f (tagPoint F 1 x) = polydiscTuple z ↔
        rv O ∘ z.1 = Function.update (Q.label (base x)) j
          ((if x.val e = 0 then T.center else x.val m) * Q.label (base x) j) ∧
        z.2 = Fin.snoc ((base x).val ∘ Fin.natAdd k) (if x.val e = 0 then rv O 2 else rv O 1) := by
    rw [show f (tagPoint F 1 x) = f₁ x from tagPoint_eval fFamily 1 x, hf1_eq, polydisc_code_iff]
    exact and_congr eq_comm eq_comm
  have hforw (p : Pt[k, r]) (hp : p ∈ nonzeroPart A) (z : Pt[k, r + 1]) (hz : ∀ i, z.1 i ≠ 0)
      (hs : stepSlice T p z) : ∃ w : W.carrier, f w = polydiscTuple z ∧ old w = polydiscTuple p := by
    by_cases hl : T.InLocus p
    · let u : Q.carrier := ⟨polydiscTuple p, (hCloc p hp).mpr hl⟩
      obtain ⟨s, b, hm, hr, ht⟩ := (step_on_locus T p hp.2 hl hT.center_value z hz).mp hs
      have hmt : (s, b) ∈ multiplierSet O (t.point u) := hm
      let x : B₁.carrier := multiplierPoint Q t u s b hmt
      have hx : base x = u := multiplierPoint_base _ _ _ _ _ hmt
      have h := hkey p ⟨u.val, u.property.1⟩ rfl
      refine ⟨tagPoint F 1 x, (hcodes₁ x z).mpr ?_, (tagPoint_eval oldFamily 1 x).trans (congrArg Subtype.val hx)⟩
      rw [hx]
      have hlu : Q.label u = rv O ∘ p.1 := h.1
      have htu : u.val ∘ Fin.natAdd k = p.2 := h.2
      rw [hlu, htu]
      by_cases hb : b = 0 <;>
        simpa only [x, multiplierPoint, m, e, j, Function.comp_apply, Fin.append_right,
          Matrix.cons_val_zero, Matrix.cons_val_one, hb, ite_true, ite_false] using And.intro hr ht
    · let u : B₀.carrier := ⟨polydiscTuple p, ⟨⟨p, hp, rfl⟩, by rw [hCeq]; exact mt (hCloc p hp).mp hl⟩⟩
      have h := hkey p ⟨u.val, u.property.1⟩ rfl
      obtain ⟨ho, _, hj, ht⟩ : (∀ i ≠ j, rv O (z.1 i) = rv O (p.1 i)) ∧
          (¬ T.InLocus p ∧ rv O (z.1 j) = rv O (p.1 j) ∧ z.2 = Fin.snoc p.2 (rv O 1)) := by
        simpa [stepSlice, hl, j] using hs
      refine ⟨tagPoint F 0 u, (hcodes₀ u z).mpr ⟨h.1.trans ?_, h.2.symm ▸ ht⟩, tagPoint_eval oldFamily 0 u⟩
      funext i
      exact if hi : i = j then hi.symm ▸ hj.symm else (ho i hi).symm
  have hback (w : W.carrier) (p : Pt[k, r]) (hp : p ∈ nonzeroPart A) (z : Pt[k, r + 1])
      (hz : f w = polydiscTuple z) (ho : old w = polydiscTuple p) : stepSlice T p z := by
    have hzn (i : Fin k) : z.1 i ≠ 0 := by
      intro he
      exact hnz w i (by rw [hz, polydiscTuple_castAdd, he, map_zero])
    obtain ⟨i, x, rfl⟩ := exists_tagPoint F w
    rw [show old (tagPoint F i x) = oldFamily i x from tagPoint_eval oldFamily i x] at ho
    revert hz ho
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) i x
    · intro x hz ho
      change x.val = polydiscTuple p at ho
      have hl : ¬ T.InLocus p := fun hl => x.property.2 (by rw [hCeq, ho]; exact (hCloc p hp).mpr hl)
      have hx := (hcodes₀ x z).mp hz
      have hpkey := hkey p ⟨x.val, x.property.1⟩ ho
      have hh := hx.1.symm.trans hpkey.1
      exact ⟨fun i _ => congrFun hh i, Or.inl ⟨hl, congrFun hh j, hx.2.trans (congrArg (Fin.snoc · _) hpkey.2)⟩⟩
    · intro x hz ho
      change (base x).val = polydiscTuple p at ho
      have hl := (hCloc p hp).mp (ho ▸ (base x).property)
      have hpkey := hkey p ⟨(base x).val, (base x).property.1⟩ ho
      have hz := (hcodes₁ x z).mp hz
      have hlab : Q.label (base x) = rv O ∘ p.1 := hpkey.1
      have htags : (base x).val ∘ Fin.natAdd k = p.2 := hpkey.2
      refine (step_on_locus T p hp.2 hl hT.center_value z hzn).mpr ⟨x.val m, x.val e, hm x, ?_⟩
      by_cases he : x.val e = 0 <;> simpa only [hlab, htags, j, Function.comp_apply, he, ite_true, ite_false] using hz
  have hpull (p : Pt[k, r]) (hp : p ∈ nonzeroPart A) (q : Pt[k, r])
      (he : polydiscRVMap O q = polydiscRVMap O p) : q ∈ nonzeroPart A :=
    h.pullback p hp q (congrArg Prod.fst he) (congrArg (fun x => x.2) he)
  have hB (z : Pt[k, r + 1]) : z ∈ nonzeroPart (T.lift '' A) ↔ ∃ w : W.carrier, f w = polydiscTuple z := by
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      have hp' : p ∈ nonzeroPart A := ⟨hp, lift_nonzero_preimage hT hp hz⟩
      obtain ⟨w, hw, _⟩ := hforw p hp' _ hz ((stepSlice_iff hT hpull hp' hz).mpr ⟨p, hp, rfl, rfl⟩)
      exact ⟨w, hw⟩
    · rintro ⟨w, hw⟩
      have hzn (i : Fin k) : z.1 i ≠ 0 := by
        intro he
        exact hnz w i (by rw [hw, polydiscTuple_castAdd, he, map_zero])
      obtain ⟨p, hp, ho⟩ := hold w
      obtain ⟨x, hx, _, he⟩ := (stepSlice_iff hT hpull hp hzn).mp (hback w p hp z hw ho.symm)
      exact ⟨⟨x, hx, he⟩, hzn⟩
  -- Equal codes lift to the same chosen field representative, so their input polydiscs agree.
  have hrecover {w w' : W.carrier} (he : f w = f w') : old w = old w' := by
    obtain ⟨p, hp, hpo⟩ := hold w
    obtain ⟨p', hp', hpo'⟩ := hold w'
    choose a ha using fun i => rv_surjective O (f w (Fin.castAdd (r + 1) i))
    let z : Pt[k, r + 1] := (a, f w ∘ Fin.natAdd k)
    have hkey : f w = polydiscTuple z := funext (Fin.addCases
      (fun i => (ha i).symm.trans (polydiscTuple_castAdd z i).symm)
      (fun i => (polydiscTuple_natAdd z i).symm))
    have hzn (i : Fin k) : z.1 i ≠ 0 := by
      intro hzero
      exact hnz w i (by rw [hkey, polydiscTuple_castAdd, hzero, map_zero])
    obtain ⟨u, hu, hup, huz⟩ := (stepSlice_iff hT hpull hp hzn).mp (hback w p hp z hkey hpo.symm)
    obtain ⟨u', hu', hup', huz'⟩ := (stepSlice_iff hT hpull hp' hzn).mp
      (hback w' p' hp' z (he.symm.trans hkey) hpo'.symm)
    have heq := T.lift_injOn hT hu hu' (huz.trans huz'.symm)
    have hpp : polydiscRVMap O p = polydiscRVMap O p' := hup.symm.trans (heq ▸ hup')
    exact hpo.symm.trans (((polydiscTuple_eq_iff p' p).mpr ⟨congrArg Prod.fst hpp,
      congrArg (fun x => x.2) hpp⟩).trans hpo')
  have hinj : Function.Injective f := by
    intro w w' he
    have ho := hrecover he
    obtain ⟨i, x, rfl⟩ := exists_tagPoint F w
    obtain ⟨i', y, rfl⟩ := exists_tagPoint F w'
    have hbranch (i : Fin 2) (x : (F i).carrier) : old (tagPoint F i x) ∈ C ↔ i = 1 := by
      rw [show old (tagPoint F i x) = oldFamily i x from tagPoint_eval oldFamily i x]
      refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) i x
      · intro x
        simp only [oldFamily, Fin.zero_ne_one, iff_false]
        exact fun hx => x.property.2 (by rwa [hCeq])
      · intro x
        change (base x).val ∈ C ↔ (1 : Fin 2) = 1
        exact ⟨fun _ => rfl, fun _ => (base x).property⟩
    have hi : i = i' := by
      have hh : i = 1 ↔ i' = 1 := (hbranch i x).symm.trans (by rw [ho]; exact hbranch i' y)
      clear he ho hbranch
      have cases₂ (i : Fin 2) : i = 0 ∨ i = 1 :=
        Fin.cases (Or.inl rfl) (fun a => Or.inr (congrArg Fin.succ (Fin.fin_one_eq_zero a))) i
      rcases cases₂ i with rfl | rfl <;> rcases cases₂ i' with rfl | rfl
      · rfl
      · exact (Fin.zero_ne_one (hh.mpr rfl)).elim
      · exact (Fin.zero_ne_one (hh.mp rfl)).elim
      · rfl
    subst i'
    change tagSum.eval fFamily _ = tagSum.eval fFamily _ at he
    change tagSum.eval oldFamily _ = tagSum.eval oldFamily _ at ho
    rw [tagPoint_eval, tagPoint_eval] at he
    rw [tagPoint_eval, tagPoint_eval] at ho
    revert he ho
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) i x y
    · intro x y _ ho
      exact congrArg (tagPoint F 0) (Subtype.ext ho)
    · intro x y he ho
      change f₁ x = f₁ y at he
      have hb : base x = base y := Subtype.ext ho
      rw [hf1_eq, hf1_eq, hb] at he
      have readTag (a : Fin k → RV0 O) (b : RV0 O) :
          Fin.append a (Fin.snoc ((base y).val ∘ Fin.natAdd k) b) (Fin.natAdd k (Fin.last r)) = b :=
        (Fin.append_right a _ _).trans (Fin.snoc_last _ _)
      have htag : (if x.val e = 0 then rv O 2 else rv O 1) = (if y.val e = 0 then rv O 2 else rv O 1) :=
        (readTag _ _).symm.trans ((congrFun he (Fin.natAdd k (Fin.last r))).trans (readTag _ _))
      have hsame : x.val e = 0 ↔ y.val e = 0 := by
        by_cases hx : x.val e = 0 <;> by_cases hy : y.val e = 0
        · simp [hx, hy]
        · exact (rv_two_ne_rv_one O (by simpa [hx, hy] using htag)).elim
        · exact (rv_two_ne_rv_one O (by simpa [hx, hy] using htag.symm)).elim
        · simp [hx, hy]
      have hnone (z : B₁.carrier) (hz : z.val e ≠ 0) : z.val e = 1 := by
        rcases multiplier_cases.mp (hm z) with h | h
        · exact h.2.2.2
        · exact (hz h.2.2).elim
      apply congrArg (tagPoint F 1)
      apply multiplierPoint_ext hb
      · by_cases hx : x.val e = 0
        · exact ((hmarked x hx).2).trans ((hmarked y (hsame.mp hx)).2).symm
        · have hy := mt hsame.mpr hx
          have hh := congrFun he (Fin.castAdd (r + 1) j)
          simp only [Fin.append_left, Function.update_self, ite_eq_right hx, ite_eq_right hy] at hh
          let b : RV0 O := Q.label (base y) j
          have hc (s : RV0 O) : s * b * b⁻¹ = s :=
            mul_inv_cancel_right₀ (G₀ := RV0 O) (Q.nonzero (base y) j) s
          exact (hc (x.val m)).symm.trans ((congrArg (fun a : RV0 O => a * b⁻¹) hh).trans (hc (y.val m)))
      · by_cases hx : x.val e = 0
        · exact hx.trans (hsame.mp hx).symm
        · exact (hnone x hx).trans (hnone y (mt hsame.mpr hx)).symm
  let factor (i : Fin k) := if T.aperture = 1 ∧ i = j then T.center else 1
  have hfnon (i : Fin k) : factor i ≠ 0 := by
    by_cases hh : T.aperture = 1 ∧ i = j
    · intro he
      have hv := hT.center_value
      simp only [factor, ite_eq_left hh] at he
      rw [he, map_zero, hh.1] at hv
      exact zero_ne_one hv
    · simpa [factor, hh] using (rv_one_ne_zero (O := O))
  have hfin := code_finite_of_scaling W f factor hfnon (fun w => (hcode w).imp id fun ⟨hγ, _, he⟩ => by
    simpa [factor, hγ] using he)
  obtain ⟨σ, h', φ, hφ, hφf, hφω, hσ⟩ := formedPullback_of_code W f hf hinj hfin hnz hB
  have hφlabel (w : W.carrier) : h'.object.label (φ w) = f w ∘ Fin.castAdd (r + 1) := by
    funext i
    exact congrFun (hφf w) (Fin.castAdd (r + 1) i)
  have hval (w : W.carrier) (i : Fin k) :
      unsignedValue O (h'.object.label (φ w) i) = unsignedValue O (W.label w i) := by
    rw [hφlabel]
    rcases hcode w with he | ⟨hγ, _, he⟩
    · rw [he]
    · rw [he]
      by_cases hi : i = j <;> simp [hi, map_mul, hT.center_value, hγ]
  let X := range Q.label
  have hX : isRVSet M₀ S X := definable_range_of_rvGraph Q.label Q.graph
  let Bad := {w | ∃ hw : w ∈ W.carrier, W.label ⟨w, hw⟩ ∈ X}
  have hBad : isRVSet M₀ S Bad := isRVSet_label_preimage W.toRVObject hX
  have hsmall : RVDimLT O Bad k := rvDimLT_label_preimage I.laws I.sat W.toRVObject hX
    (finiteDelete_empty_interior hdel)
  have hiso : W.Isomorphic h'.object := isomorphic_of_code_small I φ hφ hφω hval hBad
    (fun _ hw => hw.1) hsmall fun w hw => by
      rw [hφlabel]
      exact (hcode w).resolve_right fun h => hw ⟨w.property, h.2.1⟩
  refine ⟨σ, h', D, ?_, MuRVObject.isomorphic_symm' I hiso, ?_, ?_⟩
  · intro p hp hz
    obtain ⟨w, hw, ho⟩ := hforw p hp _ hz.2 ((stepSlice_iff hT hpull hp hz.2).mpr ⟨p, hp.1, rfl, rfl⟩)
    rw [hσ w _ hw, hform]
    exact descendedForm_eq (fun y hy z hz he =>
      let hh := (polydiscTuple_eq_iff y z).mp he
      h.form_const y hy z hz hh.1 hh.2) ⟨old w, hold w⟩ hp ho.symm
  · intro hk i x
    have hγ : T.aperture = 0 := by subst kind; exact hT.kind_spec.1
    by_contra hne
    exact (unsignedValue_ne_zero O hne) (hT.center_value.trans hγ)
  · intro hk hV
    have hγ : T.aperture ≠ 0 := by subst kind; exact hT.kind_spec.1
    have ht : t.IsAnnular := fun _ he => hγ (hT.center_value.symm.trans (by
      change T.center = 0 at he
      rw [he, map_zero]))
    have hQ := MuRVObject.restrict_isDoublyBounded hV C hC Csub
    have hW : W.IsDoublyBounded := tagSum_isDoublyBounded (fun i => Fin.cases
      (MuRVObject.restrict_isDoublyBounded hV _ D.isRVSet_compl sdiff_subset)
      (Fin.cases (elementaryBlowup_isDoublyBounded hQ j hdel t ht
        ⟨T.aperture, hγ, fun _ => hT.center_value.ge⟩) (fun i => i.elim0)) i)
    exact ⟨fun _ => ⟨ht, hQ⟩, hW, db_of_equal_values φ hW hval⟩

/-! ### Lifts, regularizations, and composition -/

/-- Reading each point as its label followed by its RV coordinates preserves volume and bounds. -/
private theorem formedPullback_of_labelTag (I : RVAlgebraInputs S) {k : ℕ} (U : MuRVObject M₀ S k)
    {B : Set Pt[k, U.arity]} (hB : ∀ y : Pt[k, U.arity], y ∈ B ↔
      ∃ x : U.carrier, Fin.append (U.label x) x.val = polydiscTuple y) :
    ∃ (ω : Pt[k, U.arity] → RV0 O) (h : IsFormedPullback S B ω),
      h.object.Isomorphic U ∧ (U.IsDoublyBounded → h.object.IsDoublyBounded) ∧
      ∀ x : U.carrier, ∀ y : Pt[k, U.arity], Fin.append (U.label x) x.val = polydiscTuple y →
        ω y = U.form x := by
  let f (x : U.carrier) := Fin.append (U.label x) x.val
  have hf := graph_append U.definable U.label Subtype.val U.graph (definable_identity_label M₀ S U.definable)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (funext fun i => by
    simpa only [f, Fin.append_right] using congrFun h (Fin.natAdd k i))
  have hfin (a : Fin k → RV0 O) : {x : U.carrier | f x ∘ Fin.castAdd U.arity = a}.Finite := by
    refine (U.finiteFibers a).subset fun x hx => ?_
    exact (funext fun i => Fin.append_left (U.label x) x.val i).symm.trans hx
  have hn (x : U.carrier) (i : Fin k) : f x (Fin.castAdd U.arity i) ≠ 0 := by
    exact (Fin.append_left (U.label x) x.val i).trans_ne (U.nonzero x i)
  obtain ⟨ω, h, e, he, hf, hform, hω⟩ := formedPullback_of_code U f hf hi hfin hn hB
  have hlabel (x : U.carrier) : h.object.label (e x) = U.label x := funext fun i =>
    (congrFun (hf x) (Fin.castAdd U.arity i)).trans (Fin.append_left _ _ i)
  exact ⟨ω, h, MuRVObject.isomorphic_symm' I (isomorphic_of_diamond_recoding I.laws I.sat e he hlabel hform),
    fun hu => db_of_equal_values e hu (fun w i => congrArg (fun a : Fin k → RV0 O => unsignedValue O (a i))
      (hlabel w)), hω⟩

private theorem formed_lift (I : RVAlgebraInputs S) {k : ℕ} (U : MuRVObject M₀ S k) :
    ∃ (ω : Pt[k, U.arity] → RV0 O)
      (h : IsFormedPullback S (nonzeroPart (fromSorted (MuRVObject.lift U).carrier)) ω),
      h.object.Isomorphic U ∧ (U.IsDoublyBounded → h.object.IsDoublyBounded) ∧
      ∀ y ∈ fromSorted (MuRVObject.lift U).carrier, ∀ hu : y.2 ∈ U.carrier,
        y ∈ nonzeroPart (fromSorted (MuRVObject.lift U).carrier) ∧ ω y = U.form ⟨y.2, hu⟩ := by
  have hB (y : Pt[k, U.arity]) : y ∈ nonzeroPart (fromSorted (MuRVObject.lift U).carrier) ↔
      ∃ x : U.carrier, Fin.append (U.label x) x.val = polydiscTuple y := by
    constructor
    · intro hy
      obtain ⟨x, hx, ht⟩ := (polydisc_mem_lift U y).mp hy.1
      exact ⟨x, polydisc_code_iff.mpr ⟨hx.symm, ht.symm⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨hl, ht⟩ := polydisc_code_iff.mp hx
      refine ⟨(polydisc_mem_lift U y).mpr ⟨x, hl.symm, ht.symm⟩, fun i hzero => ?_⟩
      have hn : (U.label x i : RV0 O) ≠ 0 := U.nonzero x i
      exact hn ((congrFun hl i).trans (by change rv O (y.1 i) = 0; rw [hzero, map_zero]))
  obtain ⟨ω, h, hi, hd, hω⟩ := formedPullback_of_labelTag I U hB
  refine ⟨ω, h, hi, hd, ?_⟩
  intro y hy hu
  obtain ⟨x, hx, ht⟩ := (polydisc_mem_lift U y).mp hy
  have hf := polydisc_code_iff.mpr ⟨hx.symm, ht.symm⟩
  exact ⟨(hB y).mpr ⟨x, hf⟩, (hω x y hf).trans (congrArg U.form (Subtype.ext ht.symm))⟩

private theorem formed_regularize (I : RVAlgebraInputs S) {k r : ℕ} {A : Set Pt[k, r]}
    {ω : Pt[k, r] → RV0 O} (h : IsFormedPullback S (nonzeroPart A) ω) :
    ∃ (σ : Pt[k, k + r] → RV0 O) (h' : IsFormedPullback S (nonzeroPart (regularize O '' A)) σ),
      h'.object.Isomorphic h.object ∧ (h.object.IsDoublyBounded → h'.object.IsDoublyBounded) ∧
      ∀ y ∈ nonzeroPart A, σ (regularize O y) = ω y := by
  let U := h.object
  let f (x : U.carrier) := Fin.append (U.label x) x.val
  have hcode (p : Pt[k, r]) (hp : p ∈ nonzeroPart A) :
      f ⟨polydiscTuple p, p, hp, rfl⟩ = polydiscTuple (regularize O p) := by
    apply polydisc_code_iff.mpr
    exact ⟨funext fun i => polydiscTuple_castAdd p i, rfl⟩
  have hB (y : Pt[k, k + r]) : y ∈ nonzeroPart (regularize O '' A) ↔
      ∃ x : U.carrier, f x = polydiscTuple y := by
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hn⟩
      exact ⟨⟨polydiscTuple p, p, ⟨hp, hn⟩, rfl⟩, hcode p ⟨hp, hn⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨hl, ht⟩ := polydisc_code_iff.mp hx
      obtain ⟨p, hp, hxval⟩ := x.property
      have hv : rv O ∘ y.1 = rv O ∘ p.1 := hl.symm.trans
        (funext fun i => (congrFun hxval (Fin.castAdd r i)).symm.trans (polydiscTuple_castAdd p i))
      let q : Pt[k, r] := (y.1, p.2)
      have hq : q ∈ nonzeroPart A := h.pullback p hp q hv rfl
      exact ⟨⟨q, hq.1, Prod.ext rfl (((polydiscTuple_eq_iff p q).mpr ⟨hv, rfl⟩).trans (hxval.trans ht))⟩, hq.2⟩
  obtain ⟨σ, h', hi, hd, hσ⟩ := formedPullback_of_labelTag I U hB
  refine ⟨σ, h', hi, hd, ?_⟩
  intro p hp
  rw [hσ ⟨polydiscTuple p, p, hp, rfl⟩ _ (hcode p hp)]
  exact descendedForm_eq (fun y hy z hz he =>
    let hh := (polydiscTuple_eq_iff y z).mp he
    h.form_const y hy z hz hh.1 hh.2) ⟨polydiscTuple p, p, hp, rfl⟩ hp rfl

private def BlowupComparison (kind : SpecialKind) {k : ℕ} (n : ℕ) (U V : MuRVObject M₀ S k) : Prop :=
  match kind with
  | .pseudo => ∃ W, IsBlowupOfLength n U W ∧ V.Isomorphic W
  | .proper => ∀ hU : U.IsDoublyBounded, V.IsDoublyBounded ∧
      ∃ W, IsDbBlowupOfLength n ⟨U, hU⟩ W ∧ V.Isomorphic W.1

private theorem BlowupComparison.of_iso {k : ℕ} {kind : SpecialKind} {U V : MuRVObject M₀ S k}
    (h : V.Isomorphic U) (hd : U.IsDoublyBounded → V.IsDoublyBounded) :
    BlowupComparison kind 0 U V := by
  cases kind
  · exact ⟨U, rfl, h⟩
  · exact fun hU => ⟨hd hU, ⟨U, hU⟩, rfl, h⟩

private theorem BlowupComparison.trans (I : RVAlgebraInputs S) {k m n : ℕ} {kind : SpecialKind}
    {U V Z : MuRVObject M₀ S k} (h : BlowupComparison kind m U V) (h' : BlowupComparison kind n V Z) :
    BlowupComparison kind (m + n) U Z := by
  cases kind
  · obtain ⟨A, hUA, hVA⟩ := h
    obtain ⟨B, hVB, hZB⟩ := h'
    have hcls := (muRV_lpcls_eq_iff I).mpr hVA
    obtain ⟨B', C, hAB', hBC, hEq⟩ := lemma_5_6 I hcls.symm (show IsBlowupOfLength 0 A A from rfl) hVB
    have he : B = C := hBC
    subst C
    exact ⟨B', blowupSteps_trans BlowupStep hUA hAB', MuRVObject.isomorphic_trans' I hZB
      (MuRVObject.isomorphic_symm' I ((muRV_lpcls_eq_iff I).mp hEq))⟩
  · intro hU
    obtain ⟨hV, A, hUA, hVA⟩ := h hU
    obtain ⟨hZ, B, hVB, hZB⟩ := h' hV
    have hcls := (muRVdb_lpcls_eq_iff I (U := ⟨V, hV⟩) (V := A)).mpr hVA
    obtain ⟨B', C, hAB', hBC, hEq⟩ := lemma_5_6_db I hcls.symm (show IsDbBlowupOfLength 0 A A from rfl) hVB
    have he : B = C := hBC
    subst C
    exact ⟨hZ, B', blowupSteps_trans DbBlowupStep hUA hAB', MuRVObject.isomorphic_trans' I hZB
      (MuRVObject.isomorphic_symm' I ((muRVdb_lpcls_eq_iff I).mp hEq))⟩

private theorem special_nonzero_preimage {d r r' ℓ : ℕ} {kind : SpecialKind} {A : Set Pt[d + 1, r]}
    {T : Pt[d + 1, r] → Pt[d + 1, r']} (hT : IsSpecialCovariantOfLength S kind ℓ A T) :
    ∀ x ∈ A, (∀ i, (T x).1 i ≠ 0) → ∀ i, x.1 i ≠ 0 := by
  induction hT with
  | id | regularize => exact fun _ _ h => h
  | centripetal _ _ hv _ _ => exact fun _ hx hn => lift_nonzero_preimage hv hx hn
  | comp _ _ ih₁ ih₂ => exact fun x hx hn => ih₁ x hx (ih₂ _ (mem_image_of_mem _ hx) hn)
  | congr _ he ih => exact fun x hx hn => ih x hx (he hx ▸ hn)

/-- Induction through the length-indexed constructors adds one blowup per centripetal step. -/
private theorem formed_special (I : RVAlgebraInputs S) (Idim : MuVFInputs S) (Pin : PreparationInputs S)
    {d r r' ℓ : ℕ} {kind : SpecialKind} {A : Set Pt[d + 1, r]} {T : Pt[d + 1, r] → Pt[d + 1, r']}
    (hT : IsSpecialCovariantOfLength S kind ℓ A T) {ω : Pt[d + 1, r] → RV0 O}
    (h : IsFormedPullback S (nonzeroPart A) ω) :
    ∃ (σ : Pt[d + 1, r'] → RV0 O) (h' : IsFormedPullback S (nonzeroPart (T '' A)) σ),
      (∀ x ∈ nonzeroPart A, T x ∈ nonzeroPart (T '' A) → σ (T x) = ω x) ∧
      BlowupComparison kind ℓ h.object h'.object := by
  revert ω
  induction hT with
  | id A _ =>
    intro ω h
    rw [image_id]
    exact ⟨ω, h, fun _ _ _ => rfl, BlowupComparison.of_iso (muRV_isomorphic_refl I.laws I.sat _) id⟩
  | regularize A _ =>
    intro ω h
    obtain ⟨σ, h', hi, hd, hσ⟩ := formed_regularize I h
    exact ⟨σ, h', fun x hx _ => hσ x hx, BlowupComparison.of_iso hi hd⟩
  | centripetal _ T hT hdef _ =>
    intro ω h
    obtain ⟨σ, h', D, he, hi, ho, hd⟩ := formed_centripetal I Idim Pin h hT hdef
    refine ⟨σ, h', he, ?_⟩
    cases kind with
    | pseudo => exact ⟨D.result, (show IsBlowupOfLength 1 h.object D.result from
        ⟨D.result, ⟨D, ho rfl, rfl⟩, rfl⟩), hi⟩
    | proper =>
      intro hU
      obtain ⟨hD, hW, hV⟩ := hd rfl hU
      let W : (muRVdb M₀ S).Obj (d + 1) := ⟨D.result, hW⟩
      exact ⟨hV, W, (show IsDbBlowupOfLength 1 ⟨h.object, hU⟩ W from ⟨W, ⟨D, hD, rfl⟩, rfl⟩), hi⟩
  | @comp l m r s t A f g hf hg ihf ihg =>
    intro ω h
    obtain ⟨ρ, hρ, hform₁, hstep₁⟩ := ihf h
    obtain ⟨σ, hσ, hform₂, hstep₂⟩ := ihg hρ
    have himg : (g ∘ f) '' A = g '' (f '' A) := (image_image g f A).symm
    rw [himg]
    refine ⟨σ, hσ, fun x hx hy => ?_, BlowupComparison.trans I hstep₁ hstep₂⟩
    have hm : _ ∈ nonzeroPart (_ '' _) := ⟨mem_image_of_mem _ hx.1,
      special_nonzero_preimage hg _ (mem_image_of_mem _ hx.1) hy.2⟩
    exact (hform₂ _ hm hy).trans (hform₁ x hx hm)
  | congr hf he ih =>
    intro ω h
    obtain ⟨σ, hσ, hs, hI⟩ := ih h
    rw [← image_congr he]
    exact ⟨σ, hσ, fun x hx hy => by rw [← he hx.1] at hy ⊢; exact hs x hx hy, hI⟩

/-! ### Lemma 5.11 -/

/-- The points of the image `T(L U)` whose field coordinates are all nonzero (the component of
degree `k` of `(A_RV)_{≤k}`). -/
@[expose]
def topImage {d r : ℕ} (U : MuRVObject M₀ S (d + 1))
    (T : (Fin (d + 1) → K) × (Fin U.arity → RV0 O) → (Fin (d + 1) → K) × (Fin r → RV0 O)) :
    Set ((Fin (d + 1) → K) × (Fin r → RV0 O)) :=
  T '' fromSorted (MuRVObject.lift U).carrier ∩ {y | ∀ j, y.1 j ≠ 0}

/-- **Lemma 5.11**, in `μRV[k]`: for a pseudo special covariant bijection `T` of length `ℓ` on
`L(U, f)`, the object `U_T` (the points of `T(L(U, f))` with nonzero field coordinates, with the
form induced by `ω`) is isomorphic to a blowup of `U` of length `ℓ`. -/
theorem lemma_5_11 (I : RVAlgebraInputs S) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {d r ℓ : ℕ}
    (U : MuRVObject M₀ S (d + 1))
    {T : (Fin (d + 1) → K) × (Fin U.arity → RV0 O) → (Fin (d + 1) → K) × (Fin r → RV0 O)}
    (hT : IsSpecialCovariantOfLength S .pseudo ℓ (fromSorted (MuRVObject.lift U).carrier) T) :
    ∃ (σ : (Fin (d + 1) → K) × (Fin r → RV0 O) → RV0 O)
      (h : IsFormedPullback (L := L) (P := P) S (topImage U T) σ),
      (∀ x ∈ (MuRVObject.lift U).carrier, ∀ hu : x .rv ∈ U.carrier,
        T (x .vf, x .rv) ∈ topImage U T → σ (T (x .vf, x .rv)) = U.form ⟨x .rv, hu⟩) ∧
      ∃ W : MuRVObject M₀ S (d + 1), IsBlowupOfLength ℓ U W ∧ h.object.Isomorphic W := by
  obtain ⟨ω, h, hI, hd, hω⟩ := formed_lift I U
  obtain ⟨σ, h', hσ, hstep⟩ := formed_special I Idim Pin hT h
  have hcomp := BlowupComparison.trans I (kind := .pseudo) (BlowupComparison.of_iso hI hd) hstep
  rw [Nat.zero_add] at hcomp
  refine ⟨σ, h', ?_, hcomp⟩
  intro x hx hu hy
  obtain ⟨hx', hωx⟩ := hω (x .vf, x .rv) ((mem_fromSorted_iff x).mp hx) hu
  exact (hσ (x .vf, x .rv) hx' hy).trans hωx

/-- **Lemma 5.11**, in `μRV^db[k]`: for a proper special covariant bijection `T` of length `ℓ` on
`L(U, f)`, `U_T` is isomorphic to a blowup of `U` of length `ℓ` in `μRV^db[k]`. -/
theorem lemma_5_11_db (I : RVAlgebraInputs S)
    (Idim : MuVFInputs S) (Pin : PreparationInputs (L := L) (P := P) S)
    {d r ℓ : ℕ} (U : (muRVdb M₀ S).Obj (d + 1))
    {T : (Fin (d + 1) → K) × (Fin U.1.arity → RV0 O) → (Fin (d + 1) → K) × (Fin r → RV0 O)}
    (hT : IsSpecialCovariantOfLength S .proper ℓ (fromSorted (MuRVObject.lift U.1).carrier) T) :
    ∃ (σ : (Fin (d + 1) → K) × (Fin r → RV0 O) → RV0 O)
      (h : IsFormedPullback (L := L) (P := P) S (topImage U.1 T) σ),
      (∀ x ∈ (MuRVObject.lift U.1).carrier, ∀ hu : x .rv ∈ U.1.carrier,
        T (x .vf, x .rv) ∈ topImage U.1 T → σ (T (x .vf, x .rv)) = U.1.form ⟨x .rv, hu⟩) ∧
      h.object.IsDoublyBounded ∧
      ∃ W : (muRVdb M₀ S).Obj (d + 1), IsDbBlowupOfLength ℓ U W ∧ h.object.Isomorphic W.1 := by
  obtain ⟨ω, h, hI, hd, hω⟩ := formed_lift I U.1
  obtain ⟨σ, h', hσ, hstep⟩ := formed_special I Idim Pin hT h
  have hcomp := BlowupComparison.trans I (kind := .proper) (BlowupComparison.of_iso hI hd) hstep
  rw [Nat.zero_add] at hcomp
  refine ⟨σ, h', ?_, hcomp U.2⟩
  intro x hx hu hy
  obtain ⟨hx', hωx⟩ := hω (x .vf, x .rv) ((mem_fromSorted_iff x).mp hx) hu
  exact (hσ (x .vf, x .rv) hx' hy).trans hωx

end IntegrationTCVF.Section5
