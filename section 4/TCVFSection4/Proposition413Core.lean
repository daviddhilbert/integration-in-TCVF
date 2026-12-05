module

public import TCVFSection4.FrozenChains
public import TCVFSection4.CenterPreparation
public import TCVFSection4.ContinuousCenters
import all TCVFSection4.CenterPreparation
import TCVFSection4.PureUnaryFactorization

/-!
# The induction behind Proposition 4.13

`exists_frozen_chain` (the statement `P(k)`, by downward induction on `k`): let `H` be a
definable, proper invariant, doubly bounded `RV`-pullback, `ρ` a point of the base with `H`
`v(ρ)`-invariant and `v(ρ)` at most the values of the coordinates of `H`, and `𝒜` finitely many
definable families (with `RV`-parameters `w`) of `v(ρ)`-invariant subsets of `H` that depend on the
coordinates `< k` only through their leading terms. Then there is a proper special covariant
bijection on `H`, frozen below `k` with continuous foci, valid (with the locus cut down) on every
`v(ρ)`-invariant subset of `H`, under which `H` and every `𝒜_l(w)` become `RV`-pullbacks; it maps
the `v(ρ)`-invariant subsets to `v(ρ')`-invariant sets and records the leading terms of the
coordinates `< k`.

For `k = n + 1` the regularization does it. For `k ≤ n`: continuous centres for the coordinate
`k` (`exists_continuous_centers`), as functions of the later coordinates, decide the targets
through truncated labels; `P(k + 1)` is applied to `H`, to the sets on which the labels of the
centres are fixed, and to the targets with the labels of the coordinate `k` prescribed; the
centres are transported to the image through the inverse on the tail (`exists_tailInverse`), and
the head chain (`exists_center_chain`) prepares the coordinate `k`.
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
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- A finite list of definable centres, continuous on the field projection of the locus and
depending only on the tail, decides all target fibers in the head through truncated labels. -/
private theorem exists_frozen_centers (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) {n r : ℕ} {k : Fin (n + 1)} {ρ : K}
    (hρ : ρ ∈ S.carrier .vf) (hρ0 : ρ ≠ 0)
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hHinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber H t))
    {ι : Type} [Finite ι] {p : ι → ℕ}
    (𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (h𝒜 : ∀ l, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r ⊕ Fin (p l))
      (fun v t => (v, t ∘ Sum.inl) ∈ 𝒜 l (t ∘ Sum.inr)))
    (h𝒜inv : ∀ l w, 𝒜 l w ∈ invClass O (O.valuation ρ) H)
    (h𝒜cyl : ∀ l w, CylindricalBelow k.val (𝒜 l w)) :
    ∃ (M : ℕ) (c : Fin M → (Fin (n + 1) → K) → K),
      (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = c j (v ∘ Sum.inl))) ∧
      (∀ j, ContinuousOn (c j) (Prod.fst '' H)) ∧
      (∀ j a b, (∀ i : Fin (n + 1), k.val < i.val → a i = b i) → c j a = c j b) ∧
      ∀ l w (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) x x',
        (∀ j, truncRV O ρ (x - c j y.1) = truncRV O ρ (x' - c j y.1)) →
        ((Function.update y.1 k x, y.2) ∈ 𝒜 l w ↔ (Function.update y.1 k x', y.2) ∈ 𝒜 l w) := by
  classical
  let m := n - k.val
  let lo (i : Fin k.val) : Fin (n + 1) := ⟨i.val, i.isLt.trans k.isLt⟩
  let hi (i : Fin m) : Fin (n + 1) := ⟨k.val + 1 + i.val, by
    have := i.isLt
    dsimp [m] at this
    omega⟩
  let split (i : Fin (n + 1)) : Fin k.val ⊕ (Unit ⊕ Fin m) :=
    if h : i.val < k.val then .inl ⟨i.val, h⟩
    else if hn : i = k then .inr (.inl ()) else .inr (.inr ⟨i.val - (k.val + 1), by
      have hi := i.isLt
      have hk := k.isLt
      have hne : i.val ≠ k.val := fun he => hn (Fin.ext he)
      dsimp [m]
      omega⟩)
  let join (a : Fin k.val → K) (x : K) (b : Fin m → K) : Fin (n + 1) → K :=
    Sum.elim a (Sum.elim (fun _ => x) b) ∘ split
  have hjlo (a : Fin k.val → K) (x : K) (b : Fin m → K) (i : Fin k.val) :
      join a x b (lo i) = a i := by
    have h : (lo i).val < k.val := i.isLt
    change Sum.elim a _ (split (lo i)) = _
    have he : split (lo i) = .inl i := by
      dsimp only [split]
      rw [dite_eq_left h]
    rw [he]
    rfl
  have hjk (a : Fin k.val → K) (x : K) (b : Fin m → K) :
      join a x b k = x := by
    simp [join, split]
  have hjhi (a : Fin k.val → K) (x : K) (b : Fin m → K) (i : Fin m) :
      join a x b (hi i) = b i := by
    have hlt : ¬ (hi i).val < k.val := by dsimp [hi]; omega
    have hne : hi i ≠ k := fun h => by
      have := congrArg Fin.val h
      dsimp [hi] at this
      omega
    change Sum.elim a _ (split (hi i)) = _
    have he : split (hi i) = .inr (.inr i) := by
      dsimp only [split]
      rw [dite_eq_right hlt, dite_eq_right hne]
      congr 2
      apply Fin.ext
      dsimp [hi]
      omega
    rw [he]
    rfl
  have htake {i : Fin (n + 1)} (h : k.val < i.val) : ∃ j, hi j = i := by
    have := i.isLt
    refine ⟨⟨i.val - (k.val + 1), ?_⟩, Fin.ext ?_⟩
    · dsimp [m]
      omega
    · dsimp [hi]
      omega
  have hcases (i : Fin (n + 1)) : (∃ j, lo j = i) ∨ i = k ∨ (∃ j, hi j = i) := by
    rcases lt_trichotomy i.val k.val with h | h | h
    · exact Or.inl ⟨⟨i.val, h⟩, rfl⟩
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (htake h))
  let Y : Set ((Fin 0 → K) × (Fin m → K)) := {z | ∃ y ∈ H, z.2 = y.1 ∘ hi}
  have hY : MixedPred (O := O) (J := L) (P := P) S (I := Fin 0 ⊕ Fin m) (R := Empty)
      (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y) := by
    let A := Fin 0 ⊕ Fin m
    have htail : MixedPred (O := O) (J := L) (P := P) S (I := A ⊕ Fin (n + 1))
        (R := Empty ⊕ Fin r) (fun v _ => ∀ i, v (.inl (.inr i)) = v (.inr (hi i))) :=
      MixedPred.iInter fun i => MixedPred.eq_vf _ _
    refine (((hH.comap Sum.inr Sum.inr).and htail).exists_mixed
      (Y := Fin (n + 1)) (Z := Fin r)).congr fun v _ => ?_
    exact ⟨fun ⟨a, t, ha, he⟩ => ⟨(a, t), ha, funext he⟩,
      fun ⟨y, hy, he⟩ => ⟨y.1, y.2, hy, congrFun he⟩⟩
  have hYinv (z : Fin 0 → K) :
      IsInvariant O (fun _ : Fin m => O.valuation ρ) {b | (z, b) ∈ Y} := by
    refine isInvariant_iff.mpr ?_
    suffices hm : ∀ a b : Fin m → K,
        (∀ i, SameClass O (O.valuation ρ) (a i) (b i)) → (z, a) ∈ Y → (z, b) ∈ Y from
      fun a b he => ⟨hm a b he, hm b a fun i => (he i).symm⟩
    rintro a b he ⟨y, hy, hya⟩
    let y' := join (y.1 ∘ lo) (y.1 k) b
    have hclose (i : Fin (n + 1)) : SameClass O (O.valuation ρ) (y.1 i) (y' i) := by
      rcases hcases i with ⟨j, rfl⟩ | hik | ⟨j, rfl⟩
      · rw [show y' (lo j) = y.1 (lo j) from hjlo _ _ _ _]
        exact sameClass_refl _ _
      · subst i
        rw [show y' k = y.1 k from hjk _ _ _]
        exact sameClass_refl _ _
      · rw [show y' (hi j) = b j from hjhi _ _ _ _]
        rw [← show a j = y.1 (hi j) from congrFun hya j]
        exact he j
    refine ⟨(y', y.2), (isInvariant_iff.mp (hHinv y.2) y.1 y' hclose).mp hy, ?_⟩
    exact funext fun i => (hjhi _ _ _ i).symm
  have hfam (l : ι) :
      ∃ (M : ℕ) (c : Fin M → (Fin (n + 1) → K) → K),
        (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Empty)
          (fun v _ => v (.inr ()) = c j (v ∘ Sum.inl))) ∧
        (∀ j, ContinuousOn (c j) (Prod.fst '' H)) ∧
        (∀ j a b, (∀ i : Fin (n + 1), k.val < i.val → a i = b i) → c j a = c j b) ∧
        ∀ w (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) x x',
          (∀ j, rv O (x - c j y.1) = rv O (x' - c j y.1)) →
          ((Function.update y.1 k x, y.2) ∈ 𝒜 l w ↔
            (Function.update y.1 k x', y.2) ∈ 𝒜 l w) := by
    let R := (Fin r ⊕ Fin (p l)) ⊕ Fin k.val
    let D : Set (K × (Fin 0 → K) × (Fin m → K) × (R → RV0 O)) :=
      {a | ∃ s : Fin k.val → K, (∀ i, a.2.2.2 (.inr i) = rv O (s i)) ∧
        (join s a.1 a.2.2.1, a.2.2.2 ∘ Sum.inl ∘ Sum.inl) ∈ 𝒜 l (a.2.2.2 ∘ Sum.inl ∘ Sum.inr)}
    have hD : MixedPred (O := O) (J := L) (P := P) S (I := Unit ⊕ Fin 0 ⊕ Fin m) (R := R)
        (fun v ξ => (v (.inl ()), v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr, ξ) ∈ D) := by
      let A := Unit ⊕ Fin 0 ⊕ Fin m
      let φ : Fin (n + 1) → A ⊕ Fin k.val :=
        Sum.elim Sum.inr (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inr)) ∘ split
      have he : MixedPred (O := O) (J := L) (P := P) S (I := A ⊕ Fin k.val) (R := R)
          (fun v t => ∀ i : Fin k.val, t (.inr i) = rv O (v (.inr i))) :=
        MixedPred.iInter fun i => mixedPred_rv_eq _ _
      refine ((he.and ((h𝒜 l).comap φ Sum.inl)).exists_vf (Y := Fin k.val)).congr fun v t => ?_
      have hφ (s : Fin k.val → K) :
          Sum.elim v s ∘ φ = join s (v (.inl ())) (v ∘ Sum.inr ∘ Sum.inr) := by
        funext i
        dsimp only [φ, join, Function.comp_apply]
        rcases split i with _ | (⟨⟩ | _) <;> rfl
      exact exists_congr fun s => and_congr_right fun _ => by rw [hφ]; rfl
    have hDinv (z : Fin 0 → K) (ξ : R → RV0 O) :
        IsInvariant O (fun _ : Unit ⊕ Fin m => O.valuation ρ)
          {w | (w (.inl ()), z, w ∘ Sum.inr, ξ) ∈ D} := by
      refine isInvariant_iff.mpr fun a b h => exists_congr fun s =>
        and_congr_right fun _ => ?_
      refine isInvariant_iff.mp ((h𝒜inv l (ξ ∘ Sum.inl ∘ Sum.inr)).2
        (ξ ∘ Sum.inl ∘ Sum.inl)) _ _ fun i => ?_
      rcases hcases i with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
      · simpa only [hjlo] using sameClass_refl (O := O) (O.valuation ρ) (s j)
      · simpa only [hjk] using h (.inl ())
      · simpa only [hjhi, Function.comp_apply] using h (.inr j)
    obtain ⟨M, d, hd, hdcont, hddec⟩ :=
      IntegrationTCVF.Section4.exists_continuous_centers I Pin hρ hρ0 m 0 D Y hD hY hDinv hYinv
    let c (j : Fin M) (a : Fin (n + 1) → K) := d j Fin.elim0 (a ∘ hi)
    refine ⟨M, c, ?_, ?_, ?_, ?_⟩
    · intro j
      refine ((hd j).comap (Sum.map (Sum.elim Fin.elim0 hi) id) id).congr fun v _ => ?_
      have he : v ∘ Sum.inl ∘ Sum.elim Fin.elim0 hi ∘ Sum.inl = (Fin.elim0 : Fin 0 → K) :=
        Subsingleton.elim _ _
      change (v (.inr ()) = d j _ (v ∘ Sum.inl ∘ hi)) ↔ v (.inr ()) = c j (v ∘ Sum.inl)
      exact Eq.congr rfl (congrArg (fun z => d j z (v ∘ Sum.inl ∘ hi)) he)
    · intro j
      have hc : Continuous (fun a : Fin (n + 1) → K => a ∘ hi) :=
        continuous_pi fun i => continuous_apply (hi i)
      exact (hdcont j Fin.elim0).comp hc.continuousOn <| by
        rintro a ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    · intro j a b hab
      exact congrArg (d j Fin.elim0) (funext fun i => hab (hi i) (by dsimp [hi]; omega))
    · intro w y x x' he
      let ξ : R → RV0 O := Sum.elim (Sum.elim y.2 w) (fun i => rv O (y.1 (lo i)))
      have hmem (a : K) :
          (a, Fin.elim0, y.1 ∘ hi, ξ) ∈ D ↔ (Function.update y.1 k a, y.2) ∈ 𝒜 l w := by
        have hlo (i : Fin k.val) : lo i ≠ k := fun h => i.isLt.ne (congrArg Fin.val h)
        have hhi (i : Fin m) : hi i ≠ k := fun h => by
          have := congrArg Fin.val h
          dsimp [hi] at this
          omega
        constructor
        · rintro ⟨s, hs, hmem⟩
          refine h𝒜cyl l w (join s a (y.1 ∘ hi), y.2) hmem _ ?_ ?_ rfl
          · intro i hik
            let j : Fin k.val := ⟨i.val, hik⟩
            change rv O (Function.update y.1 k a (lo j)) = rv O (join s a (y.1 ∘ hi) (lo j))
            rw [Function.update_of_ne (hlo j), hjlo]
            exact hs j
          · intro i hik
            rcases eq_or_lt_of_le hik with hik | hik
            · have hik' : i = k := Fin.ext hik.symm
              subst i
              simp [hjk]
            · obtain ⟨j, rfl⟩ := htake hik
              simp [hhi j, hjhi]
        · intro hmem
          refine ⟨y.1 ∘ lo, fun _ => rfl, ?_⟩
          change (join (y.1 ∘ lo) a (y.1 ∘ hi), y.2) ∈ 𝒜 l w
          convert hmem using 2
          funext i
          rcases hcases i with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
          · simp [hlo j, hjlo]
          · simp [hjk]
          · simp [hhi j, hjhi]
      exact (hmem x).symm.trans ((hddec Fin.elim0 (y.1 ∘ hi) x x' ξ he).trans (hmem x'))
  choose N d hd hdcont hdtail hddec using hfam
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin (Σ l, Fin (N l))).symm
  let c (j : Fin (Fintype.card (Σ l, Fin (N l)))) := d (e j).1 (e j).2
  refine ⟨_, c, fun j => hd _ _, fun j => hdcont _ _, fun j => hdtail _ _, ?_⟩
  intro l w y x x' he
  have hlabels (j : Fin (N l)) :
      truncRV O ρ (x - d l j y.1) = truncRV O ρ (x' - d l j y.1) := by
    have hj := he (e.symm ⟨l, j⟩)
    simp only [c] at hj
    rw [e.apply_symm_apply] at hj
    exact hj
  rcases truncRV_decide hlabels with hrv | hclose
  · exact hddec l w y x x' hrv
  · refine isInvariant_iff.mp ((h𝒜inv l w).2 y.2) _ _ fun i => ?_
    by_cases hi : i = k
    · subst i
      simp only [Function.update_self]
      exact Or.inl hclose
    · simp only [Function.update_of_ne hi]
      exact sameClass_refl _ _

section FrozenTargets

variable {n r M : ℕ}

/-- One nonzero radius in the base controls the variation of every centre on each fiber. -/
private theorem exists_frozen_center_radius (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (pts : BaseVFPoints S) {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hHi : IsProperInvariant O H) {ρ : K} (hρ : ρ ∈ S.carrier .vf) (hρ0 : ρ ≠ 0)
    (hInv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber H t))
    {c : Fin M → (Fin (n + 1) → K) → K}
    (hc : ∀ j, MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Unit) (R := Empty) (fun v _ => v (Sum.inr ()) = c j (v ∘ Sum.inl)))
    (hCont : ∀ j, ContinuousOn (c j) (Prod.fst '' H)) :
    ∃ ρ₁ ∈ S.carrier .vf, ρ₁ ≠ 0 ∧ O.valuation ρ₁ ≤ O.valuation ρ ∧
      ∀ y ∈ H, ∀ b : Fin (n + 1) → K, (b, y.2) ∈ H →
        (∀ i, O.valuation (b i - y.1 i) < O.valuation ρ₁) →
        ∀ j, SameClass O (O.valuation ρ) (c j y.1) (c j b) := by
  have hF := I.section2.terms
  classical
  let : OrderTopology K := ⟨rfl⟩
  have hρv : O.valuation ρ ≠ 0 := (Valuation.ne_zero_iff _).2 hρ0
  refine exists_base_point_ne_zero pts hF ?_ ?_
  · let Q : Set K := {ρ}
    have hQ : Q ⊆ S.carrier .vf := singleton_subset_iff.mpr hρ
    let rt {m : ℕ} : (convexLanguage L).Term (Q ⊕ Fin m) := .var (.inl ⟨ρ, rfl⟩)
    have hle : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty)
        (fun v _ => O.valuation (v 0) ≤ O.valuation ρ) :=
      (mixedPredS_val_le hF hQ (.var (.inr 0)) rt ![0]).congr fun _ _ => by simp [rt]
    let X := Fin 1 ⊕ Fin (n + 1)
    let Y := X ⊕ Fin (n + 1)
    have hcls (j : Fin M) : MixedPred (O := O) (J := L) (P := P) S (I := Y) (R := Fin r)
        (fun v _ => SameClass O (O.valuation ρ)
          (c j (v ∘ Sum.inl ∘ Sum.inr)) (c j (v ∘ Sum.inr))) := by
      have hval : MixedPred (O := O) (J := L) (P := P) S (I := Y ⊕ Fin 2) (R := Fin r)
          (fun v _ => O.valuation (v (.inr 0) - v (.inr 1)) < O.valuation ρ) :=
        (mixedPredS_val_le hF hQ rt
          (cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))) ![.inr 0, .inr 1]).not.congr
          fun _ _ => by simp [rt, realize_cSub (O := O) hF.toInterpretsFieldTerms]
      have h := ((hc j).comap
        (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inr) (fun _ => Sum.inr 0)) Empty.elim).and
        (((hc j).comap (Sum.elim (Sum.inl ∘ Sum.inr) (fun _ => Sum.inr 1)) Empty.elim).and hval)
      refine h.exists_vf.congr fun v t => ?_
      rw [sameClass_iff hρv]
      constructor
      · rintro ⟨z, hz₀, hz₁, hv⟩
        exact hz₀ ▸ hz₁ ▸ hv
      · intro hv
        exact ⟨![c j (v ∘ Sum.inl ∘ Sum.inr), c j (v ∘ Sum.inr)], rfl, rfl, hv⟩
    have hclose : MixedPred (O := O) (J := L) (P := P) S (I := Y) (R := Fin r)
        (fun v _ => ∀ i, O.valuation (v (.inr i) - v (.inl (.inr i))) <
          O.valuation (v (.inl (.inl 0)))) :=
      MixedPred.iInter fun i => mixedPredS_val_sub_lt_val hF (I := Y)
        (Sum.inr i) (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl 0))
    have hpair := ((hH.comap (Sum.inr : Fin (n + 1) → Y) id).imp
      (hclose.imp (MixedPred.iInter hcls))).forall_vf
    exact hle.and (mixedPred_forall_mem hH hpair)
  · obtain ⟨s, hs0, hs⟩ := I.section2.nontrivial
    have hcov (j : Fin M) := IntegrationTCVF.Section4.exists_covariance_radius_of_continuousOn I
      (IntegrationTCVF.Section4.MixedPred.toTop hH)
      (fun t => (hInv t).isClosed hO.out hs0 hs hρv)
      (fun t => (hInv t).isOpen hO.out hs0 hs hρv) hHi.bounded hHi.doublyBounded
      (g := fun y => c j y.1)
      (IntegrationTCVF.Section4.MixedPred.toTop ((hc j).comap id
        (Empty.elim : Empty → Fin r)))
      (fun t => (hCont j).mono fun a ha => ⟨(a, t), ha, rfl⟩) hρv
    choose γ hγ hb using hcov
    let B : Finset O.ValueGroup := insert (O.valuation ρ) (Finset.univ.image γ)
    have hB : B.Nonempty := Finset.insert_nonempty _ _
    obtain ⟨α, hα⟩ := O.valuation_surjective (B.min' hB)
    have hαv : O.valuation α ≠ 0 := by
      have hm := B.min'_mem hB
      rw [← hα] at hm
      exact (show O.valuation α ∈ B → O.valuation α ≠ 0 from by
        intro h
        rcases Finset.mem_insert.mp h with he | he
        · exact he ▸ hρv
        · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp he
          exact hj ▸ hγ j) hm
    refine ⟨α, (Valuation.ne_zero_iff _).mp hαv, hα.le.trans (B.min'_le _ (by simp [B])),
      fun y hy b _ hb' j => ?_⟩
    exact (hb j y.2 y.1 hy b (mem_openPolydisc.mpr fun i =>
      (hb' i).trans_le (hα.le.trans (B.min'_le _ (by simp [B]))))).2

variable (O)

/-- The fiber of the truncated label of a centre, or of the difference of two centres. -/
private def frozenLabelTarget (ρ : K) (H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (c : Fin M → (Fin (n + 1) → K) → K) (i : Fin M) (j : Option (Fin M))
    (ℓ : RV0 O × RV0 O) : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) :=
  {y ∈ H | truncRV O ρ (c i y.1 - j.elim 0 (fun j => c j y.1)) = ℓ}

/-- Points with a head replacement in the target with the prescribed truncated labels. -/
private def frozenPatternTarget (kk : Fin (n + 1)) (ρ : K)
    (H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (c : Fin M → (Fin (n + 1) → K) → K) (B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (ℓ : Fin M → RV0 O × RV0 O) : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) :=
  {y ∈ H | ∃ x, (Function.update y.1 kk x, y.2) ∈ B ∧
    ∀ i, truncRV O ρ (x - c i y.1) = ℓ i}

/-- The parameter arities of the ambient, centre label, and head pattern families. -/
private abbrev frozenTargetArity {ι : Type} (p : ι → ℕ) :
    Unit ⊕ ((Fin M × Option (Fin M)) ⊕ ι) → ℕ
  | .inl _ => 0
  | .inr (.inl (_, _)) => 2
  | .inr (.inr l) => p l + M * 2

/-- The targets for the tail chain, with their label tuples encoded by finite index sums. -/
private def frozenTarget {ι : Type} {p : ι → ℕ} (kk : Fin (n + 1)) (ρ : K)
    (H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
    (c : Fin M → (Fin (n + 1) → K) → K)
    (𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) :
    ∀ l, (Fin (frozenTargetArity (M := M) p l) → RV0 O) →
      Set ((Fin (n + 1) → K) × (Fin r → RV0 O))
  | .inl _, _ => H
  | .inr (.inl (i, j)), w => frozenLabelTarget O ρ H c i j (w 0, w 1)
  | .inr (.inr l), w =>
    frozenPatternTarget O kk ρ H c (𝒜 l (w ∘ finSumFinEquiv ∘ Sum.inl))
      (fun i => (w (finSumFinEquiv (.inr (finProdFinEquiv (i, 0)))),
        w (finSumFinEquiv (.inr (finProdFinEquiv (i, 1))))))

variable {O}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The images of the targets give pullbacks for the ambient set, labels, and patterns. -/
private theorem frozenTarget_image_pullbacks {ι : Type} {p : ι → ℕ} {kk : Fin (n + 1)}
    {ρ : K} {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {c : Fin M → (Fin (n + 1) → K) → K}
    {𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {r' : ℕ} (f : (Fin (n + 1) → K) × (Fin r → RV0 O) →
      (Fin (n + 1) → K) × (Fin r' → RV0 O))
    (h : ∀ l w, rvHull O (f '' frozenTarget O kk ρ H c 𝒜 l w) =
      f '' frozenTarget O kk ρ H c 𝒜 l w) :
    rvHull O (f '' H) = f '' H ∧
      (∀ i j ℓ, rvHull O (f '' frozenLabelTarget O ρ H c i j ℓ) =
        f '' frozenLabelTarget O ρ H c i j ℓ) ∧
      (∀ l w ℓ, rvHull O (f '' frozenPatternTarget O kk ρ H c (𝒜 l w) ℓ) =
        f '' frozenPatternTarget O kk ρ H c (𝒜 l w) ℓ) := by
  refine ⟨h (.inl ()) Fin.elim0, ?_, ?_⟩
  · rintro i j ⟨a, b⟩
    exact h (.inr (.inl (i, j))) ![a, b]
  · intro l w ℓ
    let w' : Fin (p l + M * 2) → RV0 O :=
      Sum.elim w (fun z => ![(ℓ (finProdFinEquiv.symm z).1).1, (ℓ (finProdFinEquiv.symm z).1).2]
        (finProdFinEquiv.symm z).2) ∘ finSumFinEquiv.symm
    have hw : w' ∘ finSumFinEquiv ∘ Sum.inl = w := by
      funext i
      exact congrArg (Sum.elim w _) (finSumFinEquiv.symm_apply_apply (Sum.inl i))
    have hℓ : (fun i : Fin M => (w' (finSumFinEquiv (.inr (finProdFinEquiv (i, 0)))),
        w' (finSumFinEquiv (.inr (finProdFinEquiv (i, 1)))))) = ℓ := by
      funext i
      dsimp only [w', Function.comp_apply]
      rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply,
        Sum.elim_inr, Sum.elim_inr, finProdFinEquiv.symm_apply_apply,
        finProdFinEquiv.symm_apply_apply]
      rfl
    have h' := h (.inr (.inr l)) w'
    simpa only [frozenTarget, hw, hℓ] using h'

/-- The leading term of a field term is definable in an RV coordinate. -/
private theorem frozen_mixedPred_rv_term {S : SortedSubstructure M₀} {I R : Type}
    (j : R) (z : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars I R s) .vf) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t => t j = rv O
      (z.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint v t s)))) := by
  have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars I R) .rv j (rvOfVF z)
  unfold MixedPred
  convert h using 1
  ext x
  simp only [mem_ofPred_eq]
  have he : vrPoint (O := O) (x .vf) (x .rv) = x := vrPoint_eta x
  rw [he]
  rfl

/-- A truncated label for the difference of two definable functions is definable. -/
private theorem frozen_mixedPred_trunc_sub (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {ρ : K} (hρ : ρ ∈ S.carrier .vf) {I R : Type}
    {a b : (I → K) → K}
    (ha : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Unit) (R := R)
      (fun v _ => v (Sum.inr ()) = a (v ∘ Sum.inl)))
    (hb : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Unit) (R := R)
      (fun v _ => v (Sum.inr ()) = b (v ∘ Sum.inl))) (i j : R) :
    MixedPred (O := O) (J := L) (P := P) S
      (fun v t => truncRV O ρ (a v - b v) = (t i, t j)) := by
  let X := I ⊕ Fin 2
  let Q : Set K := {ρ}
  have hQ : Q ⊆ S.carrier .vf := singleton_subset_iff.mpr hρ
  have hv : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun v _ => O.valuation (v (.inr 0) - v (.inr 1)) < O.valuation ρ) :=
    (mixedPredS_val_le hF hQ (.var (.inl ⟨ρ, rfl⟩))
      (cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))) ![.inr 0, .inr 1]).not.congr
      fun _ _ => by simp [realize_cSub (O := O) hF.toInterpretsFieldTerms]
  let W (s) := (S.carrier s : Type u) ⊕ VRVars X R s
  let one : SortedTerm L E W .vf := vfOneTerm F
  have hone (k : R) : MixedPred (O := O) (J := L) (P := P) S (I := X)
      (fun _ t => t k = rv O 1) :=
    (frozen_mixedPred_rv_term k one).congr fun _ _ => by
      simp [one, realize_vfOneTerm O hO.out P hF]
  have htwo : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun _ t => t i = rv O 2) :=
    (frozen_mixedPred_rv_term i (vfAddTerm F one one)).congr fun _ _ => by
      simp [one, realize_vfAddTerm O hO.out P hF, realize_vfOneTerm O hO.out P hF,
        one_add_one_eq_two]
  have hsub : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun v t => t j = rv O (v (.inr 0) - v (.inr 1))) :=
    (frozen_mixedPred_rv_term j
      (vfSubTerm F (.var (.inr (.inr 0))) (.var (.inr (.inr 1))))).congr fun _ _ => by
      rw [realize_vfSubTerm O hO.out P hF]
      rfl
  have htr : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
      (fun v t => truncRV O ρ (v (.inr 0) - v (.inr 1)) = (t i, t j)) :=
    ((hv.and (htwo.and (hone j))).or (hv.not.and ((hone i).and hsub))).congr fun v t => by
      by_cases h : O.valuation (v (.inr 0) - v (.inr 1)) < O.valuation ρ
      · simp [truncRV, h, Prod.mk.injEq, eq_comm]
      · simp [truncRV, h, Prod.mk.injEq, eq_comm]
  refine (((ha.comap (Sum.elim Sum.inl (fun _ => Sum.inr 0)) id).and
    (hb.comap (Sum.elim Sum.inl (fun _ => Sum.inr 1)) id)).and htr).exists_vf.congr
      fun v t => ?_
  exact ⟨fun ⟨z, ⟨h₀, h₁⟩, h⟩ => h₀ ▸ h₁ ▸ h,
    fun h => ⟨![a v, b v], ⟨rfl, rfl⟩, h⟩⟩

/-- All targets for the tail chain are definable over the base. -/
private theorem frozenTarget_definable (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {ι : Type} {p : ι → ℕ} {kk : Fin (n + 1)} {ρ : K}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {c : Fin M → (Fin (n + 1) → K) → K}
    {𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hρ : ρ ∈ S.carrier .vf)
    (hc : ∀ j, MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Unit) (R := Empty) (fun v _ => v (Sum.inr ()) = c j (v ∘ Sum.inl)))
    (h𝒜 : ∀ l, MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1)) (R := Fin r ⊕ Fin (p l))
      (fun v t => (v, t ∘ Sum.inl) ∈ 𝒜 l (t ∘ Sum.inr))) :
    ∀ l, MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1)) (R := Fin r ⊕ Fin (frozenTargetArity (M := M) p l))
      (fun v t => (v, t ∘ Sum.inl) ∈ frozenTarget O kk ρ H c 𝒜 l (t ∘ Sum.inr)) := by
  classical
  rintro (u | (⟨i, j⟩ | l))
  · exact hH.comap id Sum.inl
  · let R := Fin r ⊕ Fin 2
    have hj : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := R)
        (fun v _ => v (Sum.inr ()) = j.elim 0 (fun j => c j (v ∘ Sum.inl))) := by
      cases j with
      | none => exact MixedPred.eq_zero hF (Sum.inr ())
      | some j => exact (hc j).comap id Empty.elim
    have hlabel := frozen_mixedPred_trunc_sub hF hρ (R := R)
      (a := c i) (b := fun v => j.elim 0 (fun j => c j v))
      ((hc i).comap id Empty.elim) hj (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2))
    exact (hH.comap id Sum.inl).and hlabel
  · let X := Fin (n + 1) ⊕ Unit
    let R := Fin r ⊕ Fin (p l + M * 2)
    let e : Fin r ⊕ Fin (p l) → R :=
      Sum.map id (fun i => finSumFinEquiv (.inl i))
    let g : Fin (n + 1) → X := fun i => if i = kk then Sum.inr () else Sum.inl i
    have hupdate (v : X → K) : v ∘ g = Function.update (v ∘ Sum.inl) kk (v (Sum.inr ())) := by
      funext i
      by_cases hi : i = kk <;> simp [g, hi, Function.update]
    have hw : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
        (fun v t => (Function.update (v ∘ Sum.inl) kk (v (Sum.inr ())), t ∘ Sum.inl) ∈
          𝒜 l (t ∘ Sum.inr ∘ finSumFinEquiv ∘ Sum.inl)) :=
      ((h𝒜 l).comap g e).congr fun v t => by rw [hupdate]; rfl
    have hx : MixedPred (O := O) (J := L) (P := P) S (I := X ⊕ Unit) (R := R)
        (fun v _ => v (Sum.inr ()) = (v ∘ Sum.inl) (Sum.inr ())) :=
      MixedPred.eq_vf (Sum.inr ()) (Sum.inl (Sum.inr ()))
    have ht (i : Fin M) : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := R)
        (fun v t => truncRV O ρ (v (Sum.inr ()) - c i (v ∘ Sum.inl)) =
          (t (.inr (finSumFinEquiv (.inr (finProdFinEquiv (i, 0))))),
            t (.inr (finSumFinEquiv (.inr (finProdFinEquiv (i, 1))))))) :=
      frozen_mixedPred_trunc_sub hF hρ hx ((hc i).comap (Sum.map Sum.inl id) Empty.elim) _ _
    exact (hH.comap id Sum.inl).and
      ((hw.and (MixedPred.iInter ht)).exists_vf.congr fun v t =>
        ⟨fun ⟨z, hz⟩ => ⟨z (), hz⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The targets stay invariant at a radius controlling the variation of the centres. -/
private theorem frozenTarget_invariant {ι : Type} {p : ι → ℕ} {kk : Fin (n + 1)} {ρ ρ₁ : K}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {c : Fin M → (Fin (n + 1) → K) → K}
    {𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hInv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber H t))
    (h𝒜i : ∀ l w, 𝒜 l w ∈ invClass O (O.valuation ρ) H)
    (hρ0 : ρ ≠ 0) (hρ₁0 : ρ₁ ≠ 0) (hρ₁le : O.valuation ρ₁ ≤ O.valuation ρ)
    (hClose : ∀ y ∈ H, ∀ b : Fin (n + 1) → K, (b, y.2) ∈ H →
      (∀ i, O.valuation (b i - y.1 i) < O.valuation ρ₁) →
      ∀ j, SameClass O (O.valuation ρ) (c j y.1) (c j b)) :
    ∀ l w, frozenTarget O kk ρ H c 𝒜 l w ∈ invClass O (O.valuation ρ₁) H := by
  have hρv : O.valuation ρ ≠ 0 := (Valuation.ne_zero_iff _).2 hρ0
  have hρ₁v : O.valuation ρ₁ ≠ 0 := (Valuation.ne_zero_iff _).2 hρ₁0
  intro l w
  have hsub : frozenTarget O kk ρ H c 𝒜 l w ⊆ H := by
    rcases l with u | (⟨i, j⟩ | l)
    · exact subset_rfl
    · exact fun _ hy => hy.1
    · exact fun _ hy => hy.1
  refine ⟨hsub, fun t => (isInvariant_const_iff hρ₁v).mpr fun a ha b hb => ?_⟩
  have haH : (a, t) ∈ H := hsub ha
  have hb₀ (i : Fin (n + 1)) : O.valuation (b i - a i) < O.valuation ρ₁ :=
    mem_openPolydisc.mp hb i
  have hbH : (b, t) ∈ H := (isInvariant_const_iff hρv).mp (hInv t) a haH
    (mem_openPolydisc.mpr fun i => (hb₀ i).trans_le hρ₁le)
  have hcent (i : Fin M) : O.valuation (c i b - c i a) < O.valuation ρ :=
    (sameClass_iff hρv).mp (hClose (a, t) haH b hbH hb₀ i).symm
  rcases l with u | (⟨i, j⟩ | l)
  · exact hbH
  · have hj : O.valuation
        (j.elim 0 (fun j => c j b) - j.elim 0 (fun j => c j a)) < O.valuation ρ := by
      cases j with
      | none => simpa using (zero_lt_iff.mpr hρv)
      | some j => exact hcent j
    have he : c i b - j.elim 0 (fun j => c j b) =
        (c i a - j.elim 0 (fun j => c j a)) +
        ((c i b - c i a) - (j.elim 0 (fun j => c j b) - j.elim 0 (fun j => c j a))) := by
      ring
    refine ⟨hbH, ?_⟩
    rw [he, Section4.truncRV_add_of_lt (O.valuation.map_sub_lt (hcent i) hj)]
    exact ha.2
  · obtain ⟨-, x, hx, hℓ⟩ := ha
    let x' := x + (b kk - a kk)
    have hx' : (Function.update b kk x', t) ∈ 𝒜 l (w ∘ finSumFinEquiv ∘ Sum.inl) := by
      refine (isInvariant_const_iff hρv).mp ((h𝒜i l _).2 t) _ hx
        (mem_openPolydisc.mpr fun i => ?_)
      by_cases hi : i = kk
      · subst i
        simpa [x'] using (hb₀ kk).trans_le hρ₁le
      · simpa [Function.update_of_ne hi] using (hb₀ i).trans_le hρ₁le
    refine ⟨hbH, x', hx', fun i => ?_⟩
    have he : x' - c i b = (x - c i a) + ((b kk - a kk) - (c i b - c i a)) := by
      dsimp [x']
      ring
    rw [he, Section4.truncRV_add_of_lt
      (O.valuation.map_sub_lt ((hb₀ kk).trans_le hρ₁le) (hcent i))]
    exact hℓ i

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The targets for the tail chain read coordinates through the head only by leading terms. -/
private theorem frozenTarget_cylindrical {ι : Type} {p : ι → ℕ} {kk : Fin (n + 1)} {ρ : K}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {c : Fin M → (Fin (n + 1) → K) → K}
    {𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hHpb : rvHull O H = H)
    (hTail : ∀ j a b, (∀ i, kk.val < i.val → a i = b i) → c j a = c j b)
    (h𝒜cyl : ∀ l w, CylindricalBelow kk.val (𝒜 l w)) :
    ∀ l w, CylindricalBelow (kk.val + 1) (frozenTarget O kk ρ H c 𝒜 l w) := by
  intro l w y hy z hlow hhigh ht
  have hH' (hyH : y ∈ H) : z ∈ H := by
    rw [← hHpb]
    refine ⟨y, hyH, Prod.ext (funext fun i => ?_) ht.symm⟩
    rcases lt_or_ge i.val (kk.val + 1) with hi | hi
    · exact (hlow i hi).symm
    · exact congrArg (rv O) (hhigh i hi).symm
  have hc' (i : Fin M) : c i z.1 = c i y.1 := hTail i _ _ hhigh
  rcases l with u | (⟨i, j⟩ | l)
  · exact hH' hy
  · refine ⟨hH' hy.1, ?_⟩
    rw [hc' i]
    cases j with
    | none => exact hy.2
    | some j => simpa only [Option.elim, hc' j] using hy.2
  · obtain ⟨hyH, x, hx, hℓ⟩ := hy
    refine ⟨hH' hyH, x, h𝒜cyl l _ _ hx _ ?_ ?_ ht, fun i => ?_⟩
    · intro i hi
      have hin : i ≠ kk := fun h => by subst i; exact (lt_irrefl _ hi)
      simpa only [Function.update_of_ne hin] using hlow i (hi.trans (Nat.lt_succ_self _))
    · intro i hi
      by_cases hin : i = kk
      · subst i
        simp
      · have hgt : kk.val + 1 ≤ i.val :=
          Nat.succ_le_iff.mpr (lt_of_le_of_ne hi fun eq => hin (Fin.ext eq.symm))
        simpa only [Function.update_of_ne hin] using hhigh i hgt
    · rw [hc' i]
      exact hℓ i

end FrozenTargets

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- If every label fiber has pullback image, equal image polydiscs give equal input labels. -/
private theorem label_eq_of_image_rvHull {n r r' : ℕ} {V : Type*}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (hf : InjOn f H) {label : (Fin (n + 1) → K) × (Fin r → RV0 O) → V}
    (hlabel : ∀ ℓ, rvHull O (f '' {y ∈ H | label y = ℓ}) = f '' {y ∈ H | label y = ℓ})
    {y y'} (hy : y ∈ H) (hy' : y' ∈ H)
    (hpoly : polydiscRVMap O (f y') = polydiscRVMap O (f y)) : label y' = label y := by
  obtain ⟨z, hz, he⟩ := (hlabel (label y)).le ⟨f y, ⟨y, ⟨hy, rfl⟩, rfl⟩, hpoly.symm⟩
  exact (hf hz.1 hy' he) ▸ hz.2

/-- Precomposing a definable field-valued center with a definable field-tuple map is definable. -/
private theorem mixedPred_center_comp {S : SortedSubstructure M₀} {n r : ℕ}
    {c : (Fin (n + 1) → K) → K}
    {G : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K)}
    (hc : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Empty)
      (fun v _ => v (Sum.inr ()) = c (v ∘ Sum.inl)))
    (hG : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r)
      (fun v t => G (v ∘ Sum.inl, t) = v ∘ Sum.inr)) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
      (fun v t => v (Sum.inr ()) = c (G (v ∘ Sum.inl, t))) := by
  refine (Section4.mixedPred_comp_tuple_maps_with_labels (f := fun v t => G (v, t))
    (g := fun a (_ : Unit) => c a) (hG.congr (fun _ _ => eq_comm)) (hc.congr ?_)).congr ?_
  · exact fun _ _ => ⟨fun h => funext fun j => by cases j; exact h, fun h => congrFun h ()⟩
  · exact fun _ _ => ⟨fun h => congrFun h (), fun h => funext fun j => by cases j; exact h⟩

/-- The tail inverse transports the continuous centers to the chain image, where their labels
and the labels of their differences are constant on each `RV`-polydisc. -/
private theorem exists_frozen_transported_centers (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {n r r' M : ℕ}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hHi : IsProperInvariant O H) (hHdb : IsDoublyBoundedVF O (Prod.fst '' H))
    (hHpb : rvHull O H = H) (kk : Fin (n + 1)) {d : K}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (hf : IsSpecialCovariantFor S .proper (FrozenGood (kk.val + 1)) H 𝒞 f)
    (hτ : ∃ τ : {i : Fin (n + 1) // i.val < kk.val + 1} → Fin r', ∀ y ∈ H, ∀ i,
      (f y).2 (τ i) = rv O (y.1 i.1))
    {c : Fin M → (Fin (n + 1) → K) → K}
    (hc : ∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Empty)
      (fun v _ => v (Sum.inr ()) = c j (v ∘ Sum.inl)))
    (htail : ∀ j a b, (∀ i : Fin (n + 1), kk.val < i.val → a i = b i) → c j a = c j b)
    (hcont : ∀ j, ContinuousOn (c j) (Prod.fst '' H))
    (hpair : ∀ i j ℓ, rvHull O (f '' {y ∈ H | truncRV O d (c i y.1 - c j y.1) = ℓ}) =
      f '' {y ∈ H | truncRV O d (c i y.1 - c j y.1) = ℓ})
    (hzero : ∀ i ℓ, rvHull O (f '' {y ∈ H | truncRV O d (c i y.1) = ℓ}) =
      f '' {y ∈ H | truncRV O d (c i y.1) = ℓ}) :
    ∃ ĉ : Fin M → (Fin (n + 1) → K) × (Fin r' → RV0 O) → K,
      (∀ y ∈ H, ∀ j, ĉ j (f y) = c j y.1) ∧
      (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r')
        (fun v t => v (Sum.inr ()) = ĉ j (v ∘ Sum.inl, t))) ∧
      (∀ j y y', (∀ i : Fin (n + 1), kk < i → y.1 i = y'.1 i) →
        y.2 = y'.2 → ĉ j y = ĉ j y') ∧
      (∀ j t, ContinuousOn (fun a => ĉ j (a, t)) (vfFiber (f '' H) t)) ∧
      CentersRVConst d ĉ (f '' H) := by
  obtain ⟨G, hGleft, hGtail, hGdef, hGcont⟩ :=
    IntegrationTCVF.Section4.exists_tailInverse I hH hHi hHdb hHpb hf hτ
  let ĉ j y := c j (G y)
  have hleft y (hy : y ∈ H) j : ĉ j (f y) = c j y.1 := congrArg (c j) (hGleft y hy)
  refine ⟨ĉ, hleft, fun j => mixedPred_center_comp (hc j) hGdef, ?_, ?_, ?_⟩
  · exact fun j y y' ht hr => htail j (G y) (G y') fun i hi => hGtail y y' ht hr i hi
  · intro j t
    refine (hcont j).comp (hGcont t) ?_
    rintro a ⟨y, hy, he⟩
    exact ⟨y, hy, (hGleft y hy).symm.trans (congrArg G he)⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hpoly i j
    simp only [hleft _ hy, hleft _ hy']
    have hinj := IsSpecialCovariant.injOn (IsSpecialCovariantFor.toSpecial hf)
    exact ⟨label_eq_of_image_rvHull hinj (hpair i j) hy hy' hpoly,
      label_eq_of_image_rvHull hinj (hzero i) hy hy' hpoly⟩

/-- Pullback images of all head-label patterns ensure that the target image is decided by
its image polydisc and the labels relative to the transported centers. -/
private theorem frozen_image_isCenterPullback {S : SortedSubstructure M₀} {n r r' M : ℕ}
    {H B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (kk : Fin (n + 1)) {d : K}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (hf : IsSpecialCovariantFor S .proper (FrozenGood (kk.val + 1)) H 𝒞 f) (hB : B ⊆ H)
    {c : Fin M → (Fin (n + 1) → K) → K}
    {ĉ : Fin M → (Fin (n + 1) → K) × (Fin r' → RV0 O) → K}
    (hleft : ∀ y ∈ H, ∀ j, ĉ j (f y) = c j y.1)
    (hdecide : ∀ (y : (Fin (n + 1) → K) × (Fin r → RV0 O)) x x',
      (∀ j, truncRV O d (x - c j y.1) = truncRV O d (x' - c j y.1)) →
      ((Function.update y.1 kk x, y.2) ∈ B ↔ (Function.update y.1 kk x', y.2) ∈ B))
    (hpattern : ∀ ℓ : Fin M → RV0 O × RV0 O,
      rvHull O (f '' {y ∈ H | ∃ x, (Function.update y.1 kk x, y.2) ∈ B ∧
        ∀ j, truncRV O d (x - c j y.1) = ℓ j}) =
      f '' {y ∈ H | ∃ x, (Function.update y.1 kk x, y.2) ∈ B ∧
        ∀ j, truncRV O d (x - c j y.1) = ℓ j}) :
    IsCenterPullback kk d ĉ (f '' B) := by
  rintro _ ⟨p, hp, rfl⟩ q' hpoly hlab
  let ℓ j := truncRV O d (p.1 kk - c j p.1)
  have hpH := hB hp
  have hkeep y (hy : y ∈ H) : (f y).1 kk = y.1 kk :=
    (IsSpecialCovariantFor.frozen_agree hf).1 y hy kk (Nat.lt_succ_self _)
  obtain ⟨q, ⟨hqH, x, hx, hxlab⟩, rfl⟩ := (hpattern ℓ).le
    ⟨f p, ⟨p, ⟨hpH, p.1 kk, by simpa only [Function.update_eq_self, Prod.eta] using hp,
      fun _ => rfl⟩, rfl⟩, hpoly.symm⟩
  have hqx j : truncRV O d (q.1 kk - c j q.1) = truncRV O d (x - c j q.1) := by
    rw [hxlab j]
    simpa only [hkeep _ hqH, hkeep _ hpH, hleft _ hqH, hleft _ hpH] using hlab j
  refine ⟨q, ?_, rfl⟩
  simpa only [Function.update_eq_self, Prod.eta] using (hdecide q (q.1 kk) x hqx).mpr hx

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Every invariant subset at radius `α` is invariant at any smaller radius `β`. -/
private theorem invClass_mono_radius {n r : ℕ} {α β : O.ValueGroup}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (hβα : β ≤ α) :
    invClass O α H ⊆ invClass O β H :=
  fun _ hB => ⟨hB.1, fun t => IsInvariant.mono (hB.2 t) (fun _ => hβα)⟩

/-- Composing the tail and head chains preserves the class transport and the recorded
leading terms below the head. -/
private theorem frozen_chain_comp {S : SortedSubstructure M₀} {n r r' r'' : ℕ}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} {k : ℕ}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    {g : (Fin (n + 1) → K) × (Fin r' → RV0 O) → (Fin (n + 1) → K) × (Fin r'' → RV0 O)}
    {α β γ δ : O.ValueGroup} (hβα : β ≤ α)
    (hf : IsSpecialCovariantFor S .proper (FrozenGood (k + 1)) H (invClass O β H) f)
    (hg : IsSpecialCovariantFor S .proper (FrozenGood k) (f '' H) (invClass O γ (f '' H)) g)
    (hfmap : ∀ B ∈ invClass O β H, f '' B ∈ invClass O γ (f '' H))
    (hgmap : ∀ B ∈ invClass O γ (f '' H), g '' B ∈ invClass O δ (g '' (f '' H)))
    (hτ : ∃ τ : {i : Fin (n + 1) // i.val < k + 1} → Fin r',
      ∀ y ∈ H, ∀ i, (f y).2 (τ i) = rv O (y.1 i.1)) :
    IsSpecialCovariantFor S .proper (FrozenGood k) H (invClass O α H) (g ∘ f) ∧
      (∀ B ∈ invClass O α H, (g ∘ f) '' B ∈ invClass O δ ((g ∘ f) '' H)) ∧
      (∃ τ : {i : Fin (n + 1) // i.val < k} → Fin r'', ∀ y ∈ H, ∀ i,
        ((g ∘ f) y).2 (τ i) = rv O (y.1 i.1)) := by
  have hmap : ∀ B ∈ invClass O α H, f '' B ∈ invClass O γ (f '' H) :=
    fun B hB => hfmap B (invClass_mono_radius hβα hB)
  refine ⟨.comp ?_ hg (fun B hB _ => hmap B hB), ?_, ?_⟩
  · exact IsSpecialCovariantFor.mono_class
      (IsSpecialCovariantFor.mono_good hf fun _ _ _ h => ⟨Centripetal.FrozenBelow.mono h.1, h.2⟩)
      (invClass_mono_radius hβα)
  · intro B hB
    simpa only [Set.image_comp] using hgmap _ (hmap B hB)
  · obtain ⟨τ, hτ⟩ := hτ
    obtain ⟨σ, hσ⟩ := IsSpecialCovariantFor.exists_rvIndex hg
    let liftIndex (i : {i : Fin (n + 1) // i.val < k}) :
        {i : Fin (n + 1) // i.val < k + 1} := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    refine ⟨σ ∘ τ ∘ liftIndex, fun y hy i => ?_⟩
    exact (congrFun (hσ (f y) ⟨y, hy, rfl⟩) (τ (liftIndex i))).trans (hτ y hy (liftIndex i))

/-- **`P(k)`**, by downward induction on `k` (`j + k = n + 1`). -/
theorem exists_frozen_chain (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S) {n r : ℕ}
    {H : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    (hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ H))
    (hHi : IsProperInvariant O H) (hHdb : IsDoublyBoundedVF O (Prod.fst '' H))
    (hHpb : rvHull O H = H) :
    ∀ j k : ℕ, j + k = n + 1 → ∀ ρ : K, ρ ∈ S.carrier .vf → ρ ≠ 0 →
      (∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ) (vfFiber H t)) →
      (∀ y ∈ H, ∀ i, O.valuation ρ ≤ O.valuation (y.1 i)) →
      ∀ {ι : Type} [Finite ι] {p : ι → ℕ}
        (𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set ((Fin (n + 1) → K) × (Fin r → RV0 O))),
        (∀ l, MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1)) (R := Fin r ⊕ Fin (p l))
          (fun v t => (v, t ∘ Sum.inl) ∈ 𝒜 l (t ∘ Sum.inr))) →
        (∀ l w, 𝒜 l w ∈ invClass O (O.valuation ρ) H) →
        (∀ l w, CylindricalBelow k (𝒜 l w)) →
        ∃ (r' : ℕ)
          (f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O))
          (ρ' : K),
          ρ' ∈ S.carrier .vf ∧ ρ' ≠ 0 ∧ O.valuation ρ' ≤ O.valuation ρ ∧
          IsSpecialCovariantFor S .proper (FrozenGood k) H (invClass O (O.valuation ρ) H) f ∧
          (∀ B ∈ invClass O (O.valuation ρ) H,
            f '' B ∈ invClass O (O.valuation ρ') (f '' H)) ∧
          (∀ y ∈ f '' H, ∀ i, O.valuation ρ' ≤ O.valuation (y.1 i)) ∧
          rvHull O (f '' H) = f '' H ∧
          (∀ l w, rvHull O (f '' 𝒜 l w) = f '' 𝒜 l w) ∧
          (∃ τ : {i : Fin (n + 1) // i.val < k} → Fin r', ∀ y ∈ H, ∀ i,
            (f y).2 (τ i) = rv O (y.1 i.1)) := by
  have hF := I.section2.terms
  intro j
  induction j with
  | zero =>
    intro k hk
    have hk' : k = n + 1 := by omega
    subst k
    intro ρ hρ hρ0 _ hVal ι _ p 𝒜 _ _ h𝒜Cyl
    have hρv : O.valuation ρ ≠ 0 := by simpa using hρ0
    refine ⟨n + 1 + r, regularize O, ρ, hρ, hρ0, le_rfl,
      .regularize _ _ ⟨hHi, hHdb, hHi.doublyBounded⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun B hB => regularize_mem_invClass hρv hVal hB
    · rintro _ ⟨y, hy, rfl⟩ i
      exact hVal y hy i
    · exact rvHull_regularize hHpb
    · intro l w
      exact rvHull_regularize
        (Subset.antisymm (cylindricalBelow_top_iff.mp (h𝒜Cyl l w)) (subset_rvHull O _))
    · exact ⟨fun i => Fin.castAdd r i.1, fun _ _ i => Fin.append_left _ _ i.1⟩
  | succ j ih =>
    intro k hk ρ hρ hρ0 hInv hVal ι _ p 𝒜 h𝒜 h𝒜Inv h𝒜Cyl
    let kk : Fin (n + 1) := ⟨k, by omega⟩
    obtain ⟨M, c, hc, hCont, hTail, hDecide⟩ :=
      exists_frozen_centers I Pin (k := kk) hρ hρ0 hH hInv 𝒜 h𝒜 h𝒜Inv h𝒜Cyl
    obtain ⟨ρ₁, hρ₁, hρ₁0, hρ₁le, hClose⟩ :=
      exists_frozen_center_radius I pts hH hHi hρ hρ0 hInv hc hCont
    have hH₁ : H ∈ invClass O (O.valuation ρ₁) H :=
      invClass_mono_radius hρ₁le (show H ∈ invClass O (O.valuation ρ) H from ⟨Subset.rfl, hInv⟩)
    obtain ⟨r₁, f, ρ₂, hρ₂, hρ₂0, hρ₂le, hf, hfMap, hfVal, _, hfNew, hτ⟩ :=
      ih (k + 1) (by omega) ρ₁ hρ₁ hρ₁0 hH₁.2 (fun y hy i => hρ₁le.trans (hVal y hy i))
        (frozenTarget O kk ρ H c 𝒜) (frozenTarget_definable hF hH hρ hc h𝒜)
        (frozenTarget_invariant hInv h𝒜Inv hρ0 hρ₁0 hρ₁le hClose)
        (frozenTarget_cylindrical hHpb hTail h𝒜Cyl)
    obtain ⟨hfPb, hLabels, hPattern⟩ := frozenTarget_image_pullbacks f hfNew
    have hZero i ℓ : rvHull O (f '' {y ∈ H | truncRV O ρ (c i y.1) = ℓ}) =
        f '' {y ∈ H | truncRV O ρ (c i y.1) = ℓ} := by
      simpa only [frozenLabelTarget, Option.elim_none, sub_zero] using hLabels i none ℓ
    let A := f '' H
    have hfSpecial := IsSpecialCovariantFor.toSpecial hf
    have hA := mixedPred_image (IsSpecialCovariant.mixedPred_graph hF hfSpecial hH)
    obtain ⟨hAi, hAdb⟩ := IsSpecialCovariant.isProperInvariant_image I hfSpecial hHi hHdb
    obtain ⟨ĉ, hĉleft, hĉ, hĉTail, hĉCont, hĉLabels⟩ :=
      exists_frozen_transported_centers I hH hHi hHdb hHpb kk hf hτ hc hTail hCont
        (fun i j => hLabels i (some j)) hZero
    have hAPullback l w : IsCenterPullback kk ρ ĉ (f '' 𝒜 l w) :=
      frozen_image_isCenterPullback kk hf (h𝒜Inv l w).1 hĉleft (hDecide l w) (hPattern l w)
    obtain ⟨r₂, g, ρ₃, hg, hρ₃, hρ₃0, hρ₃le, hgMap, hgVal, hgPb, hgTarget, _⟩ :=
      IntegrationTCVF.Section4.exists_center_chain I pts kk hρ hρ0 M A ρ₂ ĉ hA hAi hAdb hfPb
        hρ₂ hρ₂0 (hρ₂le.trans hρ₁le) (hfMap H hH₁).2 hfVal hĉ hĉTail hĉCont hĉLabels
    obtain ⟨hgf, hgfMap, hgfτ⟩ := frozen_chain_comp hρ₁le hf hg hfMap hgMap hτ
    refine ⟨r₂, g ∘ f, ρ₃, hρ₃, hρ₃0, hρ₃le.trans (hρ₂le.trans hρ₁le), hgf,
      hgfMap, ?_, ?_, ?_, hgfτ⟩
    · simpa only [Set.image_comp] using hgVal
    · simpa only [Set.image_comp] using hgPb
    · intro l w
      simpa only [Set.image_comp] using
        hgTarget _ (image_mono (h𝒜Inv l w).1) (hAPullback l w)

end IntegrationTCVF.Section4
