module

public import TCVFSection4.ProperCovariance
public import TCVFSection4.Radii

/-!
# Lemma 4.5 · Criteria for proper covariance

Both criteria use `CovarianceInputs` and require proper invariant sets `A` and `B` with
`f '' A = B`. The source `A` and the graph of the total ambient map `f` are definable
with ambient parameters, with `MapDefinable f` expressing the graph condition.
Every field fiber map is continuous on its open domain.

`isProperCovariant_of_continuous` obtains proper covariance on `A` when the fiber ranges
are clopen. It uses `exists_uniform_radius` first to make the ranges invariant at a
common radius, then to find a common radius for polydiscs contained in the fiber domains
whose images each lie in one target class. The domains are closed because the open domains
over a fixed source `RV` tuple partition its closed field fiber.

`isProperCovariant_of_bijective` uses injectivity on `A` and openness of the fiber ranges.
For a fixed target `RV` tuple, those ranges partition the corresponding closed field
fiber of `B` into open sets, so each range is closed as well.
-/

public section

noncomputable section

/-!
## Lemma 4.3 · Proper invariance and clopen fibers

Lemma 4.3: let `A ⊆ VF^n × RV^m` be definable with `A_VF` bounded and `A_RV` doubly bounded. Then
`A` is proper invariant exactly when it is clopen, i.e. every `VF`-fiber `A_t` is open and closed
(`isProperInvariant_iff_isClopen`).

As in the paper: an invariant fiber is a union of open polydiscs of a fixed radius, and so is its
complement. Conversely, if every fiber is open, the largest radius `p(a, t)` of an open polydisc
around `a` inside `A_t` is a definable `𝔬`-partition of `A` (`exists_definable_oPartition`), and
since the fibers are also closed, Lemma 2.35 bounds `p(A)` away from `∞`: one radius serves for all
fibers. Definability of `A` is with parameters.
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder FirstOrder.Language Set Filter
  Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

/-- A neighbourhood of a point of `VF^n` contains an open polydisc around it. -/
theorem exists_openPolydisc_subset_of_mem_nhds {n : ℕ} {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) {D : Set (Fin n → K)} {a : Fin n → K} (hmem : D ∈ 𝓝 a) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ openPolydisc O a γ ⊆ D := by
  have : OrderTopology K := ⟨rfl⟩
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, -, t, ht, hsub⟩ := hmem
  have hε : ∀ i, ∃ ε : O.ValueGroup, ε ≠ 0 ∧ {y | O.valuation (y - a i) < ε} ⊆ t i := fun i =>
    (nhds_hasBasis_openDisc hO.out hc0 hc (a i)).mem_iff.mp (ht i)
  choose ε hε0 hεt using hε
  classical
  let S : Finset O.ValueGroup := insert 1 (Finset.univ.image ε)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, ?_, fun x hx => hsub fun i _ => hεt i ?_⟩
  · have hmem := S.min'_mem hSne
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with h | ⟨i, h⟩
    · rw [h]
      exact one_ne_zero
    · rw [← h]
      exact hε0 i
  · exact lt_of_lt_of_le (hx i) (S.min'_le _ (by simp [S]))

/-- An open set of `VF^n` contains an open polydisc around each of its points. -/
theorem exists_openPolydisc_subset {n : ℕ} {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {D : Set (Fin n → K)} (hD : IsOpen D) {a : Fin n → K} (ha : a ∈ D) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ openPolydisc O a γ ⊆ D :=
  exists_openPolydisc_subset_of_mem_nhds hc0 hc (hD.mem_nhds ha)

/-- Open polydiscs of finite radius are open. -/
theorem isOpen_openPolydisc {n : ℕ} {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (a : Fin n → K) {γ : O.ValueGroup} (hγ : γ ≠ 0) : IsOpen (openPolydisc O a γ) := by
  have : OrderTopology K := ⟨rfl⟩
  rw [openPolydisc_eq_pi]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_openDisc hO.out hc0 hc (a i) hγ

variable {F : OrderedFieldTerms L}

/-- `𝔬(a, v(z)) ⊆ C_t` is definable in `(a, z, t)`. -/
theorem mixedPred_polydisc_subset (I : CovarianceInputs (L := L) O P F)
    {k l : ℕ}
    {C : Set ((Fin k → K) × (Fin l → RV0 O))} (hC : MixedPred ⊤ₛ (fun v t => (v, t) ∈ C)) :
    MixedPred ⊤ₛ (I := Fin k ⊕ Unit) (R := Fin l) (fun v t =>
      openPolydisc O (v ∘ Sum.inl) (O.valuation (v (Sum.inr ()))) ⊆ vfFiber C t) := by
  have hF := I.section2.terms
  have h1 : MixedPred ⊤ₛ (I := (Fin k ⊕ Unit) ⊕ Fin k) (R := Fin l) (fun v t =>
      (∀ i : Fin k, O.valuation (v (Sum.inr i) - v (Sum.inl (Sum.inl i))) <
        O.valuation (v (Sum.inl (Sum.inr ())))) → (v ∘ Sum.inr, t) ∈ C) :=
    (MixedPred.iInter fun i => mixedPred_val_sub_lt_val hF I.section2.curve _ _ _).imp
      (hC.comap Sum.inr id)
  refine h1.forall_vf.congr fun v t => ?_
  exact ⟨fun h x hx => h x fun i => hx i, fun h x hx => h fun i => hx i⟩

/-- **One radius for all fibers.** Let `C ⊆ VF^k × RV^l` have positive field arity, be definable
with ambient parameters, and have closed field fibers, bounded `C_VF`, and doubly bounded
`C_RV`. For each `t`, the test `Φ t` on all subsets of `VF^k` is closed under arbitrary subsets
of good sets and under unions of good open polydiscs with a common center. On open polydiscs
the test is definable with ambient parameters in the center, a field representative of the
radius, and `t`. Each `(a, t) ∈ C` has a good open polydisc of nonzero radius centered at `a`,
and every good set `D` containing `a` is contained in `C_t`. Then one nonzero radius `γ` gives
`Φ t (𝔬(a, γ))` at every `(a, t) ∈ C`. Lemma 2.35 bounds the maximal radii supplied by
`exists_definable_oPartition` away from `∞`. -/
theorem exists_uniform_radius (I : CovarianceInputs (L := L) O P F)
    {k l : ℕ} [NeZero k]
    {C : Set ((Fin k → K) × (Fin l → RV0 O))} (hC : MixedPred ⊤ₛ (fun v t => (v, t) ∈ C))
    (hclosed : ∀ t, IsClosed (vfFiber C t)) (hbd : IsBoundedVF O (Prod.fst '' C))
    (hdb : IsDoublyBoundedRV O (Prod.snd '' C))
    (Φ : (Fin l → RV0 O) → Set (Fin k → K) → Prop)
    (hanti : ∀ t D D', Φ t D → D' ⊆ D → Φ t D')
    (hunion : ∀ t a (G : Set O.ValueGroup), (∀ γ ∈ G, Φ t (openPolydisc O a γ)) →
      Φ t (⋃ γ ∈ G, openPolydisc O a γ))
    (hdef : MixedPred ⊤ₛ (I := Fin k ⊕ Unit) (fun v t =>
      Φ t (openPolydisc O (v ∘ Sum.inl) (O.valuation (v (Sum.inr ()))))))
    (hloc : ∀ x ∈ C, ∃ γ ≠ 0, Φ x.2 (openPolydisc O x.1 γ))
    (hΦC : ∀ x ∈ C, ∀ D, Φ x.2 D → x.1 ∈ D → D ⊆ vfFiber C x.2) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x ∈ C, Φ x.2 (openPolydisc O x.1 γ) := by
  have hF := I.section2.terms
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F hF I.section2.omin hx) hc0 hc
  have hbF : ∀ t, IsBoundedVF O (vfFiber C t) := by
    intro t
    obtain ⟨β, hβ, hβb⟩ := (isBoundedVF_iff _).mp hbd
    exact (isBoundedVF_iff _).mpr ⟨β, hβ, fun a ha i => hβb a ⟨(a, t), ha, rfl⟩ i⟩
  obtain ⟨p, hp, hpdef, hpmax⟩ := exists_definable_oPartition hF I.holly C hC Φ hanti hunion hdef
    hloc hbF hΦC
  obtain ⟨γ, hγ, hγb⟩ := I.partition_bound C p hp hpdef
    (fun t _ => ⟨hclosed t, hbF t⟩) (by convert hdb using 2; ext t; simp [eq_comm])
  refine ⟨γ, hγ, fun x hx => hanti _ _ _ (hpmax x hx).1.2.2 (openPolydisc_mono x.1 ?_)⟩
  exact (hγb _ ⟨x, hx, rfl⟩ ()).1

/-- **Lemma 4.3.** Let `A ⊆ VF^n × RV^m` be definable (with parameters), `A_VF` bounded and `A_RV`
doubly bounded. Then `A` is proper invariant if and only if every `VF`-fiber `A_t` is clopen. -/
theorem isProperInvariant_iff_isClopen (I : CovarianceInputs (L := L) O P F)
    {n m : ℕ}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A))
    (hb : IsBoundedVF O (Prod.fst '' A)) (hdb : IsDoublyBoundedRV O (Prod.snd '' A)) :
    IsProperInvariant O A ↔ ∀ t, IsClopen (vfFiber A t) := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  constructor
  · rintro ⟨-, -, γ, hγ, hinv⟩ t
    exact ⟨(hinv t).isClosed hO.out hc0 hc hγ, (hinv t).isOpen hO.out hc0 hc hγ⟩
  intro hclopen
  refine ⟨hb, hdb, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no field coordinates: invariance is vacuous
    refine ⟨1, one_ne_zero, fun t => isInvariant_iff.mpr fun a b _ => ?_⟩
    rw [Subsingleton.elim a b]
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨γ, hγ, hγA⟩ := IntegrationTCVF.Section4.exists_uniform_radius I hA
    (fun t => (hclopen t).isClosed) hb hdb
    (fun t D => D ⊆ vfFiber A t) (fun t D D' hD hD' => hD'.trans hD)
    (fun t a G hG => iUnion₂_subset fun γ hγ => hG γ hγ)
    (IntegrationTCVF.Section4.mixedPred_polydisc_subset I hA)
    (fun x hx => exists_openPolydisc_subset hc0 hc (hclopen x.2).isOpen hx) (fun x _ D hD _ => hD)
  exact ⟨γ, hγ, fun t => (isInvariant_const_iff hγ).mpr fun a ha => hγA (a, t) ha⟩

end IntegrationTCVF.Section4

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {n n' m m' : ℕ} {F : OrderedFieldTerms L}

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

/-- The domains and ranges of the field fibers of a proper covariant map are clopen. -/
theorem diamond_fibers_clopen (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : IsProperCovariant (L := L) O P A f)
    (s : Fin m → RV0 O) (t : Fin m' → RV0 O) :
    IsClopen (fiberDom A f s t) ∧ IsClopen (fiberRan A f s t) := by
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc₀, hc⟩ := I.section2.nontrivial
  rcases (fiberDom A f s t).eq_empty_or_nonempty with h | h
  · simp [fiberRan, h, isClopen_empty]
  · obtain ⟨α, β, -, -, hrad⟩ := hf.radii
    have hu : Fin.append s t ∈ fiberIndex A f := by simpa [fiberIndex] using h
    obtain ⟨hα, hβ, -, hD, hR⟩ := hrad _ hu
    simp only [leftPart_append, rightPart_append] at hD hR
    exact ⟨⟨hD.isClosed hO.out hc₀ hc hα, hD.isOpen hO.out hc₀ hc hα⟩,
      ⟨hR.isClosed hO.out hc₀ hc hβ, hR.isOpen hO.out hc₀ hc hβ⟩⟩

/-- Membership in the domain of a `VF`-fiber, read through the graph of `f`. -/
theorem mixedPred_fiberDom {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f) :
    MixedPred ⊤ₛ (I := Fin n) (R := Fin (m + m')) (fun v u =>
      v ∈ fiberDom A f (leftPart u) (rightPart u)) := by
  have h : MixedPred ⊤ₛ (I := Fin n ⊕ Fin n') (R := Fin (m + m')) (fun v u =>
      (v ∘ Sum.inl, leftPart u) ∈ A ∧ f (v ∘ Sum.inl, leftPart u) = (v ∘ Sum.inr, rightPart u)) :=
    (hA.comap Sum.inl (Fin.castAdd m')).and
      (hf.comap id (Sum.elim (Fin.castAdd m') (Fin.natAdd m)))
  refine (h.exists_vf (I := Fin n) (Y := Fin n')).congr fun v u => ?_
  constructor
  · rintro ⟨b, hA', hf'⟩
    exact ⟨hA', congrArg Prod.snd hf'⟩
  · rintro ⟨hA', hf'⟩
    refine ⟨(f (v, leftPart u)).1, hA', ?_⟩
    exact Prod.ext rfl hf'

/-- Membership in the range of a `VF`-fiber, read through the graph of `f`. -/
theorem mixedPred_fiberRan {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f) :
    MixedPred ⊤ₛ (I := Fin n') (R := Fin (m + m')) (fun v u =>
      v ∈ fiberRan A f (leftPart u) (rightPart u)) := by
  have h : MixedPred ⊤ₛ (I := Fin n' ⊕ Fin n) (R := Fin (m + m')) (fun v u =>
      (v ∘ Sum.inr, leftPart u) ∈ A ∧ f (v ∘ Sum.inr, leftPart u) = (v ∘ Sum.inl, rightPart u)) :=
    (hA.comap Sum.inr (Fin.castAdd m')).and
      (hf.comap (Sum.elim Sum.inr Sum.inl) (Sum.elim (Fin.castAdd m') (Fin.natAdd m)))
  refine (h.exists_vf (I := Fin n') (Y := Fin n)).congr fun v u => ?_
  constructor
  · rintro ⟨a, hA', hf'⟩
    exact ⟨a, ⟨hA', congrArg Prod.snd hf'⟩, congrArg Prod.fst hf'⟩
  · rintro ⟨a, ⟨hA', hf'⟩, rfl⟩
    exact ⟨a, hA', Prod.ext rfl hf'⟩

/-- `π_β(f(x, s)) = π_β(f(y, s))` coordinatewise is definable in `(x, y, s)`, for `β ∈ |Γ|`. -/
theorem mixedPred_sameClass_image (hF : InterpretsOrderedFieldTerms (A := K) F)
    (H : letI := convexStructure O L; letI := Preorder.topology K; CurveInputs K (convexLanguage L))
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hf : MapDefinable (L := L) (P := P) f) {β : O.ValueGroup} (hβ : β ≠ 0) :
    MixedPred ⊤ₛ (I := Fin n ⊕ Fin n) (R := Fin m) (fun v s => ∀ j,
      SameClass O β ((f (v ∘ Sum.inl, s)).1 j) ((f (v ∘ Sum.inr, s)).1 j)) := by
  let := convexStructure O L
  obtain ⟨c₀, hc₀⟩ := O.valuation_surjective β
  have hv := def_valuation_lt F.toFieldTerms hF.toInterpretsFieldTerms O
  have hD : Def (convexLanguage L) {x : Fin 2 → K | O.valuation (x 0 - x 1) < O.valuation c₀} :=
    def_rel₂ (R := fun a b => O.valuation a < O.valuation b) hv
      (H.isDefTerm_sub (isDefTerm_coord 0) (isDefTerm_coord 1)) (isDefTerm_const c₀)
  have hcls : MixedPred ⊤ₛ (I := (Fin n ⊕ Fin n) ⊕ (Fin n' ⊕ Fin n'))
      (R := Fin m ⊕ (Fin m' ⊕ Fin m')) (fun v _ => ∀ j : Fin n',
        O.valuation (v (Sum.inr (Sum.inl j)) - v (Sum.inr (Sum.inr j))) < O.valuation c₀) :=
    MixedPred.iInter fun j =>
      (mixedPred_of_convex hF hD ![Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)]).congr
        fun _ _ => Iff.rfl
  have hgx := hf.comap (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) :
      Fin n ⊕ Fin n' → (Fin n ⊕ Fin n) ⊕ (Fin n' ⊕ Fin n'))
    (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : Fin m ⊕ Fin m' → Fin m ⊕ (Fin m' ⊕ Fin m'))
  have hgy := hf.comap (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr) :
      Fin n ⊕ Fin n' → (Fin n ⊕ Fin n) ⊕ (Fin n' ⊕ Fin n'))
    (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) : Fin m ⊕ Fin m' → Fin m ⊕ (Fin m' ⊕ Fin m'))
  have hall := (MixedPred.exists_mixed (I := Fin n ⊕ Fin n) (R := Fin m) (Y := Fin n' ⊕ Fin n')
    (Z := Fin m' ⊕ Fin m') (MixedPred.imp hgx (MixedPred.imp hgy hcls)).not).not
  refine hall.congr fun v s => ?_
  simp only [not_exists, not_not]
  constructor
  · intro h j
    have := h (Sum.elim (f (v ∘ Sum.inl, s)).1 (f (v ∘ Sum.inr, s)).1)
      (Sum.elim (f (v ∘ Sum.inl, s)).2 (f (v ∘ Sum.inr, s)).2) rfl rfl j
    exact Or.inl ((this.trans_eq hc₀))
  · intro h w z hx hy j
    have e1 : (f (v ∘ Sum.inl, s)).1 = w ∘ Sum.inl := congrArg Prod.fst hx
    have e2 : (f (v ∘ Sum.inr, s)).1 = w ∘ Sum.inr := congrArg Prod.fst hy
    have := (sameClass_iff hβ).mp (h j)
    rw [e1, e2] at this
    exact this.trans_eq hc₀.symm

/-- A constant radius, as a function of the `VF`-fibers of `f`, has a definable graph. -/
theorem valueGraphDefinable_const {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f)
    (γ : O.ValueGroup) :
    ValueGraphDefinable (L := L) O P (fiberIndex A f) (fun _ => γ) := by
  obtain ⟨c, hc⟩ := O.valuation_surjective γ
  refine valueGraphDefinable_of_mixedPred ?_
  have hidx : MixedPred ⊤ₛ (I := Empty) (R := Fin (m + m' + 1)) (fun _ t =>
      ∃ a : Fin n → K, a ∈ fiberDom A f (leftPart (Fin.init t)) (rightPart (Fin.init t))) := by
    have h := ((mixedPred_fiberDom hA hf).comap (Sum.inr : Fin n → Empty ⊕ Fin n)
      Fin.castSucc).exists_vf (I := Empty) (Y := Fin n)
    exact h.congr fun _ _ => Iff.rfl
  have hval : MixedPred ⊤ₛ (I := Empty) (R := Fin (m + m' + 1)) (fun _ t =>
      unsignedValue O (t (Fin.last _)) = γ) := by
    have h' := ((mixedPred_rv_eq_param (S := ⊤ₛ) (I := Empty ⊕ Empty)
      (R := Fin (m + m' + 1) ⊕ Unit) (Sum.inr ()) (rv O c) (mem_univ _)).and
      (mixedPred_unsignedValue_eq (S := ⊤ₛ) (I := Empty ⊕ Empty) (Sum.inl (Fin.last _))
        (Sum.inr ()))).exists_mixed (I := Empty) (Y := Empty) (Z := Unit)
    refine h'.congr fun v t => ?_
    constructor
    · rintro ⟨-, r, hr, hrv⟩
      simp only [Sum.elim_inl, Sum.elim_inr] at hr hrv
      rw [hrv, hr, unsignedValue_rv, hc]
    · intro ht
      refine ⟨Empty.elim, fun _ => rv O c, rfl, ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, unsignedValue_rv, hc]
      exact ht
  exact (hidx.and hval).congr fun _ _ => Iff.rfl

/-- **Lemma 4.5.** Let `A` and `B` be proper invariant sets with `f '' A = B`. Assume `A` and
the total ambient graph of `f` are definable with ambient parameters. If each field fiber map
is continuous on its open domain and has clopen range, then `f` is proper covariant on `A`. -/
theorem isProperCovariant_of_continuous (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} {B : Set ((Fin n' → K) × (Fin m' → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f)
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O B) (hfB : f '' A = B)
    (hcont : ∀ s s', ContinuousOn (fiberMap f s) (fiberDom A f s s'))
    (hdom : ∀ s s', IsOpen (fiberDom A f s s')) (hran : ∀ s s', IsClopen (fiberRan A f s s')) :
    IsProperCovariant (L := L) O P A f := by
  have hF := I.section2.terms
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hdbB : IsDoublyBoundedRV O (Prod.snd '' (f '' A)) := hfB ▸ hBi.doublyBounded
  have hbB : IsBoundedVF O (Prod.fst '' (f '' A)) := hfB ▸ hBi.bounded
  have hidx := isDoublyBoundedRV_fiberIndex hAi.doublyBounded hdbB
  -- the ranges: one radius `β₀`
  obtain ⟨β₀, hβ₀, hβ₀R⟩ : ∃ β₀ : O.ValueGroup, β₀ ≠ 0 ∧ ∀ s s',
      IsInvariant O (fun _ : Fin n' => β₀) (fiberRan A f s s') := by
    rcases Nat.eq_zero_or_pos n' with rfl | hn'
    · exact ⟨1, one_ne_zero, fun _ _ => isInvariant_iff.mpr fun a b _ => by
        rw [Subsingleton.elim a b]⟩
    have : NeZero n' := ⟨hn'.ne'⟩
    let C : Set ((Fin n' → K) × (Fin (m + m') → RV0 O)) :=
      {x | x.1 ∈ fiberRan A f (leftPart x.2) (rightPart x.2)}
    have hC : MixedPred ⊤ₛ (fun v u => (v, u) ∈ C) := mixedPred_fiberRan hA hf
    obtain ⟨β₀, hβ₀, hβ⟩ := IntegrationTCVF.Section4.exists_uniform_radius I hC
      (fun u => (hran (leftPart u) (rightPart u)).isClosed)
      (by
        obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hbB
        refine (isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩
        rintro b ⟨x, ⟨a, ⟨haA, -⟩, hab⟩, rfl⟩ i
        exact hb _ ⟨_, ⟨_, haA, rfl⟩, hab⟩ i)
      (by
        refine (isDoublyBoundedRV_iff _).mpr ?_
        obtain ⟨γ, hγ, hγb⟩ := (isDoublyBoundedRV_iff _).mp hidx
        refine ⟨γ, hγ, ?_⟩
        rintro u ⟨x, ⟨a, ha, -⟩, rfl⟩ j
        exact hγb _ ⟨a, ha⟩ j)
      (fun u D => D ⊆ vfFiber C u) (fun u D D' hD hD' => hD'.trans hD)
      (fun u a G hG => iUnion₂_subset fun γ hγ => hG γ hγ)
      (IntegrationTCVF.Section4.mixedPred_polydisc_subset I hC)
      (fun x hx => exists_openPolydisc_subset hc0 hc (hran _ _).isOpen hx) (fun x _ D hD _ => hD)
    refine ⟨β₀, hβ₀, fun s s' => (isInvariant_const_iff hβ₀).mpr fun b hb => ?_⟩
    have h := hβ (b, Fin.append s s') (by simpa [C] using hb)
    simpa [C, vfFiber] using h
  -- the domains are closed
  have hdomC : ∀ s s', IsClosed (fiberDom A f s s') := by
    intro s s'
    obtain ⟨γ, hγ, hinv⟩ := hAi.radius
    have hAs : IsClosed (vfFiber A s) := (hinv s).isClosed hO.out hc0 hc hγ
    have hopen : IsOpen (⋃ s'' ∈ ({s'}ᶜ : Set (Fin m' → RV0 O)), fiberDom A f s s'') :=
      isOpen_biUnion fun s'' _ => hdom s s''
    convert hAs.inter hopen.isClosed_compl using 1
    ext a
    constructor
    · rintro ⟨ha, hfa⟩
      refine ⟨ha, fun hmem => ?_⟩
      obtain ⟨s'', hs'', ha''⟩ := mem_iUnion₂.mp hmem
      exact hs'' (ha''.2.symm.trans hfa)
    · rintro ⟨ha, hnot⟩
      refine ⟨ha, by_contra fun hne => hnot (mem_iUnion₂.mpr ⟨(f (a, s)).2, hne, ha, rfl⟩)⟩
  -- the domains: one radius `α₀`
  obtain ⟨α₀, hα₀, hα⟩ : ∃ α₀ : O.ValueGroup, α₀ ≠ 0 ∧ ∀ s s', ∀ a ∈ fiberDom A f s s',
      openPolydisc O a α₀ ⊆ fiberDom A f s s' ∧ ∀ x ∈ openPolydisc O a α₀,
        ∀ y ∈ openPolydisc O a α₀, ∀ j, SameClass O β₀ (fiberMap f s x j) (fiberMap f s y j) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, one_ne_zero, fun s s' a ha => ⟨fun x _ => by rwa [Subsingleton.elim x a],
        fun x _ y _ j => by rw [Subsingleton.elim x y]; exact sameClass_refl _ _⟩⟩
    have : NeZero n := ⟨hn.ne'⟩
    let C : Set ((Fin n → K) × (Fin (m + m') → RV0 O)) :=
      {x | x.1 ∈ fiberDom A f (leftPart x.2) (rightPart x.2)}
    have hC : MixedPred ⊤ₛ (fun v u => (v, u) ∈ C) := mixedPred_fiberDom hA hf
    let Φ : (Fin (m + m') → RV0 O) → Set (Fin n → K) → Prop := fun u D =>
      D ⊆ fiberDom A f (leftPart u) (rightPart u) ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ j,
        SameClass O β₀ (fiberMap f (leftPart u) x j) (fiberMap f (leftPart u) y j)
    obtain ⟨c₀, hc₀⟩ := O.valuation_surjective β₀
    have hdef : MixedPred ⊤ₛ (I := Fin n ⊕ Unit) (fun v u =>
        Φ u (openPolydisc O (v ∘ Sum.inl) (O.valuation (v (Sum.inr ()))))) := by
      have h2 : MixedPred ⊤ₛ (I := (Fin n ⊕ Unit) ⊕ (Fin n ⊕ Fin n)) (R := Fin (m + m'))
          (fun v u => (∀ i, O.valuation (v (Sum.inr (Sum.inl i)) - v (Sum.inl (Sum.inl i))) <
              O.valuation (v (Sum.inl (Sum.inr ())))) →
            (∀ i, O.valuation (v (Sum.inr (Sum.inr i)) - v (Sum.inl (Sum.inl i))) <
              O.valuation (v (Sum.inl (Sum.inr ())))) →
            ∀ j, SameClass O β₀ ((f (v ∘ Sum.inr ∘ Sum.inl, leftPart u)).1 j)
              ((f (v ∘ Sum.inr ∘ Sum.inr, leftPart u)).1 j)) :=
        (MixedPred.iInter fun i => mixedPred_val_sub_lt_val hF I.section2.curve _ _ _).imp
          ((MixedPred.iInter fun i => mixedPred_val_sub_lt_val hF I.section2.curve _ _ _).imp
            ((mixedPred_sameClass_image hF I.section2.curve hf hβ₀).comap Sum.inr
              (Fin.castAdd m')))
      refine ((IntegrationTCVF.Section4.mixedPred_polydisc_subset I hC).and
        (h2.forall_vf (I := Fin n ⊕ Unit) (Y := Fin n ⊕ Fin n))).congr fun v u => ?_
      refine and_congr Iff.rfl ⟨fun h x hx y hy j => ?_, fun h w hx hy j => ?_⟩
      · exact h (Sum.elim x y) (fun i => hx i) (fun i => hy i) j
      · exact h _ (fun i => hx i) _ (fun i => hy i) j
    obtain ⟨α₀, hα₀, hα⟩ := IntegrationTCVF.Section4.exists_uniform_radius I hC
      (fun u => hdomC (leftPart u) (rightPart u))
      (by
        obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hAi.bounded
        refine (isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩
        rintro a ⟨x, ⟨haA, -⟩, rfl⟩ i
        exact hb _ ⟨_, haA, rfl⟩ i)
      (by
        refine (isDoublyBoundedRV_iff _).mpr ?_
        obtain ⟨γ, hγ, hγb⟩ := (isDoublyBoundedRV_iff _).mp hidx
        refine ⟨γ, hγ, ?_⟩
        rintro u ⟨x, hx, rfl⟩ j
        exact hγb _ ⟨x.1, hx⟩ j)
      Φ (fun u D D' hD hD' => ⟨hD'.trans hD.1, fun x hx y hy => hD.2 x (hD' hx) y (hD' hy)⟩)
      (fun u a G hG => ⟨iUnion₂_subset fun γ hγ => (hG γ hγ).1, fun x hx y hy j => by
        obtain ⟨γ₁, hγ₁, hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨γ₂, hγ₂, hy⟩ := mem_iUnion₂.mp hy
        rcases le_total γ₁ γ₂ with h | h
        · exact (hG γ₂ hγ₂).2 x (openPolydisc_mono a h hx) y hy j
        · exact (hG γ₁ hγ₁).2 x hx y (openPolydisc_mono a h hy) j⟩)
      hdef
      (fun x hx => by
        -- continuity of the `VF`-fiber at `x.1`
        have hcont' : ContinuousAt (fiberMap f (leftPart x.2)) x.1 :=
          (hcont _ _).continuousAt ((hdom _ _).mem_nhds hx)
        have hW : fiberDom A f (leftPart x.2) (rightPart x.2) ∩
            fiberMap f (leftPart x.2) ⁻¹' openPolydisc O (fiberMap f (leftPart x.2) x.1) β₀ ∈
              𝓝 x.1 :=
          inter_mem ((hdom _ _).mem_nhds hx) (hcont'.preimage_mem_nhds
            ((isOpen_openPolydisc hc0 hc _ hβ₀).mem_nhds (mem_openPolydisc_self hβ₀ _)))
        obtain ⟨γ, hγ, hγW⟩ := exists_openPolydisc_subset_of_mem_nhds hc0 hc hW
        refine ⟨γ, hγ, fun y hy => (hγW hy).1, fun y hy z hz j => ?_⟩
        have hy' := (forall_sameClass_iff hβ₀).mpr ((hγW hy).2) j
        have hz' := (forall_sameClass_iff hβ₀).mpr ((hγW hz).2) j
        exact hy'.symm.trans hz')
      (fun x _ D hD _ => hD.1)
    exact ⟨α₀, hα₀, fun s s' a ha => by
      have := hα (a, Fin.append s s') (by simpa [C] using ha)
      simpa [Φ] using this⟩
  -- proper covariance with constant radii
  refine ⟨hAi.bounded, hbB, hAi.doublyBounded, hdbB, fun _ => α₀, fun _ => β₀,
    valueGraphDefinable_const hA hf α₀, valueGraphDefinable_const hA hf β₀,
    fun u _ => ⟨hα₀, hβ₀, ?_, ?_, hβ₀R _ _⟩⟩
  · intro a ha b hb hab j
    exact (hα _ _ a ha).2 a (mem_openPolydisc_self hα₀ a) b
      ((forall_sameClass_iff hα₀).mp hab) j
  · exact (isInvariant_const_iff hα₀).mpr fun a ha => (hα _ _ a ha).1

/-- **Lemma 4.5**, bijective case. Let `A` and `B` be proper invariant sets with `f '' A = B`
and `f` injective on `A`. Assume `A` and the total ambient graph of `f` are definable with
ambient parameters. If each field fiber map is continuous on its open domain and has open
range, then `f` is proper covariant on `A`. For fixed `s'`, the ranges `ran(f_{(s, s')})`
partition the closed fiber `B_{s'}` into open sets and hence are closed. -/
theorem isProperCovariant_of_bijective (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} {B : Set ((Fin n' → K) × (Fin m' → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f)
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O B) (hfB : f '' A = B)
    (hinj : InjOn f A) (hcont : ∀ s s', ContinuousOn (fiberMap f s) (fiberDom A f s s'))
    (hdom : ∀ s s', IsOpen (fiberDom A f s s')) (hran : ∀ s s', IsOpen (fiberRan A f s s')) :
    IsProperCovariant (L := L) O P A f := by
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  refine IntegrationTCVF.Section4.isProperCovariant_of_continuous I hA hf hAi hBi hfB hcont hdom
    fun s s' => ⟨?_, hran s s'⟩
  obtain ⟨γ, hγ, hinv⟩ := hBi.radius
  have hBs : IsClosed (vfFiber B s') := (hinv s').isClosed hO.out hc0 hc hγ
  have hopen : IsOpen (⋃ s'' ∈ ({s}ᶜ : Set (Fin m → RV0 O)), fiberRan A f s'' s') :=
    isOpen_biUnion fun s'' _ => hran s'' s'
  convert hBs.inter hopen.isClosed_compl using 1
  ext b
  constructor
  · rintro ⟨a, ⟨haA, hfa⟩, rfl⟩
    refine ⟨?_, fun hmem => ?_⟩
    · rw [← hfB]
      exact ⟨(a, s), haA, Prod.ext rfl hfa⟩
    · obtain ⟨s'', hs'', a'', ⟨ha''A, hfa''⟩, hb⟩ := mem_iUnion₂.mp hmem
      have heq : f (a'', s'') = f (a, s) := Prod.ext hb (hfa''.trans hfa.symm)
      exact hs'' (congrArg Prod.snd (hinj ha''A haA heq))
  · rintro ⟨hb, hnot⟩
    rw [← hfB] at hb
    obtain ⟨⟨a, s''⟩, haA, hfa⟩ := hb
    by_cases hs : s'' = s
    · subst hs
      exact ⟨a, ⟨haA, congrArg Prod.snd hfa⟩, congrArg Prod.fst hfa⟩
    · refine absurd ?_ hnot
      have hmem : b ∈ fiberRan A f s'' s' :=
        ⟨a, ⟨haA, congrArg Prod.snd hfa⟩, congrArg Prod.fst hfa⟩
      exact mem_iUnion₂.mpr ⟨s'', hs, hmem⟩

end IntegrationTCVF.Section4

/-!
## Covariance from continuity

A definable function `λ` that is continuous on the clopen, bounded `VF`-fibers of a set `C` with
doubly bounded `RV`-part is uniformly covariant: for every radius `β` there is one radius `α` such
that, within any fiber, points `α`-close have `β`-close images
(`exists_covariance_radius_of_continuousOn`). This is `exists_uniform_radius` (Lemmas 2.35 and
4.3) for the property "`λ` varies by less than `β` on `D`".
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder FirstOrder.Language Set Filter
  Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

/-- **Covariance from continuity**: a definable function continuous on the clopen, bounded
`VF`-fibers of a set with doubly bounded `RV`-part is uniformly covariant. -/
theorem exists_covariance_radius_of_continuousOn (I : CovarianceInputs (L := L) O P F)
    {k l : ℕ} [NeZero k]
    {C : Set ((Fin k → K) × (Fin l → RV0 O))} (hC : MixedPred ⊤ₛ (fun v t => (v, t) ∈ C))
    (hclosed : ∀ t, IsClosed (vfFiber C t)) (hopen : ∀ t, IsOpen (vfFiber C t))
    (hbd : IsBoundedVF O (Prod.fst '' C)) (hdb : IsDoublyBoundedRV O (Prod.snd '' C))
    {g : (Fin k → K) × (Fin l → RV0 O) → K}
    (hg : MixedPred ⊤ₛ (I := Fin k ⊕ Unit) (R := Fin l)
      (fun v t => v (Sum.inr ()) = g (v ∘ Sum.inl, t)))
    (hcont : ∀ t, ContinuousOn (fun a => g (a, t)) (vfFiber C t))
    {β : O.ValueGroup} (hβ : β ≠ 0) :
    ∃ α : O.ValueGroup, α ≠ 0 ∧ ∀ t, ∀ a ∈ vfFiber C t, ∀ b ∈ openPolydisc O a α,
      b ∈ vfFiber C t ∧ SameClass O β (g (a, t)) (g (b, t)) := by
  have hF := I.section2.terms
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  let Φ (t : Fin l → RV0 O) (D : Set (Fin k → K)) : Prop :=
    D ⊆ vfFiber C t ∧ ∀ a ∈ D, ∀ b ∈ D, SameClass O β (g (a, t)) (g (b, t))
  let f (x : (Fin k → K) × (Fin l → RV0 O)) : (Fin 1 → K) × (Fin 0 → RV0 O) :=
    (fun _ => g x, Fin.elim0)
  have hf : MapDefinable (L := L) (P := P) f := by
    refine (hg.comap (Sum.map id (fun _ => (0 : Fin 1))) Sum.inl).congr fun v t => ?_
    change v (Sum.inr 0) = g (v ∘ Sum.inl, t ∘ Sum.inl) ↔
      f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
    refine ⟨fun h => Prod.ext (funext fun j => ?_) (Subsingleton.elim _ _),
      fun h => (congrArg (fun y => y.1 0) h).symm⟩
    rw [Subsingleton.elim j 0]
    exact h.symm
  have hcls : MixedPred ⊤ₛ (I := Fin k ⊕ Fin k) (R := Fin l) (fun v t =>
      SameClass O β (g (v ∘ Sum.inl, t)) (g (v ∘ Sum.inr, t))) :=
    (mixedPred_sameClass_image hF I.section2.curve hf hβ).congr fun _ _ =>
      ⟨fun h => h 0, fun h _ => h⟩
  have hdef : MixedPred ⊤ₛ (I := Fin k ⊕ Unit) (fun v t =>
      Φ t (openPolydisc O (v ∘ Sum.inl) (O.valuation (v (Sum.inr ()))))) := by
    have hpair : MixedPred ⊤ₛ (I := (Fin k ⊕ Unit) ⊕ (Fin k ⊕ Fin k)) (R := Fin l)
        (fun v t => (∀ i, O.valuation (v (Sum.inr (Sum.inl i)) - v (Sum.inl (Sum.inl i))) <
          O.valuation (v (Sum.inl (Sum.inr ())))) →
        (∀ i, O.valuation (v (Sum.inr (Sum.inr i)) - v (Sum.inl (Sum.inl i))) <
          O.valuation (v (Sum.inl (Sum.inr ())))) →
        SameClass O β (g (v ∘ Sum.inr ∘ Sum.inl, t)) (g (v ∘ Sum.inr ∘ Sum.inr, t))) :=
      (MixedPred.iInter fun i => mixedPred_val_sub_lt_val hF I.section2.curve _ _ _).imp
        ((MixedPred.iInter fun i => mixedPred_val_sub_lt_val hF I.section2.curve _ _ _).imp
          (hcls.comap Sum.inr id))
    refine ((IntegrationTCVF.Section4.mixedPred_polydisc_subset I hC).and
      hpair.forall_vf).congr fun v t => ?_
    exact and_congr Iff.rfl ⟨fun h a ha b hb => h (Sum.elim a b) (fun i => ha i) (fun i => hb i),
      fun h w ha hb => h (w ∘ Sum.inl) (fun i => ha i) (w ∘ Sum.inr) (fun i => hb i)⟩
  obtain ⟨α, hα, hαΦ⟩ := IntegrationTCVF.Section4.exists_uniform_radius I hC hclosed hbd hdb Φ
    (fun t D D' hD hsub => ⟨hsub.trans hD.1, fun a ha b hb => hD.2 a (hsub ha) b (hsub hb)⟩)
    (fun t a G hG => ⟨iUnion₂_subset fun γ hγ => (hG γ hγ).1, fun x hx y hy => by
      obtain ⟨γ, hγ, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨δ, hδ, hy⟩ := mem_iUnion₂.mp hy
      rcases le_total γ δ with h | h
      · exact (hG δ hδ).2 x (openPolydisc_mono a h hx) y hy
      · exact (hG γ hγ).2 x hx y (openPolydisc_mono a h hy)⟩)
    hdef
    (fun x hx => by
      have hmem := (hopen x.2).mem_nhds (show x.1 ∈ vfFiber C x.2 from hx)
      have hcont' := (hcont x.2).continuousAt hmem
      have hdisc : openDisc O (g x) β ∈ 𝓝 (g x) :=
        (nhds_hasBasis_openDisc hO.out hc0 hc (g x)).mem_iff.mpr ⟨β, hβ, subset_rfl⟩
      obtain ⟨γ, hγ, hsub⟩ := exists_openPolydisc_subset_of_mem_nhds hc0 hc
        (inter_mem hmem (hcont'.preimage_mem_nhds hdisc))
      refine ⟨γ, hγ, fun a ha => (hsub ha).1, fun a ha b hb => ?_⟩
      exact SameClass.trans ((sameClass_iff hβ).mpr (hsub ha).2)
        (SameClass.symm ((sameClass_iff hβ).mpr (hsub hb).2)))
    (fun _ _ _ hD _ => hD.1)
  refine ⟨α, hα, fun t a ha b hb => ?_⟩
  have h := hαΦ (a, t) ha
  exact ⟨h.1 hb, h.2 a (mem_openPolydisc_self hα a) b hb⟩

end IntegrationTCVF.Section4

/-!
## Terminology 4.2 with tuple radii

`IsProperCovariant` (module `ProperCovariance`) gives each `VF`-fiber `f_t` of a proper covariant
map one radius `α_t` on the source side and one radius `β_t` on the target side, used in every
coordinate. Terminology 4.2 also admits tuples of radii, one per coordinate:
`IsProperCovariantTuple`. Every proper covariant map is proper covariant with tuple radii
(`IsProperCovariant.toTuple`, constant tuples), and for continuous maps between proper invariant
sets the two readings agree (`IsProperCovariantTuple.isProperCovariant`, from Lemma 4.5); in
particular they agree on the morphisms of `μVF^◇[k]` and `μΓVF^◇[k]`, which are continuous.
-/

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} (P : E → RV0 O → RV0 O) {n n' m m' : ℕ}

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

/-- Terminology 4.2 with tuple radii: `f : A → f(A)` is proper covariant with radii
`α_t ∈ |Γ|^n` and `β_t ∈ |Γ|^{n'}`, one per coordinate, given by functions of `t` with definable
graphs. -/
structure IsProperCovariantTuple (A : Set ((Fin n → K) × (Fin m → RV0 O)))
    (f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)) : Prop where
  bounded_dom : IsBoundedVF O (Prod.fst '' A)
  bounded_ran : IsBoundedVF O (Prod.fst '' (f '' A))
  doublyBounded_dom : IsDoublyBoundedRV O (Prod.snd '' A)
  doublyBounded_ran : IsDoublyBoundedRV O (Prod.snd '' (f '' A))
  /-- The radii `α_t`, `β_t`, tuples given by functions of `t` with definable graphs. -/
  radii : ∃ (α : (Fin (m + m') → RV0 O) → Fin n → O.ValueGroup)
      (β : (Fin (m + m') → RV0 O) → Fin n' → O.ValueGroup),
    (∀ i, ValueGraphDefinable (L := L) O P (fiberIndex A f) (fun u => α u i)) ∧
    (∀ j, ValueGraphDefinable (L := L) O P (fiberIndex A f) (fun u => β u j)) ∧
    ∀ u ∈ fiberIndex A f, (∀ i, α u i ≠ 0) ∧ (∀ j, β u j ≠ 0) ∧
      IsCovariant O (α u) (β u) (fiberDom A f (leftPart u) (rightPart u))
        (fiberMap f (leftPart u)) ∧
      IsInvariant O (α u) (fiberDom A f (leftPart u) (rightPart u)) ∧
      IsInvariant O (β u) (fiberRan A f (leftPart u) (rightPart u))

variable {O P} {F : OrderedFieldTerms L}

/-- A proper covariant map is proper covariant with tuple radii (constant tuples). -/
theorem IsProperCovariant.toTuple {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (h : IsProperCovariant (L := L) O P A f) : IsProperCovariantTuple (L := L) O P A f := by
  obtain ⟨α, β, hα, hβ, hr⟩ := h.radii
  refine ⟨h.bounded_dom, h.bounded_ran, h.doublyBounded_dom, h.doublyBounded_ran,
    fun u _ => α u, fun u _ => β u, fun _ => hα, fun _ => hβ, ?_⟩
  intro u hu
  obtain ⟨hαu, hβu, hcov, hdom, hran⟩ := hr u hu
  exact ⟨fun _ => hαu, fun _ => hβu, hcov, hdom, hran⟩

/-- **The two readings of Terminology 4.2 agree on continuous maps**: a definable map between
proper invariant sets whose `VF`-fibers are continuous and which is proper covariant with tuple
radii is proper covariant (Lemma 4.5; the invariance of the fibers with nonzero radii makes them
open and closed). -/
theorem IsProperCovariantTuple.isProperCovariant (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f)
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O (f '' A))
    (hcont : ∀ s s', ContinuousOn (fiberMap f s) (fiberDom A f s s'))
    (h : IsProperCovariantTuple (L := L) O P A f) : IsProperCovariant (L := L) O P A f := by
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have isOpen_of_tuple {k : ℕ} {γ : Fin k → O.ValueGroup} {D : Set (Fin k → K)}
      (hγ : ∀ i, γ i ≠ 0) (hD : IsInvariant O γ D) : IsOpen D := by
    rw [isOpen_iff_forall_mem_open]
    intro a ha
    refine ⟨Set.pi univ (fun i => openDisc O (a i) (γ i)), ?_, ?_, ?_⟩
    · intro b hb
      refine (isInvariant_iff.mp hD b a ?_).mpr ha
      exact fun i => (sameClass_iff (hγ i)).mpr (Set.mem_pi.mp hb i (mem_univ i))
    · exact isOpen_set_pi finite_univ fun i _ => isOpen_openDisc hO.out hc0 hc (a i) (hγ i)
    · exact Set.mem_pi.mpr fun i _ => mem_openDisc_center O (hγ i) (a i)
  obtain ⟨α, β, -, -, hr⟩ := h.radii
  have hfibers (s : Fin m → RV0 O) (t : Fin m' → RV0 O) :
      IsOpen (fiberDom A f s t) ∧ IsClopen (fiberRan A f s t) := by
    rcases (fiberDom A f s t).eq_empty_or_nonempty with hempty | hne
    · simp [fiberRan, hempty, isClopen_empty]
    · have hu : Fin.append s t ∈ fiberIndex A f := by simpa [fiberIndex] using hne
      obtain ⟨hα, hβ, -, hdom, hran⟩ := hr _ hu
      simp only [leftPart_append, rightPart_append] at hdom hran
      exact ⟨isOpen_of_tuple hα hdom,
        ⟨isOpen_compl_iff.mp (isOpen_of_tuple hβ hran.compl), isOpen_of_tuple hβ hran⟩⟩
  exact isProperCovariant_of_continuous I (B := f '' A) hA hf hAi hBi rfl hcont
    (fun s t => (hfibers s t).1) (fun s t => (hfibers s t).2)

/-- For continuous maps between proper invariant sets, proper covariance with one radius per
fiber and with tuple radii are equivalent. -/
theorem isProperCovariant_iff_tuple (I : CovarianceInputs (L := L) O P F)
    {A : Set ((Fin n → K) × (Fin m → RV0 O))}
    {f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)}
    (hA : MixedPred ⊤ₛ (fun v t => (v, t) ∈ A)) (hf : MapDefinable (L := L) (P := P) f)
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O (f '' A))
    (hcont : ∀ s s', ContinuousOn (fiberMap f s) (fiberDom A f s s')) :
    IsProperCovariant (L := L) O P A f ↔ IsProperCovariantTuple (L := L) O P A f :=
  ⟨IsProperCovariant.toTuple, IsProperCovariantTuple.isProperCovariant I hA hf hAi hBi hcont⟩

end IntegrationTCVF.Section4
