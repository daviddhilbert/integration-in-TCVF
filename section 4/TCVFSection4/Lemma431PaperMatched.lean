module

public import TCVFSection4.SimultaneousSpecial

import all TCVFSection4.SimultaneousSpecial

/-!
# Matched discs for Lemma 4.31

A definable unary bijection with arbitrarily small matched discs admits a disjoint family of
matched discs at finitely many base points, with radii represented in the base.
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
local notation "Pt[" r "]" => (Fin 1 → K) × (Fin r → RV0 O)

attribute [local instance] Preorder.topology

private theorem disc_test {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {r : ℕ} {p : Pt[r]}
    (hp : p.1 0 ∈ S.carrier .vf) (ht : ∀ i, p.2 i ∈ S.carrier .rv)
    {I R : Type} (vmap : Fin 1 → I) (tmap : Fin r → R) (j : I) :
    MixedPred (J := L) S (fun v t =>
      (v ∘ vmap, t ∘ tmap) ∈ Section4.unaryDiscAt p (O.valuation (v j))) := by
  let Q : Set K := {p.1 0}
  let c : (convexLanguage L).Term (Q ⊕ Fin 2) := .var (.inl ⟨p.1 0, rfl⟩)
  have htag : MixedPred (J := L) S (I := I) (fun _ t => t ∘ tmap = p.2) :=
    (MixedPred.iInter fun i => Section4.mixedPred_rv_eq_param (tmap i) (p.2 i) (ht i)).congr
      (fun _ _ => ⟨fun h => funext h, congrFun⟩)
  refine (htag.and (Section4.mixedPredS_val_le hF (singleton_subset_iff.mpr hp)
    (.var (.inr 1)) (cSub F.toFieldTerms (.var (.inr 0)) c) ![vmap 0, j]).not).congr
    fun v t => ?_
  rw [Section4.unaryDiscAt_mem]
  simp [c, realize_cSub hF.toInterpretsFieldTerms]

private theorem disc_subset_test {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {r : ℕ} {p : Pt[r]}
    (hp : p.1 0 ∈ S.carrier .vf) (ht : ∀ i, p.2 i ∈ S.carrier .rv)
    {A : Set Pt[r]} (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) (i : Fin 2) :
    MixedPred (J := L) S (R := Empty)
      (fun v _ => Section4.unaryDiscAt p (O.valuation (v i)) ⊆ A) := by
  have h := (disc_test hF hp ht (R := Empty ⊕ Fin r) Sum.inr Sum.inr (.inl i)).and
    (hA.comap (I' := Fin 2 ⊕ Fin 1) Sum.inr Sum.inr).not
  refine (h.exists_mixed (Y := Fin 1) (Z := Fin r)).not.congr fun v _ => ?_
  constructor
  · intro hn x hx
    exact by_contra fun hno => hn ⟨x.1, x.2, hx, hno⟩
  · rintro h ⟨a, t, ht, hn⟩
    exact hn (h ht)

private theorem matched_disc_test {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {r q : ℕ}
    {A : Set Pt[r]} {f : Pt[r] → Pt[q]} (hf : MixedPred (J := L) S (GraphOn A f))
    {p : Pt[r]} {p' : Pt[q]} (hp : p.1 0 ∈ S.carrier .vf)
    (ht : ∀ i, p.2 i ∈ S.carrier .rv) (hp' : p'.1 0 ∈ S.carrier .vf)
    (ht' : ∀ i, p'.2 i ∈ S.carrier .rv) :
    MixedPred (J := L) S (I := Fin 2) (R := Empty) (fun v _ =>
      ∀ x ∈ A, x ∈ Section4.unaryDiscAt p (O.valuation (v 0)) ↔
        f x ∈ Section4.unaryDiscAt p' (O.valuation (v 1))) := by
  let V := Fin 2 ⊕ (Fin 1 ⊕ Fin 1)
  let R := Empty ⊕ (Fin r ⊕ Fin q)
  have hA := disc_test hF hp ht (I := V) (R := R)
    (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (.inl 0)
  have hB := disc_test hF hp' ht' (I := V) (R := R)
    (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) (.inl 1)
  have h := (hf.comap (Sum.inr : Fin 1 ⊕ Fin 1 → V)
    (Sum.inr : Fin r ⊕ Fin q → R)).and ((hA.imp hB).and (hB.imp hA)).not
  refine (h.exists_mixed (Y := Fin 1 ⊕ Fin 1) (Z := Fin r ⊕ Fin q)).not.congr fun v _ => ?_
  constructor
  · intro hn x hx
    by_contra hno
    exact hn ⟨Sum.elim x.1 (f x).1, Sum.elim x.2 (f x).2,
      ⟨hx, rfl⟩, fun hyes => hno ⟨hyes.1, hyes.2⟩⟩
  · rintro h ⟨w, s, ⟨hx, he⟩, hn⟩
    apply hn
    change f (w ∘ Sum.inl, s ∘ Sum.inl) = (w ∘ Sum.inr, s ∘ Sum.inr) at he
    have hmem := h (w ∘ Sum.inl, s ∘ Sum.inl) hx
    rw [he] at hmem
    exact ⟨hmem.mp, hmem.mpr⟩

/-- **Lemma 4.31.** At a named point of a definable unary bijection, both members of a
matched pair of discs can have base radii below prescribed nonzero base bounds. -/
private theorem lemma431Paper_exists_matched_discs {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[q]}
    (hf : MixedPred (J := L) S (GraphOn A f)) (hi : InjOn f A)
    (hsmall : Section4.SmallMatchedUnaryDiscs A f) {p : Pt[r]} (hpA : p ∈ A)
    (hp : p.1 0 ∈ S.carrier .vf) (ht : ∀ i, p.2 i ∈ S.carrier .rv)
    (hp' : (f p).1 0 ∈ S.carrier .vf) (ht' : ∀ i, (f p).2 i ∈ S.carrier .rv)
    {b b' : K} (hb : b ∈ S.carrier .vf) (hb' : b' ∈ S.carrier .vf)
    (hb0 : b ≠ 0) (hb'0 : b' ≠ 0) :
    ∃ d ∈ S.carrier .vf, ∃ d' ∈ S.carrier .vf,
      d ≠ 0 ∧ d' ≠ 0 ∧ O.valuation d ≤ O.valuation b ∧ O.valuation d' ≤ O.valuation b' ∧
      unaryDiscAt p (O.valuation d) ⊆ A ∧
      f '' unaryDiscAt p (O.valuation d) = unaryDiscAt (f p) (O.valuation d') := by
  have hF := I.section2.terms
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc1⟩ := I.section2.nontrivial
  have hnb {a v : K} (hv : v ≠ 0) : openDisc O a (O.valuation v) ∈ 𝓝 a :=
    (isOpen_openDisc hO.out hc0 hc1 a ((map_ne_zero _).mpr hv)).mem_nhds
      (mem_openDisc_center O ((map_ne_zero _).mpr hv) a)
  obtain ⟨ρ, σ, hρ, hσ, hρb, hσb, hsub, hImage⟩ :=
    hsmall p hpA _ (hnb hb0) _ (hnb hb'0)
  obtain ⟨d, hd⟩ := O.valuation_surjective ρ
  obtain ⟨d', hd'⟩ := O.valuation_surjective σ
  have bound {b : K} (hb : b ∈ S.carrier .vf) (i : Fin 2) :
      MixedPred (J := L) S (R := Empty) (fun v _ => O.valuation (v i) ≤ O.valuation b) :=
    (Section4.mixedPredS_val_le hF (singleton_subset_iff.mpr hb)
      (.var (.inr 0)) (.var (.inl ⟨b, rfl⟩)) ![i]).congr fun _ _ => Iff.rfl
  let Good (v : Fin 2 → K) :=
    (v 0 ≠ 0 ∧ v 1 ≠ 0) ∧ (O.valuation (v 0) ≤ O.valuation b ∧
      O.valuation (v 1) ≤ O.valuation b') ∧
    Section4.unaryDiscAt p (O.valuation (v 0)) ⊆ A ∧
    Section4.unaryDiscAt (f p) (O.valuation (v 1)) ⊆ f '' A ∧
    ∀ x ∈ A, x ∈ Section4.unaryDiscAt p (O.valuation (v 0)) ↔
      f x ∈ Section4.unaryDiscAt (f p) (O.valuation (v 1))
  have hGood : MixedPred (J := L) S (R := Empty) (fun v _ => Good v) :=
    ((MixedPred.eq_zero hF 0).not.and (MixedPred.eq_zero hF 1).not).and
      (((bound hb 0).and (bound hb' 1)).and
        ((disc_subset_test hF hp ht (Section4.mixedPred_graph_domain hf) 0).and
          ((disc_subset_test hF hp' ht' (Section4.mixedPred_image hf) 1).and
            (matched_disc_test hF hf hp ht hp' ht'))))
  have hex : ∃ v, Good v := by
    refine ⟨![d, d'], ⟨(map_ne_zero _).mp (hd.trans_ne hρ),
      (map_ne_zero _).mp (hd'.trans_ne hσ)⟩, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd, hd']
    refine ⟨⟨Section4.unaryDisc_radius_le hρb, Section4.unaryDisc_radius_le hσb⟩, hsub, ?_, ?_⟩
    · rw [← hImage]
      exact image_mono hsub
    · intro x hx
      rw [← hImage]
      exact ⟨mem_image_of_mem f, fun ⟨y, hy, he⟩ => hi (hsub hy) hx he ▸ hy⟩
  obtain ⟨z, hz, ⟨hz0, hz1⟩, ⟨hzb, hzb'⟩, hsubA, hsubB, hmatch⟩ :=
    Section4.exists_base_point pts hGood hex
  refine ⟨z 0, hz 0, z 1, hz 1, hz0, hz1, hzb, hzb', hsubA, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hmatch x (hsubA hx)).mp hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hsubB hy
    exact mem_image_of_mem f ((hmatch x hx).mpr hy)

/-- **Lemma 4.31.** For finitely many named seeds there are pairwise disjoint matched discs
with prescribed bounds. The keys of the two cap families correspond under the bijection. -/
private theorem lemma431Paper_exists_matched_caps {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {r q : ℕ} {A : Set Pt[r]} {B : Set Pt[q]} {f : Pt[r] → Pt[q]}
    (hf : MixedPred (J := L) S (GraphOn A f)) (hi : InjOn f A) (himg : f '' A = B)
    (hsmall : Section4.SmallMatchedUnaryDiscs A f) {ι : Type u} [Finite ι]
    (seed : ι → A) (hinj : Function.Injective seed)
    (hv : ∀ i, (seed i).val.1 0 ∈ S.carrier .vf ∧ ∀ j, (seed i).val.2 j ∈ S.carrier .rv)
    (hv' : ∀ i, (f (seed i).val).1 0 ∈ S.carrier .vf ∧
      ∀ j, (f (seed i).val).2 j ∈ S.carrier .rv)
    (b b' : ι → K)
    (hb : ∀ i, b i ∈ S.carrier .vf ∧ b i ≠ 0) (hb' : ∀ i, b' i ∈ S.carrier .vf ∧ b' i ≠ 0) :
    ∃ (C : Section4.UnaryCapFamily (S := S) A ι) (C' : Section4.UnaryCapFamily (S := S) B ι),
      C.seed = seed ∧ (∀ i, (C'.seed i).val = f (seed i).val) ∧
      (∀ i, O.valuation (C.radiusPoint i) ≤ O.valuation (b i) ∧
        O.valuation (C'.radiusPoint i) ≤ O.valuation (b' i)) ∧
      (∀ i, Subtype.val '' {x : A | C.key x = some i} =
        Section4.unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i))) ∧
      (∀ i, Subtype.val '' {x : B | C'.key x = some i} =
        Section4.unaryDiscAt (C'.seed i).val (O.valuation (C'.radiusPoint i))) ∧
      ∀ x : A, C'.key ⟨f x, himg ▸ mem_image_of_mem f x.property⟩ = C.key x := by
  have hF := I.section2.terms
  classical
  let W := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
  have hW (x : K) : x ∈ W ↔ x ∈ S.carrier .vf :=
    mem_subfieldOfFieldSubstructure F hF _ x
  let : Fintype ι := Fintype.ofFinite ι
  let v (i : ι) := (seed i).val.1 0
  let cand (i : ι) (j : Option ι) := j.elim (b i) (fun j =>
    if v i = v j then b i else v i - v j)
  have hc (i : ι) (j : Option ι) : cand i j ∈ S.carrier .vf ∧ cand i j ≠ 0 := by
    cases j with
    | none => exact hb i
    | some j =>
      by_cases h : v i = v j
      · simpa [cand, h] using hb i
      · simpa [cand, h] using And.intro
          ((hW _).1 (W.sub_mem ((hW _).2 (hv i).1) ((hW _).2 (hv j).1))) (sub_ne_zero.mpr h)
  have bound (i : ι) : ∃ d : K, d ∈ S.carrier .vf ∧ d ≠ 0 ∧
      ∀ j, O.valuation d ≤ O.valuation (cand i j) := by
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Option ι))
      (fun j => O.valuation (cand i j)) ⟨none, Finset.mem_univ _⟩
    exact ⟨cand i j, (hc i j).1, (hc i j).2, fun k => hj k (Finset.mem_univ _)⟩
  choose d hd hd0 hdle using bound
  have discs (i : ι) := lemma431Paper_exists_matched_discs I pts hf hi hsmall (seed i).property
    (hv i).1 (hv i).2 (hv' i).1 (hv' i).2 (hd i) (hb' i).1 (hd0 i) (hb' i).2
  choose ρ hρS σ hσS hρ0 hσ0 hr hr' hsub himages' using discs
  let C (i : ι) := Section4.unaryDiscAt (seed i).val (O.valuation (ρ i))
  let C' (i : ι) := Section4.unaryDiscAt (f (seed i).val) (O.valuation (σ i))
  have himages (i : ι) : f '' C i = C' i := himages' i
  have hsub' (i : ι) : C' i ⊆ B := himages i ▸ himg ▸ image_mono (hsub i)
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hti, ha⟩ := Section4.unaryDiscAt_mem.mp hxi
    obtain ⟨htj, ha'⟩ := Section4.unaryDiscAt_mem.mp hxj
    have hn : v i ≠ v j := fun h =>
      hij (hinj (Subtype.ext (Section4.unaryProd_ext h (hti.symm.trans htj))))
    have hdij : O.valuation (ρ i) ≤ O.valuation (v i - v j) := (hr i).trans (by
      simpa [cand, hn] using hdle i (some j))
    have hdji : O.valuation (ρ j) ≤ O.valuation (v j - v i) := (hr j).trans (by
      simpa [cand, hn.symm] using hdle j (some i))
    have h1 : SameClass O (O.valuation (v i - v j)) (v i) (x.1 0) :=
      Section4.SameClass.symm (Or.inl (ha.trans_le hdij))
    have h2 : SameClass O (O.valuation (v i - v j)) (x.1 0) (v j) := by
      rw [← Valuation.map_neg, neg_sub]
      exact Or.inl (ha'.trans_le hdji)
    exact (Section4.SameClass.trans h1 h2).elim (fun h => lt_irrefl _ h) hn
  have hdisj' : Pairwise (Function.onFun Disjoint C') := fun i j hij => by
    change Disjoint (C' i) (C' j)
    rw [← himages i, ← himages j]
    exact disjoint_image_image (fun x hx y hy he =>
      disjoint_left.mp (hdisj hij) hx (hi (hsub i hx) (hsub j hy) he ▸ hy))
  let k (x : A) : Option ι := if h : ∃ i, x.val ∈ C i then some h.choose else none
  let k' (x : B) : Option ι := if h : ∃ i, x.val ∈ C' i then some h.choose else none
  have key_iff {n : ℕ} {s : Set Pt[n]} {D : ι → Set Pt[n]}
      (hD : Pairwise (Function.onFun Disjoint D)) (x : s) (i : ι) :
      (if h : ∃ i, x.val ∈ D i then some h.choose else none) = some i ↔ x.val ∈ D i := by
    split_ifs with h
    · exact ⟨fun he => Option.some.inj he ▸ h.choose_spec, fun hm => congrArg some
        (by_contra fun hne => disjoint_left.mp (hD hne) h.choose_spec hm)⟩
    · simp [show x.val ∉ D i from fun hi => h ⟨i, hi⟩]
  let seed' (i : ι) : B := ⟨f (seed i).val, himg ▸ mem_image_of_mem f (seed i).property⟩
  have self {n : ℕ} (x : Pt[n]) {γ : O.ValueGroup} (hγ : γ ≠ 0) :
      x ∈ Section4.unaryDiscAt x γ :=
    Section4.unaryDiscAt_mem.mpr ⟨rfl, mem_openDisc_center O hγ _⟩
  let C₁ : Section4.UnaryCapFamily (S := S) A ι := ⟨seed, ρ, hρS, hρ0, k, fun i =>
    (key_iff hdisj (seed i) i).2 (self _ ((Valuation.ne_zero_iff _).2 (hρ0 i)))⟩
  let C₂ : Section4.UnaryCapFamily (S := S) B ι := ⟨seed', σ, hσS, hσ0, k', fun i =>
    (key_iff hdisj' (seed' i) i).2 (self _ ((Valuation.ne_zero_iff _).2 (hσ0 i)))⟩
  have key_image {n : ℕ} {s : Set Pt[n]} {D : Set Pt[n]} {k : s → Option ι}
      {i : ι} (hD : D ⊆ s) (hk : ∀ x, k x = some i ↔ x.val ∈ D) :
      Subtype.val '' {x | k x = some i} = D :=
    Set.ext fun y => ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hk x).mp hx,
      fun hy => ⟨⟨y, hD hy⟩, (hk _).mpr hy, rfl⟩⟩
  refine ⟨C₁, C₂, rfl, fun _ => rfl, fun i => ⟨(hr i).trans (hdle i none), hr' i⟩,
    fun i => key_image (hsub i) (fun x => key_iff hdisj x i),
    fun i => key_image (hsub' i) (fun x => key_iff hdisj' x i), fun x => ?_⟩
  have hmatch (i : ι) : k' ⟨f x, himg ▸ mem_image_of_mem f x.property⟩ =
      some i ↔ k x = some i := by
    rw [key_iff hdisj', key_iff hdisj]
    change f x.val ∈ C' i ↔ x.val ∈ C i
    rw [← himages i]
    exact ⟨fun ⟨y, hy, he⟩ => hi (hsub i hy) x.property he ▸ hy, mem_image_of_mem f⟩
  change k' ⟨f x, himg ▸ mem_image_of_mem f x.property⟩ = k x
  exact Option.ext hmatch

end IntegrationTCVF.Section4
