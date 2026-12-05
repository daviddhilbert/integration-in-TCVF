module

public import TCVFSection5.BlowupElementary
import all TCVFSection5.BlowupElementary

/-!
# Ordinary blowup comparisons

Lemmas 5.4–5.7 compare elementary blowups, complete a pair of one-step
blowups, and lift chains on isomorphism classes to common blowups of
representatives. The transport and partition of blowup data also apply to
annular blowups.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

private theorem rvHomImage_partition {k n : ℕ} {U V : MuRVObject M₀ S k} (F : U.Hom V)
    (C : Fin n → Set (Fin U.arity → RV0 O))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hc : (⋃ i, C i) = U.carrier) :
    (Pairwise fun i j => Disjoint (rvHomImage F (C i)) (rvHomImage F (C j))) ∧
      (⋃ i, rvHomImage F (C i)) = V.carrier := by
  constructor
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have h := F.toEquiv.injective (Subtype.ext he)
    exact Set.disjoint_left.mp (hd hij) hx (h ▸ hy)
  · refine Subset.antisymm (iUnion_subset fun i => rvHomImage_subset F (C i)) ?_
    intro y hy
    obtain ⟨x, hx⟩ := F.toEquiv.surjective ⟨y, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.symm ▸ (show x.val ∈ U.carrier from x.property))
    exact mem_iUnion.mpr ⟨i, x, hi, congrArg Subtype.val hx⟩

/-- The ordinary elementary blowup class comparison with named ordered-field terms. -/
theorem lemma_5_4_of_terms (I : RVAlgebraInputs S)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T)
    {d : ℕ} {U V : MuRVObject M₀ S (d + 1)}
    (h : (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') :
    (muRV M₀ S).lpcls (elementaryBlowup U j hj (Aperture.zero U)) =
      (muRV M₀ S).lpcls (elementaryBlowup V j' hj' (Aperture.zero V)) := by
  obtain ⟨F⟩ := (muRV_lpcls_eq_iff I).mp h
  by_cases hsmall : RVDimLT O U.carrier d
  · exact GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
      (elementaryBlowup_isomorphic_of_small I.toRVRegularityInputs F j j' hj hj' hsmall)
  obtain ⟨n, A, hA, hd, hc, hi⟩ := exists_delete_partition I.toRVRegularityInputs U j hj
  let B (i : Fin n) := rvHomImage F (A i)
  have hB (i) : isRVSet M₀ S (B i) := isRVSet_rvHomImage F (hA i)
  obtain ⟨hdB, hcB⟩ := rvHomImage_partition F A hd hc
  rw [lpcls_elementaryBlowup_partition I j hj (Aperture.zero U) A hA hd hc,
    lpcls_elementaryBlowup_partition I j' hj' (Aperture.zero V) B hB hdB hcB]
  refine Finset.sum_congr rfl fun i _ => GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) ?_
  let hAU : A i ⊆ U.carrier := hc ▸ subset_iUnion A i
  obtain ⟨Fi, -⟩ := exists_restrict_rvHom I.toRVRegularityInputs F (A i) (hA i) hAU
  refine elementaryBlowup_isomorphic_of_injective I hT Fi j j'
    (finiteDelete_restrict hj (hA i) hAU) (finiteDelete_restrict hj' (hB i) (rvHomImage_subset F (A i))) ?_
  intro x y he
  exact Subtype.ext (congrArg (fun z : U.carrier => z.val)
    (hi i ⟨x.val, hAU x.property⟩ ⟨y.val, hAU y.property⟩ x.property y.property he))

/-- **Lemma 5.4**, in `μRV[k]`: if `[U] = [V]`, then elementary blowups `U♭`, `V♭` (of aperture
`(∞, 0)`, in any coordinates) have `[U♭] = [V♭]`. -/
theorem lemma_5_4 (I : RVAlgebraInputs S) {d : ℕ} {U V : MuRVObject M₀ S (d + 1)}
    (h : (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') :
    (muRV M₀ S).lpcls (elementaryBlowup U j hj (Aperture.zero U)) =
      (muRV M₀ S).lpcls (elementaryBlowup V j' hj' (Aperture.zero V)) :=
  lemma_5_4_of_terms I I.interpret h j j' hj hj'

private theorem single_blowup_iff {X : Type*} {step : X → X → Prop} {x y : X} :
    BlowupSteps step 1 x y ↔ step x y := by
  change (∃ z, step x z ∧ z = y) ↔ step x y
  simp

private def classBlowupStep {X A : Type*} (cls : X → A) (step : X → X → Prop) (a b : A) : Prop :=
  ∃ x y, cls x = a ∧ cls y = b ∧ step x y

private theorem classBlowupSteps_of {X A : Type*} {cls : X → A} {step : X → X → Prop}
    {n : ℕ} {x y : X} (h : BlowupSteps step n x y) :
    BlowupSteps (classBlowupStep cls step) n (cls x) (cls y) := by
  induction n generalizing x with
  | zero =>
    have he : x = y := h
    exact congrArg cls he
  | succ n ih =>
    obtain ⟨z, hxz, hzy⟩ := h
    exact ⟨cls z, ⟨x, z, rfl, rfl, hxz⟩, ih hzy⟩

private theorem classBlowupSteps_lift {X A : Type*} {cls : X → A} {step : X → X → Prop}
    (transport : ∀ {x y z}, cls x = cls y → step x z → ∃ w, step y w ∧ cls w = cls z)
    {n : ℕ} {x : X} {b : A} (h : BlowupSteps (classBlowupStep cls step) n (cls x) b) :
    ∃ y, BlowupSteps step n x y ∧ cls y = b := by
  induction n generalizing x with
  | zero => exact ⟨x, rfl, h⟩
  | succ n ih =>
    obtain ⟨a, ⟨u, v, hu, hv, huv⟩, hab⟩ := h
    obtain ⟨z, hxz, hzv⟩ := transport hu huv
    have hz : cls z = a := hzv.trans hv
    obtain ⟨y, hzy, hy⟩ := ih (hz.symm ▸ hab)
    exact ⟨y, ⟨z, hxz, hzy⟩, hy⟩

private theorem classBlowupStep_diamond {X A : Type*} {cls : X → A} {step : X → X → Prop}
    (diamond : ∀ {x x' y y'}, cls x = cls x' → step x y → step x' y' →
      ∃ z z', step y z ∧ step y' z' ∧ cls z = cls z')
    {a b c : A} (h : classBlowupStep cls step a b) (g : classBlowupStep cls step a c) :
    ∃ d, classBlowupStep cls step b d ∧ classBlowupStep cls step c d := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  obtain ⟨x', y', hx', hy', hx'y'⟩ := g
  obtain ⟨z, z', hyz, hy'z', hz⟩ := diamond (hx.trans hx'.symm) hxy hx'y'
  exact ⟨cls z, ⟨y, z, hy, rfl, hyz⟩, ⟨y', z', hy', hz.symm, hy'z'⟩⟩

private theorem blowup_grid_of_class {X A : Type*} {cls : X → A} {step : X → X → Prop}
    (transport : ∀ {x y z}, cls x = cls y → step x z → ∃ w, step y w ∧ cls w = cls z)
    (diamond : ∀ {x x' y y'}, cls x = cls x' → step x y → step x' y' →
      ∃ z z', step y z ∧ step y' z' ∧ cls z = cls z')
    {x x' y y' : X} {m n : ℕ}
    (he : cls x = cls x') (h : BlowupSteps step m x y) (g : BlowupSteps step n x' y') :
    ∃ z z', BlowupSteps step n y z ∧ BlowupSteps step m y' z' ∧ cls z = cls z' := by
  have hg : BlowupSteps (classBlowupStep cls step) n (cls x) (cls y') := by
    rw [he]
    exact classBlowupSteps_of g
  obtain ⟨b, hb, hb'⟩ := blowup_exact_grid (classBlowupStep cls step)
    (classBlowupStep_diamond diamond) (classBlowupSteps_of h) hg
  obtain ⟨z, hz, hzb⟩ := classBlowupSteps_lift transport hb
  obtain ⟨z', hz', hz'b⟩ := classBlowupSteps_lift transport hb'
  exact ⟨z, z', hz, hz', hzb.trans hz'b.symm⟩

private theorem classCommon_iff {X A : Type*} {cls : X → A} {step iso : X → X → Prop}
    (transport : ∀ {x y z}, cls x = cls y → step x z → ∃ w, step y w ∧ cls w = cls z)
    (class_eq : ∀ {x y}, cls x = cls y ↔ iso x y)
    (x y : X) :
    (∃ x' y' m n, BlowupSteps step m x x' ∧ BlowupSteps step n y y' ∧ iso x' y') ↔
      CommonBlowup (classBlowupStep cls step) (cls x) (cls y) := by
  constructor
  · rintro ⟨x', y', m, n, hx, hy, h⟩
    exact ⟨cls x', m, n, classBlowupSteps_of hx, (class_eq.mpr h).symm ▸ classBlowupSteps_of hy⟩
  · rintro ⟨a, m, n, hx, hy⟩
    obtain ⟨x', hx', hx'a⟩ := classBlowupSteps_lift transport hx
    obtain ⟨y', hy', hy'a⟩ := classBlowupSteps_lift transport hy
    exact ⟨x', y', m, n, hx', hy', class_eq.mp (hx'a.trans hy'a.symm)⟩

private theorem classCommon_equivalence {X A : Type*} {cls : X → A} {step : A → A → Prop}
    {r : X → X → Prop} (h : ∀ x y, r x y ↔ CommonBlowup step (cls x) (cls y))
    (diamond : ∀ {a b c}, step a b → step a c → ∃ d, step b d ∧ step c d) :
    Equivalence r := by
  have eq : r = fun x y => CommonBlowup step (cls x) (cls y) :=
    funext fun x => funext fun y => propext (h x y)
  rw [eq]
  exact (commonBlowup_equivalence step diamond).comap cls

private theorem mem_rvHomImage_apply_iff {k : ℕ} {U V : MuRVObject M₀ S k}
    (F : U.Hom V) (A : Set (Fin U.arity → RV0 O)) (x : U.carrier) :
    (F.toEquiv x).val ∈ rvHomImage F A ↔ x.val ∈ A := by
  constructor
  · rintro ⟨z, hz, he⟩
    exact (F.toEquiv.injective (Subtype.ext he)) ▸ hz
  · exact fun hx => ⟨x, hx, rfl⟩

private theorem rvHomImage_eq_of_match {k : ℕ} {U V : MuRVObject M₀ S k}
    (F : U.Hom V) {A : Set (Fin U.arity → RV0 O)} {B : Set (Fin V.arity → RV0 O)}
    (hB : B ⊆ V.carrier) (h : ∀ x : U.carrier, x.val ∈ A ↔ (F.toEquiv x).val ∈ B) :
    rvHomImage F A = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).mp hx
  · intro hy
    let z : V.carrier := ⟨y, hB hy⟩
    have hz : (F.toEquiv (F.toEquiv.symm z)).val = y :=
      congrArg Subtype.val (F.toEquiv.apply_symm_apply z)
    exact ⟨F.toEquiv.symm z, (h _).mpr (hz.symm ▸ hy), hz⟩

private def BlowupData.transport {d : ℕ} {U V : MuRVObject M₀ S (d + 1)}
    (I : RVAlgebraInputs S) (D : BlowupData U) (F : U.Hom V) : BlowupData V where
  n := D.n
  locus i := rvHomImage F (D.locus i)
  definable i := isRVSet_rvHomImage F (D.definable i)
  subset i := rvHomImage_subset F _
  disjoint i j hij := Set.disjoint_left.mpr fun y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩ => by
    have he : x = z := F.toEquiv.injective (Subtype.ext (hxy.trans hzy.symm))
    exact Set.disjoint_left.mp (D.disjoint hij) hx (he.symm ▸ hz)
  source := D.source
  hom i :=
    let G := (exists_restrict_rvHom I.toRVRegularityInputs F (D.locus i)
      (D.definable i) (D.subset i)).choose
    (exists_comp_rvHom I (D.hom i) G).choose
  coord := D.coord
  finiteDelete := D.finiteDelete
  aperture := D.aperture

private theorem BlowupData.transport_complement_iso {d : ℕ} {U V : MuRVObject M₀ S (d + 1)}
    (I : RVAlgebraInputs S) (D : BlowupData U) (F : U.Hom V) :
    (U.restrict (U.carrier \ D.locusUnion) D.isRVSet_compl sdiff_subset).Isomorphic
      (V.restrict (V.carrier \ (D.transport I F).locusUnion)
        (D.transport I F).isRVSet_compl sdiff_subset) := by
  let D' := D.transport I F
  let A := U.carrier \ D.locusUnion
  let B := V.carrier \ D'.locusUnion
  have hAB : rvHomImage F A = B := by
    apply rvHomImage_eq_of_match F sdiff_subset
    intro x
    have h : (F.toEquiv x).val ∈ D'.locusUnion ↔ x.val ∈ D.locusUnion := by
      change (F.toEquiv x).val ∈ (⋃ i, rvHomImage F (D.locus i)) ↔ x.val ∈ ⋃ i, D.locus i
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨i, (mem_rvHomImage_apply_iff F (D.locus i) x).mp hi⟩
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨i, (mem_rvHomImage_apply_iff F (D.locus i) x).mpr hi⟩
    change (x.val ∈ U.carrier ∧ x.val ∉ D.locusUnion) ↔
      ((F.toEquiv x).val ∈ V.carrier ∧ (F.toEquiv x).val ∉ D'.locusUnion)
    exact ⟨fun hx => ⟨(F.toEquiv x).property, fun hm => hx.2 (h.mp hm)⟩,
      fun hx => ⟨x.property, fun hm => hx.2 (h.mpr hm)⟩⟩
  obtain ⟨G, -⟩ := exists_restrict_rvHom I.toRVRegularityInputs F A D.isRVSet_compl sdiff_subset
  have h : ∀ (B' : Set (Fin V.arity → RV0 O)) (hB' : isRVSet M₀ S B')
      (hB'V : B' ⊆ V.carrier), B' = rvHomImage F A →
      (U.restrict A D.isRVSet_compl sdiff_subset).Isomorphic (V.restrict B' hB' hB'V) := by
    intro B' hB' hB'V eq
    subst B'
    exact ⟨G⟩
  exact h B D'.isRVSet_compl sdiff_subset hAB.symm

private theorem BlowupData.transport_result_class {d : ℕ} {U V : MuRVObject M₀ S (d + 1)}
    (I : RVAlgebraInputs S) (D : BlowupData U) (F : U.Hom V) :
    (muRV M₀ S).lpcls (D.transport I F).result = (muRV M₀ S).lpcls D.result := by
  have he := D.transport_complement_iso I F
  simp only [BlowupData.result, lpcls_tagSum I, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) he]
  rfl

private theorem tagSum_isDoublyBounded_summand {k n : ℕ} {U : Fin n → MuRVObject M₀ S k}
    (hU : (tagSum U).IsDoublyBounded) (i : Fin n) : (U i).IsDoublyBounded := by
  obtain ⟨γ, hγ⟩ := hU
  refine ⟨γ, fun x j => ?_⟩
  let p := tagSum.pad U i x
  let y : (tagSum U).carrier := ⟨p.val, tagSum.piece_subset U i p.property⟩
  have hy := hγ y j
  change |Additive.ofMul (signedLabel O hO.out ((tagSum U).label y j)).2| ≤ γ at hy
  rw [tagSum.label_of_mem U i y p.property, tagSum.base_pad] at hy
  exact hy

private theorem BlowupData.transport_result_db {d : ℕ} {U V : MuRVObject M₀ S (d + 1)}
    (I : RVAlgebraInputs S) (D : BlowupData U) (F : U.Hom V)
    (hV : V.IsDoublyBounded) (hD : D.result.IsDoublyBounded) :
    (D.transport I F).result.IsDoublyBounded := by
  apply tagSum_isDoublyBounded
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact MuRVObject.restrict_isDoublyBounded hV _ _ _
  · exact tagSum_isDoublyBounded_summand hD j.succ

private theorem rvStep_transport (I : RVAlgebraInputs S) {k : ℕ}
    {U V W : MuRVObject M₀ S k}
    (h : (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V) (hW : BlowupStep U W) :
    ∃ W', BlowupStep V W' ∧ (muRV M₀ S).lpcls W' = (muRV M₀ S).lpcls W := by
  obtain ⟨F⟩ := (muRV_lpcls_eq_iff I).mp h
  cases k with
  | zero => exact hW.elim
  | succ d =>
    obtain ⟨D, hD, rfl⟩ := hW
    exact ⟨(D.transport I F).result, ⟨D.transport I F, hD, rfl⟩, D.transport_result_class I F⟩

private theorem dbStep_transport (I : RVAlgebraInputs S) {k : ℕ}
    {U V W : (muRVdb M₀ S).Obj k}
    (h : (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls V) (hW : DbBlowupStep U W) :
    ∃ W', DbBlowupStep V W' ∧ (muRVdb M₀ S).lpcls W' = (muRVdb M₀ S).lpcls W := by
  obtain ⟨F⟩ := (muRVdb_lpcls_eq_iff I).mp h
  cases k with
  | zero => exact hW.elim
  | succ d =>
    obtain ⟨D, hD, he⟩ := hW
    let D' := D.transport I F
    let W' : (muRVdb M₀ S).Obj (d + 1) :=
      ⟨D'.result, D.transport_result_db I F V.2 (he ▸ W.2)⟩
    refine ⟨W', ⟨D', hD, rfl⟩, (muRVdb_lpcls_eq_iff I).mpr ((muRV_lpcls_eq_iff I).mp ?_)⟩
    exact (D.transport_result_class I F).trans (congrArg (fun X => (muRV M₀ S).lpcls X) he.symm)

private def BlowupData.remaining {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U) :
    MuRVObject M₀ S (d + 1) := U.restrict (U.carrier \ D.locusUnion) D.isRVSet_compl sdiff_subset

private def BlowupData.changed {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (i : Fin D.n) : MuRVObject M₀ S (d + 1) :=
  elementaryBlowup (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i)

private theorem BlowupData.partition {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U) :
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
    · rintro (h | h)
      · exact h.1
      · obtain ⟨i, hi⟩ := h
        exact D.subset i hi
    · intro h
      by_cases hx : x ∈ D.locusUnion
      · exact Or.inr (mem_iUnion.mp hx)
      · exact Or.inl ⟨h, hx⟩

private theorem BlowupData.source_lpcls (I : RVAlgebraInputs S) {d : ℕ}
    {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U) :
    (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls D.remaining +
      ∑ i, (muRV M₀ S).lpcls (D.source i) := by
  have ⟨hdef, hdisj, hcov⟩ := D.partition
  rw [lpcls_rv_partition I U _ hdef hdisj hcov, Fin.sum_univ_succ]
  refine congrArg ((muRV M₀ S).lpcls D.remaining + ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) ⟨D.hom i⟩).symm

private theorem BlowupData.result_lpcls (I : RVAlgebraInputs S) {d : ℕ}
    {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U) :
    (muRV M₀ S).lpcls D.result = (muRV M₀ S).lpcls D.remaining +
      ∑ i, (muRV M₀ S).lpcls (D.changed i) := by
  simp only [BlowupData.result, lpcls_tagSum I, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

private def BlowupData.remainingDb {d : ℕ} {U : (muRVdb M₀ S).Obj (d + 1)}
    (D : BlowupData U.1) : (muRVdb M₀ S).Obj (d + 1) :=
  ⟨D.remaining, MuRVObject.restrict_isDoublyBounded U.2 _ _ _⟩

private def BlowupData.sourcesDb {d : ℕ} {U : (muRVdb M₀ S).Obj (d + 1)}
    (D : BlowupData U.1) (hD : D.IsAnnular) (i : Fin D.n) : (muRVdb M₀ S).Obj (d + 1) :=
  ⟨D.source i, (hD i).2⟩

private def BlowupData.changedDb {d : ℕ} {U : (muRVdb M₀ S).Obj (d + 1)}
    (D : BlowupData U.1) (hD : D.result.IsDoublyBounded) (i : Fin D.n) :
    (muRVdb M₀ S).Obj (d + 1) :=
  ⟨D.changed i, tagSum_isDoublyBounded_summand hD i.succ⟩

private theorem db_class_of_ordinary_sum {k n : ℕ} (I : RVAlgebraInputs S)
    (U : (muRVdb M₀ S).Obj k) (F : Fin n → (muRVdb M₀ S).Obj k)
    (h : (muRV M₀ S).lpcls U.1 = ∑ i, (muRV M₀ S).lpcls (F i).1) :
    (muRVdb M₀ S).lpcls U = ∑ i, (muRVdb M₀ S).lpcls (F i) := by
  rw [← lpcls_tagSum_db I F]
  apply (muRVdb_lpcls_eq_iff I).mpr
  apply (muRV_lpcls_eq_iff I).mp
  exact h.trans (lpcls_tagSum I (fun i => (F i).1)).symm

private theorem BlowupData.source_lpcls_db (I : RVAlgebraInputs S) {d : ℕ}
    {U : (muRVdb M₀ S).Obj (d + 1)} (D : BlowupData U.1) (hD : D.IsAnnular) :
    (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls (D.remainingDb (U := U)) +
      ∑ i, (muRVdb M₀ S).lpcls (D.sourcesDb (U := U) hD i) := by
  let F : Fin (D.n + 1) → (muRVdb M₀ S).Obj (d + 1) :=
    Fin.cons (D.remainingDb (U := U)) (D.sourcesDb hD)
  refine (db_class_of_ordinary_sum I U F ?_).trans (Fin.sum_univ_succ _)
  rw [Fin.sum_univ_succ]
  exact D.source_lpcls I

private theorem BlowupData.result_lpcls_db (I : RVAlgebraInputs S) {d : ℕ}
    {U V : (muRVdb M₀ S).Obj (d + 1)} (D : BlowupData U.1) (hV : V.1 = D.result) :
    (muRVdb M₀ S).lpcls V = (muRVdb M₀ S).lpcls (D.remainingDb (U := U)) +
      ∑ i, (muRVdb M₀ S).lpcls (D.changedDb (U := U) (hV ▸ V.2) i) := by
  let F : Fin (D.n + 1) → (muRVdb M₀ S).Obj (d + 1) :=
    Fin.cons (D.remainingDb (U := U)) (D.changedDb (U := U) (hV ▸ V.2))
  refine (db_class_of_ordinary_sum I V F ?_).trans (Fin.sum_univ_succ _)
  rw [Fin.sum_univ_succ]
  exact (congrArg ((muRV M₀ S).lpcls (k := d + 1)) hV).trans (D.result_lpcls I)

private def BlowupData.ofFamily (I : RVAlgebraInputs S) {d n : ℕ}
    (R : MuRVObject M₀ S (d + 1)) (A : Fin n → MuRVObject M₀ S (d + 1))
    (j : Fin n → Fin (d + 1)) (hj : ∀ i, FiniteDelete (A i) (j i))
    (t : ∀ i, Aperture (A i)) : BlowupData (tagSum (Fin.cons R A)) where
  n := n
  locus i := tagSum.piece (Fin.cons R A) i.succ
  definable i := tagSum.isRVSet_piece (Fin.cons R A) i.succ
  subset i := tagSum.piece_subset (Fin.cons R A) i.succ
  disjoint _ _ hij := tagSum.pairwise_disjoint (Fin.cons R A) (fun h => hij (Fin.succ_injective _ h))
  source := A
  hom i := (MuRVObject.isomorphic_symm' I
    (tagSum.restrict_piece_isomorphic I.laws I.sat (Fin.cons R A) i.succ)).some
  coord := j
  finiteDelete := hj
  aperture := t

private theorem BlowupData.remaining_ofFamily (I : RVAlgebraInputs S) {d n : ℕ}
    (R : MuRVObject M₀ S (d + 1)) (A : Fin n → MuRVObject M₀ S (d + 1))
    (j : Fin n → Fin (d + 1)) (hj : ∀ i, FiniteDelete (A i) (j i)) (t : ∀ i, Aperture (A i)) :
    (BlowupData.ofFamily I R A j hj t).remaining.Isomorphic R := by
  let F : Fin (n + 1) → MuRVObject M₀ S (d + 1) := Fin.cons R A
  let Q := ⋃ i : Fin n, tagSum.piece F i.succ
  have he : (tagSum F).carrier \ Q = tagSum.piece F 0 := by
    ext x
    change (x ∈ (tagSum F).carrier ∧ x ∉ Q) ↔ x ∈ tagSum.piece F 0
    constructor
    · rintro ⟨hx, hn⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((tagSum.iUnion_piece F).symm ▸ hx)
      exact Fin.cases id (fun i h => (hn (mem_iUnion.mpr ⟨i, h⟩)).elim) i hi
    · intro hx
      refine ⟨tagSum.piece_subset F 0 hx, ?_⟩
      rintro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact Set.disjoint_left.mp (tagSum.pairwise_disjoint F (Fin.succ_ne_zero i).symm) hx hi
  have h (B : Set (Fin (tagSum F).arity → RV0 O)) (hB : isRVSet M₀ S B)
      (hsub : B ⊆ (tagSum F).carrier) (hEq : B = tagSum.piece F 0) :
      ((tagSum F).restrict B hB hsub).Isomorphic R := by
    subst B
    exact tagSum.restrict_piece_isomorphic I.laws I.sat F 0
  exact h _ _ _ he


private def BlowupData.piece {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U) :
    Fin (D.n + 1) → Set (Fin U.arity → RV0 O) :=
  Fin.cons D.remaining.carrier D.locus

private theorem BlowupData.piece_def {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (D : BlowupData U) (i : Fin (D.n + 1)) : isRVSet M₀ S (D.piece i) :=
  D.partition.1 i

private def BlowupData.preimage {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (i : Fin D.n) (A : Set (Fin U.arity → RV0 O)) :
    Set (Fin (D.source i).arity → RV0 O) :=
  {x | ∃ hx : x ∈ (D.source i).carrier, ((D.hom i).toEquiv ⟨x, hx⟩).val ∈ A}

private theorem BlowupData.preimage_def {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (D : BlowupData U) (i : Fin D.n) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    isRVSet M₀ S (D.preimage i A) :=
  ObjectLift.tagPreimage_definable (U := (D.source i).toRVObject)
    (V := (U.restrict (D.locus i) (D.definable i) (D.subset i)).toRVObject)
    (D.hom i).toEquiv (D.hom i).definable hA

private theorem BlowupData.preimage_subset {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (D : BlowupData U) (i : Fin D.n) (A : Set (Fin U.arity → RV0 O)) :
    D.preimage i A ⊆ (D.source i).carrier := fun _ h => h.choose

private def BlowupData.sourceOn {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (i : Fin D.n) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    MuRVObject M₀ S (d + 1) :=
  (D.source i).restrict (D.preimage i A) (D.preimage_def i hA) (D.preimage_subset i A)

private theorem BlowupData.sourceOn_delete {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (i : Fin D.n) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    FiniteDelete (D.sourceOn i hA) (D.coord i) :=
  finiteDelete_restrict (D.finiteDelete i) (D.preimage_def i hA) (D.preimage_subset i A)

private def BlowupData.zeroOn {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (i : Fin D.n) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    MuRVObject M₀ S (d + 1) :=
  elementaryBlowup (D.sourceOn i hA) (D.coord i) (D.sourceOn_delete i hA) (Aperture.zero _)

private theorem BlowupData.sourceOn_iso {d : ℕ} (I : RVAlgebraInputs S)
    {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (i : Fin D.n) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    (D.sourceOn i hA).Isomorphic
      (U.restrict (D.locus i ∩ A) ((D.definable i).inter hA) (inter_subset_left.trans (D.subset i))) := by
  let V := U.restrict (D.locus i) (D.definable i) (D.subset i)
  let F : (D.source i).Hom V := D.hom i
  have hmatch (x : (D.source i).carrier) :
      x.val ∈ D.preimage i A ↔ (F.toEquiv x).val ∈ D.locus i ∩ A := by
    change (∃ hx : x.val ∈ (D.source i).carrier, (F.toEquiv ⟨x.val,hx⟩).val ∈ A) ↔ _
    exact ⟨fun ⟨_, ha⟩ => ⟨(F.toEquiv x).property, ha⟩, fun h => ⟨x.property, h.2⟩⟩
  have eq := rvHomImage_eq_of_match F (B := D.locus i ∩ A) (show _ ⊆ V.carrier from inter_subset_left) hmatch
  obtain ⟨G, -⟩ := exists_restrict_rvHom I.toRVRegularityInputs F (D.preimage i A)
    (D.preimage_def i hA) (D.preimage_subset i A)
  have lift (B : Set (Fin V.arity → RV0 O)) (hB : isRVSet M₀ S B)
      (hBV : B ⊆ V.carrier) (h : B = rvHomImage F (D.preimage i A)) :
      (D.sourceOn i hA).Isomorphic (V.restrict B hB hBV) := by
    subst B
    exact ⟨G⟩
  exact lift (D.locus i ∩ A) (isRVSet_inter (D.definable i) hA) inter_subset_left eq.symm

private theorem lpcls_restrict_set_eq {k : ℕ} (U : MuRVObject M₀ S k)
    {A B : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (h : A = B) :
    (muRV M₀ S).lpcls (U.restrict A hA hAU) = (muRV M₀ S).lpcls (U.restrict B hB hBU) := by
  subst B
  rfl

private theorem BlowupData.intersect_remaining_lpcls {d : ℕ} (I : RVAlgebraInputs S)
    {U : MuRVObject M₀ S (d + 1)} (D E : BlowupData U) :
    (muRV M₀ S).lpcls D.remaining =
      (muRV M₀ S).lpcls (U.restrict (E.remaining.carrier ∩ D.remaining.carrier)
        (E.remaining.definable.inter D.remaining.definable) (inter_subset_right.trans sdiff_subset)) +
      ∑ i, (muRV M₀ S).lpcls (E.sourceOn i D.remaining.definable) := by
  let R (i : Fin (E.n + 1)) := E.piece i ∩ D.remaining.carrier
  have hR (i) := (E.piece_def i).inter D.remaining.definable
  have hd : Pairwise fun i j => Disjoint (R i) (R j) :=
    fun i j hij => (E.partition.2.1 hij).mono inter_subset_left inter_subset_left
  have hc : ⋃ i, R i = D.remaining.carrier := by
    ext x
    simp only [mem_iUnion, R]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => by
      have hx : x ∈ U.carrier := h.1
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((show ⋃ j, E.piece j = U.carrier from E.partition.2.2).symm ▸ hx)
      exact ⟨i, hi, h⟩⟩
  rw [lpcls_rv_partition I D.remaining R hR hd hc, Fin.sum_univ_succ]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
    (E.sourceOn_iso I i D.remaining.definable)).symm

private theorem aperture_eq_of_point_eq {k : ℕ} {U : MuRVObject M₀ S k}
    {a b : Aperture U} (h : a.point = b.point) : a = b := by
  cases a
  cases b
  cases h
  rfl

private def BlowupData.apertureOn {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (i : Fin D.n) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    Aperture (D.sourceOn i hA) :=
  restrictAperture (D.aperture i) (D.preimage_def i hA) (D.preimage_subset i A)

private def BlowupData.changedOn {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D : BlowupData U)
    (i : Fin D.n) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    MuRVObject M₀ S (d + 1) :=
  elementaryBlowup (D.sourceOn i hA) (D.coord i) (D.sourceOn_delete i hA) (D.apertureOn i hA)

private theorem BlowupData.changedOn_eq_zeroOn {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {D : BlowupData U} (hD : D.IsOrdinary) (i : Fin D.n)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    D.changedOn i hA = D.zeroOn i hA := by
  have ht : D.apertureOn i hA = Aperture.zero (D.sourceOn i hA) :=
    aperture_eq_of_point_eq (funext fun x => hD i ⟨x.val, D.preimage_subset i A x.property⟩)
  rw [BlowupData.changedOn, ht]
  rfl

private theorem BlowupData.changed_partition {d : ℕ} (I : RVAlgebraInputs S)
    {U : MuRVObject M₀ S (d + 1)} (D E : BlowupData U) (i : Fin D.n) :
    (muRV M₀ S).lpcls (D.changed i) =
      ∑ j : Fin (E.n + 1), (muRV M₀ S).lpcls (D.changedOn i (E.piece_def j)) := by
  let P (j : Fin (E.n + 1)) := D.preimage i (E.piece j)
  have hP (j) := D.preimage_def i (E.piece_def j)
  let F := D.hom i
  have hd : Pairwise fun j k => Disjoint (P j) (P k) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    rintro w ⟨h₁, hw₁⟩ ⟨h₂, hw₂⟩
    exact Set.disjoint_left.mp (E.partition.2.1 hjk) hw₁ hw₂
  have hc : ⋃ j, P j = (D.source i).carrier := by
    ext w
    constructor
    · intro hw
      obtain ⟨j, hj⟩ := mem_iUnion.mp hw
      exact hj.choose
    · intro hw
      let x : (D.source i).carrier := ⟨w, hw⟩
      have hx : (F.toEquiv x).val ∈ U.carrier := D.subset i (F.toEquiv x).property
      obtain ⟨j, hj⟩ := mem_iUnion.mp ((show ⋃ r, E.piece r = U.carrier from E.partition.2.2).symm ▸ hx)
      exact mem_iUnion.mpr ⟨j, hw, hj⟩
  have hp := lpcls_elementaryBlowup_partition I (D.coord i) (D.finiteDelete i) (D.aperture i) P hP hd hc

  exact hp

private theorem BlowupData.changed_partition_lpcls {d : ℕ} (I : RVAlgebraInputs S)
    {U : MuRVObject M₀ S (d + 1)} (D E : BlowupData U) (hD : D.IsOrdinary) (i : Fin D.n) :
    (muRV M₀ S).lpcls (D.changed i) =
      (muRV M₀ S).lpcls (D.zeroOn i E.remaining.definable) +
        ∑ j, (muRV M₀ S).lpcls (D.zeroOn i (E.definable j)) := by
  rw [D.changed_partition I E, Fin.sum_univ_succ]
  simp only [BlowupData.changedOn_eq_zeroOn hD]
  rfl



private def BlowupData.exterior {d : ℕ} {U : MuRVObject M₀ S (d + 1)} (D E : BlowupData U) :
    MuRVObject M₀ S (d + 1) :=
  U.restrict (E.remaining.carrier ∩ D.remaining.carrier)
    (E.remaining.definable.inter D.remaining.definable) (inter_subset_right.trans sdiff_subset)

private theorem BlowupData.complete_remaining {d : ℕ} (I : RVAlgebraInputs S)
    {U : MuRVObject M₀ S (d + 1)} (D E : BlowupData U) :
    ∃ W, BlowupStep D.result W ∧
      (muRV M₀ S).lpcls W = (muRV M₀ S).lpcls (D.exterior E) +
        (∑ i, (muRV M₀ S).lpcls (D.changed i)) +
        ∑ j, (muRV M₀ S).lpcls (E.zeroOn j D.remaining.definable) := by
  let X := D.exterior E
  let A (j : Fin E.n) := E.sourceOn j D.remaining.definable
  let R := tagSum (Fin.cons X D.changed)
  let T := tagSum (Fin.cons R A)
  let H := BlowupData.ofFamily I R A E.coord (fun i => E.sourceOn_delete i D.remaining.definable)
    (fun i => Aperture.zero (A i))
  have hR : (muRV M₀ S).lpcls R = (muRV M₀ S).lpcls X +
      ∑ i, (muRV M₀ S).lpcls (D.changed i) := by
    simp only [R, lpcls_tagSum I, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hT : (muRV M₀ S).lpcls T = (muRV M₀ S).lpcls D.result := by
    change (muRV M₀ S).lpcls (tagSum (Fin.cons R A)) = _
    rw [D.result_lpcls I, lpcls_tagSum I, Fin.sum_univ_succ]
    change (muRV M₀ S).lpcls R + (∑ i, (muRV M₀ S).lpcls (A i)) = _
    rw [hR, D.intersect_remaining_lpcls I E]
    change (muRV M₀ S).lpcls X + (∑ i, (muRV M₀ S).lpcls (D.changed i)) +
      (∑ i, (muRV M₀ S).lpcls (A i)) = (muRV M₀ S).lpcls X +
      (∑ i, (muRV M₀ S).lpcls (A i)) + (∑ i, (muRV M₀ S).lpcls (D.changed i))
    ac_rfl
  have hH : BlowupStep T H.result := ⟨H, fun _ _ => rfl, rfl⟩
  obtain ⟨W, hW, hWcls⟩ := rvStep_transport I hT hH
  refine ⟨W, hW, ?_⟩
  have hHR : (muRV M₀ S).lpcls H.remaining = (muRV M₀ S).lpcls R :=
    GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
      (BlowupData.remaining_ofFamily I R A E.coord (fun i => E.sourceOn_delete i D.remaining.definable)
        (fun i => Aperture.zero (A i)))
  rw [hWcls, H.result_lpcls I, hHR, hR]
  rfl

private theorem BlowupData.overlap_lpcls {d : ℕ} (I : RVAlgebraInputs S)
    {U : MuRVObject M₀ S (d + 1)} (D E : BlowupData U) (i : Fin D.n) (j : Fin E.n) :
    (muRV M₀ S).lpcls (D.zeroOn i (E.definable j)) =
      (muRV M₀ S).lpcls (E.zeroOn j (D.definable i)) := by
  have hu := GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
    (D.sourceOn_iso I i (E.definable j))
  have hv := GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
    (E.sourceOn_iso I j (D.definable i))
  have hmid := lpcls_restrict_set_eq U (A := D.locus i ∩ E.locus j) (B := E.locus j ∩ D.locus i)
    (isRVSet_inter (D.definable i) (E.definable j))
    (isRVSet_inter (E.definable j) (D.definable i)) (inter_subset_left.trans (D.subset i))
    (inter_subset_left.trans (E.subset j)) (Set.inter_comm _ _)
  exact lemma_5_4 I (hu.trans (hmid.trans hv.symm)) (D.coord i) (E.coord j)
    (D.sourceOn_delete i (E.definable j)) (E.sourceOn_delete j (D.definable i))

private theorem BlowupData.complete_both {d : ℕ} (I : RVAlgebraInputs S)
    {U : MuRVObject M₀ S (d + 1)} (D E : BlowupData U) (hD : D.IsOrdinary) (hE : E.IsOrdinary) :
    ∃ W X, BlowupStep D.result W ∧ BlowupStep E.result X ∧
      (muRV M₀ S).lpcls W = (muRV M₀ S).lpcls X := by
  obtain ⟨W, hW, hwcls⟩ := D.complete_remaining I E
  obtain ⟨X, hX, hxcls⟩ := E.complete_remaining I D
  refine ⟨W, X, hW, hX, ?_⟩
  let cls (X : MuRVObject M₀ S (d + 1)) := (muRV M₀ S).lpcls X
  have refine_sum (D E : BlowupData U) (hD : D.IsOrdinary) :
      (∑ i, cls (D.changed i)) =
        (∑ i, cls (D.zeroOn i E.remaining.definable)) +
          ∑ i, ∑ j, cls (D.zeroOn i (E.definable j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => D.changed_partition_lpcls I E hD i
  have hext : cls (D.exterior E) = cls (E.exterior D) :=
    lpcls_restrict_set_eq U
      (isRVSet_inter E.remaining.definable D.remaining.definable)
      (isRVSet_inter D.remaining.definable E.remaining.definable) _ _ (Set.inter_comm _ _)
  have heq :
      (∑ i, ∑ j, cls (D.zeroOn i (E.definable j))) =
      ∑ j, ∑ i, cls (E.zeroOn j (D.definable i)) := by
    calc
      _ = ∑ i, ∑ j, cls (E.zeroOn j (D.definable i)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => D.overlap_lpcls I E i j
      _ = _ := Finset.sum_comm
  rw [hwcls, hxcls]
  change cls (D.exterior E) + (∑ i, cls (D.changed i)) +
      (∑ j, cls (E.zeroOn j D.remaining.definable)) =
    cls (E.exterior D) + (∑ j, cls (E.changed j)) +
      (∑ i, cls (D.zeroOn i E.remaining.definable))
  rw [hext, refine_sum D E hD, refine_sum E D hE, heq]
  ac_rfl


/-- **Corollary 5.5**, in `μRV[k]`. -/
theorem corollary_5_5 (I : RVAlgebraInputs S) {k : ℕ} {U V U₁ V₁ : MuRVObject M₀ S k} (F : U.Hom V)
    (hU : IsBlowupOfLength 1 U U₁) (hV : IsBlowupOfLength 1 V V₁) :
    ∃ U₂ V₂ : MuRVObject M₀ S k, IsBlowupOfLength 1 U₁ U₂ ∧ IsBlowupOfLength 1 V₁ V₂ ∧
      (muRV M₀ S).lpcls U₂ = (muRV M₀ S).lpcls V₂ := by
  have hU' : BlowupStep U U₁ := single_blowup_iff.mp hU
  have hV' : BlowupStep V V₁ := single_blowup_iff.mp hV
  cases k with
  | zero => exact hU'.elim
  | succ d =>
    obtain ⟨D, hD, rfl⟩ := hU'
    obtain ⟨E, hE, rfl⟩ := hV'
    let D' := D.transport I F
    have hD' : D'.IsOrdinary := hD
    obtain ⟨W, X, hW, hX, he⟩ := D'.complete_both I E hD' hE
    obtain ⟨Y, hY, hy⟩ := rvStep_transport I (D.transport_result_class I F) hW
    exact ⟨Y, X, single_blowup_iff.mpr hY, single_blowup_iff.mpr hX, hy.trans he⟩

private theorem rvStep_diamond (I : RVAlgebraInputs S) {k : ℕ}
    {U V W X : MuRVObject M₀ S k}
    (h : (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V) (hW : BlowupStep U W)
    (hX : BlowupStep V X) :
    ∃ W' X', BlowupStep W W' ∧ BlowupStep X X' ∧
      (muRV M₀ S).lpcls W' = (muRV M₀ S).lpcls X' := by
  obtain ⟨F⟩ := (muRV_lpcls_eq_iff I).mp h
  obtain ⟨W', X', hW', hX', he⟩ := corollary_5_5 I F
    (single_blowup_iff.mpr hW) (single_blowup_iff.mpr hX)
  exact ⟨W', X', single_blowup_iff.mp hW', single_blowup_iff.mp hX', he⟩

private theorem isp_iff_common (I : RVAlgebraInputs S) {k : ℕ}
    (U V : MuRVObject M₀ S k) :
    Isp U V ↔ CommonBlowup (classBlowupStep
      (fun X : MuRVObject M₀ S k => (muRV M₀ S).lpcls X) BlowupStep)
        ((muRV M₀ S).lpcls U) ((muRV M₀ S).lpcls V) :=
  classCommon_iff (rvStep_transport I) (muRV_lpcls_eq_iff I) U V

/-- Common ordinary blowups form an equivalence on measured RV objects. -/
theorem isp_equivalence (I : RVAlgebraInputs S) (k : ℕ) :
    Equivalence (Isp (S := S) (k := k)) :=
  classCommon_equivalence (isp_iff_common I (k := k))
    (classBlowupStep_diamond (rvStep_diamond I))

/-- **Lemma 5.6**, in `μRV[k]`. -/
theorem lemma_5_6 (I : RVAlgebraInputs S) {k : ℕ} {U V U₁ V₁ : MuRVObject M₀ S k} {m n : ℕ}
    (h : (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V)
    (hU : IsBlowupOfLength m U U₁) (hV : IsBlowupOfLength n V V₁) :
    ∃ U₂ V₂ : MuRVObject M₀ S k, IsBlowupOfLength n U₁ U₂ ∧ IsBlowupOfLength m V₁ V₂ ∧
      (muRV M₀ S).lpcls U₂ = (muRV M₀ S).lpcls V₂ := by
  exact blowup_grid_of_class (rvStep_transport I) (rvStep_diamond I) h hU hV

/-- **Corollary 5.7**, in `μRV[k]`. -/
theorem corollary_5_7 (I : RVAlgebraInputs S) {k : ℕ} {U U' V V' : MuRVObject M₀ S k}
    (hU : (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls U')
    (hV : (muRV M₀ S).lpcls V = (muRV M₀ S).lpcls V') (h : Isp U V) : Isp U' V' := by
  apply (isp_iff_common I U' V').mpr
  rw [← hU, ← hV]
  exact (isp_iff_common I U V).mp h

private def trivialBlowupData {d : ℕ} (U : MuRVObject M₀ S (d + 1)) : BlowupData U where
  n := 0
  locus i := i.elim0
  definable i := i.elim0
  subset i := i.elim0
  disjoint i := i.elim0
  source i := i.elim0
  hom i := i.elim0
  coord i := i.elim0
  finiteDelete i := i.elim0
  aperture i := i.elim0

private theorem trivialBlowup_class (I : RVAlgebraInputs S) {d : ℕ}
    (U : MuRVObject M₀ S (d + 1)) :
    (muRV M₀ S).lpcls (trivialBlowupData U).result = (muRV M₀ S).lpcls U := by
  rw [BlowupData.result, lpcls_tagSum I]
  have hsum (f : Fin ((trivialBlowupData U).n + 1) → (muRV M₀ S).LevelPlus (d + 1)) :
      ∑ i, f i = f 0 := Fin.sum_univ_one _
  rw [hsum, Fin.cons_zero]
  have hB : U.carrier \ (trivialBlowupData U).locusUnion = U.carrier := by
    simp [BlowupData.locusUnion, trivialBlowupData]
  have h (A : Set (Fin U.arity → RV0 O)) (hd : isRVSet M₀ S A) (hA : A ⊆ U.carrier)
      (he : A = U.carrier) : U.restrict A hd hA = U := by
    subst A
    rcases U with ⟨⟨a, C, hC, f, hf, hnz, hfin⟩, ω, hω, hωdef⟩
    rfl
  rw [h _ _ _ hB]

/-- **Lemma 5.4**, in `μRV[k]`, in the form of the statement: length-one blowups with equal
classes (the trivial ones, by `lemma_5_4`). -/
theorem lemma_5_4_exists (I : RVAlgebraInputs S) {d : ℕ} {U V : MuRVObject M₀ S (d + 1)}
    (h : (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') :
    ∃ U₂ V₂ : MuRVObject M₀ S (d + 1),
      IsBlowupOfLength 1 (elementaryBlowup U j hj (Aperture.zero U)) U₂ ∧
      IsBlowupOfLength 1 (elementaryBlowup V j' hj' (Aperture.zero V)) V₂ ∧
      (muRV M₀ S).lpcls U₂ = (muRV M₀ S).lpcls V₂ := by
  let Ub := elementaryBlowup U j hj (Aperture.zero U)
  let Vb := elementaryBlowup V j' hj' (Aperture.zero V)
  let DU := trivialBlowupData Ub
  let DV := trivialBlowupData Vb
  refine ⟨DU.result, DV.result, single_blowup_iff.mpr ⟨DU, fun i => i.elim0, rfl⟩,
    single_blowup_iff.mpr ⟨DV, fun i => i.elim0, rfl⟩, ?_⟩
  exact (trivialBlowup_class I Ub).trans ((lemma_5_4 I h j j' hj hj').trans
    (trivialBlowup_class I Vb).symm)

end IntegrationTCVF.Section5
