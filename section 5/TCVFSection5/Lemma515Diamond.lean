module

public import TCVFSection4.DiamondMorphisms
import all TCVFSection4.RelativelyUnaryChains
import all Section2.RVReduct
import all TCVFSection4.FormGraph
import all TCVFSection4.GammaDiamond
import all TCVFSection4.DiamondIsoLift
import all TCVFSection4.LiftMorphisms

/-!
# Tagged sums and cuts for proper invariant VF objects

RV tags encode disjoint summands while preserving the field coordinates and
the volume form. In degree one, diamond steps glue across these summands
and identify a cut with the tagged sum of its pieces.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
attribute [local instance] Preorder.topology

local notation "Obj" => MuVFObject M₀ S
local notation "Point[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

variable {k r s : ℕ} {F : OrderedFieldTerms L}

private theorem negOne_mem (I : CovarianceInputs (L := L) O P F) : rv O (-1 : K) ∈ S.carrier .rv := by
  let V : TCsort → Type u := fun _ => PEmpty
  let a : ∀ s, V s → CanonicalSort O s := fun _ i => i.elim
  let n : SortedTerm L E V .vf := vfSubTerm F (vfZeroTerm F) (vfOneTerm F)
  have hn : n.realize M₀ a = -1 := by
    simp [n, realize_vfSubTerm O hO.out P I.section2.terms,
      realize_vfZeroTerm O hO.out P I.section2.terms, realize_vfOneTerm O hO.out P I.section2.terms]
  have hmem := GeneralizedEuler.Section2.SortedTerm.realize_mem S a (fun _ i => i.elim) n
  rw [← canonicalStructure_rvMap (L := L) O hO.out P]
  exact S.rvMap_mem (hn ▸ hmem)

private theorem negOne_ne : rv O (-1 : K) ≠ 1 := by
  let _ := rvLinearOrder O hO.out
  have hn : rv O (-1 : K) < 0 := (rv_lt_zero_iff O hO.out).mpr neg_one_lt_zero
  have hp : (0 : RV0 O) < 1 := by
    rw [← map_one (rv O)]
    exact (zero_lt_rv_iff O hO.out).mpr zero_lt_one
  exact (hn.trans hp).ne

private abbrev codes (r s : ℕ) := Unit ⊕ (Fin r ⊕ Fin s)

private abbrev index (r s : ℕ) := (Fintype.equivFin (codes r s)).symm

private def dbLeft (x : Point[k, r]) : Point[k, Fintype.card (codes r s)] :=
  takeMixedRV (index r s) (padRV (rv O (-1)) 1 x)

private def dbRight (x : Point[k, s]) : Point[k, Fintype.card (codes r s)] :=
  takeMixedRV (index r s) (padRVRight (rv O (-1)) 1 x)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem dbLeft_tag_inj {t t' : Fin r → RV0 O} (h :
    dbLeft (s := s) (mixedPoint (0 : Fin k → K) t) .rv =
      dbLeft (s := s) (mixedPoint (0 : Fin k → K) t') .rv) : t = t' := by
  funext i
  have he := congrFun h ((index r s).symm (.inr (.inl i)))
  change padRV (rv O (-1)) 1 (mixedPoint (0 : Fin k → K) t)
      .rv (index r s ((index r s).symm (.inr (.inl i)))) =
    padRV (rv O (-1)) 1 (mixedPoint (0 : Fin k → K) t')
      .rv (index r s ((index r s).symm (.inr (.inl i)))) at he
  rw [Equiv.apply_symm_apply] at he
  exact he

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem dbRight_tag_inj {t t' : Fin s → RV0 O} (h :
    dbRight (r := r) (mixedPoint (0 : Fin k → K) t) .rv =
      dbRight (r := r) (mixedPoint (0 : Fin k → K) t') .rv) : t = t' := by
  funext i
  have he := congrFun h ((index r s).symm (.inr (.inr i)))
  change padRVRight (rv O (-1)) 1 (mixedPoint (0 : Fin k → K) t)
      .rv (index r s ((index r s).symm (.inr (.inr i)))) =
    padRVRight (rv O (-1)) 1 (mixedPoint (0 : Fin k → K) t')
      .rv (index r s ((index r s).symm (.inr (.inr i)))) at he
  rw [Equiv.apply_symm_apply] at he
  exact he

private theorem dbLeft_ne_dbRight (x : Point[k, r]) (y : Point[k, s]) :
    dbLeft x .rv ≠ dbRight y .rv := by
  intro h
  have he := congrFun h ((index r s).symm (.inl ()))
  change padRV (rv O (-1)) 1 x .rv (index r s ((index r s).symm (.inl ()))) =
    padRVRight (rv O (-1)) 1 y .rv (index r s ((index r s).symm (.inl ()))) at he
  rw [Equiv.apply_symm_apply] at he
  exact negOne_ne he

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem dbLeft_inj : Function.Injective (dbLeft (O := O) (k := k) (r := r) (s := s)) :=
  fun _ _ h => mixed_assignment_ext (congrFun h .vf) (dbLeft_tag_inj (congrFun h .rv))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem dbRight_inj : Function.Injective (dbRight (O := O) (k := k) (r := r) (s := s)) :=
  fun _ _ h => mixed_assignment_ext (congrFun h .vf) (dbRight_tag_inj (congrFun h .rv))

private theorem dbLeft_graph (I : CovarianceInputs (L := L) O P F) :
    DefinableRelation M₀ S.carrier fun (x : Point[k, r]) y => dbLeft (s := s) x = y := by
  refine ((padRV_graph (J := Fin s) ⟨_, negOne_mem I⟩ ⟨1, one_mem_base⟩).comp
    (rvCoordinateGraph fun j => .inl (index r s j))).congr ?_
  aesop

private theorem dbRight_graph (I : CovarianceInputs (L := L) O P F) :
    DefinableRelation M₀ S.carrier fun (x : Point[k, s]) y => dbRight (r := r) x = y := by
  refine ((padRVRight_graph (I := Fin r) ⟨_, negOne_mem I⟩ ⟨1, one_mem_base⟩).comp
    (rvCoordinateGraph fun j => .inl (index r s j))).congr ?_
  aesop

private def dbPairCarrier (A B : Obj k) : Set Point[k, Fintype.card (codes A.rvArity B.rvArity)] :=
  dbLeft '' A.carrier ∪ dbRight '' B.carrier

private theorem dbPair_disjoint (A B : Obj k) :
    Disjoint (dbLeft (s := B.rvArity) '' A.carrier) (dbRight (r := A.rvArity) '' B.carrier) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, he⟩
  exact dbLeft_ne_dbRight x y (congrFun he.symm .rv)

private def dbPairEquiv (A B : Obj k) : A.carrier ⊕ B.carrier ≃ dbPairCarrier A B := by
  classical
  exact (Equiv.sumCongr (Equiv.Set.image _ _ dbLeft_inj)
    (Equiv.Set.image _ _ dbRight_inj)).trans (Equiv.Set.union (dbPair_disjoint A B)).symm

private def dbPair (I : CovarianceInputs (L := L) O P F) (A B : Obj k) : Obj k := by
  let eq := dbPairEquiv A B
  let ω := Sum.elim A.form B.form ∘ eq.symm
  refine ⟨_, dbPairCarrier A B, ?_, vfDimension_le_arity _, ?_, ω, ?_, ?_⟩
  · exact ((dbLeft_graph I).image A.definable).union ((dbRight_graph I).image B.definable)
  · intro a
    refine (((A.finiteFibers a).image fun t =>
      dbLeft (s := B.rvArity) (mixedPoint a t) .rv).union
      ((B.finiteFibers a).image fun t =>
        dbRight (r := A.rvArity) (mixedPoint a t) .rv)).subset ?_
    rintro t ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩), he⟩
    · have hv : x .vf = a := congrArg Prod.fst he
      subst a
      exact Or.inl ⟨x .rv, ⟨x, hx, rfl⟩, congrArg Prod.snd he⟩
    · have hv : x .vf = a := congrArg Prod.fst he
      subst a
      exact Or.inr ⟨x .rv, ⟨x, hx, rfl⟩, congrArg Prod.snd he⟩
  · intro x
    unfold ω Function.comp
    cases eq.symm x with
    | inl a => exact A.form_ne_zero a
    | inr b => exact B.form_ne_zero b
  · refine (((dbLeft_graph I).transpose.comp A.form_graph).union
      ((dbRight_graph I).transpose.comp B.form_graph)).congr fun x t => ?_
    constructor
    · rintro (⟨a, rfl, ha, he⟩ | ⟨b, rfl, hb, he⟩)
      · refine ⟨(eq (.inl ⟨a, ha⟩)).property, ?_⟩
        show t .rv 0 = ω (eq (.inl ⟨a, ha⟩))
        simpa only [ω, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using he
      · refine ⟨(eq (.inr ⟨b, hb⟩)).property, ?_⟩
        show t .rv 0 = ω (eq (.inr ⟨b, hb⟩))
        simpa only [ω, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using he
    · rintro ⟨hx, he⟩
      have h := eq.apply_symm_apply ⟨x, hx⟩
      rcases hv : eq.symm ⟨x, hx⟩ with a | b <;> rw [hv] at h
      · exact Or.inl ⟨a.val, congrArg Subtype.val h, a.property, by
          simpa only [ω, Function.comp_apply, hv, Sum.elim_inl] using he⟩
      · exact Or.inr ⟨b.val, congrArg Subtype.val h, b.property, by
          simpa only [ω, Function.comp_apply, hv, Sum.elim_inr] using he⟩

private theorem form_uniform (I : CovarianceInputs (L := L) O P F) {A : Obj k}
    (h : MuVFObject.IsProperInvariantObject A) :
    ∃ ρ : O.ValueGroup, ρ ≠ 0 ∧ ∀ x ∈ fromSorted A.carrier,
      ∀ a ∈ IntegrationTCVF.Section2.openPolydisc O x.1 ρ, (a, x.2) ∈ fromSorted A.carrier ∧
        (MuVFObject.formExt A) (a, x.2) = (MuVFObject.formExt A) x := by
  obtain ⟨ρ, hρ, hρf⟩ := h.2.exists_uniform I
  refine ⟨ρ, hρ, fun x hx a ha => ?_⟩
  let v := (formValue (MuVFObject.formExt A) x).2
  have hm : x.1 ∈ fiberDom (fromSorted A.carrier) (formValue (MuVFObject.formExt A)) x.2 v :=
    ⟨by simpa only [Prod.eta] using hx, by simp [v]⟩
  obtain ⟨_, _, _, hinv, _⟩ := hρf x.2 v ⟨x.1, hm⟩
  have he := (isInvariant_const_iff hρ).mp hinv _ hm ha
  exact ⟨he.1, congrFun he.2 0⟩

private theorem dbPair_uniform (I : CovarianceInputs (L := L) O P F) {A B : Obj k}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B) :
    ∃ ρ : O.ValueGroup, ρ ≠ 0 ∧ ∀ x ∈ fromSorted (dbPair I A B).carrier,
      ∀ a ∈ IntegrationTCVF.Section2.openPolydisc O x.1 ρ, (a, x.2) ∈ fromSorted (dbPair I A B).carrier ∧
        (MuVFObject.formExt (dbPair I A B)) (a, x.2) = (MuVFObject.formExt (dbPair I A B)) x := by
  obtain ⟨ρ, hρ, hρf⟩ := form_uniform I hA
  obtain ⟨δ, hδ, hδf⟩ := form_uniform I hB
  refine ⟨min ρ δ, (lt_min (zero_lt_iff.mpr hρ) (zero_lt_iff.mpr hδ)).ne', ?_⟩
  rintro ⟨a,t⟩ h b hb
  have h' : mixedPoint a t ∈ (dbPair I A B).carrier := h
  obtain ⟨u | v, hu⟩ := (dbPairEquiv A B).surjective ⟨mixedPoint a t, h'⟩
  · have he : dbLeft (s := B.rvArity) u.val = mixedPoint a t := congrArg Subtype.val hu
    have hva : u.val .vf = a := congrFun he .vf
    have hvt : dbLeft (s := B.rvArity) u.val .rv = t := congrFun he .rv
    have hmem := (mem_fromSorted_iff u.val).mp u.property
    have hb' := openPolydisc_mono a (min_le_left ρ δ) hb
    rw [← hva] at hb'
    obtain ⟨hbA, hbf⟩ := hρf (mixedTuple u.val) hmem b hb'
    let u' : A.carrier := ⟨mixedPoint b (u.val .rv), hbA⟩
    have hw : dbLeft (s := B.rvArity) u'.val = mixedPoint b t :=
      mixed_assignment_ext rfl hvt
    have hm : (b,t) ∈ fromSorted (dbPair I A B).carrier := by
      change mixedPoint b t ∈ dbPairCarrier A B
      rw [← hw]
      exact (dbPairEquiv A B (Sum.inl u')).property
    refine ⟨hm, ?_⟩
    rw [MuVFObject.formExt_of_mem _ hm, MuVFObject.formExt_of_mem _ h]
    have hu' : dbPairEquiv A B (.inl u') = ⟨mixedPoint b t, hm⟩ := Subtype.ext hw
    change Sum.elim A.form B.form ((dbPairEquiv A B).symm ⟨mixedPoint b t, hm⟩) =
      Sum.elim A.form B.form ((dbPairEquiv A B).symm ⟨mixedPoint a t, h'⟩)
    rw [← hu', ← hu]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (MuVFObject.formExt_of_mem A hbA).symm.trans
      (hbf.trans ((MuVFObject.formExt_of_mem A hmem).trans
        (congrArg A.form (Subtype.ext (mixedPoint_eta u.val)))))
  · have he : dbRight (r := A.rvArity) v.val = mixedPoint a t := congrArg Subtype.val hu
    have hva : v.val .vf = a := congrFun he .vf
    have hvt : dbRight (r := A.rvArity) v.val .rv = t := congrFun he .rv
    have hmem := (mem_fromSorted_iff v.val).mp v.property
    have hb' := openPolydisc_mono a (min_le_right ρ δ) hb
    rw [← hva] at hb'
    obtain ⟨hbB, hbf⟩ := hδf (mixedTuple v.val) hmem b hb'
    let v' : B.carrier := ⟨mixedPoint b (v.val .rv), hbB⟩
    have hw : dbRight (r := A.rvArity) v'.val = mixedPoint b t :=
      mixed_assignment_ext rfl hvt
    have hm : (b,t) ∈ fromSorted (dbPair I A B).carrier := by
      change mixedPoint b t ∈ dbPairCarrier A B
      rw [← hw]
      exact (dbPairEquiv A B (Sum.inr v')).property
    refine ⟨hm, ?_⟩
    rw [MuVFObject.formExt_of_mem _ hm, MuVFObject.formExt_of_mem _ h]
    have hv' : dbPairEquiv A B (.inr v') = ⟨mixedPoint b t, hm⟩ := Subtype.ext hw
    change Sum.elim A.form B.form ((dbPairEquiv A B).symm ⟨mixedPoint b t, hm⟩) =
      Sum.elim A.form B.form ((dbPairEquiv A B).symm ⟨mixedPoint a t, h'⟩)
    rw [← hv', ← hu]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (MuVFObject.formExt_of_mem B hbB).symm.trans
      (hbf.trans ((MuVFObject.formExt_of_mem B hmem).trans
        (congrArg B.form (Subtype.ext (mixedPoint_eta v.val)))))

private theorem dbPair_proper (I : CovarianceInputs (L := L) O P F) {A B : Obj k}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B) :
    MuVFObject.IsProperInvariantObject (dbPair I A B) := by
  obtain ⟨ρ, hρ, hf⟩ := dbPair_uniform I hA hB
  refine isProperInvariantObject_of_const I _ ⟨?_, ?_, ρ, hρ, ?_⟩
    ⟨ρ, hρ, fun x hx a ha _ => (hf x hx a ha).2⟩
  · obtain ⟨α, hα, hαb⟩ := (isBoundedVF_iff _).mp hA.1.bounded
    obtain ⟨β, hβ, hβb⟩ := (isBoundedVF_iff _).mp hB.1.bounded
    refine (isBoundedVF_iff _).mpr ⟨max α β, (ne_of_gt ((zero_lt_iff.mpr hα).trans_le (le_max_left _ _))), ?_⟩
    rintro _ ⟨⟨a,t⟩, h, rfl⟩ i
    have h' : mixedPoint a t ∈ (dbPair I A B).carrier := h
    change mixedPoint a t ∈ dbLeft '' A.carrier ∪ dbRight '' B.carrier at h'
    rcases h' with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
    · have hva : x .vf = a := congrFun he .vf
      rw [← hva]
      exact (hαb _ ⟨mixedTuple x, (mem_fromSorted_iff x).mp hx, rfl⟩ i).trans
        (le_max_left _ _)
    · have hva : x .vf = a := congrFun he .vf
      rw [← hva]
      exact (hβb _ ⟨mixedTuple x, (mem_fromSorted_iff x).mp hx, rfl⟩ i).trans
        (le_max_right _ _)
  · obtain ⟨α, hα, hαb⟩ := (isDoublyBoundedRV_iff _).mp hA.1.doublyBounded
    obtain ⟨β, hβ, hβb⟩ := (isDoublyBoundedRV_iff _).mp hB.1.doublyBounded
    let c := min α (min β 1)
    have hc : 0 < c := lt_min (zero_lt_iff.mpr hα) (lt_min (zero_lt_iff.mpr hβ) zero_lt_one)
    have hca : c ≤ α := min_le_left _ _
    have hcb : c ≤ β := (min_le_right _ _).trans (min_le_left _ _)
    have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hcmp {d x : O.ValueGroup} (hd : c ≤ d) (hx : d ≤ x ∧ x ≤ d⁻¹) :
        c ≤ x ∧ x ≤ c⁻¹ :=
      ⟨hd.trans hx.1, hx.2.trans (inv_anti₀ hc hd)⟩
    have hunit : c ≤ (1 : O.ValueGroup) ∧ (1 : O.ValueGroup) ≤ c⁻¹ := by
      exact hcmp hc1 (by simp)
    refine (isDoublyBoundedRV_iff _).mpr ⟨c, hc.ne', ?_⟩
    rintro _ ⟨⟨a,t⟩, h, rfl⟩ i
    have h' : mixedPoint a t ∈ (dbPair I A B).carrier := h
    change mixedPoint a t ∈ dbLeft '' A.carrier ∪ dbRight '' B.carrier at h'
    rcases h' with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
    · have ht : dbLeft (s := B.rvArity) x .rv = t := congrFun he .rv
      rw [← ht]
      change c ≤ unsignedValue O (padRV (rv O (-1)) 1 x .rv (index A.rvArity B.rvArity i)) ∧
        unsignedValue O (padRV (rv O (-1)) 1 x .rv (index A.rvArity B.rvArity i)) ≤ c⁻¹
      rcases index A.rvArity B.rvArity i with ⟨⟩ | j | j
      · change c ≤ unsignedValue O (rv O (-1)) ∧ unsignedValue O (rv O (-1)) ≤ c⁻¹
        simpa using hunit
      · exact hcmp hca (hαb _ ⟨mixedTuple x, (mem_fromSorted_iff x).mp hx, rfl⟩ j)
      · change c ≤ unsignedValue O 1 ∧ unsignedValue O 1 ≤ c⁻¹
        simpa using hunit
    · have ht : dbRight (r := A.rvArity) x .rv = t := congrFun he .rv
      rw [← ht]
      change c ≤ unsignedValue O (padRVRight (rv O (-1)) 1 x .rv (index A.rvArity B.rvArity i)) ∧
        unsignedValue O (padRVRight (rv O (-1)) 1 x .rv (index A.rvArity B.rvArity i)) ≤ c⁻¹
      rcases index A.rvArity B.rvArity i with ⟨⟩ | j | j
      · change c ≤ unsignedValue O 1 ∧ unsignedValue O 1 ≤ c⁻¹
        simpa using hunit
      · change c ≤ unsignedValue O (rv O (-1)) ∧ unsignedValue O (rv O (-1)) ≤ c⁻¹
        simpa using hunit
      · exact hcmp hcb (hβb _ ⟨mixedTuple x, (mem_fromSorted_iff x).mp hx, rfl⟩ j)
  · intro t
    exact (isInvariant_const_iff hρ).mpr fun a ha b hb => (hf (a,t) ha b hb).1


local notation "Pair[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

private structure DiamondTag (A X : Obj k) where
  label : (Fin A.rvArity → RV0 O) → Fin X.rvArity → RV0 O
  inj : Function.Injective label
  graph : DefinableRelation M₀ S.carrier fun (p : Point[k, A.rvArity]) q =>
    mixedPoint (p .vf) (label (p .rv)) = q
  form : ∀ p ∈ fromSorted A.carrier,
    MuVFObject.formExt A p = MuVFObject.formExt X (p.1, label p.2)

private abbrev DiamondTag.map {A X : Obj k} (T : DiamondTag A X) (p : Pair[k, A.rvArity]) :
    Pair[k, X.rvArity] :=
  (p.1, T.label p.2)

private abbrev DiamondTag.sortedMap {A X : Obj k} (T : DiamondTag A X) (p : Point[k, A.rvArity]) :
    Point[k, X.rvArity] :=
  mixedPoint (p .vf) (T.label (p .rv))

private theorem DiamondTag.map_injective {A X : Obj k} (T : DiamondTag A X) :
    Function.Injective T.map :=
  fun _ _ h => Prod.ext (congrArg (fun p : Pair[k, X.rvArity] => p.1) h)
    (T.inj (congrArg Prod.snd h))

private theorem DiamondTag.sortedMap_injective {A X : Obj k} (T : DiamondTag A X) :
    Function.Injective T.sortedMap :=
  fun _ _ h => mixed_assignment_ext (congrFun h .vf) (T.inj (congrFun h .rv))

private theorem diamond_graphRelation {A B : Obj k} (f : DiamondStep A B) :
    DefinableRelation M₀ S.carrier (fun (x : Point[k, A.rvArity]) (y : Point[k, B.rvArity]) =>
      mixedTuple x ∈ fromSorted A.carrier ∧ f.map (mixedTuple x) = mixedTuple y) :=
  MixedPred.to_relation f.graph

private theorem diamond_pred_of_relation {A B : Obj k} {R : Pair[k, A.rvArity] → Pair[k, B.rvArity] → Prop}
    (h : DefinableRelation M₀ S.carrier (fun (x : Point[k, A.rvArity]) (y : Point[k, B.rvArity]) =>
      R (mixedTuple x) (mixedTuple y))) :
    MixedPred (O := O) (J := L) (P := P) S
      (fun v t => R (v ∘ Sum.inl, t ∘ Sum.inl) (v ∘ Sum.inr, t ∘ Sum.inr)) :=
  MixedPred.of_relation h

private theorem diamondTag_graphical {A B X Y : Obj k} (T : DiamondTag A X) (U : DiamondTag B Y)
    (f : DiamondStep A B) :
    DefinableRelation M₀ S.carrier (fun (x : Point[k, X.rvArity]) (y : Point[k, Y.rvArity]) =>
      ∃ a ∈ fromSorted A.carrier, T.map a = mixedTuple x ∧ U.map (f.map a) = mixedTuple y) := by
  refine (T.graph.transpose.comp ((diamond_graphRelation f).comp U.graph)).congr fun x y => ?_
  constructor
  · rintro ⟨p, rfl, q, ⟨hp, hq⟩, rfl⟩
    exact ⟨_, hp, rfl, congrArg U.map hq⟩
  · rintro ⟨⟨a,s⟩, ha, hx, hy⟩
    let a' := (a,s)
    refine ⟨mixedPoint a s, ?_, mixedPoint (f.map a').1 (f.map a').2, ?_, ?_⟩
    · exact (congrArg (fun p => mixedPoint p.1 p.2) hx).trans (mixedPoint_eta x)
    · exact ⟨ha, rfl⟩
    · exact (congrArg (fun p => mixedPoint p.1 p.2) hy).trans (mixedPoint_eta y)

/-- Glue diamond steps on matching partitions in degree one, allowing injective RV reindexing on
each piece. -/
private theorem diamondTag_glue (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {X Y : Obj 1} (hX : MuVFObject.IsProperInvariantObject X)
    (hY : MuVFObject.IsProperInvariantObject Y) {ι : Type} [Finite ι]
    {A B : ι → Obj 1} (T : ∀ i, DiamondTag (A i) X) (U : ∀ i, DiamondTag (B i) Y)
    (hTc : (⋃ i, (T i).map '' fromSorted (A i).carrier) = fromSorted X.carrier)
    (hUc : (⋃ i, (U i).map '' fromSorted (B i).carrier) = fromSorted Y.carrier)
    (hTd : Pairwise fun i j => Disjoint ((T i).map '' fromSorted (A i).carrier)
      ((T j).map '' fromSorted (A j).carrier))
    (hUd : Pairwise fun i j => Disjoint ((U i).map '' fromSorted (B i).carrier)
      ((U j).map '' fromSorted (B j).carrier))
    (f : ∀ i, DiamondStep (A i) (B i)) : Nonempty (DiamondStep X Y) := by
  classical
  let R (x : Pair[1, X.rvArity]) (y : Pair[1, Y.rvArity]) :=
    ∃ i, ∃ a ∈ fromSorted (A i).carrier, (T i).map a = x ∧ (U i).map ((f i).map a) = y
  have hsrc : ∀ i, ∀ a ∈ fromSorted (A i).carrier, (T i).map a ∈ fromSorted X.carrier :=
    fun i a ha => hTc ▸ mem_iUnion.mpr ⟨i, mem_image_of_mem _ ha⟩
  have htgt : ∀ i, ∀ b ∈ fromSorted (B i).carrier, (U i).map b ∈ fromSorted Y.carrier :=
    fun i b hb => hUc ▸ mem_iUnion.mpr ⟨i, mem_image_of_mem _ hb⟩
  have hfun {x y z} (hy : R x y) (hz : R x z) : y = z := by
    obtain ⟨i, a, ha, rfl, rfl⟩ := hy
    obtain ⟨j, b, hb, he, rfl⟩ := hz
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (hTd h) (mem_image_of_mem _ ha) (he ▸ mem_image_of_mem _ hb)
    subst j
    rw [(T i).map_injective he]
  let g (x : Pair[1, X.rvArity]) : Pair[1, Y.rvArity] :=
    if h : ∃ y, R x y then h.choose else (0,0)
  have hg {x y} (h : R x y) : g x = y := by
    have h' : ∃ y, R x y := ⟨y, h⟩
    exact (dite_eq_left h').trans (hfun h'.choose_spec h)
  have hbranch (i) (a) (ha : a ∈ fromSorted (A i).carrier) :
      g ((T i).map a) = (U i).map ((f i).map a) := hg ⟨i, a, ha, rfl, rfl⟩
  have hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted X.carrier) g) := by
    have hR : DefinableRelation M₀ S.carrier (fun (x : Point[1, X.rvArity]) (y : Point[1, Y.rvArity]) =>
        R (mixedTuple x) (mixedTuple y)) := by
      unfold DefinableRelation
      convert (SortedDefinableOver.iUnion fun i => diamondTag_graphical (T i) (U i) (f i)) using 1
      ext w
      simp only [mem_iUnion, mem_ofPred_eq, R]
    refine (diamond_pred_of_relation (A := X) (B := Y) hR).congr fun v t => ?_
    constructor
    · rintro ⟨i, a, ha, he, hr⟩
      exact ⟨he ▸ hsrc i a ha, hg ⟨i, a, ha, he, hr⟩⟩
    · rintro ⟨ha, he⟩
      obtain ⟨i, a, hA, hTa⟩ := mem_iUnion.mp (hTc.symm ▸ ha)
      exact ⟨i, a, hA, hTa, (hbranch i a hA).symm.trans ((congrArg g hTa).trans he)⟩
  obtain ⟨G, hG, hGgraph, hGmap⟩ := gammaDiamond_total_map I.section2.terms hgraph
  have hmap (i) (p) (hp : p ∈ fromSorted (A i).carrier) :
      G ((T i).map p) = (U i).map ((f i).map p) :=
    (hG (hsrc i p hp)).trans (hbranch i p hp)
  have himage : G '' fromSorted X.carrier = fromSorted Y.carrier := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp (hTc.symm ▸ ha)
      rw [hmap i p hp]
      exact htgt i _ ((f i).image.subset (mem_image_of_mem _ hp))
    · intro hx
      obtain ⟨i, b, hb, rfl⟩ := mem_iUnion.mp (hUc.symm ▸ hx)
      obtain ⟨a, ha, rfl⟩ := (f i).image.superset hb
      exact ⟨_, hsrc i a ha, hmap i a ha⟩
  have hinj : InjOn G (fromSorted X.carrier) := by
    intro x hx y hy he
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.mp (hTc.symm ▸ hx)
    obtain ⟨j, b, hb, rfl⟩ := mem_iUnion.mp (hTc.symm ▸ hy)
    rw [hmap i a ha, hmap j b hb] at he
    have haB : (f i).map a ∈ fromSorted (B i).carrier := (f i).image.subset (mem_image_of_mem _ ha)
    have hbB : (f j).map b ∈ fromSorted (B j).carrier := (f j).image.subset (mem_image_of_mem _ hb)
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (hUd h) (mem_image_of_mem _ haB) (he.symm ▸ mem_image_of_mem _ hbB)
    subst j
    exact congrArg (T i).map ((f i).injOn ha hb ((U i).map_injective he))
  have hopen (i) (s t) := diamond_fibers_clopen I (f i).covariant s t
  have hD {i} {s : Fin (A i).rvArity → RV0 O} {t : Fin (B i).rvArity → RV0 O} :
      fiberDom (fromSorted (A i).carrier) (f i).map s t ⊆
        fiberDom (fromSorted X.carrier) G ((T i).label s) ((U i).label t) := by
    rintro b ⟨hb, hbt⟩
    exact ⟨hsrc i (b,s) hb, (congrArg Prod.snd (hmap i (b,s) hb)).trans (congrArg (U i).label hbt)⟩
  have hfield {i} {s : Fin (A i).rvArity → RV0 O} {t : Fin (B i).rvArity → RV0 O} :
      EqOn (fiberMap G ((T i).label s)) (fiberMap (f i).map s)
        (fiberDom (fromSorted (A i).carrier) (f i).map s t) := fun b hb =>
    congrArg Prod.fst (hmap i (b,s) hb.1)
  have hRange {i} {s : Fin (A i).rvArity → RV0 O} {t : Fin (B i).rvArity → RV0 O} :
      fiberRan (fromSorted (A i).carrier) (f i).map s t ⊆
        fiberRan (fromSorted X.carrier) G ((T i).label s) ((U i).label t) := by
    rintro b ⟨a, ha, rfl⟩
    exact ⟨a, hD ha, hfield ha⟩
  have hfiber {s t a} (ha : a ∈ fiberDom (fromSorted X.carrier) G s t) :
      ∃ (i : ι) (u : Fin (A i).rvArity → RV0 O) (v : Fin (B i).rvArity → RV0 O),
        (T i).label u = s ∧ (U i).label v = t ∧
          a ∈ fiberDom (fromSorted (A i).carrier) (f i).map u v := by
    obtain ⟨i, ⟨b,u⟩, hb, he⟩ := mem_iUnion.mp (hTc.symm ▸ ha.1)
    have hba : b = a := congrArg Prod.fst he
    subst b
    refine ⟨i, u, ((f i).map (a,u)).2, congrArg Prod.snd he, ?_, hb, rfl⟩
    have h := congrArg Prod.snd (hmap i (a,u) hb)
    rw [he] at h
    exact h.symm.trans ha.2
  have hdom s t : IsOpen (fiberDom (fromSorted X.carrier) G s t) := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    obtain ⟨i, u, v, rfl, rfl, h⟩ := hfiber ha
    exact Filter.mem_of_superset ((hopen i u v).1.isOpen.mem_nhds h) hD
  have hran s t : IsOpen (fiberRan (fromSorted X.carrier) G s t) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, u, v, rfl, rfl, h⟩ := hfiber ha
    exact Filter.mem_of_superset ((hopen i u v).2.isOpen.mem_nhds
      ⟨a, h, (hfield h).symm⟩) hRange
  have hcont s t : ContinuousOn (fiberMap G s) (fiberDom (fromSorted X.carrier) G s t) := by
    intro a ha
    obtain ⟨i, u, v, rfl, rfl, h⟩ := hfiber ha
    exact (((f i).cont u v).congr hfield a h).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds ((hopen i u v).1.isOpen.mem_nhds h))
  refine ⟨⟨G, isUnaryStepOn_one _ _, hinj, himage, hGgraph, hcont,
    isProperCovariant_of_bijective I (MixedPred.toTop (mixedPred_of_sorted mem_fromSorted_iff X.definable))
      hGmap hX.1 hY.1 himage hinj hcont hdom hran, ?_⟩⟩
  choose N hN hsmall hJ using fun i => (f i).jacobian
  have hNG i := ((T i).graph.image (hN i) : SortedDefinableOver M₀ S.carrier ((T i).sortedMap '' N i))
  refine ⟨⋃ i, (T i).sortedMap '' N i, SortedDefinableOver.iUnion hNG,
    vfDimLT_iUnion Idim.toVFDimensionInputs hNG (fun i =>
      vfDimLT_definableImage Idim.toVFDimensionInputs (T i).sortedMap_injective (T i).graph (hN i)
        (hsmall i)), ?_⟩
  intro x hx hN' J hJ'
  obtain ⟨i, ⟨a,s⟩, ha, he⟩ := mem_iUnion.mp (hTc.symm ▸ ((mem_fromSorted_iff x).mp hx))
  have hsx : (T i).label s = x .rv := congrArg Prod.snd he
  have hax : a = x .vf := congrArg Prod.fst he
  have hJx : HasVFJacobianAt (fiberMap G ((T i).label s)) a J := by
    rw [hsx, hax]
    exact hJ'
  let t := ((f i).map (a,s)).2
  have haD : a ∈ fiberDom (fromSorted (A i).carrier) (f i).map s t := ⟨ha, rfl⟩
  have hJF := diamond_hasVFJacobian_congr (hopen i s t).1.isOpen haD hfield hJx
  have hxi : mixedPoint a s ∉ N i := by
    intro hi
    apply hN'
    apply mem_iUnion.mpr
    refine ⟨i, mixedPoint a s, hi, ?_⟩
    exact (congrArg (fun p => mixedPoint p.1 p.2) he).trans (mixedPoint_eta x)
  have hval := hJ i (mixedPoint a s) ha hxi J hJF
  have hB : (f i).map (a,s) ∈ fromSorted (B i).carrier :=
    (f i).image.subset (mem_image_of_mem _ ha)
  rw [← he, hmap i _ ha, ← (T i).form (a,s) ha, ← (U i).form _ hB]
  exact hval

private def dbLeftTag (I : CovarianceInputs (L := L) O P F) (A B : Obj k) :
    DiamondTag A (dbPair I A B) where
  label s := dbLeft (s := B.rvArity) (mixedPoint (0 : Fin k → K) s) .rv
  inj := fun _ _ => dbLeft_tag_inj
  graph := dbLeft_graph I
  form := by
    rintro ⟨a,s⟩ hp
    let q : A.carrier := ⟨mixedPoint a s, hp⟩
    have hq : (a, dbLeft (s := B.rvArity) (mixedPoint (0 : Fin k → K) s) .rv) ∈
        fromSorted (dbPair I A B).carrier := (dbPairEquiv A B (.inl q)).property
    refine (MuVFObject.formExt_of_mem A hp).trans (Eq.trans ?_ (MuVFObject.formExt_of_mem _ hq).symm)
    change A.form q = Sum.elim A.form B.form ((dbPairEquiv A B).symm (dbPairEquiv A B (.inl q)))
    rw [Equiv.symm_apply_apply]
    rfl

private def dbRightTag (I : CovarianceInputs (L := L) O P F) (A B : Obj k) :
    DiamondTag B (dbPair I A B) where
  label s := dbRight (r := A.rvArity) (mixedPoint (0 : Fin k → K) s) .rv
  inj := fun _ _ => dbRight_tag_inj
  graph := dbRight_graph I
  form := by
    rintro ⟨a,s⟩ hp
    let q : B.carrier := ⟨mixedPoint a s, hp⟩
    have hq : (a, dbRight (r := A.rvArity) (mixedPoint (0 : Fin k → K) s) .rv) ∈
        fromSorted (dbPair I A B).carrier := (dbPairEquiv A B (.inr q)).property
    refine (MuVFObject.formExt_of_mem B hp).trans (Eq.trans ?_ (MuVFObject.formExt_of_mem _ hq).symm)
    change B.form q = Sum.elim A.form B.form ((dbPairEquiv A B).symm (dbPairEquiv A B (.inr q)))
    rw [Equiv.symm_apply_apply]
    rfl

private def dbPairTag (I : CovarianceInputs (L := L) O P F) (A B : Obj k) (i : Bool) :
    DiamondTag (cond i A B) (dbPair I A B) :=
  i.rec (dbRightTag I A B) (dbLeftTag I A B)

private theorem dbPairTag_cover (I : CovarianceInputs (L := L) O P F) (A B : Obj k) :
    (⋃ i : Bool, (dbPairTag I A B i).map '' fromSorted (cond i A B).carrier) =
      fromSorted (dbPair I A B).carrier := by
  have h (i : Bool) : (dbPairTag I A B i).map '' fromSorted (cond i A B).carrier =
      cond i ((dbLeftTag I A B).map '' fromSorted A.carrier)
        ((dbRightTag I A B).map '' fromSorted B.carrier) := by
    cases i <;> rfl
  simp_rw [h]
  rw [← Set.union_eq_iUnion]
  ext x
  constructor
  · rintro (⟨⟨a,s⟩, ha, rfl⟩ | ⟨⟨a,s⟩, ha, rfl⟩)
    · exact (dbPairEquiv A B (.inl ⟨_, ha⟩)).property
    · exact (dbPairEquiv A B (.inr ⟨_, ha⟩)).property
  · rintro h
    change mixedPoint x.1 x.2 ∈ dbLeft '' A.carrier ∪ dbRight '' B.carrier at h
    rcases h with ⟨p, hp, he⟩ | ⟨p, hp, he⟩
    · exact Or.inl ⟨mixedTuple p, (mem_fromSorted_iff p).mp hp, congrArg mixedTuple he⟩
    · exact Or.inr ⟨mixedTuple p, (mem_fromSorted_iff p).mp hp, congrArg mixedTuple he⟩

private theorem dbPairTag_disjoint (I : CovarianceInputs (L := L) O P F) (A B : Obj k) :
    Pairwise fun i j : Bool => Disjoint
      ((dbPairTag I A B i).map '' fromSorted (cond i A B).carrier)
      ((dbPairTag I A B j).map '' fromSorted (cond j A B).carrier) := by
  have hd : Disjoint ((dbLeftTag I A B).map '' fromSorted A.carrier)
      ((dbRightTag I A B).map '' fromSorted B.carrier) := by
    rw [disjoint_left]
    rintro _ ⟨⟨a,s⟩, _, rfl⟩ ⟨⟨b,t⟩, _, he⟩
    exact dbLeft_ne_dbRight (mixedPoint a s) (mixedPoint b t) (congrArg Prod.snd he.symm)
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact hd.symm
  · exact hd
  · exact (hij rfl).elim

/-- Diamond steps on two summands induce a diamond step on their tagged sum in degree one. -/
private theorem dbPair_iso (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {A B C D : Obj 1} (hA : MuVFObject.IsProperInvariantObject A)
    (hB : MuVFObject.IsProperInvariantObject B) (hC : MuVFObject.IsProperInvariantObject C)
    (hD : MuVFObject.IsProperInvariantObject D) (f : DiamondStep A C) (g : DiamondStep B D) :
    Nonempty (DiamondStep (dbPair I A B) (dbPair I C D)) :=
  diamondTag_glue I Idim (dbPair_proper I hA hB) (dbPair_proper I hC hD)
    (dbPairTag I A B) (dbPairTag I C D) (dbPairTag_cover I A B) (dbPairTag_cover I C D)
    (dbPairTag_disjoint I A B) (dbPairTag_disjoint I C D) (fun i => i.rec g f)

private def dbRestrictionTag {A : Obj k} {D : Set Point[k, A.rvArity]}
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A.carrier) :
    DiamondTag (IntegrationTCVF.Section3.MuVFObject.restrict A D hD hDA) A where
  label := id
  inj := Function.injective_id
  graph := DefinableRelation.diagonal.congr fun a b => by
    change a = b ↔ (mixedPoint (a .vf) (a .rv) : Point[k, A.rvArity]) = b
    exact ⟨fun he => (mixedPoint_eta a).trans he, fun he => (mixedPoint_eta a).symm.trans he⟩
  form := by
    rintro ⟨a,s⟩ ha
    exact (MuVFObject.formExt_of_mem _ ha).trans (MuVFObject.formExt_of_mem A (hDA ha)).symm

/-- In degree one a cut is isomorphic to the tagged sum of its pieces by a diamond step. -/
private theorem dbPair_cut (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {A B C : (muVFDiamondLevels O L P S).Obj 1} (h : (muVFDiamondLevels O L P S).IsCut A B C) :
    Nonempty (DiamondStep A.1 (dbPair I B.1 C.1)) := by
  obtain ⟨X, Y, hX, hY, hXA, hYA, hd, hc, ⟨f⟩, ⟨g⟩⟩ := h
  let P (i : Bool) : Obj 1 :=
    cond i (IntegrationTCVF.Section3.MuVFObject.restrict A.1 X hX hXA)
      (IntegrationTCVF.Section3.MuVFObject.restrict A.1 Y hY hYA)
  let T (i : Bool) : DiamondTag (P i) A.1 := i.rec (dbRestrictionTag hY hYA) (dbRestrictionTag hX hXA)
  have steps (i : Bool) : DiamondStep (P i) (cond i B.1 C.1) := by
    cases i
    · exact g
    · exact f
  refine diamondTag_glue I Idim A.2 (dbPair_proper I B.2 C.2) T (dbPairTag I B.1 C.1) ?_
    (dbPairTag_cover I B.1 C.1) ?_ (dbPairTag_disjoint I B.1 C.1) steps
  · have h (i : Bool) : (T i).map '' fromSorted (P i).carrier =
        cond i (fromSorted X) (fromSorted Y) := by
      have e : (fun p : Pair[1, A.1.rvArity] => (p.1,p.2)) = id := rfl
      cases i
      · change (fun p : Pair[1, A.1.rvArity] => (p.1,p.2)) '' fromSorted Y = _
        rw [e, image_id]
        rfl
      · change (fun p : Pair[1, A.1.rvArity] => (p.1,p.2)) '' fromSorted X = _
        rw [e, image_id]
        rfl
    simp_rw [h]
    rw [← Set.union_eq_iUnion]
    ext a
    change mixedPoint a.1 a.2 ∈ X ∪ Y ↔ mixedPoint a.1 a.2 ∈ A.1.carrier
    rw [hc]
  · have hd' : Disjoint (fromSorted X) (fromSorted Y) :=
      disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd ha hb
    have e : (fun p : Pair[1, A.1.rvArity] => (p.1,p.2)) = id := rfl
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · change Disjoint ((fun p : Pair[1, A.1.rvArity] => (p.1,p.2)) '' fromSorted Y)
        ((fun p : Pair[1, A.1.rvArity] => (p.1,p.2)) '' fromSorted X)
      simpa only [e, image_id] using hd'.symm
    · change Disjoint ((fun p : Pair[1, A.1.rvArity] => (p.1,p.2)) '' fromSorted X)
        ((fun p : Pair[1, A.1.rvArity] => (p.1,p.2)) '' fromSorted Y)
      simpa only [e, image_id] using hd'
    · exact (hij rfl).elim

end IntegrationTCVF.Section5
