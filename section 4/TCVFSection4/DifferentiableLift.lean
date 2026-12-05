module

public import TCVFSection4.BijectionLift
public import TCVFSection3.StrictPartials
import all TCVFSection4.BijectionLift
import all TCVFSection4.IsoLift
import TCVFSection4.LiftRegularLocus
import TCVFSection4.PureUnaryFactorization
import TCVFSection4.SpecialMorphisms
import Section2.FieldReduct
import all Section2.RecoveredValuedField
import Section5.DefinableCovers
import all Section5.LiftDimensionInduction

/-!
# Lemma 4.19 with differentiability

For sets with nonzero coordinates (as in `BijectionLift`): a definable `RV`-valued map has a
definable field completion with strict partial derivatives at every point of its lifted domain
(`exists_strict_completion`), and a definable bijection of sets in `RV^k` lifts to a definable
bijection of their lifts with strict partial derivatives at every point (`exists_strict_lift`).
The completions and lifts of `BijectionLift` are regular off a definable set of `VF`-dimension
less than the arity; the labels whose `RV`-polydiscs meet it have smaller `RV`-dimension, and are
handled by induction on the `RV`-dimension. Every point lies with its whole `RV`-polydisc in one
piece, so the glued map has strict partials everywhere.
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
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- Definability of the full graph of a field tuple map. -/
private abbrev liftTupleGraph {S : SortedSubstructure M₀} {k m : ℕ}
    (f : (Fin k → K) → Fin m → K) : Prop :=
  MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin m) (R := Empty)
    (fun v _ => v ∘ Sum.inr = f (v ∘ Sum.inl))

/-- Maps agreeing on a nonzero RV fiber have the same strict partials there. -/
private theorem strictPartials_of_rv_agreement {k m : ℕ} {c : K}
    (hc0 : c ≠ 0) (hc : O.valuation c < 1) {f g : (Fin k → K) → Fin m → K}
    {a : Fin k → K} {D : Matrix (Fin m) (Fin k) K} (ha : ∀ i, rv O (a i) ≠ 0)
    (hD : HasStrictPartialsAt f a D) (he : ∀ b, rv O ∘ b = rv O ∘ a → f b = g b) :
    HasStrictPartialsAt g a D := by
  let : OrderTopology K := ⟨rfl⟩
  have h := (isClopen_rv_tuple_fiber hc0 hc (t := rv O ∘ a) ha).2.mem_nhds
    (show a ∈ {b | rv O ∘ b = rv O ∘ a} from rfl)
  obtain ⟨ε, hε, hb⟩ := IntegrationTCVF.Section3.exists_box_subset h
  exact hD.congr_nhds hε fun b h => he b (hb b h)

/-- A finite disjoint family of definable RV loci allows definable patching of field maps. -/
private theorem strictLift_glue {S : SortedSubstructure M₀} {k m : ℕ} {ι : Type} [Finite ι]
    (A : ι → Set (Fin k → RV0 O)) (hA : ∀ i, isRVSet M₀ S (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (f : ι → (Fin k → K) → Fin m → K) (hf : ∀ i, liftTupleGraph (S := S) (f i))
    (g : (Fin k → K) → Fin m → K) (hg : liftTupleGraph (S := S) g) :
    ∃ F : (Fin k → K) → Fin m → K, liftTupleGraph (S := S) F ∧
      (∀ i a, rv O ∘ a ∈ A i → F a = f i a) ∧
      ∀ a, (∀ i, rv O ∘ a ∉ A i) → F a = g a := by
  classical
  let F (a : Fin k → K) := if h : ∃ i, rv O ∘ a ∈ A i then f h.choose a else g a
  have patch i a (ha : rv O ∘ a ∈ A i) : F a = f i a := by
    have h : ∃ j, rv O ∘ a ∈ A j := ⟨i, ha⟩
    have hi : h.choose = i := by
      by_contra hne
      exact disjoint_left.mp (hdisj hne) h.choose_spec ha
    change (if h : ∃ i, rv O ∘ a ∈ A i then f h.choose a else g a) = f i a
    rw [dite_eq_left h, hi]
  have fallback a (ha : ∀ i, rv O ∘ a ∉ A i) : F a = g a :=
    dite_eq_right fun ⟨i, hi⟩ => ha i hi
  have dom i := (mixedPred_rv_preimage (hA i)).comap (I' := Fin k ⊕ Fin m) Sum.inl
    (id : Empty → Empty)
  have hp := MixedPred.iInter fun i => (dom i).imp (hf i)
  have hfall := (MixedPred.iInter fun i => (dom i).not).imp hg
  refine ⟨F, (hp.and hfall).congr ?_, patch, fallback⟩
  intro v t
  refine ⟨fun ⟨hv, hw⟩ => ?_, fun hv => ⟨?_, ?_⟩⟩
  · by_cases ha : ∃ i, rv O ∘ (v ∘ Sum.inl) ∈ A i
    · obtain ⟨i, hi⟩ := ha
      exact (hv i hi).trans (patch i _ hi).symm
    · have hn i : rv O ∘ (v ∘ Sum.inl) ∉ A i := fun hi => ha ⟨i, hi⟩
      exact (hw hn).trans (fallback _ hn).symm
  · exact fun i hi => hv.trans (patch i _ hi)
  · exact fun hn => hv.trans (fallback _ hn)

/-- The labels in a nonzero RV set that meet a small definable field set are small. -/
private theorem strictLift_bad_labels {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    {k : ℕ} {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {A : Set (Fin k → RV0 O)} (hA : isRVSet M₀ S A) (hA0 : ∀ u ∈ A, ∀ i, u i ≠ 0)
    {N : Set (Fin k → K)}
    (hN : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Empty)
      (fun a _ => a ∈ N)) (hNi : interior N = ∅) :
    isRVSet M₀ S (A ∩ (fun a => rv O ∘ a) '' N) ∧
      RVDimLT O (A ∩ (fun a => rv O ∘ a) '' N) k :=
  ⟨isRVSet_inter hA (isRVSet_rv_image_of_mixedPred hN),
    rvDimLT_rv_image_of_interior_eq_empty Lin hc0 hc hN hNi hA0⟩

/-- Pulling a tuple map back along a coordinate projection preserves definability. -/
private theorem liftTupleGraph_comp_projection {S : SortedSubstructure M₀} {k d m : ℕ}
    (p : Fin d → Fin k) {f : (Fin d → K) → Fin m → K} (hf : liftTupleGraph (S := S) f) :
    liftTupleGraph (S := S) (fun a => f (a ∘ p)) :=
  (hf.comap (Sum.elim (Sum.inl ∘ p) Sum.inr) (id : Empty → Empty)).congr
    fun _ _ => Iff.rfl

/-- Adding the valuation predicate leaves field term closure unchanged. -/
private theorem convexLanguage_closure_eq {D : Set K} :
    letI := valuedStructureOfSorted M₀ (∅ : Set K)
    (Substructure.closure (convexLanguage L) D : Set K) = Substructure.closure L D := by
  let := valuedStructureOfSorted M₀ (∅ : Set K)
  let i : L →ᴸ convexLanguage L := LHom.sumInl
  let : i.IsExpansionOn K := valuedStructureOfSorted_expansion O hO.out P ∅
  let B := Substructure.closure L D
  let Bv : (convexLanguage L).Substructure K :=
    ⟨B, fun f a ha => by
      cases f with
      | inl f =>
        change Structure.funMap (i.onFunction f) a ∈ B
        rw [LHom.map_onFunction]
        exact B.fun_mem f a ha
      | inr f => exact f.elim⟩
  exact Set.Subset.antisymm ((Substructure.closure_le (S := Bv)).mpr Substructure.subset_closure)
    ((Substructure.closure_le (S := i.substructureReduct (Substructure.closure _ D))).mpr
      Substructure.subset_closure)

/-- On a definable piece where a scalar map is constant or gives an injective coordinate
replacement, it has strict partials off a definable set of empty interior. -/
private theorem scalar_chart_regular {S : SortedSubstructure M₀} (I : MuVFInputs S) {n : ℕ}
    {f : (Fin n → K) → K} {C : Set (Fin n → K)}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl)))
    (hC : MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
      (fun a _ => a ∈ C))
    (hchart : (∃ c, ∀ x ∈ C, f x = c) ∨
      ∃ i : Fin n, Set.InjOn (fun x => Function.update x i (f x)) C) :
    ∃ N : Set (Fin n → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun a _ => a ∈ N) ∧
      interior N = ∅ ∧
      ∀ a ∈ C, a ∉ N → ∃ D, HasStrictPartialsAt (fun x (_ : Fin 1) => f x) a D := by
  classical
  let : OrderTopology K := ⟨rfl⟩
  have regular {g : (Fin n → K) → Fin n → K} (hgi : InjOn g C)
      (hg : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
        (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl))) := by
    have hgraph := (hC.comap Sum.inl id).and hg
    have himg : MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
        (fun a _ => a ∈ g '' C) :=
      ((hgraph.comap Sum.swap id).exists_vf).congr fun a _ => by
        change (∃ x, x ∈ C ∧ a = g x) ↔ a ∈ g '' C
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    have hbij : BijOn g C (g '' C) := ⟨mapsTo_image _ _, hgi, surjOn_image _ _⟩
    exact IntegrationTCVF.Section4.exists_pureField_regularLocus I hC himg hgraph hbij
      hgi.leftInvOn_invFunOn
  rcases hchart with ⟨c, hc⟩ | ⟨i, hi⟩
  · have hg : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
        (fun v _ => v ∘ Sum.inr = id (v ∘ Sum.inl)) :=
      (MixedPred.iInter fun j : Fin n =>
        MixedPred.eq_vf (S := S) (R := Empty) (Sum.inr j) (Sum.inl j)).congr
        fun _ _ => ⟨funext, congrFun⟩
    obtain ⟨N, hN, hNi, hgood⟩ := regular (g := id) (Function.injective_id.injOn) hg
    refine ⟨N, hN, hNi, fun a ha hn => ?_⟩
    obtain ⟨δ, hδ, hbox⟩ := IntegrationTCVF.Section3.exists_box_subset
      (mem_interior_iff_mem_nhds.mp (hgood a ha hn).1)
    have H : HasStrictPartialsAt (fun _ : Fin n → K => fun _ : Fin 1 => c) a 0 := by
      intro ε hε
      exact ⟨1, zero_lt_one, fun x _ i y _ _ => by
        simpa using mul_nonneg hε.le (abs_nonneg (y - x i))⟩
    exact ⟨0, H.congr_nhds hδ (fun x hx => funext fun _ => (hc x (hbox x hx)).symm)⟩
  · let g (x : Fin n → K) := Function.update x i (f x)
    have hg : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Empty)
        (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl)) := by
      have h₁ := hf.comap (Sum.elim Sum.inl fun _ => Sum.inr i) id
      have h₂ := MixedPred.iInter fun j : {j : Fin n // j ≠ i} =>
        MixedPred.eq_vf (S := S) (R := Empty) (Sum.inr j.val) (Sum.inl j.val)
      refine (h₁.and h₂).congr fun v _ => ?_
      constructor
      · rintro ⟨h, eq⟩
        funext j
        by_cases hj : j = i
        · subst j
          simpa [g, Function.comp_def] using h
        · simpa [g, Function.update_of_ne hj] using eq ⟨j, hj⟩
      · intro h
        refine ⟨?_, fun j => ?_⟩
        · simpa [g, Function.comp_def] using congrFun h i
        · simpa [g, Function.update_of_ne j.property] using congrFun h j.val
    obtain ⟨N, hN, hNi, hgood⟩ := regular hi hg
    refine ⟨N, hN, hNi, fun a ha hn => ?_⟩
    obtain ⟨_, _, D, _, hD, _, _⟩ := hgood a ha hn
    refine ⟨fun _ j => D i j, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := hD ε hε
    refine ⟨δ, hδ, fun x hx j y hy _ => ?_⟩
    simpa [g] using hbound x hx j y hy i

/-- A total definable scalar field function takes values in the closure of its arguments. -/
private theorem definable_scalar_mem_closure {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    {n : ℕ}
    {f : (Fin n → K) → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl))) (a : Fin n → K) :
    f a ∈ Substructure.closure L (S.carrier .vf ∪ Set.range a) := by
  have hR : DefinableRelation M₀ S.carrier
      (fun x : fieldAssignment n (CanonicalSort O) =>
        fun y : fieldAssignment 1 (CanonicalSort O) => y .vf 0 = f (x .vf)) := by
    let ρ : ∀ s, VRVars (Fin n ⊕ Unit) Empty s →
        SumVariables (MixedVariables n Empty) (MixedVariables 1 Empty) s
      | .vf => Sum.map id (fun _ => 0)
      | .rv => Empty.elim
    exact SortedDefinableOver.pullback_relabel hf ρ
  let x := fieldTupleAssignment (X := CanonicalSort O) a
  obtain ⟨T, hT⟩ := field_term_witness_of_elementary hR x (Lin.elem n x)
    ⟨fieldTupleAssignment (fun _ => f a), rfl⟩
  have hm : f a ∈ ((M₀).termGenerated (namedFieldAssignment S x)).carrier .vf := by
    change (T 0).realize M₀ (namedFieldAssignment S x) = f a at hT
    rw [← hT]
    exact ⟨T 0, rfl⟩
  rw [vf_carrier_termGenerated_eq O hO.out P] at hm
  have hr : Set.range (namedFieldAssignment S x .vf) = S.carrier .vf ∪ Set.range a := by
    ext b
    exact ⟨fun ⟨i, h⟩ => by cases i with
      | inl c => exact Or.inl (h ▸ c.property)
      | inr j => exact Or.inr ⟨j, h⟩,
      fun h => h.elim (fun hb => ⟨.inl ⟨b,hb⟩, rfl⟩)
        (fun ⟨j,hj⟩ => ⟨.inr j,hj⟩)⟩
  rwa [hr] at hm

/-- The graph of a term over the base, with field coordinates supplied by a tuple. -/
private theorem mixedPred_eq_valuedTerm {S : SortedSubstructure M₀} {n : ℕ} {I : Type}
    (i : I) (p : Fin n → I) (t : (convexLanguage L).Term ((S.carrier .vf) ⊕ Fin n)) :
    letI := valuedStructureOfSorted M₀ (∅ : Set K)
    MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun x _ => x i = t.realize (Sum.elim Subtype.val (x ∘ p))) := by
  let := valuedStructureOfSorted M₀ (∅ : Set K)
  let name (j : (S.carrier .vf) ⊕ Fin n) :
      SortedTerm L E (WithBase S.carrier (VRVars I Empty)) .vf := .var (Sum.map id p j)
  refine ⟨.equal (.var (.inr i)) (liftValuedTerm name t), fun x => ?_⟩
  change x .vf i = _ ↔ x .vf i = (liftValuedTerm name t).realize M₀
    (fun s => Sum.elim Subtype.val (x s))
  rw [realize_liftValuedTerm M₀ (∅ : Set K)]
  rw [show (fun j => (name j).realize M₀ (fun s => Sum.elim Subtype.val (x s))) =
    Sum.elim Subtype.val (x .vf ∘ p) from funext fun j => by cases j <;> rfl]

/-- An injective coordinate replacement or a constant chart contains every input. -/
private theorem exists_scalar_chart {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    (Idim : MuVFInputs S) {n : ℕ} {f : (Fin n → K) → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl))) (a : Fin n → K) :
    ∃ C : Set (Fin n → K), a ∈ C ∧
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun x _ => x ∈ C) ∧
      ((∃ c : K, ∀ x ∈ C, f x = c) ∨
        (∃ i : Fin n, InjOn (fun x => Function.update x i (f x)) C)) := by
  classical
  let := valuedStructureOfSorted M₀ (∅ : Set K)
  let C (U : Set K) := Substructure.closure (convexLanguage L) U
  by_cases hconst : f a ∈ C (S.carrier .vf)
  · have hfa : f a ∈ S.carrier .vf := by
      change f a ∈ (Substructure.closure (convexLanguage L) (S.carrier .vf) : Set K) at hconst
      rw [convexLanguage_closure_eq (O := O) (P := P)] at hconst
      change f a ∈ Substructure.closure L (vfReductOfSortedSubstructure O hO.out P S : Set K)
        at hconst
      rwa [Substructure.closure_eq] at hconst
    have heq : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = f a) :=
      SortedDefinableOver.coordinate_eq_parameter (M := M₀)
        (Var := VRVars (Fin n ⊕ Unit) Empty) .vf (.inr ()) ⟨f a, hfa⟩
    refine ⟨{x | f x = f a}, rfl, ((hf.and heq).exists_vf).congr ?_,
      Or.inl ⟨f a, fun _ h => h⟩⟩
    intro x _
    exact ⟨fun ⟨y, hy, hz⟩ => hy.symm.trans hz, fun h => ⟨fun _ => f x, rfl, h⟩⟩
  · let U (s : Finset (Fin n)) := S.carrier .vf ∪ a '' (↑s : Set (Fin n))
    have hcl : f a ∈ C (U Finset.univ) := by
      change f a ∈ (Substructure.closure (convexLanguage L) (U Finset.univ) : Set K)
      rw [convexLanguage_closure_eq (O := O) (P := P)]
      simpa [U] using definable_scalar_mem_closure Lin hf a
    let choices := (Finset.univ : Finset (Finset (Fin n))).filter (fun s => f a ∈ C (U s))
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image choices Finset.card
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
    have hsc := (Finset.mem_filter.mp hs).2
    have hsne : s.Nonempty := by
      by_contra! hz
      rw [hz] at hsc
      exact hconst (by simpa [U] using hsc)
    obtain ⟨i, hi⟩ := hsne
    have hn : f a ∉ C (U (s.erase i)) := by
      intro hh
      have hm := hmin (s.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      exact (Finset.card_erase_lt_of_mem hi).not_ge hm
    have hsub : U s ⊆ insert (a i) (U (s.erase i)) := by
      rintro x (hx | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl hx)
      · by_cases hij : j = i
        · exact Or.inl (congrArg a hij)
        · exact Or.inr (Or.inr ⟨j, Finset.mem_erase.mpr ⟨hij, hj⟩, rfl⟩)
    have hxi := Idim.recovery.exchange (U (s.erase i)) (a i) (f a)
      (Substructure.closure_mono hsub hsc) hn
    let upd (x : Fin n → K) := Function.update x i (f x)
    have hsub' : insert (f a) (U (s.erase i)) ⊆
        Set.range (Sum.elim (Subtype.val : S.carrier .vf → K) (upd a)) := by
      rintro x (hx | (hx | ⟨j, hj, rfl⟩))
      · exact ⟨.inr i, (Function.update_self i _ _).trans hx.symm⟩
      · exact ⟨.inl ⟨x,hx⟩, rfl⟩
      · exact ⟨.inr j, Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _⟩
    obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp
      (Substructure.closure_mono hsub' hxi)
    let v := Sum.elim (Subtype.val : S.carrier .vf → K) (upd a)
    let pick (x : Set.range v) := x.property.choose
    let τ := t.relabel pick
    have hτ : τ.realize v = a i := by
      dsimp [τ]
      rwa [Term.realize_relabel, show v ∘ pick = Subtype.val from
        funext fun x => x.property.choose_spec]
    let B : Set (Fin n → K) := {x | x i = τ.realize (Sum.elim Subtype.val (upd x))}
    let p (j : Fin n) : Fin n ⊕ Unit := if i = j then .inr () else .inl j
    have hT := mixedPred_eq_valuedTerm (S := S) (.inl i) p τ
    have hT' : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
        (fun v _ => v (.inl i) = τ.realize
          (Sum.elim Subtype.val (Function.update (v ∘ Sum.inl) i (v (.inr ()))))) :=
      hT.congr fun v _ => by
        have eq : v ∘ p = Function.update (v ∘ Sum.inl) i (v (.inr ())) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [p]
          · simp [p, hj, Ne.symm hj, Function.update_of_ne]
        rw [eq]
    refine ⟨B, hτ.symm, ((hf.and hT').exists_vf).congr ?_, Or.inr ⟨i, ?_⟩⟩
    · intro x _
      refine ⟨?_, fun h => ⟨fun _ => f x, rfl, h⟩⟩
      rintro ⟨y, hy, hz⟩
      change y () = f x at hy
      change x i = τ.realize (Sum.elim Subtype.val (Function.update x i (y ()))) at hz
      rw [hy] at hz
      exact hz
    · intro x hx y hy he
      funext j
      by_cases hj : j = i
      · subst j
        exact hx.trans ((congrArg (fun w => τ.realize (Sum.elim Subtype.val w)) he).trans hy.symm)
      · simpa only [Function.update_of_ne hj] using congrFun he j

/-- Finite unions of definable field sets of empty interior have empty interior. -/
private theorem pureField_biUnion_interior_eq_empty {S : SortedSubstructure M₀}
    (I : VFDimensionInputs S)
    {n : ℕ} {J : Type*} (F : Finset J) (N : J → Set (Fin n → K))
    (hd : ∀ j ∈ F, MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
      (fun a _ => a ∈ N j)) (hi : ∀ j ∈ F, interior (N j) = ∅) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
      (fun a _ => a ∈ ⋃ j ∈ F, N j) ∧ interior (⋃ j ∈ F, N j) = ∅ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, interior_empty, and_true]
    exact ⟨SortedFormula.falsum, fun _ => Iff.rfl⟩
  | @insert j F hj ih =>
    have hdj := hd j (Finset.mem_insert_self j F)
    obtain ⟨hdf, hif⟩ := ih (fun k hk => hd k (Finset.mem_insert_of_mem hk))
      (fun k hk => hi k (Finset.mem_insert_of_mem hk))
    rw [Finset.set_biUnion_insert]
    exact ⟨hdj.or hdf, pureField_union_interior_eq_empty I hdj hdf
      (hi j (Finset.mem_insert_self j F)) hif⟩

/-- A total definable scalar field map has strict partials off a definable set of empty interior. -/
private theorem exists_scalar_smooth_locus {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    (Idim : MuVFInputs S) {n : ℕ} {f : (Fin n → K) → K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl))) :
    ∃ N : Set (Fin n → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun a _ => a ∈ N) ∧
      interior N = ∅ ∧
      ∀ a ∉ N, ∃ D, HasStrictPartialsAt (fun x (_ : Fin 1) => f x) a D := by
  classical
  let Chart := {C : Set (Fin n → K) //
    MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty) (fun x _ => x ∈ C) ∧
      ((∃ c : K, ∀ x ∈ C, f x = c) ∨
        (∃ i : Fin n, InjOn (fun x => Function.update x i (f x)) C))}
  let A := (univ : Set (fieldAssignment n (CanonicalSort O)))
  let B (c : Chart) : Set (fieldAssignment n (CanonicalSort O)) := {x | x .vf ∈ c.val}
  have hA : SortedDefinableOver M₀ S.carrier A :=
    ⟨SortedFormula.falsum.neg, fun _ => by
      simp [A, SortedFormula.realize_neg, SortedFormula.realize]⟩
  obtain ⟨F, hF⟩ := finite_definable_cover (Lin.satVF n) A hA B (fun c => c.property.1) (by
    intro x _
    obtain ⟨C, hx, hC, hchart⟩ := exists_scalar_chart Lin Idim hf (x .vf)
    exact ⟨⟨C, hC, hchart⟩, hx⟩)
  choose N hN hi hs using fun c : Chart => scalar_chart_regular Idim hf c.property.1 c.property.2
  obtain ⟨hN', hNi⟩ := pureField_biUnion_interior_eq_empty Idim.toVFDimensionInputs F N
    (fun c _ => hN c) (fun c _ => hi c)
  refine ⟨_, hN', hNi, fun a ha => ?_⟩
  obtain ⟨c, hc, hca⟩ := hF (fieldTupleAssignment a) (mem_univ _)
  exact hs c a hca (fun h => ha (mem_iUnion₂.mpr ⟨c, hc, h⟩))

/-- Definable scalar regular loci give a common regular locus for all output coordinates. -/
private theorem tuple_smooth_locus {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    (Idim : MuVFInputs S)
    {n m : ℕ} {f : (Fin n → K) → Fin m → K} (hf : liftTupleGraph (S := S) f) :
    ∃ N : Set (Fin n → K),
      MixedPred (O := O) (J := L) (P := P) S (I := Fin n) (R := Empty)
        (fun a _ => a ∈ N) ∧ interior N = ∅ ∧
      ∀ a ∉ N, ∃ D, HasStrictPartialsAt f a D := by
  classical
  choose N hN hNi hgood using fun j =>
    exists_scalar_smooth_locus Lin Idim (f := fun a => f a j)
      (Section4.mixedPred_component_of_tuple_map j hf)
  obtain ⟨hU, hUi⟩ := pureField_biUnion_interior_eq_empty Idim.toVFDimensionInputs Finset.univ N
    (fun j _ => hN j) (fun j _ => hNi j)
  refine ⟨_, hU, hUi, ?_⟩
  intro a ha
  choose D hD using fun j =>
    hgood j a (fun hj => ha (mem_iUnion₂.mpr ⟨j, Finset.mem_univ _, hj⟩))
  exact ⟨fun j i => D j 0 i, Section4.hasStrictPartialsAt_of_components
    (fun j => Section4.hasStrictScalarPartialsAt_apply (hD j) 0)⟩

/-- **Lemma 4.19, first claim, with differentiability**: a definable map on a definable set of
`RV`-tuples with nonzero coordinates has a definable field completion with strict partial
derivatives at every point of the lifted domain. -/
theorem exists_strict_completion {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    (Idim : MuVFInputs S) {d m : ℕ} {A : Set (Fin d → RV0 O)} (hA : isRVSet M₀ S A)
    (hA0 : ∀ u ∈ A, ∀ i, u i ≠ 0) (h : (Fin d → RV0 O) → Fin m → RV0 O)
    (hh : isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 O |
      w ∘ Sum.inl ∈ A ∧ w ∘ Sum.inr = h (w ∘ Sum.inl)}) :
    ∃ rep : (Fin d → K) → Fin m → K,
      MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
        (fun v _ => v ∘ Sum.inr = rep (v ∘ Sum.inl)) ∧
      (∀ a : Fin d → K, rv O ∘ a ∈ A → rv O ∘ rep a = h (rv O ∘ a)) ∧
      ∀ a : Fin d → K, rv O ∘ a ∈ A → ∃ D, HasStrictPartialsAt rep a D := by
  classical
  obtain ⟨c, hc0, hc⟩ := Section4.exists_small_of_vfRegularity Idim.reg
  induction d using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨g, hg, hgrv⟩ := exists_definable_completion Lin hA h hh
    obtain ⟨N, hN, hNi, hNs⟩ := tuple_smooth_locus Lin Idim hg
    let B := A ∩ (fun a => rv O ∘ a) '' N
    obtain ⟨hB, hBd⟩ := strictLift_bad_labels Lin hc0 hc hA hA0 hN hNi
    have hgood a (ha : rv O ∘ a ∈ A) (hb : rv O ∘ a ∉ B) : ∃ D,
        HasStrictPartialsAt g a D :=
      hNs a (fun hn => hb ⟨ha, a, hn, rfl⟩)
    cases n with
    | zero =>
      have hBe : B = ∅ := eq_empty_of_rvDimLT_zero hBd
      exact ⟨g, hg, hgrv, fun a ha => hgood a ha (hBe ▸ notMem_empty _)⟩
    | succ d =>
      obtain ⟨t, Q, p, hQ, disj, cover, inj⟩ :=
        isoLift_projection_partition Lin (Nat.le_succ d) hB hBd
      have hQB i : Q i ⊆ B := by
        rw [show B = ⋃ i, Q i from cover.symm]
        exact subset_iUnion Q i
      have hQA i : Q i ⊆ A := (hQB i).trans inter_subset_left
      have chart (i : Fin t) :
          ∃ f : (Fin (d + 1) → K) → Fin m → K, liftTupleGraph (S := S) f ∧
            (∀ a, rv O ∘ a ∈ Q i → rv O ∘ f a = h (rv O ∘ a)) ∧
            ∀ a, rv O ∘ a ∈ Q i → ∃ D, HasStrictPartialsAt f a D := by
        let proj (u : Fin (d + 1) → RV0 O) := u ∘ p i
        let T := proj '' Q i
        let e := ((inj i).bijOn_image.equiv proj)
        let h' (v : Fin d → RV0 O) := if hv : v ∈ T then h (e.symm ⟨v, hv⟩).val else 0
        have he u (hu : u ∈ Q i) : h' (proj u) = h u := by
          have hm : proj u ∈ T := ⟨u, hu, rfl⟩
          rw [show h' (proj u) = h (e.symm ⟨proj u, hm⟩).val from dite_eq_left hm,
            show (⟨proj u, hm⟩ : T) = e ⟨u, hu⟩ from rfl, e.symm_apply_apply]
        have hT : isRVSet M₀ S T :=
          isRVSet_image_of_graph (ρ := proj) (isoLift_projection_graph (p i) (hQ i))
        have hT0 : ∀ v ∈ T, ∀ j, v j ≠ 0 := by
          rintro _ ⟨u, hu, rfl⟩ j
          exact hA0 u (hQA i hu) (p i j)
        have hQh := restrict_tuple_graph hh (hQ i) (hQA i)
        have h'Graph := Section4.projected_tuple_graph_of_arity hQh (p i) Sum.inr h' he
        obtain ⟨f, hf, hfrv, hfs⟩ := ih d (Nat.lt_succ_self d) hT hT0 h' h'Graph
        refine ⟨fun a => f (a ∘ p i), liftTupleGraph_comp_projection (p i) hf, ?_, ?_⟩
        · intro a ha
          exact (hfrv (a ∘ p i) ⟨_, ha, rfl⟩).trans (he _ ha)
        · intro a ha
          obtain ⟨D, hD⟩ := hfs (a ∘ p i) ⟨_, ha, rfl⟩
          exact Section4.hasStrictPartialsAt_precomp_coordinates (p i) hD
      choose f hf hfrv hfs using chart
      obtain ⟨F, hF, patch, fallback⟩ := strictLift_glue Q hQ disj f hf g hg
      have absent a (ha : rv O ∘ a ∉ B) i : rv O ∘ a ∉ Q i := fun hi => ha (hQB i hi)
      refine ⟨F, hF, ?_, ?_⟩
      · intro a ha
        by_cases hb : rv O ∘ a ∈ B
        · obtain ⟨i, hi⟩ := mem_iUnion.mp ((show (⋃ i, Q i) = B from cover) ▸ hb)
          rw [patch i a hi, hfrv i a hi]
        · rw [fallback a (absent a hb), hgrv a ha]
      · intro a ha
        by_cases hb : rv O ∘ a ∈ B
        · obtain ⟨i, hi⟩ := mem_iUnion.mp ((show (⋃ i, Q i) = B from cover) ▸ hb)
          obtain ⟨D, hD⟩ := hfs i a hi
          exact ⟨D, strictPartials_of_rv_agreement hc0 hc (hA0 _ ha) hD
            (fun b hb => (patch i b (hb.symm ▸ hi)).symm)⟩
        · obtain ⟨D, hD⟩ := hgood a ha hb
          exact ⟨D, strictPartials_of_rv_agreement hc0 hc (hA0 _ ha) hD
            (fun b he => (fallback b (absent b (he.symm ▸ hb))).symm)⟩

/-- Multiplying the complementary coordinates by strictly differentiable slopes
preserves strict differentiability of the projected lift. -/
private theorem strictPartials_mul_lift {d m n : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin n)
    {g : (Fin d → K) → Fin d → K} {c : (Fin d → K) → Fin m → K} {a : Fin n → K}
    {Dg : Matrix (Fin d) (Fin d) K} {Dc : Matrix (Fin m) (Fin d) K}
    (hg : HasStrictPartialsAt g (a ∘ e ∘ Sum.inl) Dg)
    (hc : HasStrictPartialsAt c (a ∘ e ∘ Sum.inl) Dc) :
    ∃ D, HasStrictPartialsAt (fun x => (Sum.elim (g (x ∘ e ∘ Sum.inl))
      (fun j => c (x ∘ e ∘ Sum.inl) j * x (e (.inr j)))) ∘ f.symm) a D := by
  classical
  let : OrderTopology K := ⟨rfl⟩
  let p (i : Fin d) := e (.inl i)
  let q (i : Fin m) := e (.inr i)
  let G (x : Fin n → K) :=
    (Sum.elim (g (x ∘ p)) (fun j => c (x ∘ p) j * x (q j))) ∘ f.symm
  let D : Matrix (Fin n) (Fin n) K := fun j i => match f.symm j, e.symm i with
    | .inl j, .inl i => Dg j i
    | .inl _, .inr _ => 0
    | .inr j, .inl i => a (q j) * Dc j i
    | .inr j, .inr i => if i = j then c (a ∘ p) j else 0
  refine ⟨D, fun ε hε => ?_⟩
  let B := (∑ j : Fin m, |a (q j)|) + 1
  let C := (∑ j : Fin m, ∑ i : Fin d, |Dc j i|) + 1
  have hB : 0 < B := by positivity
  have hC : 0 < C := by positivity
  have hDj (j : Fin m) (i : Fin d) : |Dc j i| ≤ C := by
    exact (Finset.single_le_sum (fun i _ => abs_nonneg (Dc j i)) (Finset.mem_univ i)).trans
      ((Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg (Dc j i))
        (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨δg, hδg, hgb⟩ := hg ε hε
  obtain ⟨δc, hδc, hcb⟩ := hc ((ε / 2) / B) (by positivity)
  have hbox :
      univ.pi (fun j => Ioo (c (a ∘ p) j - ε) (c (a ∘ p) j + ε)) ∈ 𝓝 (c (a ∘ p)) :=
    set_pi_mem_nhds finite_univ fun j _ => Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨δr, hδr, hr⟩ := IntegrationTCVF.Section3.exists_box_subset
    (hc.continuousAt.preimage_mem_nhds hbox)
  let δ := min δg (min δc (min δr (min 1 ((ε / 2) / C))))
  have hdg : δ ≤ δg := min_le_left _ _
  have hdc : δ ≤ δc := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : δ ≤ δr := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdrest : δ ≤ min 1 ((ε / 2) / C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, lt_min hδg (lt_min hδc (lt_min hδr (by positivity))), fun x hx i y hy j => ?_⟩
  change |G (Function.update x i y) j - G x j - D j i * (y - x i)| ≤ _
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := f.surjective j
  have ul (i : Fin d) : Function.update x (e (.inl i)) y ∘ p =
      Function.update (x ∘ p) i y := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [p]
    · have hn : p l ≠ e (.inl i) := fun h => hl (Sum.inl.inj (e.injective h))
      simp [Function.update_of_ne, hl, hn]
  have ur (i : Fin m) : Function.update x (e (.inr i)) y ∘ p = x ∘ p := by
    funext l
    exact Function.update_of_ne (fun h => Sum.inl_ne_inr (e.injective h)) _ _
  rcases i with i | i <;> rcases j with j | j
  · simpa [G, D, ul, p] using
      hgb (x ∘ p) (fun l => (hx (p l)).trans_le hdg) i y (hy.trans_le hdg) j
  · have huq : Function.update x (e (.inl i)) y (q j) = x (q j) :=
      Function.update_of_ne (fun h => Sum.inr_ne_inl (e.injective h)) _ _
    simp only [G, D, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, ul, huq]
    let t := y - x (p i)
    let Δ := c (Function.update (x ∘ p) i y) j - c (x ∘ p) j
    have hb := hcb (x ∘ p) (fun l => (hx (p l)).trans_le hdc) i y (hy.trans_le hdc) j
    change |Δ - Dc j i * t| ≤ (ε / 2) / B * |t| at hb
    have hq := hx (q j)
    have hqB : |x (q j)| ≤ B := by
      have hqa := abs_sub_abs_le_abs_sub (x (q j)) (a (q j))
      have ha := Finset.single_le_sum (fun l _ => abs_nonneg (a (q l))) (Finset.mem_univ j)
      dsimp [B]
      linarith [hq.trans_le (hdrest.trans (min_le_left _ _))]
    have h₁ : |x (q j) * (Δ - Dc j i * t)| ≤ (ε / 2) * |t| := by
      rw [abs_mul]
      calc
        _ ≤ B * ((ε / 2) / B * |t|) :=
          mul_le_mul hqB hb (abs_nonneg _) hB.le
        _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hB.ne']
    have h₂ : |(x (q j) - a (q j)) * Dc j i * t| ≤ (ε / 2) * |t| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (hq.trans_le (hdrest.trans (min_le_right _ _))).le
          (hDj j i) (abs_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hC.ne'))
        (abs_nonneg _)
    have ht : t = y - x (e (.inl i)) := rfl
    rw [← ht]
    calc
      _ = |x (q j) * (Δ - Dc j i * t) + (x (q j) - a (q j)) * Dc j i * t| :=
        congrArg abs (by dsimp [Δ]; ring)
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  · simpa [G, D, ur] using (mul_nonneg hε.le (abs_nonneg (y - x (e (.inr i)))))
  · have hnear := hr (x ∘ p) (fun l => (hx (p l)).trans_le hdr) j (mem_univ _)
    have hb : |c (x ∘ p) j - c (a ∘ p) j| ≤ ε := by
      exact (abs_lt.mpr ⟨by linarith [hnear.1], by linarith [hnear.2]⟩).le
    simp only [G, D, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, ur]
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl, show Function.update x (e (.inr j)) y (q j) = y from
        Function.update_self _ _ _]
      rw [show c (x ∘ p) j * y - c (x ∘ p) j * x (q j) -
        c (a ∘ p) j * (y - x (e (.inr j))) =
        (c (x ∘ p) j - c (a ∘ p) j) * (y - x (e (.inr j))) by simp [q]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    · have hne : q j ≠ e (.inr i) := fun h => hij (Sum.inr.inj (e.injective h)).symm
      rw [ite_eq_right hij, Function.update_of_ne hne]
      simpa using mul_nonneg hε.le (abs_nonneg (y - x (e (.inr i))))

/-- A field product equation is definable using the named multiplication term. -/
private theorem strictLift_mixedPred_mul {S : SortedSubstructure M₀} {I : Type}
    (neg : L.Term Empty) (hneg : neg.realize (Empty.elim : Empty → K) = -1)
    {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F) (i j l : I) :
    MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun v _ => v i = v j * v l) := by
  let := convexStructure O L
  let names (k : Fin 2) : SortedTerm L E (WithBase S.carrier (VRVars I Empty)) .vf :=
    .var (.inr (Fin.cases j (fun _ => l) k))
  let t := liftValuedTerm names F.mul
  have ht := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars I Empty) .vf i t
  unfold MixedPred
  convert ht using 1
  ext v
  rw [mem_ofPred_eq, mem_ofPred_eq]
  rw [show t.realize M₀ (fun s => Sum.elim Subtype.val (v s)) = v .vf j * v .vf l by
    change (liftValuedTerm names F.mul).realize M₀ _ = _
    rw [realize_liftValuedTerm M₀ (recoveredRing M₀ neg) names F.mul,
      recoveredValuedStructure_canonical_eq O hO.out P neg hneg, hF.mul]
    rfl]

/-- The affine lift with zero intercept has a definable graph. -/
private theorem strictLift_mixedPred_product {S : SortedSubstructure M₀}
    (neg : L.Term Empty) (hneg : neg.realize (Empty.elim : Empty → K) = -1)
    {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {d m k : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k)
    {g : (Fin d → K) → Fin d → K} {c : (Fin d → K) → Fin m → K}
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin d) (R := Empty)
      (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl)))
    (hc : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = c (v ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = affineLift e f g c (fun _ _ => 0) (v ∘ Sum.inl)) := by
  let I := (Fin k ⊕ Fin k) ⊕ Fin m
  let p (i : Fin d) : I := .inl (.inl (e (.inl i)))
  let q (i : Fin d) : I := .inl (.inr (f (.inl i)))
  let x (j : Fin m) : I := .inl (.inl (e (.inr j)))
  let y (j : Fin m) : I := .inl (.inr (f (.inr j)))
  have hmul := MixedPred.iInter (S := S) fun j : Fin m =>
    strictLift_mixedPred_mul (S := S) neg hneg hF (y j) (.inr j) (x j)
  refine (((hg.comap (Sum.elim p q) id).and (hc.comap (Sum.elim p Sum.inr) id)).and
    hmul).exists_vf.congr fun v _ => ?_
  simp only [p, q, x, y, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨z, ⟨hl, hz⟩, hr⟩
    change z = _ at hz
    subst z
    funext i
    obtain ⟨i | j, rfl⟩ := f.surjective i
    · simpa [affineLift, Function.comp_def] using congrFun hl i
    · simpa [affineLift, Function.comp_def] using hr j
  · intro h
    refine ⟨c (fun i => v (Sum.inl (e (.inl i)))), ⟨?_, rfl⟩, ?_⟩
    · funext i
      simpa [affineLift, Function.comp_def] using congrFun h (f (.inl i))
    · intro j
      simpa [affineLift, Function.comp_def] using congrFun h (f (.inr j))

/-- A definable strictly differentiable field bijection realizing the prescribed labels. -/
private abbrev StrictLiftResult {S : SortedSubstructure M₀} {k : ℕ}
    (U V : Set (Fin k → RV0 O)) (Φ : (Fin k → RV0 O) → Fin k → RV0 O) : Prop :=
  ∃ g : (Fin k → K) → Fin k → K, liftTupleGraph (S := S) g ∧
    (∀ a, rv O ∘ a ∈ U → rv O ∘ g a = Φ (rv O ∘ a)) ∧
    BijOn g {a | rv O ∘ a ∈ U} {a | rv O ∘ a ∈ V} ∧
    ∀ a, rv O ∘ a ∈ U → ∃ D, HasStrictPartialsAt g a D

/-- Definable RV bijections at this arity have strictly differentiable lifts. -/
private abbrev StrictLiftAtArity {S : SortedSubstructure M₀} (k : ℕ) : Prop :=
  ∀ {U V : Set (Fin k → RV0 O)}, isRVSet M₀ S U → isRVSet M₀ S V →
    (∀ u ∈ U, ∀ i, u i ≠ 0) → (∀ v ∈ V, ∀ i, v i ≠ 0) →
    ∀ {Φ : (Fin k → RV0 O) → Fin k → RV0 O}, BijOn Φ U V →
    isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)} →
    StrictLiftResult (S := S) U V Φ

/-- A projected definable bijection extends to a strictly differentiable lift by multiplying
in the complementary coordinates by completions of the ratios of the prescribed labels. -/
private theorem strictLift_projection_piece {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    (Idim : MuVFInputs S) (neg : L.Term Empty) (hneg : neg.realize (Empty.elim : Empty → K) = -1)
    {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {d m k : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k) (base : StrictLiftAtArity (S := S) d)
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    (hp : InjOn (fun u => u ∘ e ∘ Sum.inl) U)
    (hq : InjOn (fun v => v ∘ f ∘ Sum.inl) V)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)}) :
    StrictLiftResult (S := S) U V Φ := by
  classical
  let p (u : Fin k → RV0 O) := u ∘ e ∘ Sum.inl
  let q (v : Fin k → RV0 O) := v ∘ f ∘ Sum.inl
  let A := p '' U
  let B := q '' V
  let pu := hp.bijOn_image.equiv p
  let iu (x : Fin d → RV0 O) : Fin k → RV0 O :=
    if h : x ∈ A then (pu.symm ⟨x, h⟩).val else 0
  have hiu (u : Fin k → RV0 O) (hu : u ∈ U) : iu (p u) = u := by
    have hu' : p u ∈ A := mem_image_of_mem p hu
    change (if h : p u ∈ A then (pu.symm ⟨p u, h⟩).val else 0) = u
    rw [dite_eq_left hu']
    exact congrArg Subtype.val (pu.symm_apply_apply ⟨u, hu⟩)
  let Ψ x := q (Φ (iu x))
  have hΨu (u : Fin k → RV0 O) (hu : u ∈ U) : Ψ (p u) = q (Φ u) := by
    simp only [Ψ, hiu u hu]
  have hΨ := projected_tuple_graph hΦ (e ∘ Sum.inl) (Sum.inr ∘ f ∘ Sum.inl) Ψ hΨu
  have hΨb : BijOn Ψ A B := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [hΨu u hu]
      exact mem_image_of_mem q (hΦb.mapsTo hu)
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
      rw [hΨu u hu, hΨu v hv] at he
      exact congrArg p (hΦb.injOn hu hv (hq (hΦb.mapsTo hu) (hΦb.mapsTo hv) he))
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hΦb.surjOn hv
      exact ⟨p u, mem_image_of_mem p hu, hΨu u hu⟩
  have hA : isRVSet M₀ S A := isRVSet_image_of_graph (isoLift_projection_graph _ hU)
  have hB : isRVSet M₀ S B := isRVSet_image_of_graph (isoLift_projection_graph _ hV)
  have hAnz : ∀ x ∈ A, ∀ i, x i ≠ 0 := by
    rintro _ ⟨u, hu, rfl⟩ i
    exact hUnz u hu (e (.inl i))
  have hBnz : ∀ x ∈ B, ∀ i, x i ≠ 0 := by
    rintro _ ⟨v, hv, rfl⟩ i
    exact hVnz v hv (f (.inl i))
  obtain ⟨g, hg, hgl, hgb, hgp⟩ := base hA hB hAnz hBnz hΨb hΨ
  let w (x : Fin d → RV0 O) (j : Fin m) := Φ (iu x) (f (.inr j)) / iu x (e (.inr j))
  have hw (u : Fin k → RV0 O) (hu : u ∈ U) (j : Fin m) :
      w (p u) j = Φ u (f (.inr j)) / u (e (.inr j)) := by simp only [w, hiu u hu]
  have hwg : isRVSet M₀ S {v : Fin d ⊕ Fin m → RV0 O |
      v ∘ Sum.inl ∈ A ∧ v ∘ Sum.inr = w (v ∘ Sum.inl)} := by
    let I := (Fin d ⊕ Fin m) ⊕ (Fin k ⊕ Fin k)
    have h₁ := isRVSet_precomp (Sum.inr : Fin k ⊕ Fin k → I) hΦ
    have h₂ := isRVSet_iInter fun i : Fin d =>
      isRVSet_eq (S := S) (.inl (.inl i) : I) (.inr (.inl (e (.inl i))))
    have h₃ := isRVSet_iInter fun j : Fin m =>
      isRVSet_div (S := S) (.inr (.inr (f (.inr j))) : I) (.inr (.inl (e (.inr j))))
        (.inl (.inr j))
    convert isRVSet_project (isRVSet_inter (isRVSet_inter h₁ h₂) h₃) using 1
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    change (_ ∧ _) ↔ ∃ z : Fin k ⊕ Fin k → RV0 O,
      ((z ∘ Sum.inl ∈ U ∧ z ∘ Sum.inr = Φ (z ∘ Sum.inl)) ∧
      (∀ i : Fin d, v (.inl i) = z (.inl (e (.inl i))))) ∧
      (∀ j : Fin m, v (.inr j) = z (.inr (f (.inr j))) / z (.inl (e (.inr j))))
    constructor
    · rintro ⟨⟨u, hu, he⟩, hv⟩
      refine ⟨Sum.elim u (Φ u),
        ⟨⟨hu, rfl⟩, fun i => (congrFun he i).symm⟩, fun j => ?_⟩
      exact (congrFun hv j).trans ((congrArg (fun a => w a j) he).symm.trans (hw u hu j))
    · rintro ⟨z, ⟨⟨hu, hv⟩, he⟩, hz⟩
      let u := z ∘ Sum.inl
      have h : p u = v ∘ Sum.inl := funext fun i => (he i).symm
      refine ⟨⟨u, hu, h⟩, funext fun j => ?_⟩
      rw [← h, hw u hu j, ← hv]
      exact hz j
  obtain ⟨c, hc, hcrv, hcp⟩ := exists_strict_completion Lin Idim hA hAnz w hwg
  let r (x : Fin d → K) (j : Fin m) := (rv_surjective O (iu (rv O ∘ x) (e (.inr j)))).choose
  let s (x : Fin d → K) (j : Fin m) := c x j * r x j
  have hrrv (x : Fin d → K) u (hu : u ∈ U) (hx : rv O ∘ x = p u) (j : Fin m) :
      rv O (r x j) = u (e (.inr j)) :=
    (rv_surjective O _).choose_spec.trans (congrFun ((congrArg iu hx).trans (hiu u hu)) _)
  have hsrv (x : Fin d → K) u (hu : u ∈ U) (hx : rv O ∘ x = p u) (j : Fin m) :
      rv O (s x j) = Φ u (f (.inr j)) := by
    have hxa : rv O ∘ x ∈ A := hx.symm ▸ mem_image_of_mem p hu
    change rv O (c x j * r x j) = _
    rw [map_mul, show rv O (c x j) = w (rv O ∘ x) j from congrFun (hcrv x hxa) j,
      hx, hw u hu j, hrrv x u hu hx j]
    exact rv_div_mul_aux (hVnz _ (hΦb.mapsTo hu) _) (hUnz u hu _)
  obtain ⟨hbij, hrv⟩ := affineLift_bijOn e f rfl rfl hq hUnz hVnz hΦb.mapsTo hgb
    (fun x u hu hx => by rw [hgl x (hx.symm ▸ mem_image_of_mem p hu), hx, hΨu u hu])
    r s c hrrv hsrv (fun _ _ _ => (map_mul _ _ _).symm)
  let G := affineLift e f g c (fun _ _ => 0)
  refine ⟨G, strictLift_mixedPred_product neg hneg hF e f hg hc, ?_, ?_, ?_⟩
  · simpa only [s, sub_self, G] using hrv
  · simpa only [s, sub_self, G] using hbij
  · intro a ha
    have hxa : rv O ∘ a ∘ e ∘ Sum.inl ∈ A := mem_image_of_mem p ha
    obtain ⟨D, hD⟩ := hgp (a ∘ e ∘ Sum.inl) hxa
    obtain ⟨C, hC⟩ := hcp (a ∘ e ∘ Sum.inl) hxa
    have heq : G = fun x => (Sum.elim (g (x ∘ e ∘ Sum.inl))
        (fun j => c (x ∘ e ∘ Sum.inl) j * x (e (.inr j)))) ∘ f.symm := by
      funext x i
      obtain ⟨i | j, rfl⟩ := f.surjective i <;> simp [G, affineLift]
    rw [heq]
    exact strictPartials_mul_lift e f hD hC

/-- A definable lift can be replaced on the bad labels by projected
strictly differentiable lifts. -/
private theorem strictLift_bij_core {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    (Idim : MuVFInputs S) (neg : L.Term Empty) (hneg : neg.realize (Empty.elim : Empty → K) = -1)
    {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (k : ℕ) : StrictLiftAtArity (S := S) k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k lower =>
    intro U V hU hV hUnz hVnz Φ hΦb hΦ
    obtain ⟨g, hg, hgrv, hgb⟩ :=
      exists_definable_lift Lin ⟨neg, hneg⟩ ⟨F, hF⟩ hU hV hUnz hVnz (hΦb.equiv Φ)
        ((Section4.definable_totalized_rvGraph _ Φ (fun _ => rfl)).mpr hΦ)
    have hrv (a : Fin k → K) (ha : rv O ∘ a ∈ U) : rv O ∘ g a = Φ (rv O ∘ a) := hgrv a ha
    cases k with
    | zero =>
      refine ⟨g, hg, hrv, hgb, fun a _ => ⟨0, ?_⟩⟩
      intro ε hε
      exact ⟨1, one_pos, fun _ _ i => i.elim0⟩
    | succ d =>
      have hD := mixedPred_rv_preimage hU
      have hA := mixedPred_rv_preimage hV
      have hgraph := (hD.comap Sum.inl (id : Empty → Empty)).and hg
      obtain ⟨N, hN, hNi, hNreg⟩ := exists_pureField_regularLocus Idim hD hA hgraph
        hgb hgb.injOn.leftInvOn_invFunOn
      let B := U ∩ (fun a => rv O ∘ a) '' N
      obtain ⟨hB, hBdim⟩ := strictLift_bad_labels Lin hc0 hc hU hUnz hN hNi
      have hBU : B ⊆ U := inter_subset_left
      have hBΦ := restrict_tuple_graph hΦ hB hBU
      have hBV := isRVSet_image_of_graph hBΦ
      obtain ⟨n, m, A, p, q, hAs, hdisj, hcover, hinj⟩ := Section4.strictLift_paired_partition Lin
        (Nat.le_succ d) hB hBV (hΦb.injOn.mono hBU).bijOn_image hBΦ hBdim
      have hcoverB : (⋃ i, A i) = B := hcover
      have hAB (i) : A i ⊆ B := hcoverB ▸ subset_iUnion A i
      have hAU (i) : A i ⊆ U := (hAB i).trans hBU
      have chart (i) : StrictLiftResult (S := S) (A i) (Φ '' A i) Φ := by
        obtain ⟨e, he⟩ := exists_coordinate_enumeration (p i.1)
        obtain ⟨f, hf⟩ := exists_coordinate_enumeration (q i.2)
        have he' : (e ∘ Sum.inl : Fin d → Fin (d + 1)) = p i.1 := funext he
        have hf' : (f ∘ Sum.inl : Fin d → Fin (d + 1)) = q i.2 := funext hf
        have hAΦ := restrict_tuple_graph hΦ (hAs i) (hAU i)
        exact strictLift_projection_piece Lin Idim neg hneg hF e f
          (lower d (Nat.lt_succ_self d))
          (hAs i) (isRVSet_image_of_graph hAΦ) (fun u hu => hUnz u (hAU i hu))
          (by rintro _ ⟨u, hu, rfl⟩; exact hVnz _ (hΦb.mapsTo (hAU i hu)))
          (by simpa only [← Function.comp_assoc, he'] using (hinj i).1)
          (by simpa only [← Function.comp_assoc, hf'] using (hinj i).2)
          (hΦb.injOn.mono (hAU i)).bijOn_image hAΦ
      choose f hf hfrv hfb hfp using chart
      obtain ⟨G, hG, patch, fallback⟩ := strictLift_glue A hAs hdisj f hf g hg
      have hpiece {a} (ha : rv O ∘ a ∈ B) : ∃ i, rv O ∘ a ∈ A i :=
        mem_iUnion.mp (hcoverB ▸ ha)
      have absent a (ha : rv O ∘ a ∉ B) i : rv O ∘ a ∉ A i := fun hi => ha (hAB i hi)
      have hGrv (a : Fin (d + 1) → K) (ha : rv O ∘ a ∈ U) :
          rv O ∘ G a = Φ (rv O ∘ a) := by
        by_cases hb : rv O ∘ a ∈ B
        · obtain ⟨i, hi⟩ := hpiece hb
          rw [patch i a hi, hfrv i a hi]
        · rw [fallback a (absent a hb), hrv a ha]
      refine ⟨G, hG, hGrv, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro a ha
        change rv O ∘ G a ∈ V
        rw [hGrv a ha]
        exact hΦb.mapsTo ha
      · intro a ha b hb hab
        have he : rv O ∘ a = rv O ∘ b :=
          hΦb.injOn ha hb ((hGrv a ha).symm.trans ((congrArg (fun x => rv O ∘ x) hab).trans
            (hGrv b hb)))
        change rv O ∘ a ∈ U at ha
        change rv O ∘ b ∈ U at hb
        by_cases hbA : rv O ∘ a ∈ B
        · obtain ⟨i, hi⟩ := hpiece hbA
          have hj : rv O ∘ b ∈ A i := he ▸ hi
          rw [patch i a hi, patch i b hj] at hab
          exact (hfb i).injOn hi hj hab
        · rw [fallback a (absent a hbA), fallback b (absent b (he ▸ hbA))] at hab
          exact hgb.injOn ha hb hab
      · intro b hb
        obtain ⟨a, ha, he⟩ := hgb.surjOn hb
        by_cases hbA : rv O ∘ a ∈ B
        · obtain ⟨i, hi⟩ := hpiece hbA
          have hb' : rv O ∘ b ∈ Φ '' A i :=
            ⟨_, hi, (hrv a ha).symm.trans (congrArg (fun x => rv O ∘ x) he)⟩
          obtain ⟨a', ha', he'⟩ := (hfb i).surjOn hb'
          exact ⟨a', hAU i ha', (patch i a' ha').trans he'⟩
        · exact ⟨a, ha, (fallback a (absent a hbA)).trans he⟩
      · intro a ha
        by_cases hb : rv O ∘ a ∈ B
        · obtain ⟨i, hi⟩ := hpiece hb
          obtain ⟨D, hD⟩ := hfp i a hi
          exact ⟨D, strictPartials_of_rv_agreement hc0 hc (hUnz _ ha) hD
            (fun b hb => (patch i b (hb.symm ▸ hi)).symm)⟩
        · have hn : a ∉ N := fun h => hb ⟨ha, mem_image_of_mem _ h⟩
          obtain ⟨_, _, D, _, hD, _, _⟩ := hNreg a ha hn
          exact ⟨D, strictPartials_of_rv_agreement hc0 hc (hUnz _ ha) hD
            (fun b he => (fallback b (absent b (he.symm ▸ hb))).symm)⟩

/-- **Lemma 4.19, second claim, with differentiability**: a definable bijection of definable sets
in `RV^k` with nonzero coordinates lifts to a definable bijection of their lifts with strict
partial derivatives at every point. -/
theorem exists_strict_lift {S : SortedSubstructure M₀} (Lin : LiftInputs S) (Idim : MuVFInputs S)
    (minusOne : ∃ t : L.Term Empty, t.realize (Empty.elim : Empty → K) = -1)
    (fieldTerms : ∃ F : FieldTerms (convexLanguage L),
      letI := convexStructure O L; InterpretsFieldTerms (K := K) F) {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0) (e : U ≃ V)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U => (e x).val)) :
    ∃ g : (Fin k → K) → Fin k → K,
      MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
        (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl)) ∧
      (∀ (a : Fin k → K) (h : rv O ∘ a ∈ U), rv O ∘ g a = (e ⟨rv O ∘ a, h⟩).val) ∧
      Set.BijOn g {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V} ∧
      ∀ a : Fin k → K, rv O ∘ a ∈ U → ∃ D, HasStrictPartialsAt g a D := by
  classical
  obtain ⟨neg, hneg⟩ := minusOne
  obtain ⟨F, hF⟩ := fieldTerms
  obtain ⟨c, hc0, hc⟩ := Section4.exists_small_of_vfRegularity Idim.reg
  let Φ (u : Fin k → RV0 O) : Fin k → RV0 O := if hu : u ∈ U then (e ⟨u, hu⟩).val else 0
  have hΦ (u : U) : Φ u.val = (e u).val := dite_eq_left u.property
  have hΦg := (Section4.definable_totalized_rvGraph (fun u : U => (e u).val) Φ hΦ).mp he
  have hΦb : BijOn Φ U V := by
    refine ⟨fun u hu => hΦ ⟨u, hu⟩ ▸ (e ⟨u, hu⟩).property, ?_, ?_⟩
    · intro u hu v hv he
      have h := (hΦ ⟨u, hu⟩).symm.trans (he.trans (hΦ ⟨v, hv⟩))
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · intro v hv
      obtain ⟨u, h⟩ := e.surjective ⟨v, hv⟩
      exact ⟨u.val, u.property, (hΦ u).trans (congrArg Subtype.val h)⟩
  obtain ⟨g, hg, hrv, hgb, hgp⟩ :=
    strictLift_bij_core Lin Idim neg hneg hF hc0 hc k hU hV hUnz hVnz hΦb hΦg
  exact ⟨g, hg, fun a ha => (hrv a ha).trans (hΦ ⟨_, ha⟩), hgb, hgp⟩

end IntegrationTCVF.Section4
