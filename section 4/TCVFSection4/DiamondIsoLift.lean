module

public import TCVFSection4.DiamondCategories
public import TCVFSection4.IsoLift
import TCVFSection4.ChainContinuity
import TCVFSection4.Proposition413
import TCVFSection3.VFProducts
import TCVFSection4.LiftRegularLocus
import TCVFSection4.LiftSemigroup
import TCVFSection4.PureUnaryFactorization
import all TCVFSection4.FormGraph
import all TCVFSection4.IsoLift
import all Section5.RelativeUnaryShears

/-!
# Lemma 4.24, the proper part: lifts of isomorphisms of `μRV^db[k]` in `K₊ μVF^◇[k]`

`MuRVObject.exists_regularDiamond_lift_partition` lifts a given morphism of `μRV[k]` with doubly
bounded labels and coordinates. It produces finitely many matching pieces, each pair related by
composites of differentiable continuous proper covariant relatively unary morphisms.
`MuRVObject.diamond_lpcls_lift_eq` gives the ensuing class equality in `K₊ μVF^◇[k]`.

The first paper's `unary_piecewise_factorization` factors the field lift into relatively unary
bijections. Intermediate objects carry the original volume form divided by the Jacobian of the
partial composite. The labels of irregular points form a set of smaller `RV`-dimension, where the
affine constructions of `IsoLift` factor the lift coordinate by coordinate.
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
local notation "◇" => muVFDiamondLevels O L P
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

variable {F : OrderedFieldTerms L}

local notation "VolGraph(" U ", " ω ")" =>
  Set.ofPred (fun (t : _ ⊕ Fin 1 → _) => t ∘ Sum.inl ∈ U ∧ t (Sum.inr 0) = ω (t ∘ Sum.inl))
local notation "TupleGraph(" U ", " f ")" =>
  Set.ofPred (fun (t : _ ⊕ _ → _) => t ∘ Sum.inl ∈ U ∧ t ∘ Sum.inr = f (t ∘ Sum.inl))
local notation "FieldGraph(" S ", " f ")" =>
  MixedPred (O := O) (J := L) (P := P) S (R := Empty)
    (fun v _ => v ∘ Sum.inr = f (v ∘ Sum.inl))
local notation "VF[" k "]" => fieldAssignment k (CanonicalSort O)

local notation "MixedOver(" S ")" => MixedPred (O := O) (J := L) (P := P) S
local notation "Point[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

local notation "ScalarGraph(" S ", " f ")" =>
  MixedPred (O := O) (J := L) (P := P) S (I := _ ⊕ Unit) (R := Empty)
    (fun v _ => v (Sum.inr ()) = f (v ∘ Sum.inl))

/-- A path of diamond steps with strict field partials at all source points. -/
inductive RegularDiamondPath {S : SortedSubstructure M₀} {k : ℕ} :
    (A B : MuVFObject M₀ S k) → (Point[k, A.rvArity] → Point[k, B.rvArity]) → Prop
  | refl (A : MuVFObject M₀ S k) (hA : MuVFObject.IsProperInvariantObject A) :
      RegularDiamondPath A A id
  | cons {A B C : MuVFObject M₀ S k} {g : Point[k, B.rvArity] → Point[k, C.rvArity]}
      (hA : MuVFObject.IsProperInvariantObject A) (s : DiamondStep A B)
      (hs : ∀ x ∈ fromSorted A.carrier, ∃ D : Matrix (Fin k) (Fin k) K,
        HasStrictPartialsAt (fiberMap s.map x.2) x.1 D)
      (p : RegularDiamondPath B C g) : RegularDiamondPath A C (g ∘ s.map)

/-- The composite of a regular diamond path is a bijection of the carriers. -/
theorem RegularDiamondPath.bijOn {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} {g : Point[k, A.rvArity] → Point[k, B.rvArity]}
    (p : RegularDiamondPath A B g) : BijOn g (fromSorted A.carrier) (fromSorted B.carrier) := by
  induction p with
  | refl => exact bijOn_id _
  | cons _ s _ _ ih => exact ih.comp (s.image ▸ s.injOn.bijOn_image)

private theorem RegularDiamondPath.comp {S : SortedSubstructure M₀} {k : ℕ}
    {A B C : MuVFObject M₀ S k} {f : Point[k, A.rvArity] → Point[k, B.rvArity]}
    {g : Point[k, B.rvArity] → Point[k, C.rvArity]}
    (p : RegularDiamondPath A B f) (q : RegularDiamondPath B C g) :
    RegularDiamondPath A C (g ∘ f) := by
  induction p with
  | refl => exact q
  | cons hA s hs _ ih => exact .cons hA s hs (ih q)

private theorem RegularDiamondPath.class_eq {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} {g : Point[k, A.rvArity] → Point[k, B.rvArity]}
    (p : RegularDiamondPath A B g) (hA : MuVFObject.IsProperInvariantObject A)
    (hB : MuVFObject.IsProperInvariantObject B) :
    (◇ S).lpcls ⟨A, hA⟩ = (◇ S).lpcls ⟨B, hB⟩ := by
  induction p with
  | refl => rfl
  | cons hA s _ p ih =>
    have hM := by cases p <;> assumption
    exact (GradedScissors.lpcls_eq_of_iso (C := ◇ S) (U := ⟨_, hA⟩) (V := ⟨_, hM⟩)
      ⟨s⟩).trans (ih hM hB)

/-- A partition of the tags of a lift and a regular diamond path over each part, retaining
both the matching target tags and the map on them. -/
@[expose]
def RegularDiamondLiftPartition {S : SortedSubstructure M₀} {k : ℕ}
    (U V : MuRVObject M₀ S k) (Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (Q : ι → Set (Fin U.arity → RV0 O))
    (hQ : ∀ i, isRVSet M₀ S (Q i)) (hQU : ∀ i, Q i ⊆ U.carrier)
    (hR : ∀ i, isRVSet M₀ S (Φ '' Q i)) (hRV : ∀ i, Φ '' Q i ⊆ V.carrier),
    Pairwise (Function.onFun Disjoint Q) ∧ (⋃ i, Q i) = U.carrier ∧
    ∀ i, ∃ g, RegularDiamondPath (MuRVObject.lift (U.restrict (Q i) (hQ i) (hQU i)))
        (MuRVObject.lift (V.restrict (Φ '' Q i) (hR i) (hRV i))) g ∧
      ∀ x ∈ fromSorted (MuRVObject.lift (U.restrict (Q i) (hQ i) (hQU i))).carrier,
        (g x).2 = Φ x.2

private theorem regularDiamondPath_restrict_target_congr {S : SortedSubstructure M₀} {k : ℕ}
    {A : MuVFObject M₀ S k} (V : MuRVObject M₀ S k)
    {D E : Set (Fin V.arity → RV0 O)} (hDE : D = E)
    {hD : isRVSet M₀ S D} {hsD : D ⊆ V.carrier}
    {hE : isRVSet M₀ S E} {hsE : E ⊆ V.carrier}
    {g : Point[k, A.rvArity] → Point[k, V.arity]}
    (p : RegularDiamondPath A (MuRVObject.lift (V.restrict D hD hsD)) g) :
    RegularDiamondPath A (MuRVObject.lift (V.restrict E hE hsE)) g := by
  subst E
  exact p

private theorem RegularDiamondLiftPartition.congr {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} {Φ Ψ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    (p : RegularDiamondLiftPartition U V Φ) (he : EqOn Φ Ψ U.carrier) :
    RegularDiamondLiftPartition U V Ψ := by
  obtain ⟨ι, hι, Q, hQ, hQU, hR, hRV, hdisj, hcover, hp⟩ := p
  have h (i) : Φ '' Q i = Ψ '' Q i := (he.mono (hQU i)).image_eq
  have hR' (i) := h i ▸ hR i
  have hRV' (i) := h i ▸ hRV i
  refine ⟨ι, hι, Q, hQ, hQU, hR', hRV', hdisj, hcover, fun i => ?_⟩
  obtain ⟨g, hg, htags⟩ := hp i
  refine ⟨g, regularDiamondPath_restrict_target_congr V (h i) hg,
    fun x hx => (htags x hx).trans (he (hQU i ?_))⟩
  exact ((MuRVObject.mem_lift_iff _ (mixedPoint x.1 x.2)).mp hx).1

private theorem RegularDiamondLiftPartition.single {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    (hΦ : BijOn Φ U.carrier V.carrier)
    {g : Point[k, U.arity] → Point[k, V.arity]}
    (p : RegularDiamondPath (MuRVObject.lift U) (MuRVObject.lift V) g)
    (ht : ∀ x ∈ fromSorted (MuRVObject.lift U).carrier, (g x).2 = Φ x.2) :
    RegularDiamondLiftPartition U V Φ := by
  have hR : isRVSet M₀ S (Φ '' U.carrier) := hΦ.image_eq ▸ V.definable
  have hRV : Φ '' U.carrier ⊆ V.carrier := hΦ.mapsTo.image_subset
  refine ⟨Unit, inferInstance, fun _ => U.carrier, fun _ => U.definable, fun _ => subset_rfl,
    fun _ => hR, fun _ => hRV, fun i j hne => (hne (Subsingleton.elim i j)).elim,
    iUnion_const _, fun _ => ⟨g, ?_, ht⟩⟩
  exact regularDiamondPath_restrict_target_congr V hΦ.image_eq.symm
    (hD := V.definable) (hsD := subset_rfl) p

/-- Refining each tag part by a further finite partition gives a partition of the original lift. -/
private theorem RegularDiamondLiftPartition.glue {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    {ι : Type} [Finite ι] (Q : ι → Set (Fin U.arity → RV0 O))
    (hQ : ∀ i, isRVSet M₀ S (Q i)) (hQU : ∀ i, Q i ⊆ U.carrier)
    (hR : ∀ i, isRVSet M₀ S (Φ '' Q i)) (hRV : ∀ i, Φ '' Q i ⊆ V.carrier)
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hcover : (⋃ i, Q i) = U.carrier)
    (hpiece : ∀ i, RegularDiamondLiftPartition (U.restrict (Q i) (hQ i) (hQU i))
      (V.restrict (Φ '' Q i) (hR i) (hRV i)) Φ) : RegularDiamondLiftPartition U V Φ := by
  classical
  choose J hJ P hP hPQ hC hCR hPd hPc paths using hpiece
  let (i : ι) : Finite (J i) := hJ i
  let R (s : Σ i, J i) : Set (Fin U.arity → RV0 O) := P s.1 s.2
  refine ⟨Σ i, J i, inferInstance, R, fun s => hP s.1 s.2,
    fun s => (hPQ s.1 s.2).trans (hQU s.1), fun s => hC s.1 s.2,
    fun s => (hCR s.1 s.2).trans (hRV s.1), ?_, ?_, fun s => paths s.1 s.2⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ hne
    by_cases h : i = j
    · subst j
      exact hPd i (fun e => hne (by cases e; rfl))
    · exact (hdisj h).mono (hPQ i a) (hPQ j b)
  · rw [iUnion_sigma]
    exact (iUnion_congr (fun i => show (⋃ j, P i j) = Q i from hPc i)).trans hcover

private theorem RegularDiamondLiftPartition.cut {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    {C D : Set (Fin U.arity → RV0 O)} (hC : isRVSet M₀ S C) (hD : isRVSet M₀ S D)
    (hCU : C ⊆ U.carrier) (hDU : D ⊆ U.carrier)
    (hC' : isRVSet M₀ S (Φ '' C)) (hD' : isRVSet M₀ S (Φ '' D))
    (hCV : Φ '' C ⊆ V.carrier) (hDV : Φ '' D ⊆ V.carrier)
    (hdisj : Disjoint C D) (hcover : C ∪ D = U.carrier)
    (p : RegularDiamondLiftPartition (U.restrict C hC hCU) (V.restrict (Φ '' C) hC' hCV) Φ)
    (q : RegularDiamondLiftPartition (U.restrict D hD hDU) (V.restrict (Φ '' D) hD' hDV) Φ) :
    RegularDiamondLiftPartition U V Φ := by
  let Q (b : Bool) : Set (Fin U.arity → RV0 O) := Bool.rec C D b
  refine RegularDiamondLiftPartition.glue Q (Bool.rec hC hD) (Bool.rec hCU hDU)
    (Bool.rec hC' hD') (Bool.rec hCV hDV) ?_ ?_ (Bool.rec p q)
  · intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (h rfl).elim
  · rw [← hcover]
    ext u
    constructor
    · intro hu
      obtain ⟨b, hb⟩ := mem_iUnion.mp hu
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · rintro (hu | hu)
      · exact mem_iUnion.mpr ⟨false, hu⟩
      · exact mem_iUnion.mpr ⟨true, hu⟩

/-- A definable, form-preserving recoding of the tags of proper invariant sets is a diamond
step. -/
private def diamondRecodingStep {S : SortedSubstructure M₀} {k : ℕ} {A B : MuVFObject M₀ S k}
    (hA : IsProperInvariant O (fromSorted A.carrier))
    (hB : IsProperInvariant O (fromSorted B.carrier))
    (ψ : (Fin A.rvArity → RV0 O) → Fin B.rvArity → RV0 O)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S
      (GraphOn (fromSorted A.carrier) fun p => (p.1, ψ p.2)))
    (hinj : InjOn (fun p => (p.1, ψ p.2)) (fromSorted A.carrier))
    (himage : (fun p => (p.1, ψ p.2)) '' fromSorted A.carrier = fromSorted B.carrier)
    (hform : ∀ x ∈ fromSorted A.carrier, MuVFObject.formExt A x =
      MuVFObject.formExt B (x.1, ψ x.2)) : DiamondStep A B := by
  classical
  let D := fromSorted A.carrier
  let f (x : Point[k, A.rvArity]) :=
    (x.1, if x ∈ D then ψ x.2 else (0 : Fin B.rvArity → RV0 O))
  have heq (x) (hx : x ∈ D) : f x = (x.1, ψ x.2) := by simp [f, hx]
  have hfgraph : MixedOver(S) (GraphOn D f) :=
    hgraph.congr fun v t => and_congr_right fun hx => by rw [heq _ hx]
  have hD := mixedPred_of_sorted mem_fromSorted_iff A.definable
  have hfdef : MapDefinable (L := L) (P := P) f := by
    have hv := MixedPred.iInter fun i : Fin k =>
      MixedPred.eq_vf (S := ⊤ₛ) (R := Fin A.rvArity ⊕ Fin B.rvArity) (Sum.inl i) (Sum.inr i)
    have hr := MixedPred.iInter fun j : Fin B.rvArity =>
      mixedPred_rv_eq_param (S := ⊤ₛ) (I := Fin k ⊕ Fin k) (R := Fin A.rvArity ⊕ Fin B.rvArity)
        (.inr j) 0 (by simp [topSubstructure])
    refine ((MixedPred.toTop hfgraph).or (((MixedPred.toTop hD).comap Sum.inl Sum.inl).not.and
      (hv.and hr))).congr fun v t => ?_
    change (GraphOn D f v t ∨ ((v ∘ Sum.inl, t ∘ Sum.inl) ∉ D ∧
      (∀ i : Fin k, v (.inl i) = v (.inr i)) ∧ (∀ j : Fin B.rvArity, t (.inr j) = 0))) ↔ _
    by_cases hx : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ D <;>
      simp [GraphOn, hx, f, Prod.mk.injEq, funext_iff, eq_comm]
  have hfB : f '' D = fromSorted B.carrier := (image_congr heq).trans himage
  refine ⟨f, Or.inr (fun _ _ => rfl), hinj.congr (fun x hx => (heq x hx).symm), hfB, hfgraph,
    (fun _ _ => continuous_id.continuousOn), ?_, ∅, sortedDefinableOver_empty,
    vfDimLT_empty k, ?_⟩
  · obtain ⟨γ, hγ, hinv⟩ := hA.radius
    have hγdef := valueGraphDefinable_const (MixedPred.toTop hD) hfdef γ
    refine ⟨hA.bounded, hfB ▸ hB.bounded, hA.doublyBounded, hfB ▸ hB.doublyBounded,
      fun _ => γ, fun _ => γ, hγdef, hγdef, ?_⟩
    rintro u ⟨a, ha, hs⟩
    have hψ : ψ (leftPart u) = rightPart u :=
      (congrArg Prod.snd (heq (a, leftPart u) ha)).symm.trans hs
    have hdom : fiberDom D f (leftPart u) (rightPart u) = vfFiber D (leftPart u) := by
      ext b
      exact ⟨And.left, fun hb =>
        ⟨hb, (congrArg Prod.snd (heq (b, leftPart u) hb)).trans hψ⟩⟩
    have hran : fiberRan D f (leftPart u) (rightPart u) = vfFiber D (leftPart u) :=
      (image_id _).trans hdom
    rw [hdom, hran]
    exact ⟨hγ, hγ, fun _ _ _ _ hab => hab, hinv _, hinv _⟩
  · intro x hx _ j hj
    have hx' := (mem_fromSorted_iff x).mp hx
    simpa only [jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ (x .vf)) (fun _ _ => rfl) hj,
      map_one, mul_one (M := RV0 O), heq _ hx'] using hform _ hx'

private theorem diamondRecodingStep_eqOn {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} (hA : IsProperInvariant O (fromSorted A.carrier))
    (hB : IsProperInvariant O (fromSorted B.carrier))
    (ψ : (Fin A.rvArity → RV0 O) → Fin B.rvArity → RV0 O)
    {hg : MixedOver(S) (GraphOn (fromSorted A.carrier) fun x => (x.1, ψ x.2))}
    {hi : InjOn (fun x => (x.1, ψ x.2)) (fromSorted A.carrier)}
    {he : (fun x => (x.1, ψ x.2)) '' fromSorted A.carrier = fromSorted B.carrier}
    {hf : ∀ x ∈ fromSorted A.carrier, MuVFObject.formExt A x = MuVFObject.formExt B (x.1, ψ x.2)} :
    EqOn (diamondRecodingStep hA hB ψ hg hi he hf).map (fun x => (x.1, ψ x.2))
      (fromSorted A.carrier) := by
  classical
  intro x hx
  change (x.1, (if x ∈ fromSorted A.carrier then ψ x.2 else 0)) = (x.1, ψ x.2)
  rw [ite_eq_left hx]

private theorem diamondRecodingPath {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} (hA : MuVFObject.IsProperInvariantObject A)
    (hB : MuVFObject.IsProperInvariantObject B)
    (ψ : (Fin A.rvArity → RV0 O) → Fin B.rvArity → RV0 O)
    (hg : MixedOver(S) (GraphOn (fromSorted A.carrier) fun x => (x.1, ψ x.2)))
    (hi : InjOn (fun x => (x.1, ψ x.2)) (fromSorted A.carrier))
    (he : (fun x => (x.1, ψ x.2)) '' fromSorted A.carrier = fromSorted B.carrier)
    (hf : ∀ x ∈ fromSorted A.carrier, MuVFObject.formExt A x = MuVFObject.formExt B (x.1, ψ x.2)) :
    ∃ g, RegularDiamondPath A B g ∧ EqOn g (fun x => (x.1, ψ x.2)) (fromSorted A.carrier) := by
  let s := diamondRecodingStep hA.1 hB.1 ψ hg hi he hf
  refine ⟨s.map, .cons hA s (fun x _ => ⟨1, ?_⟩) (.refl B hB),
    diamondRecodingStep_eqOn hA.1 hB.1 ψ⟩
  exact hasStrictPartialsAt_id x.1

/-- The proper diamond object obtained by lifting a doubly bounded formed RV object. -/
private abbrev diamondLift (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (hU : U.IsDoublyBounded) (hc : IsDoublyBoundedRV O U.carrier) :
    (◇ S).Obj k :=
  ⟨MuRVObject.lift U, IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I U hU hc⟩

/-- The proper lift of an RV object restricted to a definable subset of its tags. -/
private abbrev diamondRestrictLift (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (hU : U.IsDoublyBounded) (hc : IsDoublyBoundedRV O U.carrier)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    (◇ S).Obj k :=
  diamondLift I (U.restrict A hA hAU) (MuRVObject.restrict_isDoublyBounded hU A hA hAU)
    (isDoublyBoundedRV_mono hc hAU)

/-- Cutting the tags of a lift adds the classes of the resulting lifts in the diamond semigroup. -/
private theorem diamondLpcls_lift_split (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (hU : U.IsDoublyBounded) (hc : IsDoublyBoundedRV O U.carrier)
    {A B : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hd : Disjoint A B)
    (hcov : A ∪ B = U.carrier) :
    (◇ S).lpcls (diamondLift I U hU hc) =
      (◇ S).lpcls (diamondLift I (U.restrict A hA hAU)
        (MuRVObject.restrict_isDoublyBounded hU A hA hAU) (isDoublyBoundedRV_mono hc hAU)) +
      (◇ S).lpcls (diamondLift I (U.restrict B hB hBU)
        (MuRVObject.restrict_isDoublyBounded hU B hB hBU) (isDoublyBoundedRV_mono hc hBU)) := by
  have step (D : Set (Fin U.arity → RV0 O)) (hD : isRVSet M₀ S D) (hDU : D ⊆ U.carrier) :
      Nonempty (DiamondStep
        (MuVFObject.restrict (MuRVObject.lift U) (liftAbove U D)
          (sortedDefinableOver_liftAbove U hD) fun _ hx => hx.1)
        (MuRVObject.lift (U.restrict D hD hDU))) := by
    rw [IntegrationTCVF.Section4.MuRVObject.restrict_lift_eq U hD hDU]
    exact ⟨IntegrationTCVF.Section4.DiamondStep.refl _
      (IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I _
        (MuRVObject.restrict_isDoublyBounded hU D hD hDU) (isDoublyBoundedRV_mono hc hDU))⟩
  obtain ⟨hdisj, hcover⟩ := IntegrationTCVF.Section4.liftAbove_cut U hd hcov
  exact GradedScissors.lpcls_eq_add ⟨liftAbove U A, liftAbove U B,
    sortedDefinableOver_liftAbove U hA, sortedDefinableOver_liftAbove U hB,
    fun _ hx => hx.1, fun _ hx => hx.1, hdisj, hcover, step A hA hAU, step B hB hBU⟩

/-- The class of a proper lift adds over a finite definable partition of its tags. -/
private theorem diamondLpcls_lift_partition (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k)
    (hU : U.IsDoublyBounded) (hc : IsDoublyBoundedRV O U.carrier)
    {J : Type} [Fintype J] (Q : J → Set (Fin U.arity → RV0 O))
    (hQ : ∀ i, isRVSet M₀ S (Q i)) (hsub : ∀ i, Q i ⊆ U.carrier)
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hcover : ⋃ i, Q i = U.carrier) :
    (◇ S).lpcls (diamondLift I U hU hc) =
      ∑ i, (◇ S).lpcls (diamondRestrictLift I U hU hc (hQ i) (hsub i)) := by
  let b (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A) (hsub : A ⊆ U.carrier) :=
    (◇ S).lpcls (diamondRestrictLift I U hU hc hA hsub)
  apply definable_partition_sum U.carrier U.definable b _ _ Q hQ hsub hd hcover
  · intro h
    exact GradedScissors.lpcls_eq_zero (C := ◇ S)
      (MuRVObject.lift_carrier_eq_empty (U.restrict ∅ h _) rfl)
  · intro A B hA hB hAD hBD hdAB
    exact diamondLpcls_lift_split I (U.restrict (A ∪ B) (hA.union hB)
      (union_subset hAD hBD)) (MuRVObject.restrict_isDoublyBounded hU _ _ _)
      (isDoublyBoundedRV_mono hc (union_subset hAD hBD))
      hA hB subset_union_left subset_union_right hdAB rfl

/-- Regular diamond paths over a tag partition induce equality in the diamond semigroup. -/
private theorem diamondLpcls_lift_of_partition (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} (U V : MuRVObject M₀ S k)
    (hU : U.IsDoublyBounded) (hV : V.IsDoublyBounded)
    (hUc : IsDoublyBoundedRV O U.carrier) (hVc : IsDoublyBoundedRV O V.carrier)
    {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O} (hΦ : BijOn Φ U.carrier V.carrier)
    (part : IntegrationTCVF.Section4.RegularDiamondLiftPartition U V Φ) :
    (◇ S).lpcls (diamondLift I U hU hUc) = (◇ S).lpcls (diamondLift I V hV hVc) := by
  classical
  obtain ⟨ι, hι, Q, hQ, hQU, hR, hRV, hdisj, hcover, hpath⟩ := part
  let : Fintype ι := Fintype.ofFinite ι
  let R (i : ι) := Φ '' Q i
  have hRd : Pairwise fun i j => Disjoint (R i) (R j) :=
    fun i j hij => (hdisj hij).image hΦ.injOn (hQU i) (hQU j)
  have hRc : ⋃ i, R i = V.carrier := by
    simp only [R, ← image_iUnion, hcover, hΦ.image_eq]
  rw [diamondLpcls_lift_partition I U hU hUc Q hQ hQU hdisj hcover,
    diamondLpcls_lift_partition I V hV hVc R hR hRV hRd hRc]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨g, hg, _⟩ := hpath i
  exact IntegrationTCVF.Section4.RegularDiamondPath.class_eq hg _ _

/-- The image of a doubly bounded label is doubly bounded as a set of tuples. -/
private theorem doublyBounded_labelRange {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (hU : U.IsDoublyBounded) :
    IsDoublyBoundedRV O (range U.label) := by
  obtain ⟨δ, hδ, hb⟩ := RVObject.exists_label_bound (U := U.toRVObject) hU
  refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨x, rfl⟩ j
  exact hb x j

/-- Doubly bounded coordinates give a doubly bounded object with the identity label. -/
private theorem doublyBounded_ofSet {S : SortedSubstructure M₀} {k : ℕ}
    {U : Set (Fin k → RV0 O)} (hU : IsDoublyBoundedRV O U) (hdef : isRVSet M₀ S U)
    (hnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (ω : (Fin k → RV0 O) → RV0 O)
    (hωnz : ∀ u ∈ U, ω u ≠ 0) (hω : isRVSet M₀ S VolGraph(U, ω)) :
    (MuRVObject.ofSet U hdef hnz ω hωnz hω).IsDoublyBounded := by
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff U).mp hU
  refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x i => abs_le.mpr ⟨?_, ?_⟩⟩
  · exact Units.val_le_val.mp ((signedLabel_snd (hnz x.val x.property i)).symm ▸ (hb _ x.2 i).1)
  · change (signedLabel O hO.out (x.val i)).2 ≤ (Units.mk0 δ hδ)⁻¹
    apply Units.val_le_val.mp
    rw [Units.val_inv_eq_inv_val, signedLabel_snd (hnz x.val x.property i)]
    exact (hb _ x.2 i).2

/-- A definable tag equivalence preserving the field fibers and forms gives a diamond path. -/
private theorem diamondPath_recode_lifts {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (hgraph : SortedDefinableOver M₀ S.carrier (rvGraph (fun u => (e u).val)))
    (hlabel : ∀ u, V.label (e u) = U.label u)
    (hform : ∀ u, V.form (e u) = U.form u)
    (hU : Section4.MuVFObject.IsProperInvariantObject (Section4.MuRVObject.lift U))
    (hV : Section4.MuVFObject.IsProperInvariantObject (Section4.MuRVObject.lift V)) :
    ∃ g, Section4.RegularDiamondPath (Section4.MuRVObject.lift U) (Section4.MuRVObject.lift V) g ∧
      ∀ x ∈ Section4.fromSorted (Section4.MuRVObject.lift U).carrier,
        ∃ hu : x.2 ∈ U.carrier, (g x).2 = (e ⟨x.2, hu⟩).val := by
  classical
  let A := Section4.MuRVObject.lift U
  let B := Section4.MuRVObject.lift V
  let ψ (u : Fin U.arity → RV0 O) := if hu : u ∈ U.carrier then (e ⟨u, hu⟩).val else 0
  have hψ (u : U.carrier) : ψ u.val = (e u).val := dite_eq_left u.property
  have hΨ := (Section4.definable_tuple_graph (fun u => (e u).val) ψ hψ).mp hgraph
  have hA (x : Point[k, U.arity]) :
      x ∈ Section4.fromSorted A.carrier ↔ ∃ hx : x.2 ∈ U.carrier, U.label ⟨x.2, hx⟩ = rv O ∘ x.1 :=
    Section4.MuRVObject.mem_lift_iff U (mixedPoint x.1 x.2)
  have hB (x : Point[k, V.arity]) :
      x ∈ Section4.fromSorted B.carrier ↔ ∃ hx : x.2 ∈ V.carrier, V.label ⟨x.2, hx⟩ = rv O ∘ x.1 :=
    Section4.MuRVObject.mem_lift_iff V (mixedPoint x.1 x.2)
  have hmaps : MapsTo (fun x : Point[k, U.arity] => (x.1, ψ x.2))
      (Section4.fromSorted A.carrier) (Section4.fromSorted B.carrier) := by
    intro x hx
    obtain ⟨hu, hl⟩ := (hA x).mp hx
    have he := hψ ⟨x.2, hu⟩
    change ψ x.2 = _ at he
    exact (hB ((x.1, ψ x.2) : Point[k, V.arity])).mpr
      ⟨he.symm ▸ (e ⟨_, hu⟩).property,
        (congrArg V.label (Subtype.ext he)).trans ((hlabel _).trans hl)⟩
  have hbij : BijOn (fun x : Point[k, U.arity] => (x.1, ψ x.2))
      (Section4.fromSorted A.carrier) (Section4.fromSorted B.carrier) := by
    refine ⟨hmaps, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨hu, _⟩ := (hA x).mp hx
      obtain ⟨hv, _⟩ := (hA y).mp hy
      have hrv := (hψ ⟨x.2, hu⟩).symm.trans ((congrArg Prod.snd hxy).trans (hψ ⟨y.2, hv⟩))
      exact Prod.ext (congrArg (fun z : Point[k, V.arity] => z.1) hxy)
        (congrArg Subtype.val (e.injective (Subtype.ext hrv)))
    · intro y hy
      obtain ⟨hv, hl⟩ := (hB y).mp hy
      let u := e.symm ⟨y.2, hv⟩
      have he : e u = ⟨y.2, hv⟩ := e.apply_symm_apply _
      have hx : (y.1, u.val) ∈ Section4.fromSorted A.carrier := (hA _).mpr
        ⟨u.property, (hlabel u).symm.trans ((congrArg V.label he).trans hl)⟩
      exact ⟨(y.1, u.val), hx, Prod.ext rfl ((hψ u).trans (congrArg Subtype.val he))⟩
  have hg : MixedOver(S) (Section4.GraphOn (Section4.fromSorted A.carrier) fun x => (x.1, ψ x.2)) :=
    (((MixedPred.of_set A.definable).comap Sum.inl Sum.inl).and
      ((MixedPred.iInter fun i : Fin k => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
        (Section4.mixedPred_of_isRVSet (I := Fin k ⊕ Fin k) hΨ id))).congr fun v t =>
      and_congr_right fun ha =>
        ⟨fun ⟨hv, _, ht⟩ => Prod.ext (funext hv) ht.symm, fun he =>
          ⟨fun i => congrFun (congrArg Prod.fst he) i,
            ((hA (v ∘ Sum.inl, t ∘ Sum.inl)).mp ha).1, (congrArg Prod.snd he).symm⟩⟩
  have hf : ∀ x ∈ Section4.fromSorted A.carrier,
      Section4.MuVFObject.formExt A x = Section4.MuVFObject.formExt B (x.1, ψ x.2) := by
    rintro ⟨a, t⟩ hx
    have ht := ((hA (a, t)).mp hx).1
    have hy : (a, ψ t) ∈ Section4.fromSorted B.carrier := hmaps hx
    change Section4.MuVFObject.formExt A (a, t) = Section4.MuVFObject.formExt B (a, ψ t)
    rw [Section4.MuVFObject.formExt_of_mem A hx, Section4.MuVFObject.formExt_of_mem B hy]
    let u := ObjectLift.tag U.toRVObject ⟨mixedPoint a t, hx⟩
    let v := ObjectLift.tag V.toRVObject ⟨mixedPoint a (ψ t), hy⟩
    have hu : u = ⟨t, ht⟩ := Subtype.ext (ObjectLift.tag_val _ _)
    have hv : v = e u := Subtype.ext ((ObjectLift.tag_val _ _).trans ((hψ _).trans
      (congrArg (fun z => (e z).val) hu).symm))
    change U.form u = V.form v
    rw [hv, hform]
  obtain ⟨g, hg, he⟩ := diamondRecodingPath hU hV ψ hg hbij.injOn hbij.image_eq hf
  exact ⟨g, hg, fun x hx => ⟨((hA x).mp hx).1,
    (congrArg Prod.snd (he hx)).trans (hψ ⟨x.2, ((hA x).mp hx).1⟩)⟩⟩

/-- Relabeling a restricted lift and undoing that relabeling give matching diamond paths. -/
private theorem diamondPaths_labelImage_restrictions (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k)
    (hinj : Function.Injective U.label) (hU : U.IsDoublyBounded)
    (hUc : IsDoublyBoundedRV O U.carrier) {D : Set (Fin U.arity → RV0 O)}
    (hD : isRVSet M₀ S D) (hDU : D ⊆ U.carrier)
    {Q : Set (Fin k → RV0 O)} (hQ : isRVSet M₀ S Q) (hQU : Q ⊆ range U.label)
    (hlabel : range (U.restrict D hD hDU).label = Q) :
    let A := U.restrict D hD hDU
    let B := (Section4.rvImageObject U hinj).restrict Q hQ hQU
    (∃ g, Section4.RegularDiamondPath (Section4.MuRVObject.lift A) (Section4.MuRVObject.lift B) g ∧
      ∀ x ∈ Section4.fromSorted (Section4.MuRVObject.lift A).carrier,
        ∃ hu : x.2 ∈ D, (g x).2 = A.label ⟨x.2, hu⟩) ∧
    (∃ g, Section4.RegularDiamondPath (Section4.MuRVObject.lift B) (Section4.MuRVObject.lift A) g ∧
      ∀ x ∈ Section4.fromSorted (Section4.MuRVObject.lift B).carrier,
        ∃ hu : (g x).2 ∈ D, A.label ⟨(g x).2, hu⟩ = x.2) := by
  dsimp only
  let A := U.restrict D hD hDU
  let W := Section4.rvImageObject U hinj
  let B := W.restrict Q hQ hQU
  have hAi : Function.Injective A.label := fun x y he =>
    Subtype.ext (congrArg (fun u : U.carrier => u.val)
      (hinj (show U.label ⟨x.val, hDU x.property⟩ = U.label ⟨y.val, hDU y.property⟩ from he)))
  let e : A.carrier ≃ B.carrier :=
    (Equiv.ofInjective A.label hAi).trans (Set.equivOfEq hlabel)
  have he (a : A.carrier) : (e a).val = A.label a := rfl
  have hg : SortedDefinableOver M₀ S.carrier (rvGraph (fun u => (e u).val)) := A.graph
  have hl (a : A.carrier) : B.label (e a) = A.label a := he a
  have hf (a : A.carrier) : B.form (e a) = A.form a :=
    Section4.rvImageForm_label U hinj ⟨a.val, hDU a.property⟩
  have hWc := doublyBounded_labelRange U hU
  have hW : W.IsDoublyBounded := doublyBounded_ofSet hWc _ _ _ _ _
  have hA : Section4.MuVFObject.IsProperInvariantObject (Section4.MuRVObject.lift A) :=
    Section4.MuRVObject.isProperInvariantObject_lift I A
      (MuRVObject.restrict_isDoublyBounded hU D hD hDU) (isDoublyBoundedRV_mono hUc hDU)
  have hB : Section4.MuVFObject.IsProperInvariantObject (Section4.MuRVObject.lift B) :=
    Section4.MuRVObject.isProperInvariantObject_lift I B
      (MuRVObject.restrict_isDoublyBounded hW Q hQ hQU) (isDoublyBoundedRV_mono hWc hQU)
  refine ⟨diamondPath_recode_lifts e hg hl hf hA hB, ?_⟩
  have hl' (b : B.carrier) : A.label (e.symm b) = B.label b := by rw [← hl, e.apply_symm_apply]
  have hf' (b : B.carrier) : A.form (e.symm b) = B.form b := by rw [← hf, e.apply_symm_apply]
  obtain ⟨g, hpath, htag⟩ := diamondPath_recode_lifts e.symm
    (definable_rvGraph_inverse e hg) hl' hf' hB hA
  refine ⟨g, hpath, fun x hx => ?_⟩
  obtain ⟨hb, heq⟩ := htag x hx
  have ha : (g x).2 ∈ D := heq.symm ▸ (e.symm ⟨x.2, hb⟩).property
  have hs : (⟨(g x).2, ha⟩ : A.carrier) = e.symm ⟨x.2, hb⟩ := Subtype.ext heq
  exact ⟨ha, (congrArg A.label hs).trans (hl' ⟨x.2, hb⟩)⟩

/-- The image under the total extension of a tag morphism agrees with its definable image. -/
private theorem rvHomMap_image_eq {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} (Φ : U.Hom V) {D : Set (Fin U.arity → RV0 O)}
    (hD : D ⊆ U.carrier) :
    Section4.rvHomMap Φ '' D = homImage (Section4.gammaHomOfRV Φ) D := by
  ext v
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨⟨u, hD hu⟩, hu, (Section4.rvHomMap_of_mem Φ (hD hu)).symm.trans he⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨u.val, hu, (Section4.rvHomMap_of_mem Φ u.property).trans he⟩

/-- A diamond partition of the label images gives a diamond partition of their tag lifts. -/
private theorem diamond_partition_injective (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (hU : U.IsDoublyBounded) (hV : V.IsDoublyBounded)
    (hUc : IsDoublyBoundedRV O U.carrier) (hVc : IsDoublyBoundedRV O V.carrier)
    (hUi : Function.Injective U.label) (hVi : Function.Injective V.label)
    (Φ : U.Hom V) (Ψ : (Section4.rvImageObject U hUi).Hom (Section4.rvImageObject V hVi))
    (hΨ : ∀ u : U.carrier, (Ψ.toEquiv ⟨U.label u, mem_range_self u⟩).val =
      V.label (Φ.toEquiv u))
    (p : Section4.RegularDiamondLiftPartition (Section4.rvImageObject U hUi)
      (Section4.rvImageObject V hVi) (Section4.rvHomMap Ψ)) :
    Section4.RegularDiamondLiftPartition U V (Section4.rvHomMap Φ) := by
  obtain ⟨ι, hι, Q, hQ, hQU, hT, hTV, hdisj, hcover, hpath⟩ := p
  let D (i : ι) := {u | ∃ hu : u ∈ U.carrier, U.label ⟨u, hu⟩ ∈ Q i}
  let R (i : ι) := Section4.rvHomMap Φ '' D i
  have hD (i : ι) : isRVSet M₀ S (D i) := isRVSet_label_preimage U.toRVObject (hQ i)
  have hDU (i : ι) : D i ⊆ U.carrier := fun _ h => h.1
  have hR (i : ι) : isRVSet M₀ S (R i) := by
    change isRVSet M₀ S (Section4.rvHomMap Φ '' D i)
    rw [rvHomMap_image_eq Φ (hDU i)]
    exact isRVSet_homImage (Section4.gammaHomOfRV Φ) (hD i)
  have hRV (i : ι) : R i ⊆ V.carrier :=
    ((Section4.rvHomMap_bijOn Φ).mapsTo.mono_left (hDU i)).image_subset
  refine ⟨ι, hι, D, hD, hDU, hR, hRV, ?_, ?_, fun i => ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun u hu hv => ?_
    exact Set.disjoint_left.mp (hdisj hij) hu.2 hv.2
  · ext u
    constructor
    · intro hu
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact hDU i hi
    · intro hu
      have hq : U.label ⟨u, hu⟩ ∈ ⋃ i, Q i := hcover ▸ mem_range_self _
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨i, hu, hi⟩
  let T := Section4.rvHomMap Ψ '' Q i
  let A := U.restrict (D i) (hD i) (hDU i)
  let B := V.restrict (R i) (hR i) (hRV i)
  have hAQ : range A.label = Q i := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property.2
    · intro ha
      obtain ⟨u, rfl⟩ := hQU i ha
      exact ⟨⟨u.val, u.property, ha⟩, rfl⟩
  have hψ (u : U.carrier) : Section4.rvHomMap Ψ (U.label u) = V.label (Φ.toEquiv u) :=
    (Section4.rvHomMap_of_mem Ψ (mem_range_self u)).trans (hΨ u)
  have hBT : range B.label = T := by
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, ⟨hu, hqu⟩, he⟩ := x.property
      have hv : Φ.toEquiv ⟨u, hu⟩ = ⟨x.val, hRV i x.property⟩ :=
        Subtype.ext ((Section4.rvHomMap_of_mem Φ hu).symm.trans he)
      exact ⟨_, hqu, (hψ ⟨u, hu⟩).trans (congrArg V.label hv)⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨u, rfl⟩ := hQU i ha
      have hu : u.val ∈ D i := ⟨u.property, ha⟩
      have hv : (Φ.toEquiv u).val ∈ R i :=
        ⟨u.val, hu, Section4.rvHomMap_of_mem Φ u.property⟩
      exact ⟨⟨_, hv⟩, (hψ u).symm⟩
  obtain ⟨⟨f, hf, hft⟩, _⟩ :=
    diamondPaths_labelImage_restrictions I U hUi hU hUc (hD i) (hDU i) (hQ i) (hQU i) hAQ
  obtain ⟨g, hg, hgt⟩ := hpath i
  obtain ⟨_, j, hj, hjt⟩ :=
    diamondPaths_labelImage_restrictions I V hVi hV hVc (hR i) (hRV i) (hT i) (hTV i) hBT
  have hfgj := Section4.RegularDiamondPath.comp (Section4.RegularDiamondPath.comp hf hg) hj
  refine ⟨_, hfgj, fun x hx => ?_⟩
  have hfx := (Section4.RegularDiamondPath.bijOn hf).mapsTo hx
  have hgfx := (Section4.RegularDiamondPath.bijOn hg).mapsTo hfx
  obtain ⟨hu, hfx₂⟩ := hft x hx
  obtain ⟨hv, he⟩ := hjt (g (f x)) hgfx
  change V.label ⟨(j (g (f x))).2, hRV i hv⟩ = (g (f x)).2 at he
  have hmap := he.trans ((hgt (f x) hfx).trans
    ((congrArg (Section4.rvHomMap Ψ) hfx₂).trans (hψ ⟨x.2, hDU i hu⟩)))
  exact (congrArg Subtype.val (hVi hmap)).trans
    (Section4.rvHomMap_of_mem Φ (hDU i hu)).symm

/-- The proper lift of a doubly bounded set with identity labels and a nonzero form. -/
private abbrev diamondLiftOfSet (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    {U : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hUdb : IsDoublyBoundedRV O U)
    (hnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (ω : (Fin k → RV0 O) → RV0 O)
    (hωnz : ∀ u ∈ U, ω u ≠ 0) (hω : isRVSet M₀ S VolGraph(U, ω)) : (◇ S).Obj k :=
  diamondLift I (MuRVObject.ofSet U hU hnz ω hωnz hω)
    (doublyBounded_ofSet hUdb hU hnz ω hωnz hω) hUdb

private theorem regularDiamondLiftPartition_restrict_target_congr
    {S : SortedSubstructure M₀} {k : ℕ} {U : MuRVObject M₀ S k} (V : MuRVObject M₀ S k)
    {D E : Set (Fin V.arity → RV0 O)} (hDE : D = E)
    {hD : isRVSet M₀ S D} {hsD : D ⊆ V.carrier}
    {hE : isRVSet M₀ S E} {hsE : E ⊆ V.carrier}
    {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    (p : RegularDiamondLiftPartition U (V.restrict D hD hsD) Φ) :
    RegularDiamondLiftPartition U (V.restrict E hE hsE) Φ := by
  subst E
  exact p

/-- Reduce to identity labels on a finite partition where both labels are injective. -/
private theorem diamond_lift_paths_of_identity (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {J : Type} [Finite J] (D : Set (J → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (J → O.ValueGroupˣ) × (J → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    {k : ℕ}
    (hid : ∀ (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
      (_hUdb : IsDoublyBoundedRV O U) (_hVdb : IsDoublyBoundedRV O V)
      (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
      (ω σ : (Fin k → RV0 O) → RV0 O) (hωnz : ∀ x ∈ U, ω x ≠ 0) (hσnz : ∀ x ∈ V, σ x ≠ 0)
      (hω : isRVSet M₀ S VolGraph(U, ω))
      (hσ : isRVSet M₀ S VolGraph(V, σ))
      (Φ : (MuRVObject.ofSet U hU hUnz ω hωnz hω).Hom
        (MuRVObject.ofSet V hV hVnz σ hσnz hσ)),
      RegularDiamondLiftPartition (MuRVObject.ofSet U hU hUnz ω hωnz hω)
        (MuRVObject.ofSet V hV hVnz σ hσnz hσ) (rvHomMap Φ))
    (U V : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
    (hV : MuRVObject.IsDoublyBounded V) (hUc : IsDoublyBoundedRV O U.carrier)
    (hVc : IsDoublyBoundedRV O V.carrier) (Φ : U.Hom V) :
    RegularDiamondLiftPartition U V (rvHomMap Φ) := by
  let G := gammaHomOfRV Φ
  obtain ⟨n, m, A, hA, hAd, hAc, _, _, hiA, hiB⟩ := exists_paired_label_partition sat G
  have hAU (i) : A i ⊆ U.carrier := hAc ▸ subset_iUnion A i
  have he (i) : rvHomMap Φ '' A i = homImage G (A i) := rvHomMap_image_eq Φ (hAU i)
  have hR (i) : isRVSet M₀ S (rvHomMap Φ '' A i) := (he i).symm ▸ isRVSet_homImage G (hA i)
  have hRV (i) : rvHomMap Φ '' A i ⊆ V.carrier := (he i).symm ▸ homImage_subset G (A i)
  refine RegularDiamondLiftPartition.glue A hA hAU hR hRV hAd hAc fun i => ?_
  let UA := U.restrict (A i) (hA i) (hAU i)
  let VB := V.restrict (homImage G (A i)) (isRVSet_homImage G (hA i)) (homImage_subset G (A i))
  have hUA : Function.Injective UA.label :=
    restrict_label_injective U.toRVObject (hA := hA i) (hsub := hAU i) (hiA i)
  have hVB : Function.Injective VB.label :=
    restrict_label_injective V.toRVObject (hA := isRVSet_homImage G (hA i))
      (hsub := homImage_subset G (A i)) (hiB i)
  obtain ⟨Φ', hΦ'⟩ := IntegrationTCVF.Section4.MuRVObject.exists_hom_restrict_of_injective
    laws sat tsmooth T separate Φ (A i) (hA i) (hAU i) hUA
  obtain ⟨Ψ, hΨ⟩ := IntegrationTCVF.Section4.exists_rvImageObject_hom laws sat UA VB hUA hVB Φ'
  have hUd : MuRVObject.IsDoublyBounded UA := MuRVObject.restrict_isDoublyBounded hU _ _ _
  have hVd : MuRVObject.IsDoublyBounded VB := MuRVObject.restrict_isDoublyBounded hV _ _ _
  have p : RegularDiamondLiftPartition (rvImageObject UA hUA) (rvImageObject VB hVB)
      (rvHomMap Ψ) :=
    hid _ _ _ _ (doublyBounded_labelRange UA hUd) (doublyBounded_labelRange VB hVd)
      _ _ _ _ _ _ _ _ Ψ
  have q := diamond_partition_injective I hUd hVd (isDoublyBoundedRV_mono hUc (hAU i))
    (isDoublyBoundedRV_mono hVc (homImage_subset G (A i))) hUA hVB Φ' Ψ hΨ p
  apply regularDiamondLiftPartition_restrict_target_congr V (he i).symm
  exact q.congr fun u hu => (rvHomMap_of_mem Φ' hu).trans
    ((hΦ' u hu).trans (rvHomMap_of_mem Φ (hAU i hu)).symm)

/-- The form on an identity-labelled lift is the form on its tag. -/
private theorem formExt_liftOfSet {S : SortedSubstructure M₀} {k : ℕ}
    {U : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U)
    (hnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (ω : (Fin k → RV0 O) → RV0 O)
    (hωnz : ∀ u ∈ U, ω u ≠ 0) (hω : isRVSet M₀ S VolGraph(U, ω))
    {a : Fin k → K} {u : Fin k → RV0 O}
    (ha : (a, u) ∈ fromSorted (MuRVObject.lift (MuRVObject.ofSet U hU hnz ω hωnz hω)).carrier) :
    MuVFObject.formExt (MuRVObject.lift (MuRVObject.ofSet U hU hnz ω hωnz hω)) (a, u) = ω u := by
  exact (MuVFObject.formExt_of_mem (MuRVObject.lift (MuRVObject.ofSet U hU hnz ω hωnz hω))
    ha).trans (congrArg ω (ObjectLift.tag_val (setRVObject U hU hnz) ⟨mixedPoint a u, ha⟩))

/-- A recoding with matching field coordinates and forms gives a regular diamond path. -/
private theorem diamondPath_recode_ofSet (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    (A : (◇ S).Obj k)
    {U : Set (Fin A.1.rvArity → RV0 O)} {V : Set (Fin k → RV0 O)}
    (hV : isRVSet M₀ S V) (hVdb : IsDoublyBoundedRV O V)
    (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0) (σ : (Fin k → RV0 O) → RV0 O)
    (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hσ : isRVSet M₀ S VolGraph(V, σ))
    {Φ : (Fin A.1.rvArity → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S TupleGraph(U, Φ))
    (hc : ∀ a u, (a, u) ∈ fromSorted A.1.carrier ↔ u ∈ U ∧ rv O ∘ a = Φ u)
    (hform : ∀ x ∈ fromSorted A.1.carrier, MuVFObject.formExt A.1 x = σ (Φ x.2)) :
    ∃ g, RegularDiamondPath A.1 (diamondLiftOfSet I hV hVdb hVnz σ hσnz hσ).1 g ∧
      EqOn g (fun x => (x.1, Φ x.2)) (fromSorted A.1.carrier) := by
  let B := diamondLiftOfSet I hV hVdb hVnz σ hσnz hσ
  have hB (a u) : (a, u) ∈ fromSorted B.1.carrier ↔ u ∈ V ∧ rv O ∘ a = u :=
    mem_idLift_iff hV hVnz (mixedPoint a u)
  have hU x (hx : x ∈ fromSorted A.1.carrier) : x.2 ∈ U := ((hc x.1 x.2).mp hx).1
  have hmap : MapsTo (fun x => (x.1, Φ x.2)) (fromSorted A.1.carrier) (fromSorted B.1.carrier) :=
    fun x hx => (hB _ _).mpr ⟨hΦb.mapsTo (hU x hx), ((hc _ _).mp hx).2⟩
  have hbij : BijOn (fun x => (x.1, Φ x.2)) (fromSorted A.1.carrier) (fromSorted B.1.carrier) := by
    refine ⟨hmap, fun x hx y hy he => Prod.ext (congrArg (fun z : Point[k, k] => z.1) he)
      (hΦb.injOn (hU x hx) (hU y hy) (congrArg Prod.snd he)), ?_⟩
    rintro ⟨a, v⟩ hv
    obtain ⟨u, hu, rfl⟩ := hΦb.surjOn ((hB a v).mp hv).1
    exact ⟨(a, u), (hc a u).mpr ⟨hu, ((hB a (Φ u)).mp hv).2⟩, rfl⟩
  have hg : MixedOver(S) (GraphOn (fromSorted A.1.carrier) fun x => (x.1, Φ x.2)) :=
    (((MixedPred.of_set A.1.definable).comap Sum.inl Sum.inl).and
      ((MixedPred.iInter fun i : Fin k => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
        (mixedPred_of_isRVSet (I := Fin k ⊕ Fin k) hΦ id))).congr fun v t =>
      and_congr_right fun ha =>
        ⟨fun ⟨hv, _, ht⟩ => Prod.ext (funext hv) ht.symm, fun he =>
          ⟨fun i => congrFun (congrArg Prod.fst he) i, hU (v ∘ Sum.inl, t ∘ Sum.inl) ha,
            (congrArg Prod.snd he).symm⟩⟩
  exact diamondRecodingPath A.2 B.2 Φ hg hbij.injOn hbij.image_eq fun x hx =>
    (hform x hx).trans (formExt_liftOfSet hV hVnz σ hσnz hσ (hmap hx)).symm

/-- The projected lift factors on tags outside a set of smaller RV dimension. -/
private def DiamondProjectedPathProperty {S : SortedSubstructure M₀} {k : ℕ} : Prop :=
    ∀ {d m : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k) (_j₀ : Fin m)
    {U V : Set (Fin k → RV0 O)} (_hU : isRVSet M₀ S U) (_hV : isRVSet M₀ S V)
    (_hUdb : IsDoublyBoundedRV O U) (_hVdb : IsDoublyBoundedRV O V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    (_hp : InjOn (fun u => u ∘ e ∘ Sum.inl) U)
    (_hq : InjOn (fun v => v ∘ f ∘ Sum.inl) V)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (_hΦ : isRVSet M₀ S TupleGraph(U, Φ))
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ u ∈ U, ω u ≠ 0) (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S VolGraph(U, ω)) (hσ : isRVSet M₀ S VolGraph(V, σ))
    (_hΓ : ∀ u ∈ U, unsignedValue O (ω u) =
      unsignedValue O (σ (Φ u)) * absGammaJacobian O u (Φ u)),
    ∃ (B : Set (Fin k → RV0 O)) (_ : isRVSet M₀ S B), B ⊆ U ∧ RVDimLT O B d ∧
      ∃ (hC : isRVSet M₀ S (U \ B)) (hD : isRVSet M₀ S (Φ '' (U \ B))),
        let hsub := (hΦb.mapsTo.mono_left (sdiff_subset : U \ B ⊆ U)).image_subset
        RegularDiamondLiftPartition
          (MuRVObject.ofSet (U \ B) hC (fun u hu => hUnz u hu.1) ω (fun u hu => hωnz u hu.1)
            (restrict_volume_graph hω hC sdiff_subset))
          (MuRVObject.ofSet (Φ '' (U \ B)) hD (fun v hv => hVnz v (hsub hv)) σ
            (fun v hv => hσnz v (hsub hv)) (restrict_volume_graph hσ hD hsub)) Φ

/-- Factor the projected lifts by induction on the dimension of the tags. -/
private theorem diamond_lift_paths_of_small {S : SortedSubstructure M₀}
    (Lin : LiftInputs S) (laws : OrdinaryRVProjectionLaws M₀)
    {k n : ℕ} (hpiece : DiamondProjectedPathProperty (S := S) (k := k)) (hn : n ≤ k)
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUdb : IsDoublyBoundedRV O U) (hVdb : IsDoublyBoundedRV O V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S TupleGraph(U, Φ))
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ u ∈ U, ω u ≠ 0) (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S VolGraph(U, ω)) (hσ : isRVSet M₀ S VolGraph(V, σ))
    (hΓ : ∀ u ∈ U, unsignedValue O (ω u) =
      unsignedValue O (σ (Φ u)) * absGammaJacobian O u (Φ u)) (hdim : RVDimLT O U n) :
    RegularDiamondLiftPartition (MuRVObject.ofSet U hU hUnz ω hωnz hω)
      (MuRVObject.ofSet V hV hVnz σ hσnz hσ) Φ := by
  classical
  induction n generalizing U V with
  | zero =>
    have hUe := eq_empty_of_rvDimLT_zero hdim
    exact ⟨Empty, inferInstance, fun _ => ∅, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim,
      by rw [iUnion_of_empty]; exact hUe.symm, fun i => i.elim⟩
  | succ d ih =>
    have hd : d ≤ k := by omega
    obtain ⟨N, M, A, p, q, hA, disj, cover, hinj⟩ :=
      isoLift_paired_partition Lin laws hd hU hV hΦb hΦ hdim
    let B (i : Fin N × Fin M) := Φ '' A i
    have hAU (i) : A i ⊆ U := cover ▸ subset_iUnion A i
    have hBV (i) : B i ⊆ V := (hΦb.mapsTo.mono_left (hAU i)).image_subset
    have hΦi (i) := restrict_tuple_graph hΦ (hA i) (hAU i)
    have hB (i) : isRVSet M₀ S (B i) := isRVSet_image_of_graph (hΦi i)
    refine RegularDiamondLiftPartition.glue A hA hAU hB hBV disj cover fun i => ?_
    have hAi := fun u hu => hUnz u (hAU i hu)
    have hBi := fun v hv => hVnz v (hBV i hv)
    have hωi := restrict_volume_graph hω (hA i) (hAU i)
    have hσi := restrict_volume_graph hσ (hB i) (hBV i)
    have hωni := fun u hu => hωnz u (hAU i hu)
    have hσni := fun v hv => hσnz v (hBV i hv)
    have hAdb := isDoublyBoundedRV_mono hUdb (hAU i)
    have hBdb := isDoublyBoundedRV_mono hVdb (hBV i)
    have hΦbi : BijOn Φ (A i) (B i) := (hΦb.injOn.mono (hAU i)).bijOn_image
    obtain ⟨e, he⟩ := exists_coordinate_enumeration (p i.1)
    obtain ⟨f, hf⟩ := exists_coordinate_enumeration (q i.2)
    let j : Fin (k - d) := ⟨0, by omega⟩
    have hp' : InjOn (fun u => u ∘ e ∘ Sum.inl) (A i) := by
      simpa only [Function.comp_def, he] using (hinj i).1
    have hq' : InjOn (fun v => v ∘ f ∘ Sum.inl) (B i) := by
      simpa only [Function.comp_def, hf] using (hinj i).2
    obtain ⟨D, hD, hDA, hDd, hgood, htgt, hiso⟩ :=
      hpiece e f j (hA i) (hB i) hAdb hBdb hAi hBi hp' hq' hΦbi (hΦi i)
      hωni hσni hωi hσi (fun u hu => hΓ u (hAU i hu))
    have hDΦ := restrict_tuple_graph (hΦi i) hD hDA
    have hE := isRVSet_image_of_graph hDΦ
    have hEB : Φ '' D ⊆ B i := image_mono hDA
    have hgt : Φ '' (A i \ D) ⊆ B i := image_mono sdiff_subset
    refine RegularDiamondLiftPartition.cut hgood hD sdiff_subset hDA htgt hE hgt hEB
      disjoint_sdiff_left (sdiff_union_of_subset hDA) hiso ?_
    exact ih hd hD hE (isDoublyBoundedRV_mono hAdb hDA) (isDoublyBoundedRV_mono hBdb hEB)
      (fun u hu => hAi u (hDA hu)) (fun v hv => hBi v (hEB hv))
      (hΦbi.injOn.mono hDA).bijOn_image hDΦ
      (fun u hu => hωni u (hDA hu)) (fun v hv => hσni v (hEB hv))
      (restrict_volume_graph hωi hD hDA) (restrict_volume_graph hσi hE hEB)
      (fun u hu => hΓ u (hAU i (hDA hu))) hDd

/-- The Jacobian depends only on the restriction to an open neighbourhood of its point. -/
private theorem diamond_hasVFJacobian_congr {k : ℕ} {A : Set (Fin k → K)}
    (hA : IsOpen A) {a : Fin k → K} (ha : a ∈ A)
    {f g : (Fin k → K) → Fin k → K} {J : K} (he : EqOn f g A)
    (hf : HasVFJacobianAt f a J) : HasVFJacobianAt g a J := by
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨D, hD, hJ⟩ := hf
  exact ⟨D, fun i j => hasOrderDerivativeAt_partial_congr hA ha he (hD i j), hJ⟩

/-- A unary map with bijective field and injective label parts gives a diamond step when it
transports the volume forms. -/
private def diamondStep_of_fiberwise_regular {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    {𝒜 ℬ : MuVFObject M₀ S k}
    (hA : MuVFObject.IsProperInvariantObject 𝒜) (hB : MuVFObject.IsProperInvariantObject ℬ)
    (g : (Fin k → K) → Fin k → K) (η : (Fin 𝒜.rvArity → RV0 O) → Fin ℬ.rvArity → RV0 O)
    (hη : Function.Injective η)
    (hgraph : MixedOver(S)
      (GraphOn (fromSorted 𝒜.carrier) (fun x => (g x.1, η x.2))))
    (hmap : MapDefinable (L := L) (P := P) (fun x => (g x.1, η x.2)))
    (hinj : InjOn (fun x => (g x.1, η x.2)) (fromSorted 𝒜.carrier))
    (himage : (fun x => (g x.1, η x.2)) '' fromSorted 𝒜.carrier = fromSorted ℬ.carrier)
    (hunary : IsUnaryStepOn (O := O) (fromSorted 𝒜.carrier) (fun x => (g x.1, η x.2)))
    (hcont : ContinuousOn g (Prod.fst '' fromSorted 𝒜.carrier))
    (hJ : ∀ x ∈ fromSorted 𝒜.carrier, ∀ J, HasVFJacobianAt g x.1 J →
      MuVFObject.formExt 𝒜 x = MuVFObject.formExt ℬ (g x.1, η x.2) * rv O J) :
    DiamondStep 𝒜 ℬ := by
  let A := fromSorted 𝒜.carrier
  let f := fun x : Point[k, 𝒜.rvArity] => (g x.1, η x.2)
  have hc s t : ContinuousOn (fiberMap f s) (fiberDom A f s t) :=
    hcont.mono fun a ha => ⟨(a, s), ha.1, rfl⟩
  refine ⟨f, hunary, hinj, himage, hgraph, hc, ?_, ∅, sortedDefinableOver_empty, vfDimLT_empty k,
    fun x hx _ J hJac => hJ (x .vf, x .rv) ((mem_fromSorted_iff x).mp hx) J hJac⟩
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨e, he, he'⟩ := I.section2.nontrivial
  obtain ⟨α, hα, hAi⟩ := hA.1.radius
  obtain ⟨β, hβ, hBi⟩ := hB.1.radius
  refine IntegrationTCVF.Section4.isProperCovariant_of_bijective I
    (MixedPred.toTop (MixedPred.of_set 𝒜.definable)) hmap hA.1 hB.1 himage hinj hc ?_ ?_
  · intro s t
    by_cases h : η s = t
    · simpa [fiberDom, f, h, vfFiber] using (hAi s).isOpen hO.out he he' hα
    · simp [fiberDom, f, h]
  · intro s t
    by_cases h : η s = t
    · subst t
      have hset : fiberRan A f s (η s) = vfFiber (fromSorted ℬ.carrier) (η s) := by
        ext b
        change b ∈ g '' {a | (a, s) ∈ A ∧ η s = η s} ↔ (b, η s) ∈ fromSorted ℬ.carrier
        rw [← himage]
        simp [A, Prod.mk.injEq, hη.eq_iff]
      rw [hset]
      exact (hBi (η s)).isOpen hO.out he he' hβ
    · simp [fiberRan, fiberDom, f, h]

/-- A definable, locally constant volume form on a proper invariant set is proper invariant. -/
private theorem diamond_proper_of_locallyConstant {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    (𝒜 : MuVFObject M₀ S k) (hA : IsProperInvariant O (fromSorted 𝒜.carrier))
    (hloc : ∀ x ∈ fromSorted 𝒜.carrier, ∀ᶠ b in 𝓝 x.1,
      (b, x.2) ∈ fromSorted 𝒜.carrier ∧ MuVFObject.formExt 𝒜 (b, x.2) = MuVFObject.formExt 𝒜 x) :
    MuVFObject.IsProperInvariantObject 𝒜 := by
  let A := fromSorted 𝒜.carrier
  let ω := MuVFObject.formExt 𝒜
  refine IntegrationTCVF.Section4.isProperInvariantObject_of_const I 𝒜 hA ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_ne_zero, fun x _ b _ _ => by rw [Subsingleton.elim b x.1]⟩
  have : NeZero k := ⟨hk.ne'⟩
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨δ, hδ, hrad⟩ := hA.radius
  let Φ (t : Fin 𝒜.rvArity → RV0 O) (D : Set (Fin k → K)) : Prop :=
    ∃ w, ∀ a ∈ D, (a, t) ∈ A ∧ ω (a, t) = w
  let C : Set ((Fin k → K) × (Fin (𝒜.rvArity + 1) → RV0 O)) :=
    {x | (x.1, Fin.init x.2) ∈ A ∧ x.2 (Fin.last _) = ω (x.1, Fin.init x.2)}
  have hC : MixedOver(⊤ₛ) (fun v t => (v, t) ∈ C) :=
    MixedPred.toTop ((MuVFObject.mixedPred_formExt 𝒜).comap id
      (Sum.elim Fin.castSucc (fun _ => Fin.last _)))
  have hdef₀ := IntegrationTCVF.Section4.mixedPred_polydisc_subset I hC
  have hdef₁ := (hdef₀.comap id (Fin.lastCases (.inr ()) (fun j => .inl j) :
    Fin (𝒜.rvArity + 1) → Fin 𝒜.rvArity ⊕ Unit))
  have hdef : MixedPred (O := O) (J := L) (P := P) ⊤ₛ
      (I := Fin k ⊕ Unit) (R := Fin 𝒜.rvArity)
      (fun v t => Φ t (openPolydisc O (v ∘ Sum.inl) (O.valuation (v (.inr ()))))) := by
    refine ((hdef₁.comap (Sum.inl : Fin k ⊕ Unit → (Fin k ⊕ Unit) ⊕ Empty) id).exists_mixed
      (Y := Empty) (Z := Unit)).congr fun v t => ?_
    let D := openPolydisc O (v ∘ Sum.inl) (O.valuation (v (.inr ())))
    change (∃ (_ : Empty → K) (w : Unit → RV0 O),
      D ⊆ vfFiber C (Sum.elim t w ∘ Fin.lastCases (.inr ()) (fun j => .inl j))) ↔ Φ t D
    have he (w : Unit → RV0 O) :
        Sum.elim t w ∘ Fin.lastCases (.inr ()) (fun j => .inl j) = Fin.snoc t (w ()) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    simp only [he, Φ, vfFiber, C, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, subset_def]
    exact ⟨fun ⟨_, w, hw⟩ => ⟨w (), fun a ha => ⟨(hw a ha).1, (hw a ha).2.symm⟩⟩,
      fun ⟨w, hw⟩ => ⟨Empty.elim, fun _ => w, fun a ha => ⟨(hw a ha).1, (hw a ha).2.symm⟩⟩⟩
  obtain ⟨γ, hγ, H⟩ := IntegrationTCVF.Section4.exists_uniform_radius I
    (MixedPred.toTop (MixedPred.of_set 𝒜.definable))
    (fun t => (hrad t).isClosed hO.out hc0 hc hδ) hA.bounded hA.doublyBounded Φ
    (fun t D B ⟨w, hw⟩ hBD => ⟨w, fun a ha => hw a (hBD ha)⟩)
    (fun t a G H => ⟨ω (a, t), by
      intro b hb
      obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hb
      obtain ⟨w, hw⟩ := H β hβ
      have hβ0 : β ≠ 0 := (zero_le.trans_lt (hb ⟨0, hk⟩)).ne'
      exact ⟨(hw b hb).1, (hw b hb).2.trans (hw a (mem_openPolydisc_self hβ0 a)).2.symm⟩⟩)
    hdef (fun x hx => by
      obtain ⟨γ, hγ, h⟩ := exists_openPolydisc_subset_of_mem_nhds hc0 hc (hloc x hx)
      exact ⟨γ, hγ, ω x, fun _ hb => h hb⟩)
    (fun _ _ _ ⟨w, hw⟩ _ b hb => (hw b hb).1)
  refine ⟨γ, hγ, fun x hx b hb _ => ?_⟩
  obtain ⟨w, hw⟩ := H x hx
  exact (hw b hb).2.trans (hw x.1 (mem_openPolydisc_self hγ x.1)).2.symm

/-- The field preimage of a doubly bounded set of leading terms is clopen. -/
private theorem diamond_isClopen_lift {k : ℕ} {W : Set (Fin k → RV0 O)}
    (hW : IsDoublyBoundedRV O W) {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) :
    IsClopen {a : Fin k → K | rv O ∘ a ∈ W} := by
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨δ, hδ, hB⟩ := (isDoublyBoundedRV_iff W).mp hW
  have hInv : IsInvariant O (fun _ : Fin k => δ) {a : Fin k → K | rv O ∘ a ∈ W} :=
    (isInvariant_const_iff hδ).mpr fun a ha b hb => by
      have h (i : Fin k) : δ ≤ O.valuation (a i) := by
        simpa only [Function.comp_apply, unsignedValue_rv] using (hB (rv O ∘ a) ha i).1
      have hrv : rv O ∘ b = rv O ∘ a := funext fun i => by
        have h0 : a i ≠ 0 := fun e => hδ (le_antisymm (by simpa [e] using h i) zero_le)
        exact (rv_eq_rv_iff_valuation O h0).mpr ((hb i).trans_le (h i))
      change rv O ∘ a ∈ W at ha
      change rv O ∘ b ∈ W
      rwa [hrv]
  exact ⟨hInv.isClosed hO.out hc0 hc hδ, hInv.isOpen hO.out hc0 hc hδ⟩

/-- Applying a continuous definable field map with open images of the fibers preserves proper
invariance when the whole field projection is closed. -/
private theorem diamond_properInvariant_field_image {S : SortedSubstructure M₀} {k r : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    {A : Set (Point[k, r])} {p : (Fin k → K) → Fin k → K}
    (hA : IsProperInvariant O A) (hClosed : IsClosed (Prod.fst '' A))
    (hADef : MixedOver(S) (fun v t => (v, t) ∈ A))
    (hGraph : MixedOver(S) (GraphOn A (fun x => (p x.1, x.2))))
    (hTotal : FieldGraph(S, p))
    (hCont : ContinuousOn p (Prod.fst '' A))
    (hOpen : ∀ t, IsOpen (p '' vfFiber A t)) :
    IsProperInvariant O ((fun x => (p x.1, x.2)) '' A) := by
  let B := (fun x => (p x.1, x.2)) '' A
  let : OrderTopology K := ⟨rfl⟩
  let := convexStructure O L
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hrad⟩ := hA.radius
  have hD : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inl ∈ Prod.fst '' A) := by
    refine ((hADef.comap (Sum.inl ∘ Sum.inl : Fin k → (Fin k ⊕ Fin k) ⊕ Empty)
      (Sum.inr : Fin r → Empty ⊕ Fin r)).exists_mixed (Y := Empty) (Z := Fin r)).congr ?_
    intro v t
    exact ⟨fun ⟨_, w, hw⟩ => ⟨(v ∘ Sum.inl, w), hw, rfl⟩,
      fun ⟨⟨a, w⟩, hw, he⟩ => ⟨Empty.elim, w, he ▸ hw⟩⟩
  have hImage {D : Set (Fin k → K)} (hsub : D ⊆ Prod.fst '' A) (hcl : IsClosed D)
      (hdef : Def (convexLanguage L) (graphOn D p)) :
      IsClosed (p '' D) ∧ IsBoundedVF O (p '' D) := by
    obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hA.bounded
    exact isClosed_and_isBoundedVF_image I.section2.curve hO.out
      (exists_not_mem_of_valuation_lt_one hc0 hc) hdef (hCont.mono hsub) hcl
      ((isBoundedVF_iff _).mpr ⟨β, hβ, fun a ha => hb a (hsub ha)⟩)
  refine (IntegrationTCVF.Section4.isProperInvariant_iff_isClopen I
    (MixedPred.toTop (mixedPred_image hGraph)) ?_ ?_).mpr fun t => ?_
  · have hGraphField : Def (convexLanguage L) (graphOn (Prod.fst '' A) p) := by
      let q : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
      have hd := mixedPred_fix_rv ((MixedPred.toTop (hD.and hTotal)).comap q id) Empty.elim
      have h := Def.preimage (I.toConvex {v : Fin (k + k) → K |
        (v ∘ q) ∘ Sum.inl ∈ Prod.fst '' A ∧ (v ∘ q) ∘ Sum.inr = p ((v ∘ q) ∘ Sum.inl)} hd) q.symm
      convert h using 1
      ext v
      change _ ∧ _ ↔ _ ∧ _
      simp [Function.comp_def, eq_comm]
    simpa only [image_image] using (hImage Subset.rfl hClosed hGraphField).2
  · simpa only [image_image] using hA.doublyBounded
  have hBfib : vfFiber B t = p '' vfFiber A t := by
    ext b
    simp [B, vfFiber, Prod.mk.injEq]
  rw [hBfib]
  refine ⟨(hImage (fun a ha => ⟨(a, t), ha, rfl⟩) ((hrad t).isClosed hO.out hc0 hc hγ) ?_).1,
    hOpen t⟩
  have he : fiberDom A (fun x => (p x.1, x.2)) t t = vfFiber A t := by
    ext x
    simp [fiberDom, vfFiber]
  have hg := def_graphOn_fiberMap_of_graphOn I (MixedPred.toTop hGraph) t t
  rw [he] at hg
  exact hg

/-- A proper invariant object's volume form is locally constant on each field fiber. -/
private theorem diamond_form_eventually_eq {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F) {𝒜 : MuVFObject M₀ S k}
    (hA : MuVFObject.IsProperInvariantObject 𝒜)
    {x : Point[k, 𝒜.rvArity]} (hx : x ∈ fromSorted 𝒜.carrier) :
    ∀ᶠ b in 𝓝 x.1, (b, x.2) ∈ fromSorted 𝒜.carrier ∧
      MuVFObject.formExt 𝒜 (b, x.2) = MuVFObject.formExt 𝒜 x := by
  let : OrderTopology K := ⟨rfl⟩
  let f := formValue (MuVFObject.formExt 𝒜)
  have hx' : x.1 ∈ fiberDom (fromSorted 𝒜.carrier) f x.2 (f x).2 := ⟨hx, rfl⟩
  filter_upwards [(diamond_fibers_clopen I hA.2 x.2 (f x).2).1.isOpen.mem_nhds hx'] with b hb
  exact ⟨hb.1, congrFun hb.2 0⟩

/-- The extension of an object's form is nonzero at its carrier points. -/
private theorem diamond_formExt_ne_zero {S : SortedSubstructure M₀} {k : ℕ}
    (A : MuVFObject M₀ S k) {x : Point[k, A.rvArity]} (hx : x ∈ fromSorted A.carrier) :
    MuVFObject.formExt A x ≠ 0 := by
  rcases x with ⟨a, t⟩
  rw [MuVFObject.formExt_of_mem A hx]
  exact A.form_ne_zero _

/-- The graph of a definable field map with its input labels retained is definable. -/
private theorem diamond_field_graph {S : SortedSubstructure M₀} {k r : ℕ}
    {A : Set (Point[k, r])} {p : (Fin k → K) → Fin k → K}
    (hA : MixedOver(S) (fun v t => (v, t) ∈ A))
    (hp : FieldGraph(S, p)) :
    MixedOver(S) (GraphOn A (fun x => (p x.1, x.2))) :=
  ((hA.comap Sum.inl Sum.inl).and
    ((hp.comap (id : Fin k ⊕ Fin k → Fin k ⊕ Fin k) Empty.elim).and
      (MixedPred.iInter fun j : Fin r => MixedPred.eq_rv (Sum.inl j) (Sum.inr j)))).congr
    fun v t => by simp [GraphOn, Prod.mk.injEq, funext_iff, eq_comm]

local notation "FieldImage(" A ", " p ")" =>
  (fun x => (p (Prod.fst x), Prod.snd x)) '' fromSorted (MuVFObject.carrier A)

/-- A field transport of the original formed object, with its labels unchanged and its form
divided by the Jacobian of the field map. -/
private structure DiamondFieldTransport {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k) (p : (Fin k → K) → Fin k → K) where
  form : Point[k, 𝒜.rvArity] → RV0 O
  definable : MixedOver(S) (fun v t => (v, t) ∈ FieldImage(𝒜, p))
  finite : ∀ b, {t | (b, t) ∈ FieldImage(𝒜, p)}.Finite
  nonzero : ∀ x ∈ FieldImage(𝒜, p), form x ≠ 0
  form_def : MixedOver(S) (fun v (t : Fin 𝒜.rvArity ⊕ Fin 1 → RV0 O) =>
    (v, t ∘ Sum.inl) ∈ FieldImage(𝒜, p) ∧ t (.inr 0) = form (v, t ∘ Sum.inl))
  proper : IsProperInvariant O (FieldImage(𝒜, p))
  locallyConstant : ∀ x ∈ FieldImage(𝒜, p), ∀ᶠ b in 𝓝 x.1,
    (b, x.2) ∈ FieldImage(𝒜, p) ∧ form (b, x.2) = form x
  transport : ∀ x ∈ fromSorted 𝒜.carrier, ∀ J, HasVFJacobianAt p x.1 J →
    form (p x.1, x.2) = MuVFObject.formExt 𝒜 x / rv O J

/-- Realize a field transport as a formed object. -/
private abbrev DiamondFieldTransport.object {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 : MuVFObject M₀ S k} {p : (Fin k → K) → Fin k → K} (T : DiamondFieldTransport 𝒜 p) :
    MuVFObject M₀ S k :=
  let B : Set Point[k, 𝒜.rvArity] := FieldImage(𝒜, p)
  { rvArity := 𝒜.rvArity
    carrier := toSorted B
    definable := T.definable.to_set
    dimension := vfDimension_le_arity _
    finiteFibers := fun a => (T.finite a).subset fun t ht => by
      change mixedPoint a t ∈ toSorted B
      exact (mem_mixedTuple_image_iff a t).mp ht
    form := fun x => T.form (x.val .vf, x.val .rv)
    form_ne_zero := fun x => T.nonzero _ (show (x.val .vf, x.val .rv) ∈ B from x.property)
    form_graph := (definableRelation_of_mixedPred_rv
      (Q := fun v t w => (v, t) ∈ B ∧ w = T.form (v, t)) T.form_def).congr fun _ _ =>
          ⟨fun ⟨hx, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨hx, he⟩⟩ }

/-- The points of the transported object are the images under the field map with labels retained. -/
private theorem DiamondFieldTransport.carrier {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 : MuVFObject M₀ S k} {p : (Fin k → K) → Fin k → K} (T : DiamondFieldTransport 𝒜 p) :
    fromSorted T.object.carrier = FieldImage(𝒜, p) :=
  rfl

/-- The transported volume form has the specified value at each point of the object. -/
private theorem DiamondFieldTransport.formExt {S : SortedSubstructure M₀} {k : ℕ}
    {𝒜 : MuVFObject M₀ S k} {p : (Fin k → K) → Fin k → K} (T : DiamondFieldTransport 𝒜 p)
    {x} (hx : x ∈ FieldImage(𝒜, p)) :
    MuVFObject.formExt T.object x = T.form x :=
  by
    rcases x with ⟨a, t⟩
    exact MuVFObject.formExt_of_mem T.object (show mixedPoint a t ∈ T.object.carrier from hx)

/-- The object of a field transport is proper invariant. -/
private theorem DiamondFieldTransport.isProper {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    {𝒜 : MuVFObject M₀ S k} {p : (Fin k → K) → Fin k → K} (T : DiamondFieldTransport 𝒜 p) :
    MuVFObject.IsProperInvariantObject T.object := by
  refine diamond_proper_of_locallyConstant I T.object (T.carrier.symm ▸ T.proper) fun x hx => ?_
  rw [T.carrier] at hx
  filter_upwards [T.locallyConstant x hx] with b hb
  refine ⟨?_, ?_⟩
  · change (b, x.2) ∈ fromSorted T.object.carrier
    rw [T.carrier]
    exact hb.1
  · exact (T.formExt (x := (b, x.2)) hb.1).trans (hb.2.trans (T.formExt hx).symm)

set_option maxHeartbeats 1500000 in
/-- A definable field bijection regular in both directions transports a proper invariant object
with closed field projection to a proper invariant object. -/
private def diamond_fieldTransport {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    (𝒜 : MuVFObject M₀ S k) (hA : MuVFObject.IsProperInvariantObject 𝒜)
    {D : Set (Fin k → K)} (hD : IsClopen D) (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {p q : (Fin k → K) → Fin k → K}
    (hp : FieldGraph(S, p))
    (hleft : LeftInvOn q p D) (hOpen : IsOpen (p '' D))
    (hregs : ∀ a ∈ D, ∃ M : Matrix (Fin k) (Fin k) K, HasStrictPartialsAt p a M)
    (hregq : ∀ a ∈ D, ∃ M : Matrix (Fin k) (Fin k) K, HasStrictPartialsAt q (p a) M) :
    DiamondFieldTransport 𝒜 p := by
  have hF := I.section2.terms
  classical
  let : OrderTopology K := ⟨rfl⟩
  let A := fromSorted 𝒜.carrier
  let B := (fun x => (p x.1, x.2)) '' A
  let ω := MuVFObject.formExt 𝒜
  let M (a : Fin k → K) : Matrix (Fin k) (Fin k) K :=
    if ha : a ∈ D then (hregs a ha).choose else 0
  let J (a : Fin k → K) := (M a).det
  let σ (x : Point[k, 𝒜.rvArity]) := ω (q x.1, x.2) / rv O (J (q x.1))
  have hM a (ha : a ∈ D) : HasStrictPartialsAt p a (M a) := by
    simpa only [M, dite_eq_left ha] using (hregs a ha).choose_spec
  have hJ a (ha : a ∈ D) : HasVFJacobianAt p a (J a) :=
    ⟨M a, fun i j => (hM a ha).hasOrderDerivativeAt_partial j i, rfl⟩
  have hP a t (ha : (a, t) ∈ A) : a ∈ D := hproj ▸ mem_image_of_mem Prod.fst ha
  have hJ0 a (ha : a ∈ D) : J a ≠ 0 :=
    hasStrictPartialsAt_det_ne_zero_of_eventually_leftInverse (hM a ha) (hregq a ha).choose_spec
      (Filter.mem_of_superset (hD.isOpen.mem_nhds ha) fun _ hb => hleft hb)
  have hCont : ContinuousOn p D := fun a ha => (hM a ha).continuousAt.continuousWithinAt
  have hContq : ContinuousOn q (p '' D) := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hregq a ha).choose_spec.continuousAt.continuousWithinAt
  have hAdef : MixedOver(S) (fun v t => (v, t) ∈ A) := MixedPred.of_set 𝒜.definable
  have hGraph := diamond_field_graph hAdef hp
  have hB : IsProperInvariant O B := by
    refine diamond_properInvariant_field_image I hA.1 (hproj.symm ▸ hD.isClosed)
      hAdef hGraph hp (hproj.symm ▸ hCont) fun t => ?_
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    obtain ⟨γ, hγ, hAi⟩ := hA.1.radius
    exact IntegrationTCVF.Section4.isOpen_image_of_continuousAt_leftInverse
      (hleft.injOn.bijOn_image) hleft ((hAi t).isOpen hO.out hc0 hc hγ)
      (fun a ha => hP a t ha)
      (fun a ha => by rw [hOpen.interior_eq]; exact mem_image_of_mem p (hP a t ha))
      (fun a ha => (hregq a (hP a t ha)).choose_spec.continuousAt)
  have hFinite (b : Fin k → K) : {t | (b, t) ∈ B}.Finite := by
    refine (𝒜.finiteFibers (q b)).subset ?_
    rintro t ⟨⟨a, s⟩, ha, hab⟩
    apply (IntegrationTCVF.Section4.mem_mixedTuple_image_iff (q b) t).mpr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    change (q (p a), s) ∈ A
    rwa [hleft (hP a s ha)]
  have hσEq a t (ha : (a, t) ∈ A) : σ (p a, t) = ω (a, t) / rv O (J a) := by
    change ω (q (p a), t) / rv O (J (q (p a))) = _
    rw [hleft (hP a t ha)]
  have hFormNZ : ∀ x ∈ B, σ x ≠ 0 := by
    rintro _ ⟨⟨a, t⟩, ha, rfl⟩
    rw [hσEq a t ha]
    exact rv_div_ne_zero (diamond_formExt_ne_zero 𝒜 ha)
      ((map_ne_zero (rv O)).mpr (hJ0 a (hP a t ha)))
  have hFormDef : MixedPred (O := O) (J := L) (P := P) S (I := Fin k)
      (R := Fin 𝒜.rvArity ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ B ∧ t (.inr 0) = σ (v, t ∘ Sum.inl)) := by
    let R := (Fin 𝒜.rvArity ⊕ Fin 1) ⊕ Fin 2
    have hωdef := (MuVFObject.mixedPred_formExt 𝒜).comap (Sum.inr : Fin k → Fin k ⊕ Fin k)
      (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr (0 : Fin 2)) : Fin 𝒜.rvArity ⊕ Fin 1 → R)
    have hjdef := (mixedPred_hasVFJacobian_rv hF p
      (hp.comap id (Empty.elim : Empty → Unit))).comap
      (Sum.inr : Fin k → Fin k ⊕ Fin k) (fun _ => (Sum.inr (1 : Fin 2) : R))
    have hpdef := hp.comap Sum.swap (Empty.elim : Empty → R)
    have hdiv := mixedPred_of_isRVSet (I := Fin k ⊕ Fin k)
      (isRVSet_div (S := S) (Sum.inr (0 : Fin 2) : R) (Sum.inr (1 : Fin 2))
        (Sum.inl (Sum.inr 0))) id
    refine ((hωdef.and (hpdef.and (hjdef.and hdiv))).exists_mixed
      (Y := Fin k) (Z := Fin 2)).congr fun b t => ?_
    change (∃ (a : Fin k → K) (w : Fin 2 → RV0 O), ((a, t ∘ Sum.inl) ∈ A ∧
      w 0 = ω (a, t ∘ Sum.inl)) ∧ b = p a ∧
      (∃ J', HasVFJacobianAt p a J' ∧ rv O J' = w 1) ∧ t (.inr 0) = w 0 / w 1) ↔ _
    constructor
    · rintro ⟨a, w, ⟨ha, hw⟩, rfl, ⟨J', hj', hrv'⟩, he⟩
      refine ⟨⟨(a, t ∘ Sum.inl), ha, rfl⟩, ?_⟩
      rw [hσEq a _ ha, ← hasVFJacobianAt_unique hj' (hJ a (hP a _ ha)), hrv', ← hw]
      exact he
    · rintro ⟨⟨⟨a, t'⟩, ha, he⟩, hw⟩
      obtain ⟨rfl, ht⟩ := Prod.mk.inj he
      change t' = t ∘ Sum.inl at ht
      subst t'
      rw [hσEq a _ ha] at hw
      exact ⟨a, ![ω (a, t ∘ Sum.inl), rv O (J a)], ⟨ha, rfl⟩, rfl,
        ⟨J a, hJ a (hP a _ ha), rfl⟩, hw⟩
  have hLoc : ∀ x ∈ B, ∀ᶠ b in 𝓝 x.1, (b, x.2) ∈ B ∧ σ (b, x.2) = σ x := by
    rintro _ ⟨⟨a, t⟩, ha, rfl⟩
    have haD := hP a t ha
    have hqAt := hContq.continuousAt (hOpen.mem_nhds (mem_image_of_mem p haD))
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    have hRv := eventuallyEq_rv_det_strictPartials (hM a haD) hM (hJ0 a haD) hc0 hc
    rw [hD.isOpen.nhdsWithin_eq haD] at hRv
    have hPre : ∀ᶠ z in 𝓝 (q (p a)), ((z, t) ∈ A ∧ ω (z, t) = ω (a, t)) ∧
        rv O (J z) = rv O (J a) := by
      rw [hleft haD]
      exact (diamond_form_eventually_eq I hA (x := (a, t)) ha).and hRv
    filter_upwards [hOpen.mem_nhds (mem_image_of_mem p haD), hqAt.tendsto.eventually hPre]
      with b hb he
    obtain ⟨a', ha', rfl⟩ := hb
    refine ⟨⟨(q (p a'), t), he.1.1, Prod.ext (congrArg p (hleft ha')) rfl⟩, ?_⟩
    rw [hσEq a t ha]
    change ω (q (p a'), t) / rv O (J (q (p a'))) = ω (a, t) / rv O (J a)
    rw [he.1.2, he.2]
  refine ⟨σ, mixedPred_image hGraph, hFinite, hFormNZ, hFormDef, hB, hLoc, fun x hx J' hJ' => ?_⟩
  rw [hσEq x.1 x.2 hx, hasVFJacobianAt_unique hJ' (hJ x.1 (hP x.1 x.2 hx))]

/-- Acting by a definable field map and retaining the labels has a definable total graph. -/
private theorem diamond_field_map_definable {S : SortedSubstructure M₀} {k r : ℕ}
    {p : (Fin k → K) → Fin k → K}
    (hp : FieldGraph(S, p)) :
    MapDefinable (L := L) (P := P) (fun x : Point[k, r] => (p x.1, x.2)) :=
  MixedPred.toTop (((hp.comap (id : Fin k ⊕ Fin k → Fin k ⊕ Fin k) Empty.elim).and
    (MixedPred.iInter fun j : Fin r => MixedPred.eq_rv (Sum.inl j) (Sum.inr j))).congr
      fun v t => by simp [Prod.mk.injEq, funext_iff, eq_comm])

/-- A pure graph regular on the field projection gives a weighted field transport. -/
private def diamond_transport_of_pureGraph {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    (𝒜 : MuVFObject M₀ S k) (hA : MuVFObject.IsProperInvariantObject 𝒜)
    {D : Set (Fin k → K)} (hD : IsClopen D) (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {R : VF[k] → VF[k] → Prop}
    (hR : PureFieldGraph S R) (hreg : ∀ a ∈ D, PureFieldGraph.RegularAt R a) :
    DiamondFieldTransport 𝒜 (PureFieldGraph.toFun R) := by
  let : OrderTopology K := ⟨rfl⟩
  have hDom a (ha : a ∈ D) := interior_subset (hreg a ha).1
  have hInv a (ha : a ∈ D) := (hreg a ha).2.2.choose_spec.choose_spec.2.1
  exact diamond_fieldTransport I 𝒜 hA hD hproj (hR.toFun_definable I.section2.terms)
    (fun a ha => hR.leftInvOn_toFun (hDom a ha))
    (isOpen_image_of_continuousAt_leftInverse hR.bijOn_toFun hR.leftInvOn_toFun hD.isOpen
      hDom (fun a ha => (hreg a ha).2.1) (fun a ha => (hInv a ha).continuousAt))
    (fun a ha => ⟨_, (hreg a ha).2.2.choose_spec.choose_spec.1⟩)
    (fun a ha => ⟨_, hInv a ha⟩)

/-- The identity on the carrier is a regular diamond path to the base transport. -/
private theorem diamond_transport_base {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    (𝒜 : MuVFObject M₀ S k) (hA : MuVFObject.IsProperInvariantObject 𝒜)
    {D : Set (Fin k → K)} (hD : IsOpen D) (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {p : (Fin k → K) → Fin k → K} (hfix : EqOn p id D) (T : DiamondFieldTransport 𝒜 p) :
    ∃ g, RegularDiamondPath 𝒜 T.object g ∧
      EqOn g (fun x => (p x.1, x.2)) (fromSorted 𝒜.carrier) := by
  have hP x (hx : x ∈ fromSorted 𝒜.carrier) : x.1 ∈ D := hproj ▸ mem_image_of_mem _ hx
  have he : EqOn (fun x => (p x.1, x.2)) id (fromSorted 𝒜.carrier) :=
    fun x hx => Prod.ext (hfix (hP x hx)) rfl
  have hcar : fromSorted T.object.carrier = fromSorted 𝒜.carrier :=
    T.carrier.trans (he.image_eq.trans (image_id _))
  have hg := diamond_field_graph (p := id) (A := fromSorted 𝒜.carrier)
    (MixedPred.of_set 𝒜.definable) ((MixedPred.iInter fun i : Fin k =>
      MixedPred.eq_vf (S := S) (R := Empty) (Sum.inr i) (Sum.inl i)).congr
        fun _ _ => funext_iff.symm)
  suffices hform : ∀ x ∈ fromSorted 𝒜.carrier,
      MuVFObject.formExt 𝒜 x = MuVFObject.formExt T.object x by
    obtain ⟨g, hg', he'⟩ := diamondRecodingPath hA (T.isProper I) id hg
      Function.injective_id.injOn ((image_id _).trans hcar.symm) hform
    exact ⟨g, hg', he'.trans he.symm⟩
  intro x hx
  have hJ : HasVFJacobianAt p x.1 1 := diamond_hasVFJacobian_congr hD (hP x hx) hfix.symm
    ⟨1, fun i j => by simpa only [Matrix.one_apply, id_eq] using
      hasOrderDerivativeAt_update_coord x.1 i j, Matrix.det_one⟩
  have ht := (T.formExt (mem_image_of_mem _ hx)).trans (T.transport x hx 1 hJ)
  change MuVFObject.formExt T.object (p x.1, x.2) = _ at ht
  rw [show (p x.1, x.2) = x from he hx] at ht
  change MuVFObject.formExt 𝒜 x = MuVFObject.formExt T.object x
  rw [ht, map_one]
  have h := rv_div_mul_aux (diamond_formExt_ne_zero 𝒜 hx)
    ((map_ne_zero (rv O)).mpr (one_ne_zero (α := K)))
  rw [map_one, mul_one (M := RV0 O)] at h
  exact h.symm

/-- The unary factor defines a regular diamond step between consecutive field transports. -/
private theorem diamond_transport_snoc {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    (𝒜 : MuVFObject M₀ S k) {D : Set (Fin k → K)}
    (hD : IsOpen D) (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {Q R : VF[k] → VF[k] → Prop}
    (hQ : PureFieldGraph S Q) (hR : PureFieldGraph S R) (i : Option (Fin k))
    (hfix : ∀ a b, R a b → ∀ j, some j ≠ i → b .vf j = a .vf j)
    (hQreg : ∀ a ∈ D, PureFieldGraph.RegularAt Q a)
    (hStep : ∀ a ∈ D, PureFieldGraph.RegularAt R (PureFieldGraph.toFun Q a))
    (hComp : ∀ a ∈ D, PureFieldGraph.RegularAt (fun a c => ∃ b, Q a b ∧ R b c) a)
    (TQ : DiamondFieldTransport 𝒜 (PureFieldGraph.toFun Q))
    (TC : DiamondFieldTransport 𝒜 (PureFieldGraph.toFun (fun a c => ∃ b, Q a b ∧ R b c))) :
    ∃ f, RegularDiamondPath TQ.object TC.object f ∧
      EqOn f (fun x => (PureFieldGraph.toFun R x.1, x.2)) (fromSorted TQ.object.carrier) := by
  have hF := I.section2.terms
  let : OrderTopology K := ⟨rfl⟩
  let p := PureFieldGraph.toFun Q
  let g := PureFieldGraph.toFun R
  let h := PureFieldGraph.toFun (fun a c => ∃ b, Q a b ∧ R b c)
  let A := fromSorted 𝒜.carrier
  have hP x (hx : x ∈ A) : x.1 ∈ D := hproj ▸ mem_image_of_mem Prod.fst hx
  have hEq : EqOn (g ∘ p) h D := fun a ha =>
    (hQ.toFun_comp hR (interior_subset (hComp a ha).1)).symm
  have hDom x (hx : x ∈ fromSorted TQ.object.carrier) : x.1 ∈ PureFieldGraph.domain R := by
    rw [TQ.carrier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact interior_subset (hStep y.1 (hP y hy)).1
  have hImage : (fun x : Point[k, 𝒜.rvArity] => (g x.1, x.2)) ''
      fromSorted TQ.object.carrier = fromSorted TC.object.carrier := by
    rw [TQ.carrier, TC.carrier, image_image]
    exact EqOn.image_eq (fun x hx => Prod.ext (hEq (hP x hx)) rfl)
  have hInj : InjOn (fun x : Point[k, 𝒜.rvArity] => (g x.1, x.2))
      (fromSorted TQ.object.carrier) := fun x hx y hy he => by
    have h2 := congrArg Prod.snd he
    exact Prod.ext (hR.bijOn_toFun.injOn (hDom x hx) (hDom y hy) (congrArg Prod.fst he)) h2
  have hUnary : IsUnaryStepOn (O := O) (fromSorted TQ.object.carrier)
      (fun x : Point[k, 𝒜.rvArity] => (g x.1, x.2)) := by
    cases i with
    | none =>
      exact Or.inr (fun x hx => funext fun j =>
        hfix _ _ (PureFieldGraph.mem_toFun (hDom x hx)) j (by simp))
    | some i =>
      exact Or.inl ⟨i, fun x hx j hj =>
        hfix _ _ (PureFieldGraph.mem_toFun (hDom x hx)) j (by simpa using hj)⟩
  have hGraph := diamond_field_graph (A := fromSorted TQ.object.carrier)
    (MixedPred.of_set TQ.object.definable) (hR.toFun_definable hF)
  have hMap := diamond_field_map_definable (r := 𝒜.rvArity) (hR.toFun_definable hF)
  have hDiff : ∀ x ∈ fromSorted TQ.object.carrier, ∃ M, HasStrictPartialsAt g x.1 M := by
    intro x hx
    rw [TQ.carrier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨_, _, M, _, hM, _, _⟩ := hStep y.1 (hP y hy)
    exact ⟨M, hM⟩
  have hCont : ContinuousOn g (Prod.fst '' fromSorted TQ.object.carrier) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, hM⟩ := hDiff x hx
    exact hM.continuousAt.continuousWithinAt
  suffices hJ : ∀ x ∈ fromSorted TQ.object.carrier, ∀ JG, HasVFJacobianAt g x.1 JG →
      MuVFObject.formExt TQ.object x =
        MuVFObject.formExt TC.object (g x.1, x.2) * rv O JG by
    let s := diamondStep_of_fiberwise_regular I (TQ.isProper I) (TC.isProper I) g id
      Function.injective_id hGraph hMap hInj hImage hUnary hCont hJ
    exact ⟨s.map, .cons (TQ.isProper I) s hDiff (.refl _ (TC.isProper I)), fun _ _ => rfl⟩
  intro x hx JG hJG
  rw [TQ.carrier] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyD := hP y hy
  obtain ⟨_, _, MP, _, hMP, _, hMP0⟩ := hQreg y.1 hyD
  obtain ⟨_, _, MG, _, hMG, _, hMG0⟩ := hStep y.1 hyD
  have hJP : HasVFJacobianAt p y.1 MP.det :=
    ⟨MP, fun i j => hMP.hasOrderDerivativeAt_partial j i, rfl⟩
  have hJGe := hasVFJacobianAt_unique hJG
    ⟨MG, fun i j => hMG.hasOrderDerivativeAt_partial j i, rfl⟩
  have hJC := diamond_hasVFJacobian_congr hD hyD hEq
    (J := MG.det * MP.det) ⟨MG * MP, fun i j => by
      rw [Matrix.mul_apply]
      exact hMG.hasOrderDerivativeAt_curve (γ := fun r => p (Function.update y.1 j r))
        (by rw [Function.update_eq_self]) (fun l => hMP.hasOrderDerivativeAt_partial j l) i,
      Matrix.det_mul _ _⟩
  change MuVFObject.formExt TQ.object (p y.1, y.2) =
    MuVFObject.formExt TC.object (g (p y.1), y.2) * rv O JG
  rw [show g (p y.1) = h y.1 from hEq hyD, hJGe,
    TQ.formExt (mem_image_of_mem _ hy), TC.formExt (mem_image_of_mem _ hy),
    TQ.transport y hy _ hJP, TC.transport y hy _ hJC, map_mul,
    mul_comm (rv O MG.det) (rv O MP.det)]
  let w := MuVFObject.formExt 𝒜 y
  let rp := rv O MP.det
  let rg := rv O MG.det
  change w / rp = w / (rp * rg) * rg
  have hdiv : w / (rp * rg) = (w / rp) / rg := by
    rw [div_eq_mul_inv w (rp * rg), mul_inv_rev rp rg, mul_comm rg⁻¹ rp⁻¹, ← mul_assoc,
      ← div_eq_mul_inv w rp, ← div_eq_mul_inv (w / rp) rg]
  rw [hdiv]
  exact (rv_div_mul_aux
    (rv_div_ne_zero (diamond_formExt_ne_zero 𝒜 hy) ((map_ne_zero (rv O)).mpr hMP0))
    ((map_ne_zero (rv O)).mpr hMG0)).symm

/-- A regular unary path of pure field bijections gives a chain of diamond steps from a proper
invariant object to its transport along the final field map. -/
private theorem diamond_path_of_regular_path {S : SortedSubstructure M₀} {k : ℕ}
    (I : CovarianceInputs (L := L) O P F)
    (𝒜 : MuVFObject M₀ S k) (hA : MuVFObject.IsProperInvariantObject 𝒜)
    {D : Set (Fin k → K)} (hD : IsClopen D) (hproj : Prod.fst '' fromSorted 𝒜.carrier = D)
    {Q : VF[k] → VF[k] → Prop}
    (path : RegularPureUnaryPath S D Q) :
    ∃ (T : DiamondFieldTransport 𝒜 (PureFieldGraph.toFun Q))
      (g : Point[k, 𝒜.rvArity] → Point[k, 𝒜.rvArity]),
      RegularDiamondPath 𝒜 T.object g ∧
      EqOn g (fun x => (PureFieldGraph.toFun Q x.1, x.2)) (fromSorted 𝒜.carrier) := by
  induction path with
  | base hQ hfix hreg =>
    let T := diamond_transport_of_pureGraph I 𝒜 hA hD hproj hQ hreg
    obtain ⟨g, hg, he⟩ := diamond_transport_base I 𝒜 hA hD.isOpen hproj hfix T
    exact ⟨T, g, hg, he⟩
  | snoc path hR i hfix hStep hComp ih =>
    obtain ⟨TQ, f, hf, he⟩ := ih
    let TC := diamond_transport_of_pureGraph I 𝒜 hA hD hproj (path.graph.comp hR) hComp
    obtain ⟨g, hg, he'⟩ := diamond_transport_snoc I 𝒜 hD.isOpen hproj path.graph
      hR i hfix path.regular hStep hComp TQ TC
    refine ⟨TC, g ∘ f, hf.comp hg, fun x hx => ?_⟩
    have hxD : x.1 ∈ D := hproj ▸ mem_image_of_mem Prod.fst hx
    rw [Function.comp_apply, he' (hf.bijOn.mapsTo hx), he hx]
    exact Prod.ext (path.graph.toFun_comp hR (interior_subset (hComp x.1 hxD).1)).symm rfl

/-- A regular unary field path with the required Jacobian transports a proper lift. -/
private theorem diamondLift_regularPiece (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUdb : IsDoublyBoundedRV O U) (hVdb : IsDoublyBoundedRV O V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ u ∈ U, ω u ≠ 0) (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S VolGraph(U, ω)) (hσ : isRVSet M₀ S VolGraph(V, σ))
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S TupleGraph(U, Φ))
    {g : (Fin k → K) → Fin k → K}
    (hgb : BijOn g {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hgΦ : ∀ a, rv O ∘ a ∈ U → rv O ∘ g a = Φ (rv O ∘ a))
    (hJ : ∀ a, rv O ∘ a ∈ U → ∀ J, HasVFJacobianAt g a J →
      ω (rv O ∘ a) = σ (Φ (rv O ∘ a)) * rv O J)
    {R : VF[k] → VF[k] → Prop}
    (hpath : RegularPureUnaryPath S {a | rv O ∘ a ∈ U} R)
    (he : EqOn (PureFieldGraph.toFun R) g {a | rv O ∘ a ∈ U}) :
    RegularDiamondLiftPartition (MuRVObject.ofSet U hU hUnz ω hωnz hω)
      (MuRVObject.ofSet V hV hVnz σ hσnz hσ) Φ := by
  let A := diamondLiftOfSet I hU hUdb hUnz ω hωnz hω
  let D : Set (Fin k → K) := {a | rv O ∘ a ∈ U}
  have hA (a u) : (a, u) ∈ fromSorted A.1.carrier ↔ u ∈ U ∧ rv O ∘ a = u :=
    mem_idLift_iff hU hUnz (mixedPoint a u)
  have hp : Prod.fst '' fromSorted A.1.carrier = D := by
    ext a
    constructor
    · rintro ⟨⟨b, u⟩, hb, rfl⟩
      obtain ⟨hu, e⟩ := (hA b u).mp hb
      exact e.symm ▸ hu
    · intro ha
      exact ⟨(a, rv O ∘ a), (hA _ _).mpr ⟨ha, rfl⟩, rfl⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hD : IsClopen D := diamond_isClopen_lift hUdb hc0 hc
  obtain ⟨T, p, hpathT, heT⟩ := diamond_path_of_regular_path I A.1 A.2 hD hp hpath
  let B : (◇ S).Obj k := ⟨T.object, T.isProper I⟩
  have hB (a u) : (a, u) ∈ fromSorted B.1.carrier ↔ u ∈ U ∧ rv O ∘ a = Φ u := by
    change (a, u) ∈ fromSorted T.object.carrier ↔ _
    rw [T.carrier]
    constructor
    · rintro ⟨⟨b, t⟩, hb, hba⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hba
      obtain ⟨ht, ht'⟩ := (hA b t).mp hb
      have hbd : b ∈ D := show rv O ∘ b ∈ U from ht'.symm ▸ ht
      exact ⟨ht, (congrArg (rv O ∘ ·) (he hbd)).trans ((hgΦ b hbd).trans (congrArg Φ ht'))⟩
    · rintro ⟨hu, hra⟩
      obtain ⟨b, hb, hr⟩ := hgb.surjOn (show rv O ∘ a ∈ V from hra.symm ▸ hΦb.mapsTo hu)
      have hbu : rv O ∘ b = u := hΦb.injOn hb hu ((hgΦ b hb).symm.trans
        ((congrArg (rv O ∘ ·) hr).trans hra))
      exact ⟨(b, u), (hA _ _).mpr ⟨hu, hbu⟩, Prod.ext ((he hb).trans hr) rfl⟩
  suffices hform : ∀ x ∈ fromSorted B.1.carrier, MuVFObject.formExt B.1 x = σ (Φ x.2) by
    obtain ⟨q, hq, heq⟩ := diamondPath_recode_ofSet I B hV hVdb hVnz σ hσnz hσ hΦb hΦ hB hform
    refine RegularDiamondLiftPartition.single hΦb (hpathT.comp hq) fun x hx => ?_
    rw [Function.comp_apply, heq (hpathT.bijOn.mapsTo hx), heT hx]
  rintro ⟨a, u⟩ ha
  change (a, u) ∈ fromSorted T.object.carrier at ha
  rw [T.carrier] at ha
  obtain ⟨⟨b, t⟩, hb, hba⟩ := ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hba
  obtain ⟨ht, ht'⟩ := (hA b t).mp hb
  have hbd : b ∈ D := show rv O ∘ b ∈ U from ht'.symm ▸ ht
  obtain ⟨_, _, J, _, hJb, _, hJ0⟩ := hpath.regular b hbd
  have hj : HasVFJacobianAt (PureFieldGraph.toFun R) b J.det :=
    ⟨J, fun i j => hJb.hasOrderDerivativeAt_partial j i, rfl⟩
  have heq := hJ b hbd J.det (diamond_hasVFJacobian_congr hD.isOpen hbd he hj)
  have hform := (T.formExt (mem_image_of_mem _ hb)).trans (T.transport (b, t) hb J.det hj)
  change MuVFObject.formExt T.object (PureFieldGraph.toFun R b, t) = σ (Φ t)
  rw [hform, formExt_liftOfSet hU hUnz ω hωnz hω hb, ← ht', heq,
    mul_comm (σ (Φ (rv O ∘ b))) (rv O J.det)]
  exact rv_mul_div_cancel_left O ((map_ne_zero (rv O)).mpr hJ0) _

/-- Factor the lift with identity labels by recursion on the exceptional tags. -/
private theorem diamond_lift_paths_ofSet (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀) (tsmooth : TorsorGenericSmoothness O M₀)
    (T : RVValueSection O)
    (separate : ∀ {J : Type} [Finite J] (D : Set (J → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (J → O.ValueGroupˣ) × (J → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {k : ℕ} (hpiece : DiamondProjectedPathProperty (S := S) (k := k))
    (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUdb : IsDoublyBoundedRV O U) (hVdb : IsDoublyBoundedRV O V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    (ω σ : (Fin k → RV0 O) → RV0 O) (hωnz : ∀ u ∈ U, ω u ≠ 0) (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S VolGraph(U, ω)) (hσ : isRVSet M₀ S VolGraph(V, σ))
    (Fm : (MuRVObject.ofSet U hU hUnz ω hωnz hω).Hom
      (MuRVObject.ofSet V hV hVnz σ hσnz hσ)) :
    RegularDiamondLiftPartition (MuRVObject.ofSet U hU hUnz ω hωnz hω)
      (MuRVObject.ofSet V hV hVnz σ hσnz hσ) (rvHomMap Fm) := by
  classical
  let Φ : (Fin k → RV0 O) → Fin k → RV0 O := rvHomMap Fm
  have hΦU (u : U) : Φ u.val = (Fm.toEquiv u).val := rvHomMap_of_mem Fm u.property
  have hΦ := rvHomMap_graph Fm
  have hΦb := rvHomMap_bijOn Fm
  have hΓ (u : Fin k → RV0 O) (hu : u ∈ U) : unsignedValue O (ω u) =
      unsignedValue O (σ (Φ u)) * absGammaJacobian O u (Φ u) := by
    rw [hΦU ⟨u, hu⟩]
    exact Fm.everywhere ⟨u, hu⟩
  obtain ⟨g, hg, hrv, hgb⟩ := exists_definable_lift Lin Pin.minusOne Pin.fieldTerms hU hV hUnz hVnz
    Fm.toEquiv Fm.definable
  have hgl (a : Fin k → K) (ha : rv O ∘ a ∈ U) := (hrv a ha).trans (hΦU ⟨_, ha⟩).symm
  obtain ⟨B, hB, hBk, hBJ⟩ :=
    MuRVObject.Hom.lift_jacobian laws tsmooth T separate rdi I.section2.terms Fm g hg hrv
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨X, hX, hXU, hXk, q, Q, hQ, _, hQdisj, hQcover, hpaths⟩ :=
    exists_regularPureUnary_lift_partition Idim Pin Lin laws hc0 hc hU hUnz hg hgb
  let D := X ∪ (U ∩ B)
  have hD : isRVSet M₀ S D := hX.union (isRVSet_inter hU hB)
  have hDU : D ⊆ U := union_subset hXU inter_subset_left
  have hDk := rvDimLT_union laws hX (isRVSet_inter hU hB) hXk
    (RVDimLT.mono O hBk (inter_subset_right : U ∩ B ⊆ B))
  let A := U \ D
  let C := Φ '' A
  let D' := Φ '' D
  have hA : isRVSet M₀ S A := isRVSet_inter hU (isRVSet_compl hD)
  have hAU : A ⊆ U := sdiff_subset
  have hCV : C ⊆ V := (hΦb.mapsTo.mono_left hAU).image_subset
  have hDV : D' ⊆ V := (hΦb.mapsTo.mono_left hDU).image_subset
  have hAΦ := restrict_tuple_graph hΦ hA hAU
  have hDΦ := restrict_tuple_graph hΦ hD hDU
  have hC : isRVSet M₀ S C := isRVSet_image_of_graph hAΦ
  have hD' : isRVSet M₀ S D' := isRVSet_image_of_graph hDΦ
  refine RegularDiamondLiftPartition.cut hA hD hAU hDU hC hD' hCV hDV
    disjoint_sdiff_left (sdiff_union_of_subset hDU) ?_ ?_
  swap
  · exact diamond_lift_paths_of_small Lin laws hpiece le_rfl hD hD'
      (isDoublyBoundedRV_mono hUdb hDU) (isDoublyBoundedRV_mono hVdb hDV)
      (fun u hu => hUnz u (hDU hu)) (fun v hv => hVnz v (hDV hv))
      (hΦb.injOn.mono hDU).bijOn_image hDΦ
      (fun u hu => hωnz u (hDU hu)) (fun v hv => hσnz v (hDV hv))
      (restrict_volume_graph hω hD hDU) (restrict_volume_graph hσ hD' hDV)
      (fun u hu => hΓ u (hDU hu)) hDk
  let R (i : Fin q) := Q i \ B
  have hR i : isRVSet M₀ S (R i) := isRVSet_inter (hQ i) (isRVSet_compl hB)
  have hRcover : ⋃ i, R i = A := by
    change (⋃ i, Q i \ B) = _
    rw [← iUnion_sdiff, hQcover]
    ext u
    simp [A, D]
    tauto
  have hRA (i) : R i ⊆ A := hRcover ▸ subset_iUnion R i
  have hRdisj : Pairwise fun i j => Disjoint (R i) (R j) :=
    fun _ _ hij => (hQdisj hij).mono sdiff_subset sdiff_subset
  have hRC (i) : Φ '' R i ⊆ C := image_mono (hRA i)
  refine RegularDiamondLiftPartition.glue R hR hRA
    (fun i => isRVSet_image_of_graph (restrict_tuple_graph hAΦ (hR i) (hRA i))) hRC
    hRdisj hRcover fun i => ?_
  have hRU := (hRA i).trans hAU
  have hRV := (hRC i).trans hCV
  have hRiΦ := restrict_tuple_graph hΦ (hR i) hRU
  have hRi' := isRVSet_image_of_graph hRiΦ
  obtain ⟨P, hpath, he⟩ := hpaths i
  refine diamondLift_regularPiece I (hR i) hRi'
    (isDoublyBoundedRV_mono hUdb hRU) (isDoublyBoundedRV_mono hVdb hRV)
    (fun u hu => hUnz u (hRU hu)) (fun v hv => hVnz v (hRV hv))
    (fun u hu => hωnz u (hRU hu)) (fun v hv => hσnz v (hRV hv))
    (restrict_volume_graph hω (hR i) hRU) (restrict_volume_graph hσ hRi' hRV)
    (hΦb.injOn.mono hRU).bijOn_image hRiΦ
    (bijOn_lift_image hΦb hgb hgl hRU) (fun a ha => hgl a (hRU ha))
    ?_ (hpath.mono fun _ ha => ha.1) (he.mono fun _ ha => ha.1)
  intro a ha J hJ
  obtain ⟨J₀, hJ₀, hJω⟩ := hBJ a (hRU ha) ha.2
  change ω (rv O ∘ a) = σ (Φ (rv O ∘ a)) * rv O J
  have hΦa : Φ (rv O ∘ a) = (Fm.toEquiv ⟨_, hRU ha⟩).val := hΦU ⟨_, hRU ha⟩
  rw [hasVFJacobianAt_unique hJ hJ₀, hΦa]
  exact hJω

/-- A one-coordinate affine update with nonzero slope is a definable bijection on its domain. -/
private theorem diamond_affine_update_graph (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {k : ℕ} (i : Fin k) {c b : (Fin k → K) → K}
    (hc : ScalarGraph(S, c))
    (hb : ScalarGraph(S, b))
    (hcfix : ∀ a s, c (Function.update a i s) = c a)
    (hbfix : ∀ a s, b (Function.update a i s) = b a) :
    PureFieldGraph S (fun (a y : VF[k]) =>
      c (a .vf) ≠ 0 ∧ y .vf = Function.update (a .vf) i (b (a .vf) + c (a .vf) * a .vf i)) := by
  classical
  let J := (Fin k ⊕ Fin k) ⊕ (Unit ⊕ Unit)
  let x (j : Fin k) : J := .inl (.inl j)
  let y (j : Fin k) : J := .inl (.inr j)
  let u : J := .inr (.inl ())
  let w : J := .inr (.inr ())
  have hc' := hc.comap (Sum.elim x fun _ => u) id
  have hb' := hb.comap (Sum.elim x fun _ => w) id
  have hu := (MixedPred.eq_zero (S := S) (R := Empty) hF u).not
  have ha := mixedPred_affine_eq (S := S) (R := Empty) hF (y i) w u (x i)
  have hy := MixedPred.iInter fun j : {j : Fin k // j ≠ i} =>
    MixedPred.eq_vf (S := S) (R := Empty) (y j.val) (x j.val)
  have hdef : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => c (v ∘ Sum.inl) ≠ 0 ∧ v ∘ Sum.inr =
        Function.update (v ∘ Sum.inl) i (b (v ∘ Sum.inl) + c (v ∘ Sum.inl) * v (.inl i))) := by
    refine ((hc'.and (hb'.and (hu.and (ha.and hy)))).exists_vf).congr fun v t => ?_
    change (∃ z : Unit ⊕ Unit → K, z (.inl ()) = c (v ∘ Sum.inl) ∧
      z (.inr ()) = b (v ∘ Sum.inl) ∧ z (.inl ()) ≠ 0 ∧
      v (.inr i) = z (.inr ()) + z (.inl ()) * v (.inl i) ∧
      (∀ j : {j : Fin k // j ≠ i}, v (.inr j.val) = v (.inl j.val))) ↔ _
    rw [Function.eq_update_iff]
    constructor
    · rintro ⟨z, hz, hz', h0, h, hf⟩
      exact ⟨hz ▸ h0, by simpa only [Function.comp_apply, hz, hz'] using h, fun j hj => hf ⟨j, hj⟩⟩
    · rintro ⟨hc0, hi, hj⟩
      exact ⟨Sum.elim (fun _ => c (v ∘ Sum.inl)) (fun _ => b (v ∘ Sum.inl)), rfl, rfl,
        hc0, hi, fun j => hj j j.property⟩
  refine ⟨PureFieldGraph.of_mixedPred
    (R := fun a y => c a ≠ 0 ∧ y = Function.update a i (b a + c a * a i)) hdef,
    fun h h' => fieldAssignment_ext fun j =>
    congrFun (h.2.trans h'.2.symm) j, ?_⟩
  intro a a' y ha ha'
  have he := ha.2.symm.trans ha'.2
  have hcoeff {f : (Fin k → K) → K} (hfix : ∀ x z, f (Function.update x i z) = f x) :
      f (a .vf) = f (a' .vf) := by
    rw [← hfix (a .vf) _, ← hfix (a' .vf) _, he]
  apply fieldAssignment_ext
  intro j
  have h := congrFun he j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, ← hcoeff hcfix, ← hcoeff hbfix, add_right_inj] at h
    exact mul_left_cancel₀ ha.1 h
  · simpa only [Function.update_of_ne hj] using h

/-- The forward and inverse affine update have strict partials wherever their coefficients do. -/
private theorem diamond_affine_update_regular
    {S : SortedSubstructure M₀} {k : ℕ} (i : Fin k) {c b : (Fin k → K) → K}
    (hT : PureFieldGraph S (fun (x y : VF[k]) =>
      c (x .vf) ≠ 0 ∧ y .vf = Function.update (x .vf) i (b (x .vf) + c (x .vf) * x .vf i)))
    (hcfix : ∀ a s, c (Function.update a i s) = c a)
    (hbfix : ∀ a s, b (Function.update a i s) = b a)
    {a : Fin k → K} (hca : c a ≠ 0)
    (hstrict : ∀ x, x = a ∨ x = Function.update a i (b a + c a * a i) →
      ∃ dc db, HasStrictScalarPartialsAt c x dc ∧ HasStrictScalarPartialsAt b x db) :
    let T (x y : VF[k]) :=
      c (x .vf) ≠ 0 ∧ y .vf = Function.update (x .vf) i (b (x .vf) + c (x .vf) * x .vf i)
    PureFieldGraph.RegularAt T a ∧
      PureFieldGraph.toFun T a = Function.update a i (b a + c a * a i) := by
  classical
  let : OrderTopology K := ⟨rfl⟩
  let f (x : Fin k → K) := Function.update x i (b x + c x * x i)
  let g (y : Fin k → K) := Function.update y i ((y i - b y) / c y)
  let U : Set (Fin k → K) := {x | c x ≠ 0}
  let T (x y : VF[k]) := c (x .vf) ≠ 0 ∧ y .vf = f (x .vf)
  have hf x (hx : x ∈ U) : PureFieldGraph.toFun T x = f x :=
    hT.toFun_eq (a := fieldTupleAssignment x) (b := fieldTupleAssignment (f x)) ⟨hx, rfl⟩
  have hfg y (hy : y ∈ U) : f (g y) = y := by
    simp only [f, g, Function.update_self, hcfix, hbfix, Function.update_idem,
      Function.update_eq_self_iff]
    field_simp [show c y ≠ 0 from hy]
    ring
  have hg y (hy : y ∈ U) : PureFieldGraph.toFun (fun y x => T x y) y = g y :=
    hT.swap.toFun_eq (a := fieldTupleAssignment y) (b := fieldTupleAssignment (g y))
      ⟨(hcfix y _).trans_ne hy, (hfg y hy).symm⟩
  have hDom : PureFieldGraph.domain T = U := by
    ext x
    exact ⟨fun ⟨y, h⟩ => h.1, fun h => ⟨fieldTupleAssignment (f x), h, rfl⟩⟩
  have hRan : PureFieldGraph.range T = U := by
    ext y
    exact ⟨fun ⟨x, hx, he⟩ => (show c y = c (x .vf) from
      (congrArg c he).trans (hcfix _ _)).trans_ne hx,
      fun h => ⟨fieldTupleAssignment (g y), (hcfix y _).trans_ne h, (hfg y h).symm⟩⟩
  have hI x (hx : x = a ∨ x = f a) (hcx : c x ≠ 0) : U ∈ 𝓝 x := by
    obtain ⟨dc, db, hDc, hDb⟩ := hstrict x hx
    exact ((continuous_apply (0 : Fin 1)).continuousAt.comp hDc.continuousAt).preimage_mem_nhds
      (isOpen_ne.mem_nhds hcx)
  have hcf : c (f a) ≠ 0 := (hcfix a _).trans_ne hca
  obtain ⟨dc, db, hdc, hdb⟩ := hstrict a (Or.inl rfl)
  obtain ⟨dc', db', hdc', hdb'⟩ := hstrict (f a) (Or.inr rfl)
  obtain ⟨D, hD⟩ := hasStrictPartialsAt_update
    (hdb.add (hdc.mul (hasStrictScalarPartialsAt_coordinate a i))) i
  obtain ⟨E, hE⟩ := hasStrictPartialsAt_update
    (((hasStrictScalarPartialsAt_coordinate (f a) i).sub hdb').mul (hdc'.inv hcf)) i
  have hEg : HasStrictPartialsAt g (f a) E := by simpa only [g, div_eq_mul_inv] using hE
  have hD0 : D.det ≠ 0 :=
    hasStrictPartialsAt_det_ne_zero_of_eventually_leftInverse hD hEg
      (mem_of_superset (hI a (Or.inl rfl) hca) fun x hx => by
        change g (f x) = x
        simp only [f, g, Function.update_self, hcfix, hbfix, Function.update_idem,
          Function.update_eq_self_iff]
        rw [add_sub_cancel_left, mul_comm (c x), mul_div_cancel_right₀ _ (show c x ≠ 0 from hx)])
  have hEq := hf a hca
  refine ⟨⟨?_, ?_, D, E, ?_, ?_, hD0⟩, hEq⟩
  · rw [hDom]
    exact mem_interior_iff_mem_nhds.mpr (hI a (Or.inl rfl) hca)
  · rw [hRan, hEq]
    exact mem_interior_iff_mem_nhds.mpr (hI (f a) (Or.inr rfl) hcf)
  · exact hasStrictPartialsAt_congr_eventually hD (mem_of_superset (hI a (Or.inl rfl) hca)
      fun x hx => (hf x hx).symm)
  · rw [hEq]
    exact hasStrictPartialsAt_congr_eventually hEg (mem_of_superset (hI (f a) (Or.inr rfl) hcf)
      fun y hy => (hg y hy).symm)

/-- A regular path can be followed by the independent affine updates of its complementary
coordinates. Each successive factor changes just one complementary coordinate. -/
private theorem diamond_append_affine (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {k d m : ℕ} (e : Fin d ⊕ Fin m ≃ Fin k)
    {D : Set (Fin k → K)}
    {R : VF[k] → VF[k] → Prop}
    (hpath : RegularPureUnaryPath S D R) {c b : (Fin d → K) → Fin m → K}
    (hc : FieldGraph(S, c)) (hb : FieldGraph(S, b))
    (hnz : ∀ a ∈ D, ∀ j, c (PureFieldGraph.toFun R a ∘ e ∘ Sum.inl) j ≠ 0)
    (hreg : ∀ a ∈ D, ∃ Dc Db,
      HasStrictPartialsAt c (PureFieldGraph.toFun R a ∘ e ∘ Sum.inl) Dc ∧
      HasStrictPartialsAt b (PureFieldGraph.toFun R a ∘ e ∘ Sum.inl) Db) :
    ∃ Q, RegularPureUnaryPath S D Q ∧ EqOn (PureFieldGraph.toFun Q)
      (affineLift e e id c b ∘ PureFieldGraph.toFun R) D := by
  classical
  let π : Fin d ↪ Fin k := ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩
  let l (j : Fin m) := e (.inr j)
  let p := PureFieldGraph.toFun R
  let G (t : ℕ) (a : Fin k → K) : Fin k → K :=
    Sum.elim (p a ∘ π) (fun j => if j.val < t then b (p a ∘ π) j + c (p a ∘ π) j * p a (l j)
      else p a (l j)) ∘ e.symm
  have hπ (a : Fin k → K) (t : ℕ) : G t a ∘ π = p a ∘ π := by
    funext j
    simp [G, π, Function.comp_def]
  have hp (t : ℕ) (ht : t ≤ m) :
      ∃ Q, RegularPureUnaryPath S D Q ∧ EqOn (PureFieldGraph.toFun Q) (G t) D := by
    induction t with
    | zero =>
      refine ⟨R, hpath, fun a _ => ?_⟩
      funext j
      obtain ⟨i | i, rfl⟩ := e.surjective j <;> simp [G, p, π, l]
    | succ t ih =>
      obtain ⟨Q, hQ, hEq⟩ := ih (by omega)
      let j : Fin m := ⟨t, by omega⟩
      let c' (a : Fin k → K) := c (a ∘ π) j
      let b' (a : Fin k → K) := b (a ∘ π) j
      have hπupd (a : Fin k → K) (s : K) : Function.update a (l j) s ∘ π = a ∘ π :=
        Function.update_comp_eq_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩
          exact Sum.inl_ne_inr (e.injective hi))
      have hscalar (vmap : (Fin d → K) → Fin m → K)
          (hvmap : FieldGraph(S, vmap)) :
          MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Unit) (R := Empty)
            (fun v _ => v (.inr ()) = vmap (v ∘ Sum.inl ∘ π) j) := by
        exact (mixedPred_component_of_tuple_map (f := vmap) j hvmap).comap
          (Sum.elim (Sum.inl ∘ π) Sum.inr) id
      have hc' := hscalar c hc
      have hb' := hscalar b hb
      have hcf (a : Fin k → K) (s : K) : c' (Function.update a (l j) s) = c' a :=
        congrArg (fun x => c x j) (hπupd a s)
      have hbf (a : Fin k → K) (s : K) : b' (Function.update a (l j) s) = b' a :=
        congrArg (fun x => b x j) (hπupd a s)
      let T (x y : VF[k]) := c' (x .vf) ≠ 0 ∧
        y .vf = Function.update (x .vf) (l j) (b' (x .vf) + c' (x .vf) * x .vf (l j))
      have hT : PureFieldGraph S T := diamond_affine_update_graph hF (l j) hc' hb' hcf hbf
      have hnext a (ha : a ∈ D) := by
        have hbase : PureFieldGraph.toFun Q a ∘ π = p a ∘ π := by rw [hEq ha, hπ]
        apply diamond_affine_update_regular (l j) hT hcf hbf
        · exact show c (PureFieldGraph.toFun Q a ∘ π) j ≠ 0 from hbase.symm ▸ hnz a ha j
        · intro x hx
          have hxπ : x ∘ π = p a ∘ π := by
            rcases hx with rfl | rfl
            · exact hbase
            · rw [hπupd, hbase]
          obtain ⟨Dc, Db, hDc, hDb⟩ := hreg a ha
          obtain ⟨Dc', hDc'⟩ := hasStrictPartialsAt_precomp_coordinates π (hxπ.symm ▸ hDc)
          obtain ⟨Db', hDb'⟩ := hasStrictPartialsAt_precomp_coordinates π (hxπ.symm ▸ hDb)
          exact ⟨_, _, hasStrictScalarPartialsAt_apply hDc' j,
            hasStrictScalarPartialsAt_apply hDb' j⟩
      have hQ' := hQ.snocRegular hT (some (l j))
        (fun _ _ h i hi => (congrFun h.2 i).trans
          (Function.update_of_ne (fun he => hi (congrArg some he)) _ _))
        (fun a ha => (hnext a ha).1)
      refine ⟨_, hQ', fun a ha => ?_⟩
      rw [hQ.graph.toFun_comp hT (interior_subset (hQ'.regular a ha).1), (hnext a ha).2, hEq ha]
      funext r
      obtain ⟨i | i, rfl⟩ := e.surjective r
      · rw [Function.update_of_ne (e.injective.ne Sum.inl_ne_inr)]
        simp [G, π, Function.comp_def]
      · by_cases hi : i = j
        · subst i
          simp only [c', b', hπ]
          simp [G, l, j, Function.comp_def]
        · have hlt : i.val < t + 1 ↔ i.val < t := by
            have hne : i.val ≠ t := fun he => hi (Fin.ext he)
            omega
          rw [Function.update_of_ne (e.injective.ne (Sum.inr_injective.ne hi))]
          simp only [G, l, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, hlt]
  obtain ⟨Q, hQ, he⟩ := hp m le_rfl
  refine ⟨Q, hQ, fun a ha => (he ha).trans ?_⟩
  simp only [G, affineLift, p, π, l, id_eq, Function.comp_apply, Fin.isLt, ite_true]
  rfl

/-- Replacing coordinate `i` with `α x_i + β x_j` has strict partial derivatives everywhere. -/
private theorem diamond_linear_update_strict {k : ℕ} (i j : Fin k)
    (α β : K) (a : Fin k → K) :
    ∃ D : Matrix (Fin k) (Fin k) K,
      HasStrictPartialsAt (fun x => Function.update x i (α * x i + β * x j)) a D := by
  classical
  have hscale (c : K) (j : Fin k) :
      HasStrictScalarPartialsAt (fun x => c * x j) a (fun l => if j = l then c else 0) := by
    refine fun ε hε => ⟨1, one_pos, fun x _ l t _ _ => ?_⟩
    by_cases h : j = l
    · subst l
      simpa [show c * t - c * x j - c * (t - x j) = 0 by ring] using
        mul_nonneg hε.le (abs_nonneg (t - x j))
    · simpa [h] using mul_nonneg hε.le (abs_nonneg (t - x l))
  exact hasStrictPartialsAt_update ((hscale α i).add (hscale β j)) i

/-- A total definable bijection with strict partials in both directions can be appended as
a unary graph, with its action on the chosen source. -/
private theorem diamond_path_append_equiv {S : SortedSubstructure M₀} {k : ℕ}
    {D : Set (Fin k → K)}
    {Q : VF[k] → VF[k] → Prop}
    (path : RegularPureUnaryPath S D Q) (e : (Fin k → K) ≃ (Fin k → K))
    (hgraph : DefinableRelation M₀ S.carrier (fun (a b : VF[k]) =>
      e (a .vf) = b .vf))
    (i : Fin k) (hfix : ∀ a j, j ≠ i → e a j = a j)
    (hfor : ∀ a, ∃ M : Matrix (Fin k) (Fin k) K, HasStrictPartialsAt e a M)
    (hback : ∀ b, ∃ M : Matrix (Fin k) (Fin k) K, HasStrictPartialsAt e.symm b M) :
    ∃ R, RegularPureUnaryPath S D R ∧
      EqOn (PureFieldGraph.toFun R) (e ∘ PureFieldGraph.toFun Q) D := by
  let T := PureFieldGraph.equivGraph (O := O) e
  have hT : PureFieldGraph S T := PureFieldGraph.of_equiv e hgraph
  have hreg a : PureFieldGraph.RegularAt T a := by
    obtain ⟨M, hM⟩ := hfor a
    obtain ⟨N, hN⟩ := hback (e a)
    exact hT.regularAt_equiv hM hN
  have hpath := path.snocRegular hT (some i)
    (fun a b hab j hj => by
      change e (a .vf) = b .vf at hab
      rw [← hab]
      exact hfix (a .vf) j (fun he => hj (congrArg some he))) (fun a _ => hreg _)
  refine ⟨_, hpath, fun a ha => ?_⟩
  rw [path.graph.toFun_comp hT (interior_subset (hpath.regular a ha).1), hT.toFun_equiv]
  rfl

set_option maxHeartbeats 1000000 in
/-- Append a coordinate transposition to a regular unary path by three unary shears. -/
private theorem diamond_path_swap {S : SortedSubstructure M₀} {k : ℕ}
    (Pin : PreparationInputs (L := L) (P := P) S) {D : Set (Fin k → K)}
    {Q : VF[k] → VF[k] → Prop}
    (path : RegularPureUnaryPath S D Q) (i j : Fin k) :
    ∃ R, RegularPureUnaryPath S D R ∧
      ∀ a ∈ D, PureFieldGraph.toFun R a = PureFieldGraph.toFun Q a ∘ Equiv.swap i j := by
  classical
  by_cases he : i = j
  · subst j
    exact ⟨Q, path, fun _ _ => by simp⟩
  obtain ⟨F, hF⟩ := Pin.fieldTerms
  obtain ⟨minusOne, hm⟩ := Pin.minusOne
  let plus := addCoordinate (K := K) i j (Ne.symm he)
  let reflect := reflectCoordinate (K := K) j i he
  let minus := plus.symm
  have triv (a b : VF[k]) : a .rv = b .rv := Subsingleton.elim _ _
  have hGraphPlus : DefinableRelation M₀ S.carrier (fun (a b : VF[k]) => plus (a .vf) = b .vf) :=
    (fieldAddUpdate_definable O hO.out P S (I := Empty) i j (Ne.symm he) F minusOne hm hF).congr
      fun a b => and_iff_left (triv a b)
  have hGraphReflect :
      DefinableRelation M₀ S.carrier (fun (a b : VF[k]) => reflect (a .vf) = b .vf) :=
    (fieldSubtractionUpdates_definable O hO.out P S j i F minusOne hm hF true).congr
      fun a b => by
        simp only [ite_true]
        exact and_iff_left (triv a b)
  have hGraphMinus : DefinableRelation M₀ S.carrier (fun (a b : VF[k]) => minus (a .vf) = b .vf) :=
    (fieldSubtractionUpdates_definable O hO.out P S i j F minusOne hm hF false).congr
      fun a b => by
        simp only [Bool.false_eq_true, ite_false]
        exact and_iff_left (triv a b)
  have hPlus a : ∃ M, HasStrictPartialsAt (plus : (Fin k → K) → Fin k → K) a M := by
    change ∃ M, HasStrictPartialsAt (fun x => Function.update x i (x i + x j)) a M
    simpa only [one_mul] using diamond_linear_update_strict i j (1 : K) 1 a
  have hMinus a : ∃ M, HasStrictPartialsAt (minus : (Fin k → K) → Fin k → K) a M := by
    change ∃ M, HasStrictPartialsAt (fun x => Function.update x i (x i - x j)) a M
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
      diamond_linear_update_strict i j (1 : K) (-1) a
  have hReflect a : ∃ M, HasStrictPartialsAt (reflect : (Fin k → K) → Fin k → K) a M := by
    change ∃ M, HasStrictPartialsAt (fun x => Function.update x j (x i - x j)) a M
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg, add_comm] using
      diamond_linear_update_strict j i (-1 : K) 1 a
  obtain ⟨R₁, p₁, hp₁⟩ := diamond_path_append_equiv path plus hGraphPlus i
    (fun x l hl => Function.update_of_ne hl _ _) hPlus hMinus
  obtain ⟨R₂, p₂, hp₂⟩ := diamond_path_append_equiv p₁ reflect hGraphReflect j
    (fun x l hl => Function.update_of_ne hl _ _) hReflect hReflect
  obtain ⟨R₃, p₃, hp₃⟩ := diamond_path_append_equiv p₂ minus hGraphMinus i
    (fun x l hl => Function.update_of_ne hl _ _) hMinus hPlus
  refine ⟨R₃, p₃, fun a ha => ?_⟩
  rw [hp₃ ha, Function.comp_apply, hp₂ ha, Function.comp_apply, hp₁ ha, Function.comp_apply]
  exact (transposition_by_relatively_unary (A := Empty → RV0 O) i j he).2.2.2 _

/-- Every permutation of field coordinates can be appended to a regular unary path. -/
private theorem diamond_path_perm {S : SortedSubstructure M₀} {k : ℕ}
    (Pin : PreparationInputs (L := L) (P := P) S) {D : Set (Fin k → K)}
    {Q : VF[k] → VF[k] → Prop}
    (path : RegularPureUnaryPath S D Q) (σ : Equiv.Perm (Fin k)) :
    ∃ R, RegularPureUnaryPath S D R ∧
      ∀ a ∈ D, PureFieldGraph.toFun R a = PureFieldGraph.toFun Q a ∘ σ := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨Q, path, fun _ _ => rfl⟩
  | mul_swap σ i j _ ih =>
    obtain ⟨R, hR, he⟩ := ih
    obtain ⟨T, hT, he'⟩ := diamond_path_swap Pin hR i j
    exact ⟨T, hT, fun a ha => by rw [he' a ha, he a ha]; rfl⟩

/-- Extend a regular path of the projected variables, then apply the affine coordinate maps and
permute into target coordinates. -/
private theorem diamond_projected_path (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs S) {k d m : ℕ}
    (e f : Fin d ⊕ Fin m ≃ Fin k)
    {D : Set (Fin k → K)} {D₀ : Set (Fin d → K)}
    {R : VF[d] → VF[d] → Prop}
    (hpath : RegularPureUnaryPath S D₀ R) (hproj : ∀ a ∈ D, a ∘ e ∘ Sum.inl ∈ D₀)
    {g : (Fin d → K) → Fin d → K} (he : EqOn (PureFieldGraph.toFun R) g D₀)
    {c b : (Fin d → K) → Fin m → K}
    (hc : FieldGraph(S, c)) (hb : FieldGraph(S, b))
    (hnz : ∀ a ∈ D, ∀ j, c (a ∘ e ∘ Sum.inl) j ≠ 0)
    (hreg : ∀ a ∈ D, ∃ Dc Db, HasStrictPartialsAt c (a ∘ e ∘ Sum.inl) Dc ∧
      HasStrictPartialsAt b (a ∘ e ∘ Sum.inl) Db) :
    ∃ Q, RegularPureUnaryPath S D Q ∧ EqOn (PureFieldGraph.toFun Q) (affineLift e f g c b) D := by
  let p := PureFieldGraph.toFun R
  let q := PureFieldGraph.toFun (fun b a => R a b)
  let p' := PureFieldGraph.toFun (PureFieldGraph.passive e R)
  have hpass (a) (ha : a ∈ D) :
      p' a = passiveMap e p a :=
    hpath.graph.toFun_passive e (interior_subset (hpath.regular _ (hproj a ha)).1)
  have hbase a (ha : a ∈ D) : p' a ∘ e ∘ Sum.inl = p (a ∘ e ∘ Sum.inl) := by
    funext i
    simp [hpass a ha, passiveMap, Function.comp_def]
  have hleft a (ha : a ∈ D) : q (p' a ∘ e ∘ Sum.inl) = a ∘ e ∘ Sum.inl := by
    rw [hbase a ha]
    exact hpath.graph.leftInvOn_toFun (interior_subset (hpath.regular _ (hproj a ha)).1)
  have hq : FieldGraph(S, q) := hpath.graph.swap.toFun_definable hF
  obtain ⟨Q, hQ, hQe⟩ := diamond_append_affine hF e (hpath.passive e hproj)
    (c := c ∘ q) (b := b ∘ q) (mixedPred_comp_tuple_maps (f := q) (g := c) hq hc)
    (mixedPred_comp_tuple_maps (f := q) (g := b) hq hb) (fun a ha j => by
      change c (q (p' a ∘ e ∘ Sum.inl)) j ≠ 0
      rw [hleft a ha]
      exact hnz a ha j) (fun a ha => by
      obtain ⟨_, _, _, Dq, _, hDq, _⟩ := hpath.regular _ (hproj a ha)
      obtain ⟨Dc, Db, hDc, hDb⟩ := hreg a ha
      change HasStrictPartialsAt q (p (a ∘ e ∘ Sum.inl)) Dq at hDq
      rw [← hbase a ha] at hDq
      rw [← hleft a ha] at hDc hDb
      exact ⟨_, _, hasStrictPartialsAt_comp hDq hDc, hasStrictPartialsAt_comp hDq hDb⟩)
  obtain ⟨W, hW, hWe⟩ := diamond_path_perm Pin hQ (f.symm.trans e)
  refine ⟨W, hW, fun a ha => ?_⟩
  rw [hWe a ha, hQe ha]
  funext i
  obtain ⟨i | j, rfl⟩ := f.surjective i
  · simpa [affineLift] using congrFun ((hbase a ha).trans (he (hproj a ha))) i
  · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      affineLift, Sum.elim_inr]
    rw [show q (p' a ∘ e ∘ Sum.inl) = a ∘ e ∘ Sum.inl from hleft a ha]
    have htail : p' a (e (.inr j)) = a (e (.inr j)) := by simp [hpass a ha, passiveMap]
    exact congrArg (fun z => b (a ∘ e ∘ Sum.inl) j + c (a ∘ e ∘ Sum.inl) j * z) htail

set_option maxHeartbeats 2000000 in
/-- The affine lift factors into regular diamond paths away from a smaller set of labels. -/
private theorem diamond_projected_property (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {J : Type} [Finite J] (D : Set (J → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (J → O.ValueGroupˣ) × (J → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P) {k : ℕ} :
    DiamondProjectedPathProperty (S := S) (k := k) := by
  have hF := I.section2.terms
  classical
  intro d m e f j₀ U V hU hV hUdb hVdb hUnz hVnz hp hq Φ hΦb hΦ ω σ hωnz hσnz hω hσ hΓ
  let p (u : Fin k → RV0 O) := u ∘ e ∘ Sum.inl
  let q (v : Fin k → RV0 O) := v ∘ f ∘ Sum.inl
  let A := p '' U
  let C := q '' V
  let pu := hp.bijOn_image.equiv p
  let iu (x : Fin d → RV0 O) : Fin k → RV0 O :=
    if h : x ∈ A then (pu.symm ⟨x, h⟩).val else 0
  have hiu : LeftInvOn iu p U := fun u hu => by
    rw [show iu (p u) = (pu.symm ⟨p u, mem_image_of_mem p hu⟩).val from
      dite_eq_left (mem_image_of_mem p hu)]
    exact congrArg Subtype.val (pu.symm_apply_apply ⟨u, hu⟩)
  let Ψ := q ∘ Φ ∘ iu
  have hΨu (u) (hu : u ∈ U) : Ψ (p u) = q (Φ u) := by simp [Ψ, hiu hu]
  have hΨ := projected_tuple_graph hΦ (e ∘ Sum.inl) (Sum.inr ∘ f ∘ Sum.inl) Ψ hΨu
  have hip : LeftInvOn p iu A := by
    rintro _ ⟨u, hu, rfl⟩
    exact congrArg p (hiu hu)
  have hΨb : BijOn Ψ A C :=
    hq.bijOn_image.comp (hΦb.comp (hp.bijOn_image.symm ⟨hip, hiu⟩))
  have hA : isRVSet M₀ S A := isRVSet_image_of_graph (isoLift_projection_graph _ hU)
  have hC : isRVSet M₀ S C := isRVSet_image_of_graph (isoLift_projection_graph _ hV)
  have hAnz : ∀ x ∈ A, ∀ i, x i ≠ 0 := fun _ ⟨u, hu, he⟩ i => he ▸ hUnz u hu (e (.inl i))
  have hCnz : ∀ x ∈ C, ∀ i, x i ≠ 0 := fun _ ⟨v, hv, he⟩ i => he ▸ hVnz v hv (f (.inl i))
  obtain ⟨g, hg, hgl, hgb⟩ := exists_definable_lift Lin Pin.minusOne Pin.fieldTerms hA hC hAnz
    hCnz (hΨb.equiv Ψ)
    ((definable_tuple_graph (fun x : A => (hΨb.equiv Ψ x).val) Ψ (fun _ => rfl)).mpr hΨ)
  obtain ⟨B', hB', hB'd, N, hN, hNd, hγ⟩ :=
    IntegrationTCVF.Section4.exists_gammaJacobian_eq Idim laws tsmooth T separate rdi hF
      hA hC hAnz hCnz hΨb hΨ hg hgb (fun a ha => hgl a ha)

  let r₀ (x : Fin d → RV0 O) : Fin m → RV0 O := iu x ∘ e ∘ Sum.inr
  let s₀ (x : Fin d → RV0 O) : Fin m → RV0 O := Φ (iu x) ∘ f ∘ Sum.inr
  have hr₀ (u : Fin k → RV0 O) (hu : u ∈ U) :
      r₀ (p u) = u ∘ e ∘ Sum.inr := by simp only [r₀, hiu hu]
  have hs₀ (u : Fin k → RV0 O) (hu : u ∈ U) :
      s₀ (p u) = Φ u ∘ f ∘ Sum.inr := by simp only [s₀, hiu hu]
  obtain ⟨r, hr, hrrv⟩ := exists_definable_completion Lin hA r₀
    (projected_tuple_graph hΦ (e ∘ Sum.inl) (Sum.inl ∘ e ∘ Sum.inr) r₀ hr₀)
  obtain ⟨s, hs, hsrv⟩ := exists_definable_completion Lin hA s₀
    (projected_tuple_graph hΦ (e ∘ Sum.inl) (Sum.inr ∘ f ∘ Sum.inr) s₀ hs₀)
  have hrep {a : Fin d → K} {u : Fin k → RV0 O} (hu : u ∈ U) (ha : rv O ∘ a = p u) :
      (∀ j, rv O (r a j) = u (e (.inr j))) ∧
      (∀ j, rv O (s a j) = Φ u (f (.inr j))) := by
    have h : rv O ∘ a ∈ A := ha.symm ▸ mem_image_of_mem p hu
    exact ⟨fun j => congrFun (show rv O ∘ r a = u ∘ e ∘ Sum.inr by rw [hrrv a h, ha, hr₀ u hu]) j,
      fun j => congrFun (show rv O ∘ s a = Φ u ∘ f ∘ Sum.inr by rw [hsrv a h, ha, hs₀ u hu]) j⟩
  let sg := Equiv.Perm.sign (f.symm.trans e)
  let ε : K := ((sg : ℤ) : K)
  obtain ⟨hεbase, hεval, hεnz⟩ := isoLift_sign_spec Pin sg
  let weight (u : Fin k → RV0 O) : RV0 O :=
    (ω u * ∏ i, u (e (.inr i))) / (σ (Φ u) * ∏ i, Φ u (f (.inr i))) / rv O ε
  let w (x : Fin d → RV0 O) : Fin 1 → RV0 O := fun _ => weight (iu x)
  have hw (u : Fin k → RV0 O) (hu : u ∈ U) : w (p u) 0 = weight u := by
    simp only [w, hiu hu]
  have hwnz (u : Fin k → RV0 O) (hu : u ∈ U) : weight u ≠ 0 :=
    isoLift_adjusted_ne_zero e f u (Φ u) (hUnz u hu) (hVnz _ (hΦb.mapsTo hu))
      (hωnz u hu) (hσnz _ (hΦb.mapsTo hu)) hεnz
  obtain ⟨Ew, hEw, hEwrv⟩ := exists_definable_completion Lin hA w
    (projected_weight_graph hΦ hΦb.mapsTo hω hσ e f hεbase w hw)
  obtain ⟨c₀, hc₀, hval₀, hcor⟩ := exists_definable_unitSlope hF hg hEw
  let c (x : Fin d → K) (j : Fin m) := (s x j / r x j) * (if j = j₀ then c₀ x else 1)
  let b (x : Fin d → K) (j : Fin m) := s x j - c x j * r x j
  have hc : FieldGraph(S, c) := mixedPred_correctedSlope hF j₀ hr hs hc₀
  have hb : FieldGraph(S, b) := mixedPred_affineIntercept hF hr hs (c := c) hc
  have hscale (x : Fin d → K) (hx : rv O ∘ x ∈ A) (j : Fin m) :
      O.valuation (c x j) * O.valuation (r x j) = O.valuation (s x j) := by
    obtain ⟨u, hu, he⟩ := hx
    have hn : r x j ≠ 0 := (map_ne_zero (rv O)).mp ((hrep hu he.symm).1 j ▸ hUnz u hu _)
    have hv : O.valuation (r x j) ≠ 0 := (map_ne_zero O.valuation).mpr hn
    dsimp only [c]
    rw [map_mul, map_div₀, show O.valuation (if j = j₀ then c₀ x else 1) = 1 by
      split <;> simp [hval₀], mul_one, div_mul_cancel₀ _ hv]
  obtain ⟨hGb, hGrv⟩ := affineLift_bijOn e f rfl rfl hq hUnz hVnz hΦb.mapsTo hgb
    (fun x u hu ha => (hgl x (ha.symm ▸ mem_image_of_mem p hu)).trans
      ((congrArg Ψ ha).trans (hΨu u hu)))
    r s c (fun _ _ hu ha => (hrep hu ha).1) (fun _ _ hu ha => (hrep hu ha).2) hscale

  obtain ⟨cval, hc0, hcval⟩ := I.section2.nontrivial
  obtain ⟨Nc, hcdef, hcsmall, hcreg⟩ := exists_pureField_smoothLocus Idim hF hc
  obtain ⟨Nb, hbdef, hbsmall, hbreg⟩ := exists_pureField_smoothLocus Idim hF hb
  let N₀ : Set (Fin d → K) := {a | mixedPoint a (rv O ∘ a) ∈ N}
  let Ns : Fin 3 → Set (Fin d → K) := ![N₀, Nc, Nb]
  have hNs (j : Fin 3) : MixedOver(S) (fun a (_ : Empty → RV0 O) => a ∈ Ns j) := by
    fin_cases j <;> first | exact mixedPred_rv_diagonal hN | exact hcdef | exact hbdef
  have hNsi (j : Fin 3) : interior (Ns j) = ∅ := by
    fin_cases j <;>
      first | exact interior_rv_diagonal_eq_empty_of_vfDimLT hc0 hcval hNd
            | exact hcsmall | exact hbsmall
  obtain ⟨Y, hY, _, hYd, hYgood⟩ :=
    exists_rv_exception_of_field_family Lin laws hc0 hcval hA hAnz hB' hB'd Ns hNs hNsi
  obtain ⟨X, hX, _, hXd, n, Q, hQ, _, hQdisj, hQcover, hpath⟩ :=
    exists_regularPureUnary_lift_partition Idim Pin Lin laws hc0 hcval hA hAnz hg hgb
  let B : Set (Fin k → RV0 O) := {u | u ∈ U ∧ p u ∈ X ∪ Y}
  have hB : isRVSet M₀ S B := isRVSet_inter hU (isRVSet_precomp _ (hX.union hY))
  have hBd : RVDimLT O B d := isoLift_projection_preimage_dim laws (e ∘ Sum.inl) hU
    (hX.union hY) hp (rvDimLT_union laws hX hY hXd hYd)
  let W := U \ B
  let Z := Φ '' W
  have hW : isRVSet M₀ S W := isRVSet_inter hU (isRVSet_compl hB)
  have hWΦ := restrict_tuple_graph hΦ hW sdiff_subset
  have hZ : isRVSet M₀ S Z := isRVSet_image_of_graph hWΦ
  have hZV : Z ⊆ V := (hΦb.mapsTo.mono_left sdiff_subset).image_subset
  refine ⟨B, hB, inter_subset_left, hBd, hW, hZ, ?_⟩
  let R (i : Fin n) := W ∩ p ⁻¹' Q i
  have hR i : isRVSet M₀ S (R i) := isRVSet_inter hW (isRVSet_precomp (e ∘ Sum.inl) (hQ i))
  have hRW (i) : R i ⊆ W := inter_subset_left
  have hRdisj : Pairwise fun i j => Disjoint (R i) (R j) := fun _ _ hij =>
    ((hQdisj hij).preimage p).mono inter_subset_right inter_subset_right
  have hPY (u : Fin k → RV0 O) (hu : u ∈ W) : p u ∈ A \ Y :=
    ⟨mem_image_of_mem p hu.1, fun h => hu.2 ⟨hu.1, Or.inr h⟩⟩
  have hRcover : ⋃ i, R i = W := by
    rw [show (⋃ i, R i) = W ∩ p ⁻¹' (⋃ i, Q i) by simp [R, preimage_iUnion, inter_iUnion],
      hQcover]
    exact inter_eq_left.mpr fun u hu => ⟨(hPY u hu).1, fun hx => hu.2 ⟨hu.1, Or.inl hx⟩⟩
  have hRΦ i := restrict_tuple_graph hWΦ (hR i) (hRW i)
  have hRi i := isRVSet_image_of_graph (hRΦ i)
  have hRZ (i) : Φ '' R i ⊆ Z := image_mono (hRW i)
  refine RegularDiamondLiftPartition.glue R hR hRW hRi hRZ hRdisj hRcover fun i => ?_
  have hRU : R i ⊆ U := (hRW i).trans sdiff_subset
  have hRV := (hRZ i).trans hZV
  have hpa (a : Fin k → K) (ha : rv O ∘ a ∈ R i) : rv O ∘ a ∘ e ∘ Sum.inl ∈ A \ Y :=
    hPY _ ha.1
  obtain ⟨Q', hQ', hQ'e⟩ := hpath i
  have hcnz (a : Fin k → K) (ha : rv O ∘ a ∈ R i) (j : Fin m) :
      c (a ∘ e ∘ Sum.inl) j ≠ 0 := by
    have hs0 : s (a ∘ e ∘ Sum.inl) j ≠ 0 :=
      (map_ne_zero (rv O)).mp ((hrep (hRU ha) rfl).2 j ▸ hVnz _ (hΦb.mapsTo (hRU ha)) _)
    intro hzero
    have hv := hscale (a ∘ e ∘ Sum.inl) (hpa a ha).1 j
    rw [hzero, map_zero, zero_mul] at hv
    exact (map_ne_zero O.valuation).mpr hs0 hv.symm
  obtain ⟨R', hR', he⟩ := diamond_projected_path hF Pin e f (D := {a | rv O ∘ a ∈ R i})
    hQ' (fun _ ha => ha.2) hQ'e hc hb hcnz (fun a ha => by
      have hh := (hYgood (a ∘ e ∘ Sum.inl) (hpa a ha)).2
      obtain ⟨Dc, hDc⟩ := hcreg (a ∘ e ∘ Sum.inl) (hh 1)
      obtain ⟨Db, hDb⟩ := hbreg (a ∘ e ∘ Sum.inl) (hh 2)
      exact ⟨Dc, Db, hDc, hDb⟩)
  refine diamondLift_regularPiece I (hR i) (hRi i)
    (isDoublyBoundedRV_mono hUdb hRU) (isDoublyBoundedRV_mono hVdb hRV)
    (fun u hu => hUnz u (hRU hu)) (fun v hv => hVnz v (hRV hv))
    (fun u hu => hωnz u (hRU hu)) (fun v hv => hσnz v (hRV hv))
    (restrict_volume_graph hω (hR i) hRU) (restrict_volume_graph hσ (hRi i) hRV)
    (hΦb.injOn.mono hRU).bijOn_image (hRΦ i) (bijOn_lift_image hΦb hGb hGrv hRU)
    (fun a ha => hGrv a (hRU ha)) ?_ hR' he
  intro a ha J hJ
  let x := a ∘ e ∘ Sum.inl
  let u := rv O ∘ a
  have hx := (hpa a ha).1
  have hYN := hYgood x (hpa a ha)
  obtain ⟨j, hj, hdet⟩ := hasVFJacobianAt_affineLift e f g c b a hJ
  have hE : rv O (Ew x 0) = weight u := (congrFun (hEwrv x hx) 0).trans (hw u (hRU ha))
  have heval : O.valuation (Ew x 0) = absGammaJacobian O (p u) (q (Φ u)) := by
    rw [← unsignedValue_rv, hE]
    exact isoLift_unsignedValue_adjusted e f u (Φ u) (hUnz u (hRU ha))
      (hVnz _ (hΦb.mapsTo (hRU ha))) (hσnz _ (hΦb.mapsTo (hRU ha)))
      ((unsignedValue_rv O ε).trans hεval) (hΓ u (hRU ha))
  have hjval := hγ x hx hYN.1 (hYN.2 0) j hj
  change unsignedValue O (rv O j) = absGammaJacobian O (p u) (Ψ (p u)) at hjval
  rw [unsignedValue_rv, hΨu u (hRU ha)] at hjval
  have hce := hcor x j hj ((map_ne_zero (rv O)).mp (hE.symm ▸ hwnz u (hRU ha)))
    (hjval.trans heval.symm)
  have ⟨hrv, hsv⟩ := hrep (a := x) (u := u) (hRU ha) rfl
  refine correctedJacobian_weight j₀ (r x) (s x) (fun j => hrv j ▸ hUnz u (hRU ha) _)
    (fun j => hsv j ▸ hVnz _ (hΦb.mapsTo (hRU ha)) _) (hσnz _ (hΦb.mapsTo (hRU ha))) hεnz
    hdet hce (hE.trans ?_)
  simp only [weight, hrv, hsv]
  rfl

/-- A morphism of doubly bounded RV objects lifts to regular diamond paths on a finite
partition of the tags. -/
theorem MuRVObject.exists_regularDiamond_lift_partition (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {k : ℕ} (U V : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
    (hV : MuRVObject.IsDoublyBounded V) (hUc : IsDoublyBoundedRV O U.carrier)
    (hVc : IsDoublyBoundedRV O V.carrier) (Φ : U.Hom V) :
    RegularDiamondLiftPartition U V (rvHomMap Φ) := by
  exact diamond_lift_paths_of_identity I laws Lin.rvCountableSaturation tsmooth T separate
    (diamond_lift_paths_ofSet I Idim Pin Lin laws tsmooth T separate rdi
      (diamond_projected_property I Idim Pin Lin laws tsmooth T separate rdi))
    U V hU hV hUc hVc Φ

/-- **Lemma 4.24, the proper part, at the level of classes.** -/
theorem MuRVObject.diamond_lpcls_lift_eq (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {k : ℕ} (U V : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
    (hV : MuRVObject.IsDoublyBounded V) (hUc : IsDoublyBoundedRV O U.carrier)
    (hVc : IsDoublyBoundedRV O V.carrier) (h : U.Isomorphic V) :
    (muVFDiamondLevels O L P S).lpcls
        ⟨MuRVObject.lift U,
          IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I U hU hUc⟩ =
      (muVFDiamondLevels O L P S).lpcls
        ⟨MuRVObject.lift V,
          IntegrationTCVF.Section4.MuRVObject.isProperInvariantObject_lift I V hV hVc⟩ := by
  obtain ⟨Φ⟩ := h
  exact diamondLpcls_lift_of_partition I U V hU hV hUc hVc (rvHomMap_bijOn Φ)
    (IntegrationTCVF.Section4.MuRVObject.exists_regularDiamond_lift_partition
      I Idim Pin Lin laws tsmooth T separate rdi U V hU hV hUc hVc Φ)

end IntegrationTCVF.Section4
