module

public import TCVFSection4.LiftFactorizationPaperPath
public import TCVFSection4.IsoLift
public import TCVFSection4.PureUnaryFactorization

/-! Lemma 4.24 on identity-labelled objects, by induction on the dimension of exceptional tags. -/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

local notation "VolGraph(" U ", " ω ")" =>
  Set.ofPred (fun (t : _ ⊕ Fin 1 → _) => t ∘ Sum.inl ∈ U ∧ t (Sum.inr 0) = ω (t ∘ Sum.inl))
local notation "TupleGraph(" U ", " f ")" =>
  Set.ofPred (fun (t : _ ⊕ _ → _) => t ∘ Sum.inl ∈ U ∧ t ∘ Sum.inr = f (t ∘ Sum.inl))
local notation "VF[" k "]" => fieldAssignment k (CanonicalSort O)
local notation "Point[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

/-- Lemma 4.24 on a finite definable partition of the source tags. Each path maps onto the lift
of the corresponding target tags and realizes the specified map on those tags. -/
@[expose]
def PointwiseLiftPartition {S : SortedSubstructure M₀} {k : ℕ}
    (U V : MuRVObject M₀ S k) (Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (Q : ι → Set (Fin U.arity → RV0 O))
    (hQ : ∀ i, isRVSet M₀ S (Q i)) (hQU : ∀ i, Q i ⊆ U.carrier)
    (hR : ∀ i, isRVSet M₀ S (Φ '' Q i)) (hRV : ∀ i, Φ '' Q i ⊆ V.carrier),
    Pairwise (Function.onFun Disjoint Q) ∧ (⋃ i, Q i) = U.carrier ∧
    ∀ i, ∃ g, PointwiseUnaryPath (Section4.MuRVObject.lift (U.restrict (Q i) (hQ i) (hQU i)))
        (Section4.MuRVObject.lift (V.restrict (Φ '' Q i) (hR i) (hRV i))) g ∧
      ∀ x ∈ fromSorted (Section4.MuRVObject.lift (U.restrict (Q i) (hQ i) (hQU i))).carrier,
        (g x).2 = Φ x.2

private theorem pointwiseUnaryPath_restrict_target_congr {S : SortedSubstructure M₀} {k : ℕ}
    {A : MuVFObject M₀ S k} (V : MuRVObject M₀ S k)
    {D E : Set (Fin V.arity → RV0 O)} (hDE : D = E)
    {hD : isRVSet M₀ S D} {hsD : D ⊆ V.carrier}
    {hE : isRVSet M₀ S E} {hsE : E ⊆ V.carrier}
    {g : Point[k, A.rvArity] → Point[k, V.arity]}
    (p : PointwiseUnaryPath A (Section4.MuRVObject.lift (V.restrict D hD hsD)) g) :
    PointwiseUnaryPath A (Section4.MuRVObject.lift (V.restrict E hE hsE)) g := by
  subst E
  exact p

/-- The lift partition in Lemma 4.24 realizes any tag map equal to the given map on the source. -/
theorem PointwiseLiftPartition.congr {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} {Φ Ψ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    (p : PointwiseLiftPartition U V Φ) (he : EqOn Φ Ψ U.carrier) :
    PointwiseLiftPartition U V Ψ := by
  obtain ⟨ι, hι, Q, hQ, hQU, hR, hRV, hdisj, hcover, hp⟩ := p
  have h (i) : Φ '' Q i = Ψ '' Q i := (he.mono (hQU i)).image_eq
  have hR' (i) := h i ▸ hR i
  have hRV' (i) := h i ▸ hRV i
  refine ⟨ι, hι, Q, hQ, hQU, hR', hRV', hdisj, hcover, fun i => ?_⟩
  obtain ⟨g, hg, htags⟩ := hp i
  refine ⟨g, pointwiseUnaryPath_restrict_target_congr V (h i) hg,
    fun x hx => (htags x hx).trans (he (hQU i ?_))⟩
  exact ((Section4.MuRVObject.mem_lift_iff _ (mixedPoint x.1 x.2)).mp hx).1

/-- A path over the whole lift gives a one-part tag partition for Lemma 4.24. -/
theorem PointwiseLiftPartition.single {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    (hΦ : BijOn Φ U.carrier V.carrier)
    {g : Point[k, U.arity] → Point[k, V.arity]}
    (p : PointwiseUnaryPath (Section4.MuRVObject.lift U) (Section4.MuRVObject.lift V) g)
    (ht : ∀ x ∈ fromSorted (Section4.MuRVObject.lift U).carrier, (g x).2 = Φ x.2) :
    PointwiseLiftPartition U V Φ := by
  have hR : isRVSet M₀ S (Φ '' U.carrier) := hΦ.image_eq ▸ V.definable
  have hRV : Φ '' U.carrier ⊆ V.carrier := hΦ.mapsTo.image_subset
  refine ⟨Unit, inferInstance, fun _ => U.carrier, fun _ => U.definable, fun _ => subset_rfl,
    fun _ => hR, fun _ => hRV, fun i j hne => (hne (Subsingleton.elim i j)).elim,
    iUnion_const _, fun _ => ⟨g, ?_, ht⟩⟩
  exact pointwiseUnaryPath_restrict_target_congr V hΦ.image_eq.symm
    (hD := V.definable) (hsD := subset_rfl) p

/-- Refining each tag part by a finite partition gives a lift partition for Lemma 4.24. -/
theorem PointwiseLiftPartition.glue {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    {ι : Type} [Finite ι] (Q : ι → Set (Fin U.arity → RV0 O))
    (hQ : ∀ i, isRVSet M₀ S (Q i)) (hQU : ∀ i, Q i ⊆ U.carrier)
    (hR : ∀ i, isRVSet M₀ S (Φ '' Q i)) (hRV : ∀ i, Φ '' Q i ⊆ V.carrier)
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hcover : (⋃ i, Q i) = U.carrier)
    (hpiece : ∀ i, PointwiseLiftPartition (U.restrict (Q i) (hQ i) (hQU i))
      (V.restrict (Φ '' Q i) (hR i) (hRV i)) Φ) : PointwiseLiftPartition U V Φ := by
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

/-- The lift partitions in Lemma 4.24 combine over disjoint tag sets. -/
theorem PointwiseLiftPartition.cut {S : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ S k} {Φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    {C D : Set (Fin U.arity → RV0 O)} (hC : isRVSet M₀ S C) (hD : isRVSet M₀ S D)
    (hCU : C ⊆ U.carrier) (hDU : D ⊆ U.carrier)
    (hC' : isRVSet M₀ S (Φ '' C)) (hD' : isRVSet M₀ S (Φ '' D))
    (hCV : Φ '' C ⊆ V.carrier) (hDV : Φ '' D ⊆ V.carrier)
    (hdisj : Disjoint C D) (hcover : C ∪ D = U.carrier)
    (p : PointwiseLiftPartition (U.restrict C hC hCU) (V.restrict (Φ '' C) hC' hCV) Φ)
    (q : PointwiseLiftPartition (U.restrict D hD hDU) (V.restrict (Φ '' D) hD' hDV) Φ) :
    PointwiseLiftPartition U V Φ := by
  let Q (b : Bool) : Set (Fin U.arity → RV0 O) := Bool.rec C D b
  refine PointwiseLiftPartition.glue Q (Bool.rec hC hD) (Bool.rec hCU hDU)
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

/-- Lemma 4.24 on tags whose field lift has a regular unary factorization and preserves
the lifted forms. -/
@[expose]
def PointwiseRegularPieceProperty {S : SortedSubstructure M₀} {k : ℕ} : Prop :=
    ∀ {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ u ∈ U, ω u ≠ 0) (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S VolGraph(U, ω)) (hσ : isRVSet M₀ S VolGraph(V, σ))
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (_hΦb : BijOn Φ U V)
    (_hΦ : isRVSet M₀ S TupleGraph(U, Φ))
    {g : (Fin k → K) → Fin k → K}
    (_hgb : BijOn g {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (_hgΦ : ∀ a, rv O ∘ a ∈ U → rv O ∘ g a = Φ (rv O ∘ a))
    (_hJ : ∀ a, rv O ∘ a ∈ U → ∀ J, HasVFJacobianAt g a J →
      ω (rv O ∘ a) = σ (Φ (rv O ∘ a)) * rv O J)
    {R : VF[k] → VF[k] → Prop}
    (_hpath : RegularPureUnaryPath S {a | rv O ∘ a ∈ U} R)
    (_he : EqOn (PureFieldGraph.toFun R) g {a | rv O ∘ a ∈ U}),
    PointwiseLiftPartition (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)
      (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ) Φ

/-- Lemma 4.24 on labels with injective coordinate projections, off an exception of
smaller dimension. At least one coordinate remains outside the projections. -/
@[expose]
def PointwiseProjectedPathProperty {S : SortedSubstructure M₀} {k : ℕ} : Prop :=
    ∀ {d m : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k) (_j₀ : Fin m)
    {U V : Set (Fin k → RV0 O)} (_hU : isRVSet M₀ S U) (_hV : isRVSet M₀ S V)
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
        PointwiseLiftPartition
          (Section4.MuRVObject.ofSet (U \ B) hC (fun u hu => hUnz u hu.1) ω
            (fun u hu => hωnz u hu.1) (Section4.restrict_volume_graph hω hC sdiff_subset))
          (Section4.MuRVObject.ofSet (Φ '' (U \ B)) hD (fun v hv => hVnz v (hsub hv)) σ
            (fun v hv => hσnz v (hsub hv)) (Section4.restrict_volume_graph hσ hD hsub)) Φ

/-- Factor the projected lifts by induction on the dimension of the tags. -/
private theorem pointwise_lift_paths_of_small {S : SortedSubstructure M₀}
    (Lin : LiftInputs S) (laws : OrdinaryRVProjectionLaws M₀)
    {k n : ℕ} (hpiece : PointwiseProjectedPathProperty (S := S) (k := k)) (hn : n ≤ k)
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S TupleGraph(U, Φ))
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ u ∈ U, ω u ≠ 0) (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S VolGraph(U, ω)) (hσ : isRVSet M₀ S VolGraph(V, σ))
    (hΓ : ∀ u ∈ U, unsignedValue O (ω u) =
      unsignedValue O (σ (Φ u)) * absGammaJacobian O u (Φ u)) (hdim : RVDimLT O U n) :
    PointwiseLiftPartition (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)
      (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ) Φ := by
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
      Section4.isoLift_paired_partition Lin laws hd hU hV hΦb hΦ hdim
    let B (i : Fin N × Fin M) := Φ '' A i
    have hAU (i) : A i ⊆ U := cover ▸ subset_iUnion A i
    have hBV (i) : B i ⊆ V := (hΦb.mapsTo.mono_left (hAU i)).image_subset
    have hΦi (i) := Section4.restrict_tuple_graph hΦ (hA i) (hAU i)
    have hB (i) : isRVSet M₀ S (B i) := isRVSet_image_of_graph (hΦi i)
    refine PointwiseLiftPartition.glue A hA hAU hB hBV disj cover fun i => ?_
    have hAi := fun u hu => hUnz u (hAU i hu)
    have hBi := fun v hv => hVnz v (hBV i hv)
    have hωi := Section4.restrict_volume_graph hω (hA i) (hAU i)
    have hσi := Section4.restrict_volume_graph hσ (hB i) (hBV i)
    have hωni := fun u hu => hωnz u (hAU i hu)
    have hσni := fun v hv => hσnz v (hBV i hv)
    have hΦbi : BijOn Φ (A i) (B i) := (hΦb.injOn.mono (hAU i)).bijOn_image
    obtain ⟨e, he⟩ := Section4.exists_coordinate_enumeration (p i.1)
    obtain ⟨f, hf⟩ := Section4.exists_coordinate_enumeration (q i.2)
    let j : Fin (k - d) := ⟨0, by omega⟩
    have hp' : InjOn (fun u => u ∘ e ∘ Sum.inl) (A i) := by
      simpa only [Function.comp_def, he] using (hinj i).1
    have hq' : InjOn (fun v => v ∘ f ∘ Sum.inl) (B i) := by
      simpa only [Function.comp_def, hf] using (hinj i).2
    obtain ⟨D, hD, hDA, hDd, hgood, htgt, hiso⟩ :=
      hpiece e f j (hA i) (hB i) hAi hBi hp' hq' hΦbi (hΦi i)
      hωni hσni hωi hσi (fun u hu => hΓ u (hAU i hu))
    have hDΦ := Section4.restrict_tuple_graph (hΦi i) hD hDA
    have hE := isRVSet_image_of_graph hDΦ
    have hEB : Φ '' D ⊆ B i := image_mono hDA
    have hgt : Φ '' (A i \ D) ⊆ B i := image_mono sdiff_subset
    refine PointwiseLiftPartition.cut hgood hD sdiff_subset hDA htgt hE hgt hEB
      disjoint_sdiff_left (sdiff_union_of_subset hDA) hiso ?_
    exact ih hd hD hE
      (fun u hu => hAi u (hDA hu)) (fun v hv => hBi v (hEB hv))
      (hΦbi.injOn.mono hDA).bijOn_image hDΦ
      (fun u hu => hωni u (hDA hu)) (fun v hv => hσni v (hEB hv))
      (Section4.restrict_volume_graph hωi hD hDA) (Section4.restrict_volume_graph hσi hE hEB)
      (fun u hu => hΓ u (hAU i (hDA hu))) hDd

/-- Lemma 4.24 for identity-labelled objects, using regular field paths and induction on
the dimension of their exceptional tags. -/
theorem pointwise_lift_paths_ofSet {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Pin : PreparationInputs S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀) (tsmooth : TorsorGenericSmoothness O M₀)
    (T : RVValueSection O)
    (separate : ∀ {J : Type} [Finite J] (D : Set (J → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (J → O.ValueGroupˣ) × (J → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    (hpiece : PointwiseProjectedPathProperty (S := S) (k := k))
    (hregular : PointwiseRegularPieceProperty (S := S) (k := k))
    (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    (ω σ : (Fin k → RV0 O) → RV0 O) (hωnz : ∀ u ∈ U, ω u ≠ 0) (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S VolGraph(U, ω)) (hσ : isRVSet M₀ S VolGraph(V, σ))
    (Fm : (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω).Hom
      (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)) :
    PointwiseLiftPartition (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)
      (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ) (Section4.rvHomMap Fm) := by
  classical
  let Φ : (Fin k → RV0 O) → Fin k → RV0 O := Section4.rvHomMap Fm
  have hΦU (u : U) : Φ u.val = (Fm.toEquiv u).val := Section4.rvHomMap_of_mem Fm u.property
  have hΦ := Section4.rvHomMap_graph Fm
  have hΦb := Section4.rvHomMap_bijOn Fm
  have hΓ (u : Fin k → RV0 O) (hu : u ∈ U) : unsignedValue O (ω u) =
      unsignedValue O (σ (Φ u)) * absGammaJacobian O u (Φ u) := by
    rw [hΦU ⟨u, hu⟩]
    exact Fm.everywhere ⟨u, hu⟩
  obtain ⟨g, hg, hrv, hgb⟩ :=
    Section4.exists_definable_lift Lin Pin.minusOne Pin.fieldTerms hU hV hUnz hVnz
      Fm.toEquiv Fm.definable
  have hgl (a : Fin k → K) (ha : rv O ∘ a ∈ U) := (hrv a ha).trans (hΦU ⟨_, ha⟩).symm
  obtain ⟨B, hB, hBk, hBJ⟩ :=
    Section4.MuRVObject.Hom.lift_jacobian laws tsmooth T separate rdi hF Fm g hg hrv
  obtain ⟨c, hc0, hc⟩ := Section4.exists_small_of_vfRegularity Idim.reg
  obtain ⟨X, hX, hXU, hXk, q, Q, hQ, _, hQdisj, hQcover, hpaths⟩ :=
    Section4.exists_regularPureUnary_lift_partition Idim Pin Lin laws hc0 hc hU hUnz hg hgb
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
  have hAΦ := Section4.restrict_tuple_graph hΦ hA hAU
  have hDΦ := Section4.restrict_tuple_graph hΦ hD hDU
  have hC : isRVSet M₀ S C := isRVSet_image_of_graph hAΦ
  have hD' : isRVSet M₀ S D' := isRVSet_image_of_graph hDΦ
  refine PointwiseLiftPartition.cut hA hD hAU hDU hC hD' hCV hDV
    disjoint_sdiff_left (sdiff_union_of_subset hDU) ?_ ?_
  swap
  · exact pointwise_lift_paths_of_small Lin laws hpiece le_rfl hD hD'
      (fun u hu => hUnz u (hDU hu)) (fun v hv => hVnz v (hDV hv))
      (hΦb.injOn.mono hDU).bijOn_image hDΦ
      (fun u hu => hωnz u (hDU hu)) (fun v hv => hσnz v (hDV hv))
      (Section4.restrict_volume_graph hω hD hDU) (Section4.restrict_volume_graph hσ hD' hDV)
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
  refine PointwiseLiftPartition.glue R hR hRA
    (fun i => isRVSet_image_of_graph (Section4.restrict_tuple_graph hAΦ (hR i) (hRA i))) hRC
    hRdisj hRcover fun i => ?_
  have hRU := (hRA i).trans hAU
  have hRV := (hRC i).trans hCV
  have hRiΦ := Section4.restrict_tuple_graph hΦ (hR i) hRU
  have hRi' := isRVSet_image_of_graph hRiΦ
  obtain ⟨P, hpath, he⟩ := hpaths i
  refine hregular (hR i) hRi'
    (fun u hu => hUnz u (hRU hu)) (fun v hv => hVnz v (hRV hv))
    (fun u hu => hωnz u (hRU hu)) (fun v hv => hσnz v (hRV hv))
    (Section4.restrict_volume_graph hω (hR i) hRU) (Section4.restrict_volume_graph hσ hRi' hRV)
    (hΦb.injOn.mono hRU).bijOn_image hRiΦ
    (Section4.bijOn_lift_image hΦb hgb hgl hRU) (fun a ha => hgl a (hRU ha))
    ?_ (hpath.mono fun _ ha => ha.1) (he.mono fun _ ha => ha.1)
  intro a ha J hJ
  obtain ⟨J₀, hJ₀, hJω⟩ := hBJ a (hRU ha) ha.2
  change ω (rv O ∘ a) = σ (Φ (rv O ∘ a)) * rv O J
  have hΦa : Φ (rv O ∘ a) = (Fm.toEquiv ⟨_, hRU ha⟩).val := hΦU ⟨_, hRU ha⟩
  rw [Section4.hasVFJacobianAt_unique hJ hJ₀, hΦa]
  exact hJω

end IntegrationTCVF.Section4
