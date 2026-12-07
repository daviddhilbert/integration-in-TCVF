module

public import TCVFSection4.PaperSpecialPrepared

import all TCVFSection4.RelativeProperSpecial
import all TCVFSection4.DiamondPreparation

/-!
# Relatively special covariant bijections and lifting in degree zero

Definition 4.21 tests special covariance on unary fibers over the base with the fixed
coordinates adjoined, allowing the initial regularization of Convention 4.7. The relative
chains record definability at each step. In degree zero,
Lemma 4.18 uses the identity on form graphs to obtain lifts with doubly bounded labels.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {n r r' : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" k ", " s "]" => ((Fin k → K) × (Fin s → RV0 O))
local notation "Base[" S ", " a "]" =>
  SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)
local notation "Fiber[" s ", " i ", " A ", " a "]" =>
  Set.ofPred (fun z : Pt[1, s] => (Fin.insertNth i (Prod.fst z 0) a, Prod.snd z) ∈ A)
local notation "FiberMap[" s ", " i ", " G ", " a "]" =>
  (fun z : Pt[1, s] => Prod.map (fun w (_ : Fin 1) => w i) _root_.id
    (G (Fin.insertNth i (Prod.fst z 0) a, Prod.snd z)))

/-- **Definition 4.21.** The map fixes the other field coordinates, and on every nonempty
unary fiber it is proper special covariant over the base with the fixed coordinates adjoined. -/
@[expose]
def IsRelativelyPaperProperSpecialOn {S : SortedSubstructure M₀}
    (i : Fin (n + 1)) (A : Set Pt[n + 1, r]) (G : Pt[n + 1, r] → Pt[n + 1, r']) : Prop :=
  Section4.RelativelyUnaryOn i A G ∧
    ∀ a ∈ (fun y : Pt[n + 1, r] => i.removeNth y.1) '' A,
      Section4.IsPaperProperSpecialCovariant Base[S, a] (fun _ _ => True)
        (Fiber[r, i, A, a]) (FiberMap[r, i, G, a])

/-- **Definition 4.21.** The map fixes the other field coordinates. On every nonempty unary
fiber it has a descending pseudo special certificate over the base with the fixed coordinates
adjoined, allowing the regularization of Convention 4.7 before the first centripetal step. -/
@[expose]
def IsRelativelyPaperPseudoSpecialOn {S : SortedSubstructure M₀}
    (i : Fin (n + 1)) (A : Set Pt[n + 1, r]) (G : Pt[n + 1, r] → Pt[n + 1, r']) : Prop :=
  Section4.RelativelyUnaryOn i A G ∧
    ∀ a ∈ (fun y : Pt[n + 1, r] => i.removeNth y.1) '' A,
      ∃ ℓ J', Section4.IsDescendingSpecialOfLength Base[S, a] .pseudo (fun _ _ => True) ℓ
        (Fiber[r, i, A, a]) (fun _ => Finset.univ) (FiberMap[r, i, G, a]) J'

/-- **Definition 4.8.** An alternating pseudo special chain gives a descending certificate with
the same length and live masks, by treating each lift and regularization as separate steps. -/
theorem IsLiftedSpecialChain.toDescendingPseudo {S : SortedSubstructure M₀}
    {ℓ : ℕ} {A : Set Pt[n + 1, r]}
    {J : Pt[n + 1, r] → Finset (Fin (n + 1))} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    {J' : Pt[n + 1, r'] → Finset (Fin (n + 1))}
    (h : Section4.IsLiftedSpecialChain S .pseudo ℓ A J f J') :
    Section4.IsDescendingSpecialOfLength S .pseudo (fun _ _ => True) ℓ A J f J' := by
  induction h with
  | nil A _ hA => exact .id A hA (fun _ _ => rfl)
  | @cons _ _ _ B _ g _ _ T hT hd hA hdesc J'' hmask ih =>
    have hlift : Section4.IsDescendingSpecialOfLength S .pseudo (fun _ _ => True) 1
        (g '' B) _ T.lift (J'' ∘ Section4.regularize O) :=
      .centripetal _ T hT hd hA trivial hdesc hmask
    have hreg : Section4.IsDescendingSpecialOfLength S .pseudo (fun _ _ => True) 0
        (T.lift '' (g '' B)) (J'' ∘ Section4.regularize O) (Section4.regularize O) J'' :=
      .regularize _ trivial (fun _ _ => rfl)
    simpa only [Nat.add_zero, Function.comp_assoc] using
      Section4.IsDescendingSpecialOfLength.comp ih
        (Section4.IsDescendingSpecialOfLength.comp hlift hreg)

private theorem liftedChain_congr_input_mask {S : SortedSubstructure M₀}
    {kind : Section4.SpecialKind} {ℓ : ℕ} {A : Set Pt[n + 1, r]}
    {J : Pt[n + 1, r] → Finset (Fin (n + 1))} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    {J' : Pt[n + 1, r'] → Finset (Fin (n + 1))}
    (h : Section4.IsLiftedSpecialChain S kind ℓ A J f J') :
    ∀ {I}, EqOn I J A → ∃ I', Section4.IsLiftedSpecialChain S kind ℓ A I f I' ∧
      EqOn I' J' (f '' A) := by
  induction h with
  | nil A _ hA =>
    intro I hI
    exact ⟨I, .nil A I hA, by simpa only [image_id] using hI⟩
  | cons _ T hT hd hA hdesc J'' hmask ih =>
    intro I hI
    obtain ⟨I', hi, he⟩ := ih hI
    refine ⟨J'', .cons hi T hT hd hA ⟨?_, ?_⟩ J'' ?_, fun _ _ => rfl⟩
    · intro y hy hl
      rw [he hy]
      exact hdesc.live_coord y hy hl
    · intro y hy z hz hl hm hu
      rw [he hy, he hz] at hm hu
      exact hdesc.focus_eq y hy z hz hl hm hu
    · intro y hy
      rw [he hy]
      exact hmask y hy

/-- **Definition 4.8.** A descending certificate with all field coordinates live at the
input agrees, up to RV recoding, with a paper special covariant map on the regularized source. -/
theorem IsDescendingSpecialOfLength.exists_paperSpecialCovariant {S : SortedSubstructure M₀}
    {kind : Section4.SpecialKind} {good : ∀ {s}, Centripetal O n s → Set Pt[n + 1, s] → Prop}
    {ℓ : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    {J' : Pt[n + 1, r'] → Finset (Fin (n + 1))}
    (hf : Section4.IsDescendingSpecialOfLength S kind (@good) ℓ A (fun _ => Finset.univ) f J') :
    ∃ (r'' : ℕ) (g : Pt[n + 1, n + 1 + r] → Pt[n + 1, r''])
      (ρ : ((Fin (n + 1) → RV0 O) × (Fin r'' → RV0 O)) → Fin r' → RV0 O),
      Section4.IsPaperSpecialCovariantOfLength S kind ℓ (Section4.regularize O '' A) g ∧
      ∀ z ∈ A, let y := g (Section4.regularize O z)
        f z = (y.1, ρ (polydiscRVMap O y)) := by
  obtain ⟨r'', J₀, g, J'', ρ, hg, he⟩ :=
    Section4.IsDescendingSpecialOfLength.exists_liftedChain hf
  have hJ₀ : EqOn (fun _ => Finset.univ) J₀ (Section4.regularize O '' A) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (he z hz).1.symm
  obtain ⟨Jg, hg', _⟩ := Section4.liftedChain_congr_input_mask hg hJ₀
  exact ⟨r'', g, ρ, ⟨Jg, hg'⟩, fun z hz => (he z hz).2.1⟩

/-- **Definition 4.21.** On each nonempty unary fiber, a relatively pseudo special map
agrees with an alternating pseudo special chain on the regularized fiber up to RV recoding. -/
theorem IsRelativelyPaperPseudoSpecialOn.exists_fiber_liftedChain {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A : Set Pt[n + 1, r]} {G : Pt[n + 1, r] → Pt[n + 1, r']}
    (hG : Section4.IsRelativelyPaperPseudoSpecialOn (S := S) i A G)
    {a : Fin n → K} (ha : a ∈ (fun y : Pt[n + 1, r] => i.removeNth y.1) '' A) :
    ∃ (r'' : ℕ) (g : Pt[1, 1 + r] → Pt[1, r''])
      (ρ : ((Fin 1 → RV0 O) × (Fin r'' → RV0 O)) → Fin r' → RV0 O),
      Section4.IsPaperSpecialCovariant Base[S, a] .pseudo
        (Section4.regularize O '' Fiber[r, i, A, a]) g ∧
      ∀ z ∈ Fiber[r, i, A, a],
        let y := g (Section4.regularize O z)
        FiberMap[r, i, G, a] z = (y.1, ρ (polydiscRVMap O y)) := by
  obtain ⟨ℓ, _, hf⟩ := hG.2 a ha
  obtain ⟨r'', g, ρ, hg, he⟩ :=
    Section4.IsDescendingSpecialOfLength.exists_paperSpecialCovariant hf
  exact ⟨r'', g, ρ, ⟨ℓ, hg⟩, he⟩

set_option linter.unusedVariables false in
private theorem fiber_eq_of_saturated {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A B : Set Pt[n + 1, r]}
    (hBA : B ⊆ A)
    (hB : ∀ x ∈ A, ∀ y ∈ B, i.removeNth x.1 = i.removeNth y.1 → x ∈ B)
    {a : Fin n → K} (ha : a ∈ (fun y : Pt[n + 1, r] => i.removeNth y.1) '' B) :
    (Fiber[r, i, B, a]) = (Fiber[r, i, A, a]) := by
  obtain ⟨y, hy, hya⟩ := ha
  ext z
  refine ⟨fun hz => hBA hz, fun hz => hB (i.insertNth (Prod.fst z 0) a, Prod.snd z) hz y hy ?_⟩
  simpa only [Fin.removeNth_insertNth] using hya.symm

set_option linter.unusedVariables false in
private theorem fiberMap_id {S : SortedSubstructure M₀} (i : Fin (n + 1)) (a : Fin n → K) :
    FiberMap[r, i, (_root_.id : Pt[n + 1, r] → Pt[n + 1, r]), a] = _root_.id := by
  funext z
  refine Prod.ext (funext fun j => ?_) rfl
  rw [Fin.fin_one_eq_zero j]
  simp

/-- **Definition 4.21.** A relatively proper special covariant map fixes the other coordinates. -/
theorem IsRelativelyPaperProperSpecialOn.relativelyUnaryOn {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A : Set Pt[n + 1, r]} {G : Pt[n + 1, r] → Pt[n + 1, r']}
    (hG : Section4.IsRelativelyPaperProperSpecialOn (S := S) i A G) :
    Section4.RelativelyUnaryOn i A G :=
  hG.1

/-- **Definition 4.21.** The identity is relatively proper special on admissible proper domains. -/
theorem IsRelativelyPaperProperSpecialOn.id {S : SortedSubstructure M₀}
    (i : Fin (n + 1)) {A : Set Pt[n + 1, r]} (hA : Section4.SpecialKind.Domain O .proper A) :
    Section4.IsRelativelyPaperProperSpecialOn (S := S) i A _root_.id := by
  refine ⟨fun _ _ _ _ => rfl, fun a _ => ?_⟩
  rw [Section4.fiberMap_id (S := S)]
  exact .special (.id _ (Section4.specialKind_domain_unaryFiber (S := S) i hA a) (fun _ _ => rfl))

/-- **Definition 4.21.** Relative proper special covariance restricts to unions of whole fibers. -/
theorem IsRelativelyPaperProperSpecialOn.restrict {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A B : Set Pt[n + 1, r]} {G : Pt[n + 1, r] → Pt[n + 1, r']}
    (hG : Section4.IsRelativelyPaperProperSpecialOn (S := S) i A G) (hBA : B ⊆ A)
    (hB : ∀ x ∈ A, ∀ y ∈ B, i.removeNth x.1 = i.removeNth y.1 → x ∈ B) :
    Section4.IsRelativelyPaperProperSpecialOn (S := S) i B G := by
  refine ⟨fun x hx => hG.1 x (hBA hx), fun a ha => ?_⟩
  rw [Section4.fiber_eq_of_saturated (S := S) hBA hB ha]
  exact hG.2 a (image_mono hBA ha)

/-- **Definition 4.21.** A relatively pseudo special covariant map fixes the other coordinates. -/
theorem IsRelativelyPaperPseudoSpecialOn.relativelyUnaryOn {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A : Set Pt[n + 1, r]} {G : Pt[n + 1, r] → Pt[n + 1, r']}
    (hG : Section4.IsRelativelyPaperPseudoSpecialOn (S := S) i A G) :
    Section4.RelativelyUnaryOn i A G :=
  hG.1

/-- **Definition 4.21.** The identity is relatively pseudo special on every source. -/
theorem IsRelativelyPaperPseudoSpecialOn.id {S : SortedSubstructure M₀}
    (i : Fin (n + 1)) (A : Set Pt[n + 1, r]) :
    Section4.IsRelativelyPaperPseudoSpecialOn (S := S) i A _root_.id := by
  refine ⟨fun _ _ _ _ => rfl, fun a _ => ?_⟩
  rw [Section4.fiberMap_id (S := S)]
  exact ⟨0, _, .id _ trivial (fun _ _ => rfl)⟩

/-- **Definition 4.21.** Relative pseudo special covariance restricts to unions of whole fibers. -/
theorem IsRelativelyPaperPseudoSpecialOn.restrict {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A B : Set Pt[n + 1, r]} {G : Pt[n + 1, r] → Pt[n + 1, r']}
    (hG : Section4.IsRelativelyPaperPseudoSpecialOn (S := S) i A G) (hBA : B ⊆ A)
    (hB : ∀ x ∈ A, ∀ y ∈ B, i.removeNth x.1 = i.removeNth y.1 → x ∈ B) :
    Section4.IsRelativelyPaperPseudoSpecialOn (S := S) i B G := by
  refine ⟨fun x hx => hG.1 x (hBA hx), fun a ha => ?_⟩
  rw [Section4.fiber_eq_of_saturated (S := S) hBA hB ha]
  exact hG.2 a (image_mono hBA ha)

/-- **Definition 4.21.** A finite chain of definable relatively special covariant steps, of the
chosen kind, with each step acting on the image of the preceding map. -/
inductive IsRelativelyPaperSpecialChain {S : SortedSubstructure M₀} {n : ℕ}
    (kind : Section4.SpecialKind) :
    {r r' : ℕ} → (A : Set Pt[n + 1, r]) → (Pt[n + 1, r] → Pt[n + 1, r']) → Prop
  /-- The empty composition. -/
  | nil {r : ℕ} (A : Set Pt[n + 1, r]) : IsRelativelyPaperSpecialChain (S := S) kind A _root_.id
  /-- One definable relatively special covariant map. -/
  | step {r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
      (i : Fin (n + 1))
      (hf : match kind with
        | .proper => Section4.IsRelativelyPaperProperSpecialOn (S := S) i A f
        | .pseudo => Section4.IsRelativelyPaperPseudoSpecialOn (S := S) i A f)
      (hgraph : MixedPred (J := L) S (Section4.GraphOn A f)) :
      IsRelativelyPaperSpecialChain (S := S) kind A f
  /-- Compose along the successive images. -/
  | comp {r r' r'' : ℕ} {A : Set Pt[n + 1, r]}
      {f : Pt[n + 1, r] → Pt[n + 1, r']} {g : Pt[n + 1, r'] → Pt[n + 1, r'']}
      (hf : IsRelativelyPaperSpecialChain (S := S) kind A f)
      (hg : IsRelativelyPaperSpecialChain (S := S) kind (f '' A) g) :
      IsRelativelyPaperSpecialChain (S := S) kind A (g ∘ f)
  /-- Agreement on the source preserves the composite. -/
  | congr {r r' : ℕ} {A : Set Pt[n + 1, r]} {f g : Pt[n + 1, r] → Pt[n + 1, r']}
      (hf : IsRelativelyPaperSpecialChain (S := S) kind A f) (he : EqOn f g A) :
      IsRelativelyPaperSpecialChain (S := S) kind A g

/-- **Definition 4.21.** A finite chain of definable relatively proper special covariant steps. -/
@[expose]
def IsRelativelyPaperProperSpecialChain {S : SortedSubstructure M₀}
    (A : Set Pt[n + 1, r]) (f : Pt[n + 1, r] → Pt[n + 1, r']) : Prop :=
  Section4.IsRelativelyPaperSpecialChain (S := S) .proper A f

/-- **Definition 4.21.** A finite chain of definable relatively pseudo special covariant steps. -/
@[expose]
def IsRelativelyPaperPseudoSpecialChain {S : SortedSubstructure M₀}
    (A : Set Pt[n + 1, r]) (f : Pt[n + 1, r] → Pt[n + 1, r']) : Prop :=
  Section4.IsRelativelyPaperSpecialChain (S := S) .pseudo A f


section DegreeZero

variable {F : OrderedFieldTerms L}

set_option linter.unusedVariables false in
/-- **Definition 4.8.** A special covariant bijection in degree zero is the identity on its
source, since there are no field coordinates to move or regularize. -/
@[expose]
def IsPaperSpecialCovariantZero {S : SortedSubstructure M₀}
    (A : Set Pt[0, r]) (f : Pt[0, r] → Pt[0, r]) : Prop :=
  EqOn f _root_.id A

/-- **Lemma 4.18, the proper part in degree zero.** The identity on the form-graph hull takes
each piece to a doubly bounded RV-pullback. The induced morphisms to doubly bounded lifts read
the output RV-coordinates from the form-graph labels and preserve the diamond classes. -/
theorem MuVFObject.exists_proper_lift_pieces_map_zero
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (𝒜 : MuVFObject M₀ S 0) {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier)
    (_hdisj : Pairwise (Function.onFun Disjoint D))
    (hprop : ∀ i, Section4.MuVFObject.IsProperInvariantObject
      (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i))) :
    let T : Pt[0, 𝒜.rvArity + 1] → Pt[0, 𝒜.rvArity + 1] := _root_.id
    Section4.IsPaperSpecialCovariantZero (S := S)
      (rvHull O (fromSorted (Section4.MuVFObject.formGraphObject 𝒜).carrier)) T ∧
    ∀ i, let Ai := Section4.formGraph (Section4.MuVFObject.formExt 𝒜) '' fromSorted (D i)
      Section4.IsPaperSpecialCovariantZero (S := S) Ai T ∧ rvHull O (T '' Ai) = T '' Ai ∧
      IsDoublyBoundedVF O (Prod.fst '' (T '' Ai)) ∧
      IsDoublyBoundedRV O (Prod.snd '' (T '' Ai)) ∧
      ∃ (U : MuRVObject M₀ S 0) (hU : MuRVObject.IsDoublyBounded U)
        (hc : IsDoublyBoundedRV O U.carrier)
        (Φ : (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
          (Section4.MuRVObject.lift U))
        (g : (Fin 0 → RV0 O) × (Fin (𝒜.rvArity + 1) → RV0 O) → (Fin U.arity → RV0 O)),
        (∀ x (hx : x ∈ Φ.toEssential.domain),
          (Φ.toEssential.equiv ⟨x, hx⟩).val .vf =
            (T (Section4.formGraph (Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv))).1 ∧
          (Φ.toEssential.equiv ⟨x, hx⟩).val .rv =
            g (GeneralizedEuler.Section5.preparationLabel
              (T (Section4.formGraph (Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv))))) ∧
        (muVFDiamondLevels O L P S).lpcls ⟨_, hprop i⟩ =
          (muVFDiamondLevels O L P S).lpcls
            ⟨Section4.MuRVObject.lift U,
              Section4.MuRVObject.isProperInvariantObject_lift I U hU hc⟩ := by
  refine ⟨fun _ _ => rfl, fun i => ?_⟩
  let A := IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)
  let G := Section4.MuVFObject.formGraphObject A
  let B : Set Pt[0, 𝒜.rvArity + 1] := fromSorted G.carrier
  let j : Fin (𝒜.rvArity + 1) := Fin.last 𝒜.rvArity
  have hgraph (x : Pt[0, 𝒜.rvArity]) (hx : x ∈ fromSorted (D i)) :
      Section4.formGraph (Section4.MuVFObject.formExt A) x =
        Section4.formGraph (Section4.MuVFObject.formExt 𝒜) x := by
    obtain ⟨a, t⟩ := x
    have he := (Section4.MuVFObject.formExt_of_mem A hx).trans
      (Section4.MuVFObject.formExt_of_mem 𝒜 (hDA i hx)).symm
    exact congrArg (fun w => (a, Fin.snoc (α := fun _ => RV0 O) t w)) he
  have hB : B = Section4.formGraph (Section4.MuVFObject.formExt 𝒜) '' fromSorted (D i) :=
    EqOn.image_eq hgraph
  dsimp only
  rw [← hB, image_id]
  have hBdef : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B) :=
    Section4.mixedPred_of_sorted Section4.mem_fromSorted_iff G.definable
  have hBi : Section4.IsProperInvariant O B :=
    Section4.IsProperInvariantPair.isProperInvariant_formGraph I (hprop i)
  have hBfin : ∀ a, {t | (a, t) ∈ B}.Finite :=
    Section4.finiteTagFibers_fromSorted G.finiteFibers
  have hBnz : ∀ x ∈ B, x.2 j ≠ 0 := fun x hx => G.form_ne_zero ⟨mixedPoint x.1 x.2, hx⟩
  have hpb : rvHull O B = B := by
    refine le_antisymm (fun x hx => ?_) (subset_rvHull O _)
    obtain ⟨y, hy, he⟩ := hx
    have ht : (polydiscRVMap O y).2 = (polydiscRVMap O x).2 := congrArg Prod.snd he
    exact (Prod.ext (Subsingleton.elim y.1 x.1) ht) ▸ hy
  have hdb : IsDoublyBoundedVF O (Prod.fst '' B) :=
    (isDoublyBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ p => Fin.elim0 p⟩
  refine ⟨fun _ _ => rfl, hpb, hdb, hBi.doublyBounded, ?_⟩
  obtain ⟨U, hU, hc, iso, g, hiso, hcls⟩ :=
    Section4.prepFormedObject_lift I Idim hBdef hBfin j hBnz hBi hpb hdb
  let Φ := MuVFObject.Hom.comp Idim (Section4.MuVFObject.formGraphHom Idim A) iso
  refine ⟨U, hU, hc, Φ, g, ?_, ?_⟩
  · intro x hx
    let y := Section4.formGraph (Section4.MuVFObject.formExt A) (x .vf, x .rv)
    have hy : mixedPoint y.1 y.2 ∈ iso.toEssential.domain := hx.2
    have he : (Φ.toEssential.equiv ⟨x, hx⟩).val =
        mixedPoint y.1 (g (GeneralizedEuler.Section5.preparationLabel y)) := hiso _ hy
    have hx' := (Section4.mem_fromSorted_iff x).mp (Φ.toEssential.domain_subset hx)
    have hy' := hgraph (x .vf, x .rv) hx'
    rw [he, ← hy']
    exact ⟨rfl, rfl⟩
  · exact (GradedScissors.lpcls_eq_of_iso (C := muVFDiamondLevels O L P S)
      ⟨Section4.formGraphDiamond I A (hprop i)⟩).trans hcls

end DegreeZero

section ProperDecomposition

private theorem special_eqOn_id_of_arity {S : SortedSubstructure M₀}
    {kind : Section4.SpecialKind} {ℓ : ℕ}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : Section4.IsSpecialCovariantOfLength S kind ℓ A f) (hr : r' = r) :
    EqOn f (fun x => (x.1, x.2 ∘ Fin.cast hr)) A := by
  induction h with
  | id => exact fun _ _ => rfl
  | regularize => omega
  | centripetal => omega
  | @comp _ _ a b c B g k hg hk ihg ihk =>
    have hb := Section4.specialCovariantOfLength_arity_mono hg
    have hc := Section4.specialCovariantOfLength_arity_mono hk
    have he : b = a := by omega
    subst c
    subst b
    exact fun x hx => (ihk rfl (mem_image_of_mem g hx)).trans (ihg rfl hx)
  | congr _ he ih => exact fun x hx => (he hx).symm.trans (ih hr hx)

set_option linter.unusedVariables false in
private theorem centripetal_descends_all_live {S : SortedSubstructure M₀}
    (T : Centripetal O n r) (A : Set Pt[n + 1, r]) :
    Section4.Centripetal.DescendsOn T A (fun _ => Finset.univ) := by
  refine ⟨fun _ _ _ => Finset.mem_univ _, fun y _ z _ _ _ he => ?_⟩
  have hf := funext fun j => Section4.coord_eq_of_unliftPoint he (Finset.mem_univ j)
  rw [Prod.ext hf (Section4.snd_eq_of_unliftPoint he)]

private theorem unary_direct_special {S : SortedSubstructure M₀} {ℓ : ℕ}
    {kind : Section4.SpecialKind}
    {A : Set Pt[1, r]} {f : Pt[1, r] → Pt[1, r']}
    (h : Section4.IsSpecialCovariantOfLength S kind ℓ A f) (hr : r' ≤ r + 1) :
    ∃ m J', Section4.IsDescendingSpecialOfLength S kind (fun _ _ => True)
      m A (fun _ => Finset.univ) f J' := by
  classical
  induction h with
  | id A hA => exact ⟨0, fun _ => Finset.univ, .id A hA (fun _ _ => rfl)⟩
  | regularize A hA => exact ⟨0, fun _ => Finset.univ, .regularize A hA (fun _ _ => rfl)⟩
  | @centripetal s B T hT hd hB =>
    let J' (z : Pt[1, s + 1]) : Finset (Fin 1) :=
      if z.2 (Fin.last s) = rv O 2 then ∅ else Finset.univ
    refine ⟨1, J', .centripetal B T hT hd hB trivial
      (Section4.centripetal_descends_all_live (S := S) T B) ?_⟩
    intro y _
    simp only [J', Section4.Centripetal.lift, Fin.snoc_last]
    by_cases hc : T.Collapsed y
    · simp [hc, Fin.fin_one_eq_zero T.coord]
    · simp only [hc, ite_false, Ne.symm (Section4.rv_two_ne_rv_one O)]
  | @comp _ _ a b c B g k hg hk ihg ihk =>
    have hab := Section4.specialCovariantOfLength_arity_mono hg
    have hbc := Section4.specialCovariantOfLength_arity_mono hk
    by_cases he : b = a
    · subst b
      have hgm : EqOn g _root_.id B := Section4.special_eqOn_id_of_arity hg rfl
      have hIm : g '' B = B := hgm.image_eq.trans (image_id B)
      obtain ⟨m, J', hJ⟩ := ihk hr
      rw [hIm] at hJ
      exact ⟨m, J', .congr hJ (fun x hx => congrArg k (hgm hx).symm) (fun x hx =>
        congrArg (J' ∘ k) (hgm hx))⟩
    · have hc : c = b := by omega
      subst c
      have hkm : EqOn k _root_.id (g '' B) := Section4.special_eqOn_id_of_arity hk rfl
      obtain ⟨m, J', hJ⟩ := ihg hr
      exact ⟨m, J', .congr hJ (fun x hx => (hkm (mem_image_of_mem g hx)).symm) (fun x hx =>
        congrArg J' (hkm (mem_image_of_mem g hx)))⟩
  | congr _ he ih =>
    obtain ⟨m, J', hJ⟩ := ih hr
    exact ⟨m, J', .congr hJ he (fun x hx => congrArg J' (he hx).symm)⟩

private theorem unary_direct_step {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A : Set Pt[n + 1, r]} {g : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : Section4.IsRelativelySpecialCovariantOn (S := S) .proper i A g) (hr : r' ≤ r + 1) :
    Section4.IsRelativelyPaperProperSpecialOn (S := S) i A g := by
  refine ⟨h.1, fun a ha => ?_⟩
  obtain ⟨_, hlen⟩ := h.2 a ha
  obtain ⟨_, _, hd⟩ := Section4.unary_direct_special hlen hr
  exact .special hd

private theorem unary_direct_pseudo_step {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A : Set Pt[n + 1, r]} {g : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : Section4.IsRelativelySpecialCovariantOn (S := S) .pseudo i A g) (hr : r' ≤ r + 1) :
    Section4.IsRelativelyPaperPseudoSpecialOn (S := S) i A g := by
  refine ⟨h.1, fun a ha => ?_⟩
  obtain ⟨_, hlen⟩ := h.2 a ha
  exact Section4.unary_direct_special hlen hr

private theorem paper_relative_castArity {S : SortedSubstructure M₀}
    {kind : Section4.SpecialKind}
    {a b : ℕ} {A : Set Pt[n + 1, r]} {u : Pt[n + 1, r] → Pt[n + 1, a]}
    (hab : a = b) (hu : Section4.IsRelativelyPaperSpecialChain (S := S) kind A u) :
    Section4.IsRelativelyPaperSpecialChain (S := S) kind A
      (fun x => ((u x).1, (u x).2 ∘ Fin.cast hab.symm)) := by
  subst b
  exact .congr hu (fun _ _ => rfl)

private theorem paper_regularizeSelected_chain {S : SortedSubstructure M₀} {k : ℕ}
    {kind : Section4.SpecialKind}
    (p : Fin k → Fin (n + 1)) {A : Set Pt[n + 1, r]}
    (hA : Section4.SpecialKind.Domain O kind A)
    (hAdef : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    Section4.IsRelativelyPaperSpecialChain (S := S) kind A
      (Section4.regularizeSelected (S := S) p) := by
  induction k generalizing r with
  | zero =>
    refine .congr (Section4.paper_relative_castArity (Nat.zero_add r).symm (.nil A)) ?_
    exact fun x _ => Prod.ext rfl
      (Fin.append_left_nil (fun j : Fin 0 => rv O (x.1 (p j))) x.2 rfl).symm
  | succ k ih =>
    let q : Fin k → Fin (n + 1) := p ∘ Fin.succ
    let f := Section4.regularizeSelected (S := S) q (r := r)
    let g := Section4.regularizeSelected (S := S) (fun _ : Fin 1 => p 0) (r := k + r)
    have hf := ih q hA hAdef
    have hDom : kind.Domain O (f '' A) := by
      cases kind with
      | proper => exact Section4.regularizeSelected_domain (S := S) q hA
      | pseudo => trivial
    have hi := Section4.regularizeOne_relative (S := S) (p 0) hDom
    have hg : Section4.IsRelativelyPaperSpecialChain (S := S) kind (f '' A) g := by
      refine .step (p 0) ?_ (Section4.mixedPred_regularizeSelected_graph _
        (Section4.mixedPred_image (Section4.mixedPred_regularizeSelected_graph q hAdef)))
      cases kind with
      | proper => exact Section4.unary_direct_step hi (by omega)
      | pseudo => exact Section4.unary_direct_pseudo_step hi (by omega)
    have he : 1 + (k + r) = k + 1 + r := by omega
    exact .congr (Section4.paper_relative_castArity he (.comp hf hg))
      (fun x _ => Prod.ext rfl (Section4.regularizeSelected_succ (S := S) p he x))

private theorem paper_proper_direct_chain {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {ℓ : ℕ}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (hf : Section4.IsSpecialCovariantOfLength S .proper ℓ A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    Section4.IsRelativelyPaperProperSpecialChain (S := S) A f := by
  induction hf with
  | id A _ => exact .nil A
  | regularize _ hDom =>
    exact Section4.paper_regularizeSelected_chain (kind := .proper) _root_.id hDom hA
  | centripetal _ T hT hd hDom =>
    exact .step T.coord
      (Section4.unary_direct_step (Section4.centripetal_relativelySpecial hT hd hA) (by omega))
      (Section4.IsSpecialCovariant.mixedPred_graph hF
        (Section4.IsSpecialCovariant.centripetal _ T hT hd hDom) hA)
  | comp hf _ ihf ihg =>
    exact .comp (ihf hA) (ihg (Section4.mixedPred_image
      (Section4.IsSpecialCovariant.mixedPred_graph hF ⟨_, hf⟩ hA)))
  | congr _ he ih => exact .congr (ih hA) he

/-- **Definition 4.21.** A descending proper chain on a definable source is a finite composite
of definable relatively proper special covariant steps. Each unary lift starts all-live on
its fiber, where equality of unlifted points implies equality of the input points. -/
theorem IsDescendingSpecialOfLength.exists_relativelyPaperProperSpecialChain
    {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {good : ∀ {s}, Centripetal O n s → Set Pt[n + 1, s] → Prop}
    {ℓ : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    {J : Pt[n + 1, r] → Finset (Fin (n + 1))} {J' : Pt[n + 1, r'] → Finset (Fin (n + 1))}
    (hf : Section4.IsDescendingSpecialOfLength S .proper (@good) ℓ A J f J')
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    Section4.IsRelativelyPaperProperSpecialChain (S := S) A f :=
  Section4.paper_proper_direct_chain hF (Section4.IsDescendingSpecialOfLength.toOfLength hf) hA

end ProperDecomposition

section ProperPreparation

private theorem special_preserves_zero {S : SortedSubstructure M₀}
    {kind : Section4.SpecialKind} {ℓ : ℕ}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : Section4.IsSpecialCovariantOfLength S kind ℓ A f) :
    ∀ x ∈ A, ∀ j, x.1 j = 0 → (f x).1 j = 0 := by
  classical
  induction h with
  | id | regularize => exact fun _ _ _ e => e
  | centripetal _ T hT _ _ =>
    intro x hx j hj
    by_cases hi : j = T.coord
    · subst j
      by_cases hl : T.InLocus x
      · have hf : T.focus x = 0 := by
          apply (rv_eq_zero_iff O).mp
          rw [hT.focus_rv _ hx hl, hj, map_zero]
        simp [Section4.Centripetal.lift, hj, hf]
      · have hc : ¬ T.Collapsed x := fun h => hl h.1
        simp [Section4.Centripetal.lift, hl, hc, hj]
    · simpa only [Section4.Centripetal.lift, Function.update_of_ne hi] using hj
  | comp _ _ ihf ihg =>
    exact fun x hx j hzero => ihg _ (mem_image_of_mem _ hx) j (ihf x hx j hzero)
  | congr _ he ih =>
    exact fun x hx j hzero => by rw [← he hx]; exact ih x hx j hzero

local notation "Support[" v "]" => Finset.univ.filter (fun j => v j ≠ 0)

private theorem relatively_proper_support_bound {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : Section4.IsRelativelyPaperProperSpecialOn (S := S) i A f) :
    ∀ x ∈ A, 2 * (Support[(f x).1]).card + r ≤ 2 * (Support[x.1]).card + r' := by
  classical
  intro x hx
  let a := i.removeNth x.1
  let z : Pt[1, r] := (fun _ => x.1 i, x.2)
  have hv : i.insertNth (z.1 0) a = x.1 := by
    simp only [z, a, Fin.insertNth_removeNth, Function.update_eq_self]
  have hz : z ∈ (Fiber[r, i, A, a]) := by
    change (i.insertNth (z.1 0) a, z.2) ∈ A
    rwa [hv]
  have hf := h.2 a (mem_image_of_mem _ hx)
  cases hf with
  | special hd =>
    have hm := Section4.IsDescendingSpecialOfLength.toOfLength hd
    have hr := Section4.specialCovariantOfLength_arity_mono hm
    have hsub : Support[(f x).1] ⊆ Support[x.1] := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro hzero
      apply hj
      by_cases hi : j = i
      · subst j
        have he := Section4.special_preserves_zero hm z hz 0 hzero
        change (f (i.insertNth (z.1 0) a, z.2)).1 i = 0 at he
        rwa [hv] at he
      · rw [h.1 x hx j hi, hzero]
    have hc := Finset.card_le_card hsub
    omega
  | prepared _ hd _ =>
    have hr := Section4.specialCovariantOfLength_arity_mono
      (Section4.IsDescendingSpecialOfLength.toOfLength hd)
    have hsub : Support[(f x).1] ⊆ insert i (Support[x.1]) := by
      intro j hj
      by_cases hi : j = i
      · exact Finset.mem_insert.mpr (Or.inl hi)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, h.1 x hx j hi] using hj
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

/-- **Definition 4.21 and Remark 4.9.** Along a relatively proper special chain, each net
increase in the number of nonzero field coordinates requires two additional RV slots. -/
theorem IsRelativelyPaperProperSpecialChain.support_bound {S : SortedSubstructure M₀}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : Section4.IsRelativelyPaperProperSpecialChain (S := S) A f) :
    ∀ x ∈ A, 2 * (Support[(f x).1]).card + r ≤ 2 * (Support[x.1]).card + r' := by
  classical
  induction h with
  | nil => exact fun _ _ => le_rfl
  | step _ hf _ => exact Section4.relatively_proper_support_bound hf
  | comp _ _ ihf ihg =>
    intro x hx
    have ha := ihf _ hx
    have hb := ihg _ (mem_image_of_mem _ hx)
    dsimp only [Function.comp_apply]
    omega
  | congr _ he ih => exact fun x hx => by rw [← he hx]; exact ih _ hx

/-- **Remark 4.9 and Definition 4.21.** A preparation on two field coordinates whose source
contains the origin has a proper special certificate. Its three added RV slots rule out
a relative proper chain with the same output. -/
theorem partitionPreparation_two_no_relativelyPaperProperSpecialChain
    {S : SortedSubstructure M₀} {N : ℕ} {A : Set Pt[2, r]}
    (D : Section4.ProperPreparationPartition (S := S) A N)
    {t : Fin r → RV0 O} (ht : ((fun _ => 0), t) ∈ A) :
    Section4.IsPaperProperSpecialCovariant S (fun _ _ => True) A
      (Section4.partitionPreparation D) ∧
    ¬ Section4.IsRelativelyPaperProperSpecialChain (S := S) A (Section4.partitionPreparation D) :=
  by
    classical
    obtain ⟨hi, hvf⟩ := Section4.partitionPreparation_image_bounds D
    refine ⟨.prepared D (.id _ ⟨hi, hvf, hi.doublyBounded⟩ (fun _ _ => rfl)) (fun _ _ => rfl),
      fun h => ?_⟩
    obtain ⟨i, hpiece⟩ := mem_iUnion.mp (D.cover.symm ▸ ht)
    have hvalue : (0 : O.ValueGroup) < O.valuation (D.point i) :=
      zero_lt_iff.mpr ((map_ne_zero _).mpr (D.point_ne_zero i))
    have hcount := Section4.IsRelativelyPaperProperSpecialChain.support_bound h _ ht
    rw [Section4.partitionPreparation_piece_eq D hpiece] at hcount
    have hbefore : Support[(fun _ : Fin 2 => (0 : K))] = ∅ := by ext j; simp
    have hafter : Support[(fun _ : Fin 2 => D.point i)] = Finset.univ := by
      ext j
      simp [D.point_ne_zero i]
    change 2 * (Support[(Section4.boundedPreparation O (D.point i)
      ((fun _ => 0), t)).1]).card + r ≤
        2 * (Support[(fun _ : Fin 2 => (0 : K))]).card + _ at hcount
    simp only [Section4.boundedPreparation, map_zero, hvalue, ite_true, zero_add,
      hbefore, hafter, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hcount
    omega

end ProperPreparation

section PseudoDecomposition

/-- **Definition 4.8.** Each paired lift and regularization adds one RV slot for the clause
and one for every field coordinate. -/
theorem IsLiftedSpecialChain.rvArity {S : SortedSubstructure M₀}
    {kind : Section4.SpecialKind} {ℓ : ℕ} {A : Set Pt[n + 1, r]}
    {f : Pt[n + 1, r] → Pt[n + 1, r']}
    {J : Pt[n + 1, r] → Finset (Fin (n + 1))} {J' : Pt[n + 1, r'] → Finset (Fin (n + 1))}
    (h : Section4.IsLiftedSpecialChain S kind ℓ A J f J') :
    r' = r + (n + 2) * ℓ := by
  induction h with
  | nil => simp
  | cons _ _ _ _ _ _ _ _ ih => rw [Nat.mul_succ]; omega

/-- **Definition 4.21.** A relatively pseudo special chain on a nonempty source can only
increase the number of RV coordinates. -/
theorem IsRelativelyPaperPseudoSpecialChain.rvArity_mono {S : SortedSubstructure M₀}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : Section4.IsRelativelyPaperPseudoSpecialChain (S := S) A f) (hA : A.Nonempty) :
    r ≤ r' := by
  induction h with
  | nil => exact le_rfl
  | step i h _ =>
    obtain ⟨x, hx⟩ := hA
    obtain ⟨_, _, hl⟩ := h.2 _ (mem_image_of_mem (fun y => i.removeNth y.1) hx)
    exact Section4.specialCovariantOfLength_arity_mono
      (Section4.IsDescendingSpecialOfLength.toOfLength hl)
  | comp _ _ ihf ihg => exact (ihf hA).trans (ihg (hA.image _))
  | congr _ _ ih => exact ih hA

/-- **Definition 4.21.** For a unary source with one RV coordinate, the identity on its
regularization can be recoded to drop that coordinate, even on a singleton. The resulting
map has no descending pseudo special certificate because RV arity cannot decrease. -/
theorem exists_unaryPseudo_recode_without_descending {S : SortedSubstructure M₀}
    (z : Pt[1, 1]) :
    let A : Set Pt[1, 1] := {z}
    let f : Pt[1, 1] → Pt[1, 0] := fun x => (x.1, Fin.elim0)
    (∃ (s : ℕ) (g : Pt[1, 2] → Pt[1, s])
      (ρ : ((Fin 1 → RV0 O) × (Fin s → RV0 O)) → Fin 0 → RV0 O),
      Section4.IsPaperSpecialCovariant S .pseudo (Section4.regularize O '' A) g ∧
      ∀ x ∈ A, f x =
        ((g (Section4.regularize O x)).1, ρ (polydiscRVMap O (g (Section4.regularize O x))))) ∧
    ¬ ∃ ℓ J', Section4.IsDescendingSpecialOfLength S .pseudo (fun _ _ => True)
      ℓ A (fun _ => Finset.univ) f J' := by
  refine ⟨⟨2, _root_.id, fun _ => Fin.elim0, ⟨0, _, .nil _ _ trivial⟩, ?_⟩, ?_⟩
  · exact fun _ _ => rfl
  · rintro ⟨_, _, h⟩
    exact Nat.not_succ_le_zero 0 (Section4.specialCovariantOfLength_arity_mono
      (Section4.IsDescendingSpecialOfLength.toOfLength h))

private theorem paper_pseudo_direct_chain {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {ℓ : ℕ}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (hf : Section4.IsSpecialCovariantOfLength S .pseudo ℓ A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    Section4.IsRelativelyPaperPseudoSpecialChain (S := S) A f := by
  induction hf with
  | id A _ => exact .nil A
  | regularize _ hDom =>
    exact Section4.paper_regularizeSelected_chain (kind := .pseudo) _root_.id hDom hA
  | centripetal _ T hT hd hDom =>
    exact .step T.coord
      (Section4.unary_direct_pseudo_step (Section4.centripetal_relativelySpecial hT hd hA) le_rfl)
      (Section4.IsSpecialCovariant.mixedPred_graph hF
        (Section4.IsSpecialCovariant.centripetal _ T hT hd hDom) hA)
  | comp hf _ ihf ihg =>
    exact .comp (ihf hA) (ihg (Section4.mixedPred_image
      (Section4.IsSpecialCovariant.mixedPred_graph hF ⟨_, hf⟩ hA)))
  | congr _ he ih => exact .congr (ih hA) he

/-- **Definition 4.21.** A pseudo special covariant bijection on a definable source of
positive field arity factors exactly into definable relative pseudo special steps. -/
theorem IsPaperSpecialCovariant.exists_relativelyPaperPseudoSpecialChain_exact
    {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (hf : Section4.IsPaperSpecialCovariant S .pseudo A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    Section4.IsRelativelyPaperPseudoSpecialChain (S := S) A f := by
  obtain ⟨_, _, h⟩ := hf
  exact Section4.paper_pseudo_direct_chain hF
    (Section4.IsDescendingSpecialOfLength.toOfLength
      (Section4.IsLiftedSpecialChain.toDescendingPseudo h)) hA

end PseudoDecomposition

section Unary

set_option linter.unusedVariables false in
private theorem insert_unary {S : SortedSubstructure M₀} (i : Fin 1) (a : Fin 0 → K)
    (v : Fin 1 → K) : i.insertNth (v 0) a = v := by
  funext j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Fin.insertNth_apply_same]

private theorem fiberMap_unary {S : SortedSubstructure M₀} (i : Fin 1) (a : Fin 0 → K)
    (f : Pt[1, r] → Pt[1, r']) : FiberMap[r, i, f, a] = f := by
  funext x
  have h : (i.insertNth (x.1 0) a, x.2) = x := Prod.ext (Section4.insert_unary (S := S) i a _) rfl
  change Prod.map _ _ (f (i.insertNth (x.1 0) a, x.2)) = f x
  rw [h]
  exact Prod.ext (funext fun j => congrArg (f x).1 (Subsingleton.elim i j)) rfl

/-- **Definition 4.21.** A pseudo special covariant bijection on a definable unary source
factors into definable relative pseudo special steps. -/
theorem IsPaperSpecialCovariant.exists_relativelyPaperPseudoSpecialChain_unary
    {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set Pt[1, r]} {f : Pt[1, r] → Pt[1, r']}
    (hf : Section4.IsPaperSpecialCovariant S .pseudo A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    Section4.IsRelativelyPaperPseudoSpecialChain (S := S) A f :=
  Section4.IsPaperSpecialCovariant.exists_relativelyPaperPseudoSpecialChain_exact hF hf hA

private theorem partitionPreparation_unary_step {S : SortedSubstructure M₀}
    {N : ℕ} {A : Set Pt[1, r]} (D : Section4.ProperPreparationPartition (S := S) A N) :
    Section4.IsRelativelyPaperProperSpecialOn (S := S) 0 A (Section4.partitionPreparation D) := by
  refine ⟨fun _ _ j hj => (hj (Fin.fin_one_eq_zero j)).elim, fun a _ => ?_⟩
  have he : (Fiber[r, (0 : Fin 1), A, a]) = A := by
    ext z
    change ((0 : Fin 1).insertNth (z.1 0) a, z.2) ∈ A ↔ z ∈ A
    rw [Section4.insert_unary (S := S)]
  rw [he, Section4.fiberMap_unary (S := S)]
  let D' : Section4.ProperPreparationPartition (S := Base[S, a]) A N :=
    { D with
      definable := fun j => SortedDefinableOver.mono (D.definable j) (Section4.mem_centerBase a)
      point_mem := fun j => Section4.mem_centerBase a .vf (D.point_mem j) }
  obtain ⟨hi, hvf⟩ := Section4.partitionPreparation_image_bounds D'
  exact .prepared D' (.id _ ⟨hi, hvf, hi.doublyBounded⟩ (fun _ _ => rfl)) (fun _ _ => rfl)

/-- **Definition 4.21 and Remark 4.9.** In one field coordinate, every paper-proper special
covariant bijection on a definable source is a relative proper chain, including its preparation. -/
theorem IsPaperProperSpecialCovariant.exists_relativelyPaperProperSpecialChain_unary
    {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {good : ∀ {s}, Centripetal O 0 s → Set Pt[1, s] → Prop}
    {A : Set Pt[1, r]} {f : Pt[1, r] → Pt[1, r']}
    (hf : Section4.IsPaperProperSpecialCovariant S (@good) A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    Section4.IsRelativelyPaperProperSpecialChain (S := S) A f := by
  cases hf with
  | special h =>
    exact Section4.IsDescendingSpecialOfLength.exists_relativelyPaperProperSpecialChain hF h hA
  | prepared D hg he =>
    have hp := Section4.mixedPred_partitionPreparation_graph hF D
    exact .congr (.comp (.step 0 (Section4.partitionPreparation_unary_step D) hp)
      (Section4.IsDescendingSpecialOfLength.exists_relativelyPaperProperSpecialChain hF hg
        (Section4.mixedPred_image hp))) he

end Unary

section Examples

/-- **Remark 4.9 and Definition 4.21.** Preparing the zero-centered bidisc is a definable
proper special bijection that moves both zero field coordinates with only three new RV slots. -/
theorem exists_properSpecial_two_no_relativeChain {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (hzero : (0 : K) ∈ S.carrier .vf) {b : K} (hb : b ∈ S.carrier .vf) (hb₀ : b ≠ 0) :
    ∃ (A : Set Pt[2, 0]) (f : Pt[2, 0] → Pt[2, 3]),
      MixedPred (J := L) S (fun v t => (v, t) ∈ A) ∧
      Section4.IsPaperProperSpecialCovariant S (fun _ _ => True) A f ∧
      ¬ Section4.IsRelativelyPaperProperSpecialChain (S := S) A f := by
  let A : Set Pt[2, 0] := {x | ∀ j, O.valuation (x.1 j) < O.valuation b}
  have hval : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb₀
  have hdef : MixedPred (J := L) S (fun v t => (v, t) ∈ A) := by
    refine MixedPred.iInter fun j : Fin 2 => ?_
    let e : Fin 3 → (S.carrier .vf : Type u) ⊕ Fin 2 :=
      ![.inr j, .inl ⟨0, hzero⟩, .inl ⟨b, hb⟩]
    exact (Section4.mixedPred_relabelWithParameters (fun _ => Subset.rfl)
      (Section4.mixedPredS_val_sub_lt_val hF (S := S) (R := Fin 0) (0 : Fin 3) 1 2)
      e Sum.inr).congr (fun _ _ => by simp [e])
  have hinv (t : Fin 0 → RV0 O) : Section4.IsInvariant O
      (fun _ : Fin 2 => O.valuation b) (Section4.vfFiber A t) := by
    refine (Section4.isInvariant_const_iff hval).mpr fun v hv w hw j => ?_
    have h : O.valuation (w j - v j) < O.valuation b := hw j
    change O.valuation (w j) < O.valuation b
    rw [← sub_add_cancel (w j) (v j)]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h (hv j))
  have hproper : Section4.IsProperInvariant O A := by
    refine ⟨(isBoundedVF_iff _).mpr ⟨_, hval, ?_⟩,
      (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, fun _ _ j => Fin.elim0 j⟩,
      ⟨_, hval, hinv⟩⟩
    rintro _ ⟨x, hx, rfl⟩ j
    exact (hx j).le
  let D : Section4.ProperPreparationPartition (S := S) A 1 :=
    ⟨fun _ => A, fun _ => b, fun _ => hdef, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
      iUnion_const A, fun _ => hproper, fun _ => hb, fun _ => hb₀, fun _ => hinv⟩
  exact ⟨A, _, hdef, Section4.partitionPreparation_two_no_relativelyPaperProperSpecialChain D
    (t := Fin.elim0) (fun _ => by simpa only [map_zero] using zero_lt_iff.mpr hval)⟩

end Examples

end IntegrationTCVF.Section4
