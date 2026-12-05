module

public import TCVFSection4.FormGraph
public import TCVFSection5.DefinableFunctions
public import TCVFSection5.StandardContractions
public import TCVFSection5.ContractionComparison
public import TCVFSection4.LiftMorphisms
import all TCVFSection4.FormGraph
import all TCVFSection5.DefinableFunctions

/-!
# Representatives of definable functions

Zero patterns and contraction terminals give representatives in the ordinary and
proper categories. Their operations use disjoint unions of tagged families.
-/

public section
noncomputable section

/-! ## Proper families and form graphs -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {n : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- Proper covariance depends only on the restricted volume form. -/
theorem properInvariantPair_congr_form {m : ℕ}
    {C : Set ((Fin n → K) × (Fin m → RV0 O))}
    {w w' : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (hp : IsProperInvariantPair (L := L) (P := P) C w) (he : ∀ x ∈ C, w x = w' x) :
    IsProperInvariantPair (L := L) (P := P) C w' := by
  unfold IsProperInvariantPair at hp ⊢
  obtain ⟨hA, h⟩ := hp
  have hmap : Set.EqOn (formValue w) (formValue w') C := by
    intro x hx
    exact Prod.ext rfl (funext fun _ => he x hx)
  have hImg : formValue w '' C = formValue w' '' C := hmap.image_eq
  have hDom s t : fiberDom C (formValue w) s t = fiberDom C (formValue w') s t := by
    ext x
    change ((x, s) ∈ C ∧ (formValue w (x, s)).2 = t) ↔
      ((x, s) ∈ C ∧ (formValue w' (x, s)).2 = t)
    exact and_congr_right fun hx => by rw [hmap hx]
  have hIdx : fiberIndex C (formValue w) = fiberIndex C (formValue w') := by
    ext u
    exact iff_of_eq (congrArg Set.Nonempty (hDom (leftPart u) (rightPart u)))
  obtain ⟨α, β, hα, hβ, hr⟩ := h.radii
  refine ⟨hA, h.bounded_dom, hImg ▸ h.bounded_ran, h.doublyBounded_dom, hImg ▸ h.doublyBounded_ran,
    α, β, hIdx ▸ hα, hIdx ▸ hβ, ?_⟩
  intro u hu
  obtain ⟨hα, hβ, -, hd, hr⟩ := hr u (hIdx.symm ▸ hu)
  refine ⟨hα, hβ, fun _ _ _ _ _ i => i.elim0, hDom _ _ ▸ hd, ?_⟩
  simpa only [fiberRan, hDom, show fiberMap (formValue w) (leftPart u) =
    fiberMap (formValue w') (leftPart u) from rfl] using hr

/-- Scaling the volume form by an involution of unsigned value one preserves proper invariance. -/
theorem properInvariantPair_mul_form {m : ℕ}
    {C : Set ((Fin n → K) × (Fin m → RV0 O))} {w : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (hp : IsProperInvariantPair (L := L) (P := P) C w) {c : RV0 O}
    (hc : c * c = 1) (hv : unsignedValue O c = 1) :
    IsProperInvariantPair (L := L) (P := P) C (fun x => c * w x) := by
  let w' := fun x => c * w x
  let e (t : Fin 1 → RV0 O) := fun i => c * t i
  have he (t) : e (e t) = t := funext fun i => by
    calc
      c * (c * t i) = (c * c) * t i := (mul_assoc c c (t i)).symm
      _ = t i := (congrArg (· * t i) hc).trans (one_mul (t i))
  have hd (s : Fin m → RV0 O) (t : Fin 1 → RV0 O) :
      fiberDom C (formValue w') s t = fiberDom C (formValue w) s (e t) := by
    ext a
    change ((a, s) ∈ C ∧ e (fun _ => w (a, s)) = t) ↔
      ((a, s) ∈ C ∧ (fun _ => w (a, s)) = e t)
    exact and_congr_right fun _ => ⟨fun h => (he _).symm.trans (congrArg e h),
      fun h => (congrArg e h).trans (he _)⟩
  let shift (u : Fin (m + 1) → RV0 O) := Fin.append (leftPart u) (e (rightPart u))
  have hidx (u) : u ∈ fiberIndex C (formValue w') ↔ shift u ∈ fiberIndex C (formValue w) := by
    change (fiberDom C (formValue w') (leftPart u) (rightPart u)).Nonempty ↔ _
    simp only [fiberIndex, mem_ofPred_eq, shift, leftPart_append, rightPart_append, hd]
  have hdef {g} (hg : ValueGraphDefinable (L := L) O P (fiberIndex C (formValue w)) g) :
      ValueGraphDefinable (L := L) O P (fiberIndex C (formValue w')) (g ∘ shift) := by
    let T := topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)
    let U := {t : Fin (m + 1 + 1) → RV0 O | Fin.init t ∈ fiberIndex C (formValue w) ∧
      unsignedValue O (t (Fin.last (m + 1))) = g (Fin.init t)}
    let scale := Fin.snoc (α := fun _ : Fin (m + 1 + 1) => RV0 O)
      (Fin.append (fun _ : Fin m => 1) (fun _ : Fin 1 => c)) 1
    have hU : isRVSet M₀ T U := hg
    have hs := isRVSet_mul_preimage hU scale (fun _ => Set.mem_univ _)
    change isRVSet M₀ T {t | Fin.init t ∈ fiberIndex C (formValue w') ∧
      unsignedValue O (t (Fin.last (m + 1))) = g (shift (Fin.init t))}
    suffices {t : Fin (m + 1 + 1) → RV0 O | Fin.init t ∈ fiberIndex C (formValue w') ∧
        unsignedValue O (t (Fin.last (m + 1))) = g (shift (Fin.init t))} =
        {t | (fun i => scale i * t i) ∈ U} from this.symm ▸ hs
    ext t
    have hinit : Fin.init (fun i => scale i * t i) = shift (Fin.init t) := by
      have happ := (Fin.appendEquiv m 1).apply_symm_apply (Fin.init t)
      change Fin.append (leftPart (Fin.init t)) (rightPart (Fin.init t)) = Fin.init t at happ
      funext i
      have hi := congrFun happ i
      induction i using Fin.addCases with
      | left i =>
        simpa only [scale, shift, Fin.init, Fin.snoc_castSucc, Fin.append_left,
          one_mul (t (Fin.castSucc (Fin.castAdd 1 i)))] using hi.symm
      | right i => simpa only [scale, shift, Fin.init, Fin.snoc_castSucc, Fin.append_right, e]
          using congrArg (c * ·) hi.symm
    simp only [U, mem_ofPred_eq, hinit, scale, Fin.snoc_last, one_mul (t (Fin.last _)), hidx]
  obtain ⟨hC, h⟩ := hp
  obtain ⟨α, β, hα, hβ, hr⟩ := h.radii
  have hb : IsBoundedVF O (Prod.fst '' (formValue w' '' C)) := by
    simpa only [Set.image_image, Function.comp_def, formValue] using h.bounded_ran
  change IsProperInvariantPair (L := L) (P := P) C w'
  refine ⟨hC, h.bounded_dom, hb, h.doublyBounded_dom, ?_,
    α ∘ shift, β ∘ shift, hdef hα, hdef hβ, ?_⟩
  · obtain ⟨γ, hγ, hb⟩ := (isDoublyBoundedRV_iff _).mp h.doublyBounded_ran
    refine (isDoublyBoundedRV_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
    have hi := hb _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
    change γ ≤ unsignedValue O (w x) ∧ unsignedValue O (w x) ≤ γ⁻¹ at hi
    change γ ≤ unsignedValue O (c * w x) ∧ unsignedValue O (c * w x) ≤ γ⁻¹
    rwa [map_mul, hv, one_mul]
  · intro u hu
    obtain ⟨hα, hβ, -, hdom, hran⟩ := hr (shift u) ((hidx u).mp hu)
    simp only [shift, leftPart_append, rightPart_append] at hdom hran
    refine ⟨hα, hβ, fun _ _ _ _ _ i => i.elim0, ?_, ?_⟩
    · rw [hd]
      exact hdom
    · unfold fiberRan
      rw [hd, show fiberMap (formValue w') (leftPart u) = fiberMap (formValue w) (leftPart u) from rfl]
      exact hran

end IntegrationTCVF.Section5

end

/-! ## Zero patterns and measured contractions -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ} {A : Set (Fin n → K)}

attribute [local instance] Preorder.topology

/-- Insert the structural zeros and copy the auxiliary tags. -/
@[expose] def DefFnRep.unpackPattern (R : DefFnRep S A) (J : Finset (Fin R.m))
    (t : Fin (J.card + R.l) → RV0 O) : Fin (R.m + R.l) → RV0 O :=
  Fin.addCases (fun j => if h : j ∈ J then
    t (Fin.castAdd R.l ((J.orderIsoOfFin rfl).symm ⟨j, h⟩)) else 0)
    (t ∘ Fin.natAdd J.card)

private theorem DefFnRep.unpackPattern_injective (R : DefFnRep S A) (J : Finset (Fin R.m)) :
    Function.Injective (R.unpackPattern J) := by
  intro s t h
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · let j' := J.orderIsoOfFin rfl j
    have he := congrFun h (Fin.castAdd R.l j'.val)
    have hj : (J.orderIsoOfFin rfl).symm ⟨j'.val, j'.property⟩ = j :=
      (J.orderIsoOfFin rfl).symm_apply_apply j
    simpa only [unpackPattern, Fin.addCases_left, dite_eq_left j'.property, hj] using he
  · simpa only [unpackPattern, Fin.addCases_right, Function.comp_apply] using
      congrFun h (Fin.natAdd R.m j)

private theorem DefFnRep.unpackPattern_pred (R : DefFnRep S A) (J : Finset (Fin R.m))
    {I T : Type} (i : Fin (J.card + R.l) → T) :
    MixedPred S (fun (_ : I → K) (t : T ⊕ Fin (R.m + R.l) → RV0 O) =>
      t ∘ Sum.inr = R.unpackPattern J (t ∘ Sum.inl ∘ i)) := by
  refine (MixedPred.iInter fun j : Fin (R.m + R.l) => ?_).congr fun _ _ => funext_iff.symm
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases hj : j ∈ J
    · simpa [unpackPattern, hj] using
        (MixedPred.eq_rv (S := S) (I := I) (Sum.inr (Fin.castAdd R.l j))
          (Sum.inl (i (Fin.castAdd R.l ((J.orderIsoOfFin rfl).symm ⟨j, hj⟩)))))
    · simpa [unpackPattern, hj] using
        (DefFnRep.mixedRVZero (S := S) (I := I) (J := T ⊕ Fin (R.m + R.l))
          (Sum.inr (Fin.castAdd R.l j)))
  · simpa [unpackPattern] using
      (MixedPred.eq_rv (S := S) (I := I) (Sum.inr (Fin.natAdd R.m j))
        (Sum.inl (i (Fin.natAdd J.card j))))

private theorem patternHead_pred {k l : ℕ} {I T : Type} (i : Fin (k + l) → T) :
    MixedPred S (fun (_ : I → K) (t : T → RV0 O) => ∀ j : Fin k, t (i (Fin.castAdd l j)) ≠ 0) :=
  MixedPred.iInter fun j => (DefFnRep.mixedRVZero (i (Fin.castAdd l j))).not

/-- The formed pair on one zero pattern, in the coordinate format of Lemma 5.14. -/
@[expose] def DefFnRep.patternPair (R : DefFnRep S A) (J : Finset (Fin R.m)) :
    ContractionPair S n (J.card + R.l) J.card := by
  classical
  let D := {p : (Fin n → K) × (Fin (J.card + R.l) → RV0 O) |
    (p.1, R.unpackPattern J p.2) ∈ R.carrier ∧ ∀ j : Fin J.card, p.2 (Fin.castAdd R.l j) ≠ 0}
  let w (p : (Fin n → K) × (Fin (J.card + R.l) → RV0 O)) :=
    if h : (p.1, R.unpackPattern J p.2) ∈ R.carrier then R.form ⟨_, h⟩ else 1
  exact {
    carrier := D
    definable := by
      refine MixedPred.to_set (Q := fun v t => (v, t) ∈ D)
        (((DefFnRep.mixedExistsRV ((R.definable.comap id Sum.inr).and
        (R.unpackPattern_pred J id))).and (patternHead_pred (S := S) id)).congr ?_)
      intro v t
      change ((∃ u, (v, u) ∈ R.carrier ∧ u = R.unpackPattern J t) ∧ _) ↔ (v, t) ∈ D
      simp [D]
    head := ⟨Nat.le_add_right _ _, fun p hp i => hp.2 i, by
      intro a v
      let y : Fin R.m → RV0 O := fun j => if h : j ∈ J then v ((J.orderIsoOfFin rfl).symm ⟨j, h⟩) else 0
      refine ((R.finiteFibers a y).preimage (R.unpackPattern_injective J).injOn).subset ?_
      rintro t ⟨ht, hv⟩
      refine ⟨ht.1, funext fun j => ?_⟩
      by_cases hj : j ∈ J
      · have he := congrFun hv ((J.orderIsoOfFin rfl).symm ⟨j, hj⟩)
        change t (Fin.castAdd R.l ((J.orderIsoOfFin rfl).symm ⟨j, hj⟩)) = _ at he
        simpa [y, unpackPattern, hj] using he
      · simp [y, unpackPattern, hj]⟩
    form := w
    nonzero := fun p hp => by simpa [w, hp.1] using R.form_ne_zero ⟨_, hp.1⟩
    graph := by
      let i := Fin.castSucc (n := J.card + R.l)
      have hd := R.form_graph.comap id (Sum.elim Sum.inr (fun _ => Sum.inl (Fin.last (J.card + R.l))))
      refine MixedPred.to_set (Q := fun v t => (v, t) ∈ formGraph w '' D)
        (((DefFnRep.mixedExistsRV (hd.and (R.unpackPattern_pred J i))).and
        (patternHead_pred (S := S) i)).congr ?_)
      intro v t
      change ((∃ u, (∃ h : (v, u) ∈ R.carrier, R.form ⟨_, h⟩ = t (Fin.last _)) ∧
        u = R.unpackPattern J (t ∘ i)) ∧ _) ↔ (v, t) ∈ formGraph w '' D
      constructor
      · rintro ⟨⟨_, ⟨h, hw⟩, rfl⟩, hn⟩
        refine ⟨(v, t ∘ i), ⟨h, hn⟩, Prod.ext rfl ?_⟩
        change Fin.snoc (t ∘ i) (w (v, t ∘ i)) = t
        have he : w (v, t ∘ i) = t (Fin.last _) := (dite_eq_left h).trans hw
        rw [he]
        exact Fin.snoc_init_self t
      · rintro ⟨⟨a, u⟩, ⟨h, hn⟩, he⟩
        have ha : a = v := congrArg Prod.fst he
        have ht : Fin.snoc u (w (a, u)) = t := congrArg Prod.snd he
        subst v t
        have hu : Fin.snoc u (w (a, u)) ∘ i = u := funext fun j => Fin.snoc_castSucc _ _ j
        rw [hu, Fin.snoc_last]
        refine ⟨⟨_, ⟨h, ?_⟩, rfl⟩, fun j => ?_⟩
        · exact (show w (a, u) = R.form ⟨_, h⟩ from dite_eq_left h).symm
        · simpa only [i, Fin.snoc_castSucc] using hn j }

theorem DefFnRep.patternPair_form_of_mem (R : DefFnRep S A) (J : Finset (Fin R.m))
    (p : (Fin n → K) × (Fin (J.card + R.l) → RV0 O))
    (h : (p.1, R.unpackPattern J p.2) ∈ R.carrier) :
    (R.patternPair J).form p = R.form ⟨_, h⟩ := by
  simp only [patternPair, dite_eq_left h]

private theorem ContractionPair.fiberLe_labels_ne_zero {m k : ℕ}
    (Q : ContractionPair S n m k) (a : Fin n → K) (x : (Q.fiberLe a).carrier) (j : Fin k) :
    (Q.fiberLe a).label x j ≠ 0 := by
  obtain ⟨p, hp, he⟩ := x.property
  have h := congrFun (congrArg Prod.snd he) (Fin.castSucc (Fin.castLE Q.head.le j))
  change Fin.snoc (α := fun _ => RV0 O) p.2 (Q.form p)
    (Fin.castSucc (Fin.castLE Q.head.le j)) = x.val (Fin.castSucc (Fin.castLE Q.head.le j)) at h
  rw [Fin.snoc_castSucc] at h
  change x.val (Fin.castSucc (Fin.castLE Q.head.le j)) ≠ 0
  exact h ▸ Q.head.nonzero p hp j

/-- The head coordinates of a pair are all nonzero, so only its top fiber degree occurs. -/
theorem ContractionPair.fiberComponent_eq_empty_of_ne {m k i : ℕ}
    (Q : ContractionPair S n m k) (a : Fin n → K) (hi : i ≠ k) :
    (Q.fiberComponent a i).carrier = ∅ :=
  (Q.fiberLe a).degreeSet_eq_empty_of_ne_zero (Q.fiberLe_labels_ne_zero a) hi

theorem ContractionPair.topFiber_label {m k : ℕ}
    (Q : ContractionPair S n m k) (a : Fin n → K) (x : (Q.fiberComponent a k).carrier) :
    (Q.fiberComponent a k).label x = x.val ∘ Fin.castLE (Nat.le.step Q.head.le) := by
  let U := Q.fiberLe a
  let y : U.carrier := ⟨x.val, x.property.1⟩
  have hs := RVLeObject.support_eq_univ (Q.fiberLe_labels_ne_zero a y)
  have he := Finset.orderEmbOfFin_unique (s := RVLeObject.support (U.label y)) (f := id) x.property.2
    (fun i => hs.symm ▸ Finset.mem_univ i) strictMono_id
  change U.label y ∘ (RVLeObject.support (U.label y)).orderEmbOfFin x.property.2 = U.label y
  rw [← he, Function.comp_id]

/-- A fiber of the sharp chart is the lift of its top measured fiber. -/
theorem ContractionPair.mem_topFiber_lift_iff {m k : ℕ} (Q : ContractionPair S n m k)
    (a : Fin n → K) (v : Fin k → K) (t : Fin (m + 1) → RV0 O) :
    mixedPoint v t ∈ (MuRVObject.lift (Q.fiberComponent a k)).carrier ↔
      mixedPoint (Fin.append a v) t ∈ Q.sharp.carrier := by
  refine (MuRVObject.mem_lift_iff (Q.fiberComponent a k) (mixedPoint v t)).trans ?_
  change (∃ h : t ∈ (Q.fiberLe a).degreeSet k, (Q.fiberComponent a k).label ⟨t, h⟩ = rv O ∘ v) ↔
    ((Fin.append a v ∘ Fin.castAdd k, t) ∈ Q.graphFamily.carrier ∧
      rv O ∘ Fin.append a v ∘ Fin.natAdd n = t ∘ Q.graphFamily.select)
  have he (h : t ∈ (Q.fiberLe a).degreeSet k) := Q.topFiber_label a ⟨t, h⟩
  simp only [he, Fin.append_left, Fin.append_right, Function.comp_def]
  rw [(Q.fiberLe a).degreeSet_self_of_ne_zero (Q.fiberLe_labels_ne_zero a)]
  exact ⟨fun ⟨h, e⟩ => ⟨h, e.symm⟩, fun ⟨h, e⟩ => ⟨h, e.symm⟩⟩

private def DefFnRep.packPattern (R : DefFnRep S A) (J : Finset (Fin R.m))
    (t : Fin (R.m + R.l) → RV0 O) : Fin (J.card + R.l) → RV0 O :=
  Fin.append (t ∘ Fin.castAdd R.l ∘ J.orderEmbOfFin rfl) (t ∘ Fin.natAdd R.m)

private theorem DefFnRep.unpack_packPattern (R : DefFnRep S A) (J : Finset (Fin R.m))
    (t : Fin (R.m + R.l) → RV0 O) (h : RVLeObject.support (t ∘ Fin.castAdd R.l) = J) :
    R.unpackPattern J (R.packPattern J t) = t := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    by_cases hj : j ∈ J
    · simp only [unpackPattern, Fin.addCases_left, dite_eq_left hj, packPattern,
        Fin.append_left, Function.comp_apply, ← Finset.coe_orderIsoOfFin_apply,
        OrderIso.apply_symm_apply]
    · have hzero : t (Fin.castAdd R.l j) = 0 := by
        simpa only [← h, RVLeObject.mem_support, Function.comp_apply, not_not] using hj
      simp [unpackPattern, hj, hzero]
  | right j => simp [unpackPattern, packPattern]

private theorem DefFnRep.support_unpackPattern (R : DefFnRep S A) (J : Finset (Fin R.m))
    (t : Fin (J.card + R.l) → RV0 O) (hn : ∀ j : Fin J.card, t (Fin.castAdd R.l j) ≠ 0) :
    RVLeObject.support (R.unpackPattern J t ∘ Fin.castAdd R.l) = J := by
  ext j
  by_cases hj : j ∈ J
  · simp [unpackPattern, hj, hn]
  · simp [unpackPattern, hj]

private theorem DefFnRep.patternFiber_isomorphic (R : DefFnRep S A) (a : Fin n → K)
    (I : RVRegularityInputs (baseAt S a)) (J : Finset (Fin R.m)) {i : ℕ} (hi : J.card = i)
    (hsub : (R.fiberLe a).patternSet J ⊆ (R.fiberComponent a i).carrier) :
    ((R.patternPair J).fiberComponent a i).Isomorphic
      ((R.fiberComponent a i).restrict _ ((R.fiberLe a).isRVSet_patternSet J) hsub) := by
  subst i
  let Q := R.patternPair J
  let U := Q.fiberComponent a J.card
  let V := (R.fiberComponent a J.card).restrict ((R.fiberLe a).patternSet J)
    ((R.fiberLe a).isRVSet_patternSet J) hsub
  let g (t : Fin (J.card + R.l + 1) → RV0 O) := R.unpackPattern J (Fin.init t)
  have pieces (x : U.carrier) : (a, Fin.init x.val) ∈ Q.carrier ∧
      x.val (Fin.last (J.card + R.l)) = Q.form (a, Fin.init x.val) := by
    obtain ⟨p, hp, he⟩ := x.property.1
    have ha : p.1 = a := congrArg Prod.fst he
    have ht : Fin.snoc (α := fun _ => RV0 O) p.2 (Q.form p) = x.val := congrArg Prod.snd he
    rw [← ht, Fin.init_snoc, Fin.snoc_last, ← ha]
    exact ⟨hp, rfl⟩
  let f (x : U.carrier) : V.carrier := ⟨g x.val, ((R.fiberLe a).mem_patternSet_iff).mpr
    ⟨(pieces x).1.1, R.support_unpackPattern J _ (pieces x).1.2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y he
      have hinit := R.unpackPattern_injective J (congrArg Subtype.val he)
      apply Subtype.ext
      rw [← Fin.snoc_init_self x.val, ← Fin.snoc_init_self y.val, (pieces x).2, (pieces y).2, hinit]
    · intro y
      obtain ⟨hy, hs⟩ := ((R.fiberLe a).mem_patternSet_iff).mp y.property
      let t := R.packPattern J y.val
      have ht : R.unpackPattern J t = y.val := R.unpack_packPattern J _ hs
      have hp : (a, t) ∈ Q.carrier := by
        refine ⟨ht.symm ▸ hy, fun j => ?_⟩
        have hj : J.orderEmbOfFin rfl j ∈ RVLeObject.support (y.val ∘ Fin.castAdd R.l) :=
          hs.symm ▸ (J.orderEmbOfFin_mem rfl j : J.orderEmbOfFin rfl j ∈ J)
        change t (Fin.castAdd R.l j) ≠ 0
        rw [show t (Fin.castAdd R.l j) = y.val (Fin.castAdd R.l (J.orderEmbOfFin rfl j)) from
          Fin.append_left _ _ j]
        exact (RVLeObject.mem_support (y := y.val ∘ Fin.castAdd R.l)).mp hj
      let z := Fin.snoc (α := fun _ => RV0 O) t (Q.form (a, t))
      have hz : z ∈ (Q.fiberLe a).carrier := ⟨(a, t), hp, rfl⟩
      have hx : z ∈ U.carrier := by
        change z ∈ (Q.fiberLe a).degreeSet J.card
        rwa [(Q.fiberLe a).degreeSet_self_of_ne_zero (Q.fiberLe_labels_ne_zero a)]
      refine ⟨⟨z, hx⟩, Subtype.ext ?_⟩
      change R.unpackPattern J (Fin.init z) = y.val
      simpa only [z, Fin.init_snoc] using ht
  let e := Equiv.ofBijective f hf
  apply isomorphic_of_label_form I U V e
  · have h : MixedPred (baseAt S a) (fun (_ : Empty → K)
        (t : Fin (J.card + R.l + 1) ⊕ Fin (R.m + R.l) → RV0 O) => t ∘ Sum.inr = g (t ∘ Sum.inl)) :=
      (R.unpackPattern_pred (I := Empty) J (Fin.castSucc (n := J.card + R.l))).mono
        (le_baseAt (S := S) a)
    change isRVSet M₀ (baseAt S a) {t | ∃ x : U.carrier,
      x.val = t ∘ Sum.inl ∧ (e x).val = t ∘ Sum.inr}
    have hU := mixedPred_of_isRVSet (I := Empty) (R := Fin U.arity ⊕ Fin (R.m + R.l)) U.definable Sum.inl
    refine isRVSet_of_mixedPred ((hU.and h).congr fun _ t => ?_)
    exact ⟨fun ⟨hw, he⟩ => ⟨⟨_, hw⟩, rfl, he.symm⟩, fun ⟨x, h₁, h₂⟩ =>
      ⟨h₁ ▸ x.property, h₂.symm.trans (congrArg g h₁)⟩⟩
  · intro x
    let y := f x
    obtain ⟨_, hs⟩ := ((R.fiberLe a).mem_patternSet_iff).mp y.property
    have hr : (RVLeObject.support (y.val ∘ Fin.castAdd R.l)).orderEmbOfFin
        (hsub y.property).2 = J.orderEmbOfFin rfl := RVLeObject.orderEmbOfFin_congr hs _ _
    rw [Q.topFiber_label]
    funext j
    change (R.unpackPattern J (Fin.init x.val))
      (Fin.castAdd R.l (((RVLeObject.support (y.val ∘ Fin.castAdd R.l)).orderEmbOfFin
        (hsub y.property).2) j)) = x.val (Fin.castLE (Nat.le.step Q.head.le) j)
    rw [hr]
    let j' := J.orderIsoOfFin rfl j
    change R.unpackPattern J (Fin.init x.val) (Fin.castAdd R.l j'.val) = _
    simp only [unpackPattern, Fin.addCases_left, dite_eq_left j'.property]
    rw [show (J.orderIsoOfFin rfl).symm ⟨j'.val, j'.property⟩ = j from
      (J.orderIsoOfFin rfl).symm_apply_apply j]
    rfl
  · intro x
    exact (pieces x).2.trans (R.patternPair_form_of_mem J _ (pieces x).1.1)

/-- The ordinary fiber class can be computed using the nonzero head on each pattern. -/
theorem DefFnRep.fiberClass_eq_sum_patterns (R : DefFnRep S A) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) :
    (∑ i : Fin (R.m + 1), (muRV M₀ (baseAt S a)).cls (R.fiberComponent a i)) =
      ∑ J : Finset (Fin R.m), (muRV M₀ (baseAt S a)).cls ((R.patternPair J).fiberComponent a J.card) := by
  classical
  let C := muRV M₀ (baseAt S a)
  let deg (J : Finset (Fin R.m)) : Fin (R.m + 1) :=
    ⟨J.card, Nat.lt_succ_of_le (J.card_le_univ.trans_eq (Fintype.card_fin _))⟩
  let cls (J : Finset (Fin R.m)) := C.cls ((R.patternPair J).fiberComponent a J.card)
  calc
    _ = ∑ i : Fin (R.m + 1), ∑ J : {J : Finset (Fin R.m) // J.card = i.val}, cls J.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let U := R.fiberLe a
      let e := (Fintype.equivFin {J : Finset (Fin R.m) // J.card = i.val}).symm
      let D j := U.patternSet (e j).val
      have hcover : ⋃ j, D j = (R.fiberComponent a i).carrier := by
        rw [show (R.fiberComponent a i).carrier = U.degreeSet i from rfl, U.degreeSet_eq_iUnion]
        exact e.surjective.iUnion_comp (fun J => U.patternSet J.val)
      have hd : Pairwise fun j k => Disjoint (D j) (D k) := by
        intro j k hjk
        apply Set.disjoint_left.mpr
        intro t ht hj
        obtain ⟨_, ht⟩ := U.mem_patternSet_iff.mp ht
        obtain ⟨_, hj⟩ := U.mem_patternSet_iff.mp hj
        exact hjk (e.injective (Subtype.ext (ht.symm.trans hj)))
      have hpart := lpcls_rv_partition I (R.fiberComponent a i) D
        (fun j => U.isRVSet_patternSet (e j).val) hd hcover
      refine (C.levelPlusToSemiring_lpcls (R.fiberComponent a i)).symm.trans
        ((congrArg (C.levelPlusToSemiring i.val) hpart).trans ?_)
      rw [map_sum]
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hcls (J : Finset (Fin R.m)) (k : ℕ) (hk : J.card = k) :
          C.cls ((R.patternPair J).fiberComponent a k) = cls J := by subst k; rfl
      exact (C.levelPlusToSemiring_lpcls _).trans
        ((GradedScissors.cls_eq_of_iso (C := C) (R.patternFiber_isomorphic a
        I.toRVRegularityInputs (e j).val (e j).property (hcover ▸ subset_iUnion D j))).symm.trans
        (hcls (e j).val i (e j).property))
    _ = ∑ i : Fin (R.m + 1), ∑ J ∈ Finset.univ.filter (fun J => deg J = i), cls J := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hf : Finset.univ.filter (fun J => deg J = i) =
          Finset.univ.filter (fun J => J.card = i.val) := by
        ext J
        simp [deg, Fin.ext_iff]
      rw [hf, ← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun J _ => Finset.mem_univ (deg J)) cls

/-- Addition of representatives adds their fiber classes before the blowup quotient. -/
theorem DefFnRep.fiberClass_add (R T : DefFnRep S A) (a : Fin n → K)
    (I : RVRegularityInputs (baseAt S a)) :
    (∑ i : Fin ((R.add T).m + 1), (muRV M₀ (baseAt S a)).cls ((R.add T).fiberComponent a i)) =
      (∑ i : Fin (R.m + 1), (muRV M₀ (baseAt S a)).cls (R.fiberComponent a i)) +
      (∑ i : Fin (T.m + 1), (muRV M₀ (baseAt S a)).cls (T.fiberComponent a i)) := by
  change (∑ i : Fin (max R.m T.m + 1), (muRV M₀ (baseAt S a)).cls ((R.add T).fiberComponent a i)) = _
  rw [← sum_cls_fiberComponent R a _ (le_max_left R.m T.m),
    ← sum_cls_fiberComponent T a _ (le_max_right R.m T.m), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cls_add_fiberComponent R T a i I

theorem DefFnRep.patternFiber_isomorphic_univ (R : DefFnRep S A) (a : Fin n → K)
    (I : RVRegularityInputs (baseAt S a))
    (hn : ∀ (x : (R.fiberLe a).carrier) i, (R.fiberLe a).label x i ≠ 0) :
    ((R.patternPair Finset.univ).fiberComponent a R.m).Isomorphic (R.fiberComponent a R.m) := by
  let U := R.fiberLe a
  let V := R.fiberComponent a R.m
  have h : U.patternSet Finset.univ = V.carrier := by
    ext t
    change t ∈ U.patternSet Finset.univ ↔ t ∈ U.degreeSet R.m
    rw [U.degreeSet_self_of_ne_zero hn, U.mem_patternSet_iff]
    exact ⟨fun ⟨ht, _⟩ => ht, fun ht => ⟨ht, RVLeObject.support_eq_univ (hn ⟨_, ht⟩)⟩⟩
  have restrict_eq (W : MuRVObject M₀ (baseAt S a) R.m)
      {D : Set (Fin W.arity → RV0 O)} (hd : isRVSet M₀ (baseAt S a) D)
      (hs : D ⊆ W.carrier) (he : D = W.carrier) : W.restrict D hd hs = W := by
    subst D
    revert hd hs
    cases W
    intro _ _
    rfl
  have hi := R.patternFiber_isomorphic a I Finset.univ
    ((Finset.card_univ).trans (Fintype.card_fin R.m)) h.subset
  change ((R.patternPair Finset.univ).fiberComponent a R.m).Isomorphic
    (V.restrict (U.patternSet Finset.univ) _ _) at hi
  exact Eq.mp (congrArg (fun W => ((R.patternPair Finset.univ).fiberComponent a R.m).Isomorphic W)
    (restrict_eq V (U.isRVSet_patternSet Finset.univ) h.subset h)) hi

theorem DefFnRep.patternFiber_empty_of_ne_univ (R : DefFnRep S A) (a : Fin n → K)
    (hn : ∀ (x : (R.fiberLe a).carrier) i, (R.fiberLe a).label x i ≠ 0)
    (J : Finset (Fin R.m)) (hJ : J ≠ Finset.univ) :
    ∀ t, (a, t) ∉ (R.patternPair J).graphFamily.carrier := by
  intro t
  rintro ⟨p, hp, he⟩
  have ha : p.1 = a := congrArg Prod.fst he
  have hx : (R.unpackPattern J p.2) ∈ (R.fiberLe a).carrier := ha ▸ hp.1
  exact hJ ((R.support_unpackPattern J p.2 hp.2).symm.trans
    (RVLeObject.support_eq_univ (hn ⟨_, hx⟩)))

/-- A single definable representative can realize a finite sum of fiber classes. -/
theorem exists_rep_sum_fiberClass {I : Type*} (F : I → DefFnRep S A) (s : Finset I)
    (reg : ∀ a : Fin n → K, RVRegularityInputs (baseAt S a)) :
    ∃ T : DefFnRep S A, ∀ a,
      (∑ i : Fin (T.m + 1), (muRV M₀ (baseAt S a)).cls (T.fiberComponent a i)) =
        ∑ j ∈ s, ∑ i : Fin ((F j).m + 1), (muRV M₀ (baseAt S a)).cls ((F j).fiberComponent a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨DefFnRep.zero A, fun a => ?_⟩
    rw [Finset.sum_empty]
    exact Finset.sum_eq_zero fun i _ => GradedScissors.cls_eq_zero
      (C := muRV M₀ (baseAt S a)) (Set.eq_empty_of_forall_notMem fun _ h => h.1)
  | @insert j s hj ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨(F j).add T, fun a => by
      rw [Finset.sum_insert hj, DefFnRep.fiberClass_add _ _ a (reg a), hT a]⟩

theorem properInvariantPair_empty {m : ℕ}
    (w : (Fin n → K) × (Fin m → RV0 O) → RV0 O) :
    IsProperInvariantPair (L := L) (P := P) ∅ w := by
  unfold IsProperInvariantPair
  have bounded {r : ℕ} : IsBoundedVF O (∅ : Set (Fin r → K)) :=
    (isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ h => h.elim⟩
  have db {r : ℕ} : IsDoublyBoundedRV O (∅ : Set (Fin r → RV0 O)) :=
    (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, fun _ h => h.elim⟩
  have hinv : IsProperInvariant O (∅ : Set ((Fin n → K) × (Fin m → RV0 O))) := by
    refine ⟨by simpa using bounded (r := n), by simpa using db (r := m),
      1, one_ne_zero, fun _ => ?_⟩
    exact isInvariant_iff.mpr fun _ _ _ => Iff.rfl
  have hIdx : fiberIndex ∅ (formValue w) = ∅ := by
    exact eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h
  have hRad : ValueGraphDefinable (L := L) O P (fiberIndex ∅ (formValue w)) (fun _ => 1) := by
    refine ⟨.falsum, fun t => ?_⟩
    change (Fin.init (t .rv) ∈ fiberIndex ∅ (formValue w) ∧ _) ↔ False
    simp [hIdx]
  exact ⟨hinv, by simpa using bounded (r := n), by simpa using bounded (r := 0),
    by simpa using db (r := m), by simpa using db (r := 1),
    fun _ => 1, fun _ => 1, hRad, hRad, fun _ h => (hIdx ▸ h).elim⟩

private theorem properInvariantPair_cast {m l : ℕ} (h : l = m)
    {C : Set ((Fin n → K) × (Fin m → RV0 O))}
    {w : (Fin n → K) × (Fin m → RV0 O) → RV0 O}
    (hp : IsProperInvariantPair (L := L) (P := P) C w) :
    IsProperInvariantPair (L := L) (P := P)
      {p | (p.1, p.2 ∘ Fin.cast h.symm) ∈ C} (fun p => w (p.1, p.2 ∘ Fin.cast h.symm)) := by
  subst l
  simpa [Function.comp_def] using hp

theorem DefFnRep.unpackPattern_eq_cast_of_eq_univ (R : DefFnRep S A)
    (J : Finset (Fin R.m)) (hJ : J = Finset.univ) (hc : J.card = R.m)
    (t : Fin (J.card + R.l) → RV0 O) :
    R.unpackPattern J t = t ∘ Fin.cast (congrArg (· + R.l) hc).symm := by
  classical
  funext i
  induction i using Fin.addCases with
  | left j =>
    have hj : j ∈ J := hJ.symm ▸ Finset.mem_univ j
    have he := Finset.orderEmbOfFin_unique (s := J) rfl (f := Fin.cast hc)
      (fun j => hJ.symm ▸ Finset.mem_univ (Fin.cast hc j)) (Fin.cast_strictMono hc)
    have e : (J.orderIsoOfFin rfl).symm ⟨j, hj⟩ = Fin.cast hc.symm j := by
      apply (J.orderIsoOfFin rfl).injective
      apply Subtype.ext
      simp only [OrderIso.apply_symm_apply, Finset.coe_orderIsoOfFin_apply, ← he]
      exact Fin.ext rfl
    simp only [unpackPattern, Fin.addCases_left, dite_eq_left hj, e, Function.comp_apply]
    exact congrArg t (Fin.ext rfl)
  | right j =>
    simp only [unpackPattern, Fin.addCases_right, Function.comp_apply]
    exact congrArg t (Fin.ext (by simp [hc]))

theorem DefFnRep.patternPair_proper_of_proper (R : DefFnRep S A)
    (ω : (Fin n → K) × (Fin (R.m + R.l) → RV0 O) → RV0 O)
    (hω : ∀ x : R.carrier, ω x.val = R.form x)
    (hp : IsProperInvariantPair (L := L) (P := P) R.carrier ω)
    (J : Finset (Fin R.m)) :
    IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form := by
  classical
  have hInv : IsProperInvariant O R.carrier := hp.1
  have hnz : ∀ p ∈ R.carrier, ∀ i, p.2 i ≠ 0 := by
    obtain ⟨γ, hγ, hγb⟩ := (isDoublyBoundedRV_iff _).mp hInv.doublyBounded
    intro p h i hi
    have hb := (hγb _ ⟨p, h, rfl⟩ i).1
    rw [hi, map_zero] at hb
    exact hγ (le_antisymm hb zero_le)
  by_cases hJ : J = Finset.univ
  · have hc : J.card = R.m := by rw [hJ, Finset.card_univ, Fintype.card_fin]
    have h := congrArg (· + R.l) hc
    have he := R.unpackPattern_eq_cast_of_eq_univ J hJ hc
    have hC : (R.patternPair J).carrier = {p | (p.1, p.2 ∘ Fin.cast h.symm) ∈ R.carrier} := by
      ext p
      change ((p.1, R.unpackPattern J p.2) ∈ R.carrier ∧
        ∀ j : Fin J.card, p.2 (Fin.castAdd R.l j) ≠ 0) ↔
        (p.1, p.2 ∘ Fin.cast h.symm) ∈ R.carrier
      rw [he]
      exact ⟨And.left, fun hp => ⟨hp, fun j => by
        have hz := hnz _ hp (Fin.cast h (Fin.castAdd R.l j))
        simpa using hz⟩⟩
    refine properInvariantPair_congr_form (hC.symm ▸ properInvariantPair_cast h hp) ?_
    intro p hp
    have hm : (p.1, R.unpackPattern J p.2) ∈ R.carrier := hp.1
    rw [← he]
    exact (hω ⟨_, hm⟩).trans (by simp [DefFnRep.patternPair, hm])
  · have hC : (R.patternPair J).carrier = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by
        by_contra! h
        exact hJ (Finset.eq_univ_of_forall h)
      have hm : (p.1, R.unpackPattern J p.2) ∈ R.carrier := hp.1
      exact hnz _ hm (Fin.castAdd R.l j) (by simp [unpackPattern, hj])
    rw [hC]
    exact properInvariantPair_empty _

end IntegrationTCVF.Section5

end

/-! ## Ordinary addition -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n : ℕ} {A : Set (Fin n → K)}

attribute [local instance] Preorder.topology

private theorem isomorphic_of_tag_recode {k : ℕ} (I : MuVFInputs S)
    (U V : MuVFObject M₀ S k) (f : (Fin U.rvArity → RV0 O) → Fin V.rvArity → RV0 O)
    (hf : BijOn (fun p => (p.1, f p.2)) (fromSorted U.carrier) (fromSorted V.carrier))
    (hd : MixedPred S (fun (_ : Fin k → K) (t : Fin U.rvArity ⊕ Fin V.rvArity → RV0 O) =>
      t ∘ Sum.inr = f (t ∘ Sum.inl)))
    (hw : ∀ p ∈ fromSorted U.carrier, MuVFObject.formExt U p = MuVFObject.formExt V (p.1, f p.2)) :
    U.Isomorphic V := by
  let g (p : (Fin k → K) × (Fin U.rvArity → RV0 O)) := (p.1, f p.2)
  have hgraph : MixedPred S (GraphOn (fromSorted U.carrier) g) := by
    have hv : MixedPred S (fun (v : Fin k ⊕ Fin k → K)
        (_ : Fin U.rvArity ⊕ Fin V.rvArity → RV0 O) => v ∘ Sum.inl = v ∘ Sum.inr) :=
      (MixedPred.iInter fun j : Fin k => MixedPred.eq_vf (.inl j) (.inr j)).congr
        fun _ _ => funext_iff.symm
    have hm := (MixedPred.of_set U.definable).comap (I' := Fin k ⊕ Fin k)
      (R' := Fin U.rvArity ⊕ Fin V.rvArity) Sum.inl Sum.inl
    exact (hm.and (hv.and (hd.comap Sum.inl id))).congr fun _ _ =>
      and_congr_right fun _ => ⟨fun ⟨he, ht⟩ => Prod.ext he ht.symm,
        fun he => ⟨congrArg Prod.fst he, (congrArg Prod.snd he).symm⟩⟩
  let F := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    U.definable V.definable hf.injOn hf.image_eq hgraph
  refine ⟨MuVFObject.Hom.of_fieldFixed I F (fun _ => rfl) fun x => ?_⟩
  let p := (x.val .vf, x.val .rv)
  have hp : p ∈ fromSorted U.carrier := (mem_fromSorted_iff _).mp (F.domain_subset x.property)
  have hs : MuVFObject.formExt U p = U.form ⟨x.val, F.domain_subset x.property⟩ :=
    (MuVFObject.formExt_of_mem U hp).trans (congrArg U.form (Subtype.ext (mixedPoint_eta x.val)))
  exact hs.symm.trans ((hw _ hp).trans (MuVFObject.formExt_of_mem V (hf.mapsTo hp)))

private theorem vf_cls_partition {k : ℕ} (I : MuVFInputs S) (U : MuVFObject M₀ S k)
    {ι : Type} [Fintype ι] (D : ι → MixedSet O k U.rvArity)
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (hc : ⋃ i, D i = U.carrier) :
    (muVF S).cls U = ∑ i, (muVF S).cls (Section3.MuVFObject.restrict U (D i) (hD i) (hc ▸ subset_iUnion D i)) := by
  let P (B : MixedSet O k U.rvArity) := SortedDefinableOver M₀ S.carrier B ∧ B ⊆ U.carrier
  let obj (B) (h : P B) := Section3.MuVFObject.restrict U B h.1 h.2
  let C := muVF S
  have h₀ : P ∅ := ⟨sortedDefinableOver_empty, empty_subset _⟩
  have hunion {B D} (hB : P B) (hD : P D) : P (B ∪ D) := ⟨hB.1.union hD.1, union_subset hB.2 hD.2⟩
  have hcut (B D) (hB : P B) (hD : P D) (hBD : Disjoint B D) :
      C.IsCut (obj _ (hunion hB hD)) (obj B hB) (obj D hD) :=
    ⟨B, D, hB.1, hD.1, subset_union_left, subset_union_right, hBD, rfl,
      ⟨MuVFObject.Hom.refl I _⟩, ⟨MuVFObject.Hom.refl I _⟩⟩
  obtain ⟨h, he⟩ := finite_scissor_sum (fun B h => C.cls (obj B h)) h₀
    (GradedScissors.cls_eq_zero (C := C) (U := obj ∅ h₀) rfl)
    @hunion (fun B D hB hD hBD => GradedScissors.cls_eq_add (hcut B D hB hD hBD))
    D (fun i => ⟨hD i, hc ▸ subset_iUnion D i⟩) hd
  have heq (W : MuVFObject M₀ S k) (B : MixedSet O k W.rvArity)
      (hd : SortedDefinableOver M₀ S.carrier B) (hs : B ⊆ W.carrier) (eq : B = W.carrier) :
      Section3.MuVFObject.restrict W B hd hs = W := by
    subst B
    revert hd hs
    cases W
    intro _ _
    rfl
  exact (congrArg C.cls (heq U _ h.1 h.2 hc)).symm.trans he

namespace DefFnRep

private abbrev Struct (R : DefFnRep S A) (t : Fin (R.m + R.l) → RV0 O) := t ∘ Fin.castAdd R.l

private def DegreeLabel (R : DefFnRep S A) (i : ℕ) (t : Fin (R.m + R.l) → RV0 O)
    (v : Fin i → RV0 O) : Prop :=
  ∃ h : (RVLeObject.support (R.Struct t)).card = i,
    R.Struct t ∘ (RVLeObject.support (R.Struct t)).orderEmbOfFin h = v

private theorem degreeLabel_iff (R : DefFnRep S A) (i : ℕ)
    (t : Fin (R.m + R.l) → RV0 O) (v : Fin i → RV0 O) :
    R.DegreeLabel i t v ↔ ∃ J : {J : Finset (Fin R.m) // J.card = i},
      RVLeObject.support (R.Struct t) = J.val ∧ R.Struct t ∘ J.val.orderEmbOfFin J.property = v := by
  constructor
  · rintro ⟨h, he⟩
    exact ⟨⟨_, h⟩, rfl, he⟩
  · rintro ⟨J, h, he⟩
    have hc := (congrArg Finset.card h).trans J.property
    exact ⟨hc, by rwa [RVLeObject.orderEmbOfFin_congr h hc J.property]⟩

private theorem mixedPred_support_eq (R : DefFnRep S A) {I X : Type}
    (ρ : Fin (R.m + R.l) → X) (J : Finset (Fin R.m)) :
    MixedPred S (fun (_ : I → K) (t : X → RV0 O) => RVLeObject.support (R.Struct (t ∘ ρ)) = J) := by
  have hz (j : Fin R.m) := mixedRVZero (S := S) (I := I) (ρ (Fin.castAdd R.l j))
  have h (j : Fin R.m) : MixedPred S (fun (_ : I → K) (t : X → RV0 O) =>
      (t (ρ (Fin.castAdd R.l j)) ≠ 0 ↔ j ∈ J)) := by
    by_cases hj : j ∈ J
    · exact (hz j).not.congr fun _ _ => ⟨fun hn => ⟨fun _ => hj, fun _ => hn⟩, fun h => h.mpr hj⟩
    · exact (hz j).congr fun _ _ => by simp [hj]
  exact (MixedPred.iInter h).congr fun _ t => ⟨fun he => Finset.ext fun j =>
    RVLeObject.mem_support.trans (he j), fun he j => by
      rw [← he]
      exact (RVLeObject.mem_support (y := R.Struct (t ∘ ρ)) (i := j)).symm⟩

private theorem degreeSharp_pred (R : DefFnRep S A) (i : ℕ) :
    MixedPred S (fun (v : Fin (n + i) → K) t =>
      (v ∘ Fin.castAdd i, t) ∈ R.carrier ∧ R.DegreeLabel i t (rv O ∘ v ∘ Fin.natAdd n)) := by
  classical
  let Pred (J : {J : Finset (Fin R.m) // J.card = i}) (v : Fin (n + i) → K)
      (t : Fin (R.m + R.l) → RV0 O) :=
    RVLeObject.support (R.Struct t) = J.val ∧
      R.Struct t ∘ J.val.orderEmbOfFin J.property = rv O ∘ v ∘ Fin.natAdd n
  have hd (J) : MixedPred S (Pred J) :=
    (R.mixedPred_support_eq id J.val).and ((MixedPred.iInter fun j : Fin i =>
      mixedPred_rv_eq (S := S) (Fin.natAdd n j)
        (Fin.castAdd R.l (J.val.orderEmbOfFin J.property j))).congr
          fun _ _ => funext_iff.symm)
  exact ((R.definable.comap (Fin.castAdd i) id).and
    ((MixedPred.iInter fun J => (hd J).not).not)).congr fun _ _ =>
      and_congr_right fun _ => (not_forall_not.trans (R.degreeLabel_iff _ _ _).symm)

private def degreeSharp (R : DefFnRep S A) (i : ℕ) : MuVFObject M₀ S (n + i) where
  rvArity := R.m + R.l
  carrier := {x | (x .vf ∘ Fin.castAdd i, x .rv) ∈ R.carrier ∧
    R.DegreeLabel i (x .rv) (rv O ∘ x .vf ∘ Fin.natAdd n)}
  definable := R.degreeSharp_pred i
  dimension := vfDimension_le_arity _
  finiteFibers v := by
    classical
    let y := rv O ∘ v ∘ Fin.natAdd n
    let label (J : {J : Finset (Fin R.m) // J.card = i}) (j : Fin R.m) :=
      if hj : j ∈ J.val then y ((J.val.orderIsoOfFin J.property).symm ⟨j, hj⟩) else 0
    apply (Set.finite_iUnion (fun J => R.finiteFibers (v ∘ Fin.castAdd i) (label J))).subset
    intro t ht
    obtain ⟨hv, hl⟩ := (IntegrationTCVF.Section4.mem_mixedTuple_image_iff v t).mp ht
    obtain ⟨J, hs, he⟩ := (R.degreeLabel_iff i t y).mp hl
    refine mem_iUnion.mpr ⟨J, hv, funext fun j => ?_⟩
    by_cases hj : j ∈ J.val
    · rw [show label J j = y ((J.val.orderIsoOfFin J.property).symm ⟨j, hj⟩) from dite_eq_left hj,
        ← he]
      change _ = R.Struct t (J.val.orderEmbOfFin J.property
        ((J.val.orderIsoOfFin J.property).symm ⟨j, hj⟩))
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    · rw [show label J j = 0 from dite_eq_right hj]
      simpa only [← hs, RVLeObject.mem_support, not_not] using hj
  form x := R.form ⟨_, x.property.1⟩
  form_ne_zero x := R.form_ne_zero ⟨_, x.property.1⟩
  form_graph := (definableRelation_of_mixedPred_rv (Q := fun v t s =>
      ((v ∘ Fin.castAdd i, t) ∈ R.carrier ∧ R.DegreeLabel i t (rv O ∘ v ∘ Fin.natAdd n)) ∧
        ∃ h : (v ∘ Fin.castAdd i, t) ∈ R.carrier, R.form ⟨_, h⟩ = s)
    (((R.degreeSharp_pred i).comap id Sum.inl).and (R.form_graph.comap (Fin.castAdd i) id))).congr
      fun _ _ => ⟨fun ⟨h, _, hf⟩ => ⟨h, hf.symm⟩, fun ⟨h, hf⟩ => ⟨h, h.1, hf.symm⟩⟩

private def degreePattern (R : DefFnRep S A) (i : ℕ) (J : Finset (Fin R.m)) :
    MixedSet O (n + i) (R.m + R.l) :=
  (R.degreeSharp i).carrier ∩ {x | RVLeObject.support (R.Struct (x .rv)) = J}

private theorem degreePattern_definable (R : DefFnRep S A) (i : ℕ) (J : Finset (Fin R.m)) :
    SortedDefinableOver M₀ S.carrier (R.degreePattern i J) :=
  (R.degreeSharp i).definable.inter (R.mixedPred_support_eq id J)

private theorem sharp_isomorphic_degreePattern (R : DefFnRep S A) (I : MuVFInputs S)
    (J : Finset (Fin R.m)) {i : ℕ} (hi : J.card = i) :
    (muVF S).cls (Section3.MuVFObject.restrict (R.degreeSharp i) (R.degreePattern i J)
      (R.degreePattern_definable i J) inter_subset_left) = (muVF S).cls (R.patternPair J).sharp := by
  subst i
  let Q := R.patternPair J
  let i := J.card
  let V := Section3.MuVFObject.restrict (R.degreeSharp i) (R.degreePattern i J)
    (R.degreePattern_definable i J) inter_subset_left
  let f (t : Fin (i + R.l + 1) → RV0 O) := R.unpackPattern J (Fin.init t)
  let a (v : Fin (n + i) → K) := v ∘ Fin.castAdd i
  have tag_eq (t : Fin (i + R.l + 1) → RV0 O) :
      R.Struct (f t) ∘ J.orderEmbOfFin rfl = t ∘ Q.graphFamily.select := by
    funext j
    let j' := J.orderIsoOfFin rfl j
    change R.unpackPattern J (Fin.init t) (Fin.castAdd R.l j'.val) =
      t (Fin.castSucc (Fin.castLE Q.head.le j))
    rw [unpackPattern, Fin.addCases_left, dite_eq_left j'.property,
      show (J.orderIsoOfFin rfl).symm ⟨j'.val, j'.property⟩ = j from
        (J.orderIsoOfFin rfl).symm_apply_apply j]
    rfl
  have src (p : (Fin (n+i) → K) × (Fin (i + R.l + 1) → RV0 O))
      (hp : p ∈ fromSorted Q.sharp.carrier) : (a p.1, Fin.init p.2) ∈ Q.carrier ∧
        p.2 (Fin.last (i + R.l)) = Q.form (a p.1, Fin.init p.2) := by
    obtain ⟨q, hq, he⟩ := hp.1
    have ha : q.1 = a p.1 := congrArg Prod.fst he
    have ht : Fin.snoc (α := fun _ => RV0 O) q.2 (Q.form q) = p.2 := congrArg Prod.snd he
    rw [← ht, Fin.init_snoc, Fin.snoc_last, ← ha]
    exact ⟨hq, rfl⟩
  let g (p : (Fin (n+i) → K) × (Fin (i + R.l + 1) → RV0 O)) := (p.1, f p.2)
  have hmap : MapsTo g (fromSorted Q.sharp.carrier) (fromSorted V.carrier) := by
    intro p hp
    have hQ := (src p hp).1
    have hsup := R.support_unpackPattern J _ hQ.2
    exact ⟨⟨hQ.1, (R.degreeLabel_iff i _ _).mpr ⟨⟨J, rfl⟩, hsup,
      (tag_eq p.2).trans hp.2.symm⟩⟩, hsup⟩
  symm
  apply GradedScissors.cls_eq_of_iso (C := muVF S)
  refine isomorphic_of_tag_recode I Q.sharp V f ⟨hmap, ?_, ?_⟩
    (R.unpackPattern_pred J Fin.castSucc) ?_
  · intro p hp q hq he
    change g p = g q at he
    have hv : (g p).1 = (g q).1 := congrArg Prod.fst he
    have he' : (g p).2 = (g q).2 := congrArg Prod.snd he
    have ht : Fin.init p.2 = Fin.init q.2 := R.unpackPattern_injective J he'
    refine Prod.ext hv ?_
    rw [← Fin.snoc_init_self p.2, ← Fin.snoc_init_self q.2, (src p hp).2, (src q hq).2, hv, ht]
  · intro p hp
    have hp' : ((a p.1, p.2) ∈ R.carrier ∧
        R.DegreeLabel i p.2 (rv O ∘ p.1 ∘ Fin.natAdd n)) ∧
        RVLeObject.support (R.Struct p.2) = J := hp
    obtain ⟨J', hsup, hl⟩ := (R.degreeLabel_iff i _ _).mp hp'.1.2
    have he : J' = ⟨J, rfl⟩ := Subtype.ext (hsup.symm.trans hp'.2)
    rw [he] at hl
    let t := R.packPattern J p.2
    have hft : R.unpackPattern J t = p.2 := R.unpack_packPattern J _ hp'.2
    have ht : (a p.1, t) ∈ Q.carrier := by
      refine ⟨hft.symm ▸ hp'.1.1, fun j => ?_⟩
      have hj : J.orderEmbOfFin rfl j ∈ RVLeObject.support (R.Struct p.2) :=
        hp'.2.symm ▸ (J.orderEmbOfFin_mem rfl j : J.orderEmbOfFin rfl j ∈ J)
      change t (Fin.castAdd R.l j) ≠ 0
      rw [show t (Fin.castAdd R.l j) = R.Struct p.2 (J.orderEmbOfFin rfl j) from Fin.append_left _ _ j]
      exact (RVLeObject.mem_support (y := R.Struct p.2)).mp hj
    let w := Fin.snoc (α := fun _ => RV0 O) t (Q.form (a p.1, t))
    have hfw : f w = p.2 := by simpa only [f, w, Fin.init_snoc] using hft
    have hlabel := tag_eq w
    rw [hfw] at hlabel
    have hpr : (p.1, w) ∈ fromSorted Q.sharp.carrier :=
      ⟨⟨(a p.1, t), ht, rfl⟩, hl.symm.trans hlabel⟩
    exact ⟨(p.1, w), hpr, Prod.ext rfl hfw⟩
  · intro p hp
    rw [MuVFObject.formExt_of_mem Q.sharp hp, MuVFObject.formExt_of_mem V (hmap hp)]
    exact (src p hp).2.trans (R.patternPair_form_of_mem J _ (src p hp).1.1)

private theorem cls_degreeSharp (R : DefFnRep S A) (I : MuVFInputs S) (i : ℕ) :
    (muVF S).cls (R.degreeSharp i) =
      ∑ J : {J : Finset (Fin R.m) // J.card = i}, (muVF S).cls (R.patternPair J.val).sharp := by
  classical
  let D (J : {J : Finset (Fin R.m) // J.card = i}) := R.degreePattern i J.val
  have hd : Pairwise fun J J' => Disjoint (D J) (D J') := by
    intro J J' hne
    exact disjoint_left.mpr fun p hp hp' => hne (Subtype.ext (hp.2.symm.trans hp'.2))
  have hc : ⋃ J, D J = (R.degreeSharp i).carrier := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨_, hj⟩ := mem_iUnion.mp hp
      exact hj.1
    · obtain ⟨J, hJ, _⟩ := (R.degreeLabel_iff i _ _).mp hp.2
      exact mem_iUnion.mpr ⟨J, hp, hJ⟩
  rw [vf_cls_partition I _ D (fun J => R.degreePattern_definable i J.val) hd hc]
  exact Finset.sum_congr rfl fun J _ => R.sharp_isomorphic_degreePattern I J.val J.property

/-- The sum of the sharp chart classes grouped by degree. -/
private theorem sum_patternSharp_eq_sum_degreeSharp (R : DefFnRep S A) (I : MuVFInputs S)
    (b : ℕ) (hb : R.m ≤ b) :
    (∑ J : Finset (Fin R.m), (muVF S).cls (R.patternPair J).sharp) =
    ∑ i : Fin (b + 1), (muVF S).cls (R.degreeSharp i.val) := by
  classical
  let deg (J : Finset (Fin R.m)) : Fin (b + 1) :=
    ⟨J.card, Nat.lt_succ_of_le ((J.card_le_univ.trans_eq (Fintype.card_fin _)).trans hb)⟩
  let c (J : Finset (Fin R.m)) := (muVF S).cls (R.patternPair J).sharp
  simp only [cls_degreeSharp R I]
  refine (Finset.sum_fiberwise_of_maps_to (fun J _ => Finset.mem_univ (deg J)) c).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : Finset.univ.filter (fun J => deg J = i) =
      Finset.univ.filter (fun J => J.card = i.val) := by
    ext J
    simp [deg, Fin.ext_iff]
  rw [hf, ← Finset.sum_subtype_eq_sum_filter]
  simp [c]

private theorem degreeLabel_addTuple (R : DefFnRep S A) {m l : ℕ} (hm : R.m ≤ m)
    (tag : RV0 O) (t : Fin (R.m + R.l) → RV0 O) {i : ℕ} (y : Fin i → RV0 O) :
    let z := R.addTuple (m := m) (l := l) tag t ∘ Fin.castAdd (l + 1)
    (∃ h : (RVLeObject.support z).card = i, z ∘ (RVLeObject.support z).orderEmbOfFin h = y) ↔
      R.DegreeLabel i t y := by
  intro z
  have hp (j : Fin R.m) : z (Fin.castLE hm j) = R.Struct t j := by simp [z, j.isLt]
  have hz (j : Fin m) (hj : R.m ≤ j.val) : z j = 0 := by simp [z, Nat.not_lt.mpr hj]
  have hc : (RVLeObject.support z).card = (RVLeObject.support (R.Struct t)).card := by
    rw [support_eq_map_of_padding hm _ _ hp hz, Finset.card_map]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨hc.symm.trans h, (support_label_eq_of_padding hm _ _ hp hz _ _).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨hc.trans h, support_label_eq_of_padding hm _ _ hp hz _ _⟩

private theorem cls_degreeSharp_add (R T : DefFnRep S A) (I : MuVFInputs S) (i : ℕ) :
    (muVF S).cls ((R.add T).degreeSharp i) =
      (muVF S).cls (R.degreeSharp i) + (muVF S).cls (T.degreeSharp i) := by
  let Q := R.add T
  let m := max R.m T.m
  let l := max R.l T.l
  let U := Q.degreeSharp i
  let a (v : Fin (n + i) → K) := v ∘ Fin.castAdd i
  let D (B : (Fin n → K) → (Fin (m + (l + 1)) → RV0 O) → Prop) :=
    U.carrier ∩ {x | B (a (x .vf)) (x .rv)}
  let left := R.addBranch (le_max_left R.m T.m) (le_max_left R.l T.l) 1
  let right := T.addBranch (le_max_right R.m T.m) (le_max_right R.l T.l) (rv O (-1))
  have defD (Z : DefFnRep S A) (hm : Z.m ≤ m) (hl : Z.l ≤ l) (tag : RV0 O)
      (htag : ∀ j : Fin (m + (l + 1)),
        MixedPred S (fun (_ : Fin n → K) (t : Fin (m + (l + 1)) → RV0 O) => t j = tag)) :
      SortedDefinableOver M₀ S.carrier (D (Z.addBranch hm hl tag)) :=
    U.definable.inter ((Z.addBranch_definable hm hl tag htag).comap (Fin.castAdd i) id)
  have hd (Z : DefFnRep S A) (hm : Z.m ≤ m) (hl : Z.l ≤ l) (tag : RV0 O)
      (htag : ∀ j : Fin (Z.m + Z.l) ⊕ Fin (m + (l + 1)),
        MixedPred S (fun (_ : Fin (n + i) → K) (t : Fin (Z.m + Z.l) ⊕ Fin (m + (l + 1)) → RV0 O) =>
          t j = tag))
      (hdef : SortedDefinableOver M₀ S.carrier (D (Z.addBranch hm hl tag)))
      (hsub : ∀ v t, Z.addBranch hm hl tag v t → (v, t) ∈ Q.carrier)
      (hform : ∀ v t (ht : Z.addBranch hm hl tag v t),
        Q.form ⟨(v, t), hsub v t ht⟩ = Z.form ⟨(v, Z.addDecode hm hl t), ht.1⟩) :
      (Z.degreeSharp i).Isomorphic (Section3.MuVFObject.restrict U _ hdef inter_subset_left) := by
    let z := Z.addTuple (m := m) (l := l) tag
    let V := Section3.MuVFObject.restrict U _ hdef inter_subset_left
    let g (p : (Fin (n + i) → K) × (Fin (Z.m + Z.l) → RV0 O)) := (p.1, z p.2)
    have hmap : MapsTo g (fromSorted (Z.degreeSharp i).carrier) (fromSorted V.carrier) := by
      intro p hp
      have hZ := Z.addBranch_tuple hm hl tag hp.1
      exact ⟨⟨hsub _ _ hZ, (Z.degreeLabel_addTuple hm (l := l) tag _ _).mpr hp.2⟩, hZ⟩
    refine isomorphic_of_tag_recode I (Z.degreeSharp i) V z ⟨hmap, ?_, ?_⟩
      ((Z.addTuple_definable tag htag Sum.inl Sum.inr).congr fun _ _ => eq_comm) ?_
    · intro p hp q hq he
      change g p = g q at he
      have hv : (g p).1 = (g q).1 := congrArg Prod.fst he
      have he' : (g p).2 = (g q).2 := congrArg Prod.snd he
      exact Prod.ext hv ((Z.addDecode_addTuple hm hl tag p.2).symm.trans
        ((congrArg (Z.addDecode hm hl) he').trans (Z.addDecode_addTuple hm hl tag q.2)))
    · intro p hp
      let t := Z.addDecode hm hl p.2
      have hb : Z.addBranch hm hl tag (a p.1) p.2 := hp.2
      have hlabel : Z.DegreeLabel i t (rv O ∘ p.1 ∘ Fin.natAdd n) := by
        apply (Z.degreeLabel_addTuple hm (l := l) tag _ _).mp
        have he : z t = p.2 := hb.2
        exact Eq.mpr (congrArg (fun q => Q.DegreeLabel i q (rv O ∘ p.1 ∘ Fin.natAdd n)) he) hp.1.2
      exact ⟨(p.1, t), ⟨hb.1, hlabel⟩, Prod.ext rfl hb.2⟩
    · intro p hp
      rw [MuVFObject.formExt_of_mem _ hp, MuVFObject.formExt_of_mem V (hmap hp)]
      have hb : Z.addBranch hm hl tag (a p.1) (z p.2) := Z.addBranch_tuple hm hl tag hp.1
      change Z.form ⟨(a p.1, p.2), hp.1⟩ = Q.form ⟨(a p.1, z p.2), hsub _ _ hb⟩
      have he : (⟨(a p.1, p.2), hp.1⟩ : Z.carrier) =
          ⟨(a p.1, Z.addDecode hm hl (z p.2)), hb.1⟩ :=
        Subtype.ext (Prod.ext rfl (Z.addDecode_addTuple hm hl tag p.2).symm)
      exact (congrArg Z.form he).trans (hform _ _ hb).symm
  have hsplit : D left ∪ D right = U.carrier := by
    ext p
    refine ⟨fun hp => hp.elim And.left And.left, fun hp => ?_⟩
    rcases hp.1 with hp' | hp'
    · exact Or.inl ⟨hp, hp'⟩
    · exact Or.inr ⟨hp, hp'⟩
  have hdisj : Disjoint (D left) (D right) := disjoint_left.mpr fun _ h h' =>
    rvNegOne_ne_one ((T.addBranch_last h'.2).symm.trans (R.addBranch_last h.2))
  have hl := defD R (le_max_left _ _) (le_max_left _ _) 1 mixedRVOne
  have hr := defD T (le_max_right _ _) (le_max_right _ _) (rv O (-1)) mixedRVNegOne
  have hiso := MuVFObject.isomorphic_equivalence (k := n + i) I
  apply GradedScissors.cls_eq_add (C := muVF S)
  refine ⟨D left, D right, hl, hr, inter_subset_left, inter_subset_left, hdisj, hsplit, ?_, ?_⟩
  · exact hiso.symm (hd R _ _ _ mixedRVOne hl (fun _ _ => Or.inl) fun _ _ => R.add_form_left T)
  · exact hiso.symm (hd T _ _ _ mixedRVNegOne hr (fun _ _ => Or.inr) fun _ _ => R.add_form_right T)

/-- Disjoint union of representatives is addition of the sharp lift classes. -/
theorem sum_patternSharp_add (R T : DefFnRep S A) (I : MuVFInputs S) :
    (∑ J : Finset (Fin (R.add T).m), (muVF S).cls ((R.add T).patternPair J).sharp) =
      (∑ J : Finset (Fin R.m), (muVF S).cls (R.patternPair J).sharp) +
      (∑ J : Finset (Fin T.m), (muVF S).cls (T.patternPair J).sharp) := by
  let b := max R.m T.m
  rw [(R.add T).sum_patternSharp_eq_sum_degreeSharp I b le_rfl,
    R.sum_patternSharp_eq_sum_degreeSharp I b (le_max_left _ _),
    T.sum_patternSharp_eq_sum_degreeSharp I b (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cls_degreeSharp_add R T I i

end DefFnRep

end IntegrationTCVF.Section5

end

/-! ## Representatives from terminal labels -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {n k l : ℕ} {A : Set (Fin n → K)} {I : Type}

attribute [local instance] Preorder.topology

@[expose] def encodeTerminal (e : Fin l ≃ I) (select : Fin k → I) (t : I → RV0 O) :
    Fin (k + (l + l)) → RV0 O := by
  classical
  exact Fin.append (t ∘ select)
    (Fin.append (fun i => if t (e i) = 0 then rv O (-1) else 1)
      (fun i => if t (e i) = 0 then 1 else t (e i)))

theorem encodeTerminal_injective (e : Fin l ≃ I) (select : Fin k → I) :
    Function.Injective (encodeTerminal (O := O) e select) := by
  classical
  intro s t h
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  have h₁ := congrFun h (Fin.natAdd k (Fin.castAdd l i))
  have h₂ := congrFun h (Fin.natAdd k (Fin.natAdd l i))
  simp only [encodeTerminal, Fin.append_right, Fin.append_left] at h₁ h₂
  by_cases hs : s (e i) = 0 <;> by_cases ht : t (e i) = 0
  · exact hs.trans ht.symm
  · exact (DefFnRep.rvNegOne_ne_one (by simpa [hs, ht] using h₁)).elim
  · exact (DefFnRep.rvNegOne_ne_one (by simpa [hs, ht] using h₁.symm)).elim
  · simpa only [ite_eq_right hs, ite_eq_right ht] using h₂

theorem encodeTerminal_definable {J V : Type} (e : Fin l ≃ I) (select : Fin k → I)
    (src : I → J) (dst : Fin (k + (l + l)) → J) :
    MixedPred (O := O) (J := L) (P := P) S
      (fun (_ : V → K) (t : J → RV0 O) => encodeTerminal e select (t ∘ src) = t ∘ dst) := by
  classical
  refine (MixedPred.iInter fun i : Fin (k + (l + l)) => ?_).congr fun _ _ => funext_iff.symm
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [encodeTerminal, Fin.append_left, Function.comp_apply] using
      (MixedPred.eq_rv (S := S) (I := V) (src (select i)) (dst (Fin.castAdd (l + l) i)))
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · let hz := DefFnRep.mixedRVZero (S := S) (I := V) (src (e i))
      let hn := DefFnRep.mixedRVNegOne (S := S) (I := V) (dst (Fin.natAdd k (Fin.castAdd l i)))
      let ho := DefFnRep.mixedRVOne (S := S) (I := V) (dst (Fin.natAdd k (Fin.castAdd l i)))
      refine ((hz.and hn).or (hz.not.and ho)).congr ?_
      intro _ t
      simp only [encodeTerminal, Fin.append_right, Fin.append_left, Function.comp_apply]
      by_cases h : t (src (e i)) = 0 <;> simp [h] <;> exact eq_comm
    · let hz := DefFnRep.mixedRVZero (S := S) (I := V) (src (e i))
      let ho := DefFnRep.mixedRVOne (S := S) (I := V) (dst (Fin.natAdd k (Fin.natAdd l i)))
      let he := MixedPred.eq_rv (S := S) (I := V) (src (e i)) (dst (Fin.natAdd k (Fin.natAdd l i)))
      refine ((hz.and ho).or (hz.not.and he)).congr ?_
      intro _ t
      simp only [encodeTerminal, Fin.append_right, Function.comp_apply]
      by_cases h : t (src (e i)) = 0
      · simpa [h] using (eq_comm (a := t (dst (Fin.natAdd k (Fin.natAdd l i)))) (b := (1 : RV0 O)))
      · simp [h]

variable (F : RetainedFieldFamily (O := O) (canonicalStructure (L := L) O hO.out P) S n k)
  (e : Fin l ≃ F.tags) (j : F.tags)

@[expose] def terminalCarrier : Set ((Fin n → K) × (Fin (k + (l + l)) → RV0 O)) :=
  {p | ∃ t : F.tags → RV0 O, (p.1, t) ∈ F.carrier ∧ (∀ i : Fin k, t (F.select i) ≠ 0) ∧
    encodeTerminal e F.select t = p.2}

/-- Keep the full-degree part of a terminal family, encoding zero coordinates among its tags. -/
@[expose] def DefFnRep.ofTerminal
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0) : DefFnRep S A := by
  classical
  letI : Finite F.tags := Finite.of_injective e.symm e.symm.injective
  let C := terminalCarrier F e
  let U := Fin (k + (l + l))
  let w (p : C) := p.property.choose j
  have hform (p : C) {t : F.tags → RV0 O} (he : encodeTerminal e F.select t = p.val.2) :
      w p = t j := congrFun (encodeTerminal_injective e F.select
        (p.property.choose_spec.2.2.trans he.symm)) j
  have hF : MixedPred (O := O) (J := L) (P := P) S
      (fun (a : Fin n → K) (t : F.tags → RV0 O) => (a, t) ∈ F.carrier) := by
    let ρ : ∀ s, MixedVariables n F.tags s → VRVars (Fin n) F.tags s
      | .vf => id
      | .rv => id
    exact F.definable.pullback_relabel ρ
  have hd {V : Type} (f : F.tags → V) (g : U → V) :
      MixedPred (O := O) (J := L) (P := P) S (fun (a : Fin n → K) (t : V → RV0 O) =>
        (a, t ∘ f) ∈ F.carrier ∧
        (∀ i, t (f (F.select i)) ≠ 0) ∧ encodeTerminal e F.select (t ∘ f) = t ∘ g) :=
    (hF.comap id f).and
      ((MixedPred.iInter fun i => (DefFnRep.mixedRVZero (f (F.select i))).not).and
        (encodeTerminal_definable e F.select f g))
  exact {
    m := k
    l := l + l
    carrier := C
    subset := fun p h => hA (p.1, h.choose) h.choose_spec.1
    definable := (DefFnRep.mixedExistsRV (hd Sum.inr Sum.inl)).congr fun _ _ => Iff.rfl
    tag_ne_zero := by
      rintro p ⟨t, _, _, rfl₁⟩ i
      rw [← rfl₁]
      induction i using Fin.addCases with
      | left i =>
        simp only [encodeTerminal, Fin.append_right, Fin.append_left]
        split
        · exact rv_neg_one_ne_zero
        · exact rv_one_ne_zero
      | right i =>
        simp only [encodeTerminal, Fin.append_right]
        split
        · exact rv_one_ne_zero
        · assumption
    finiteFibers := by
      intro a v
      refine ((F.finiteFibers a v).image (encodeTerminal e F.select)).subset ?_
      rintro _ ⟨⟨t, ht, _, rfl⟩, he⟩
      exact ⟨t, ⟨ht, funext fun i => (Fin.append_left _ _ i).symm.trans (congrFun he i)⟩, rfl⟩
    form := w
    form_ne_zero := fun p => hw _ p.property.choose_spec.1
    form_graph := by
      let f : F.tags → (U ⊕ Fin 1) ⊕ F.tags := Sum.inr
      let g : U → (U ⊕ Fin 1) ⊕ F.tags := Sum.inl ∘ Sum.inl
      refine (DefFnRep.mixedExistsRV ((hd f g).and
        (MixedPred.eq_rv (f j) (Sum.inl (Sum.inr 0))))).congr fun a t => ?_
      change (∃ u : F.tags → RV0 O, ((a, u) ∈ F.carrier ∧
        (∀ i, u (F.select i) ≠ 0) ∧ encodeTerminal e F.select u = t ∘ Sum.inl) ∧
        u j = t (.inr 0)) ↔ _
      constructor
      · rintro ⟨u, hu, hval⟩
        exact ⟨⟨u, hu⟩, (hform _ hu.2.2).trans hval⟩
      · rintro ⟨hp, hval⟩
        exact ⟨hp.choose, hp.choose_spec, hval⟩ }

theorem DefFnRep.ofTerminal_form
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0)
    {a : Fin n → K} {t : F.tags → RV0 O} (ht : (a, t) ∈ F.carrier)
    (hn : ∀ i, t (F.select i) ≠ 0) :
    (DefFnRep.ofTerminal F e j hA hw).form ⟨(a, encodeTerminal e F.select t), ⟨t, ht, hn, rfl⟩⟩ = t j := by
  exact congrFun (encodeTerminal_injective e F.select
    (Classical.choose_spec (show (a, encodeTerminal e F.select t) ∈ terminalCarrier F e from
      ⟨t, ht, hn, rfl⟩)).2.2) j

theorem DefFnRep.ofTerminal_labels_ne_zero
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0)
    (a : Fin n → K) (x : ((DefFnRep.ofTerminal F e j hA hw).fiberLe a).carrier) (i : Fin k) :
    ((DefFnRep.ofTerminal F e j hA hw).fiberLe a).label x i ≠ 0 := by
  classical
  obtain ⟨t, _, ht, he⟩ := x.property
  change x.val (Fin.castAdd (l + l) i) ≠ 0
  have h : x.val (Fin.castAdd (l + l) i) = t (F.select i) :=
    (congrFun he _).symm.trans (Fin.append_left _ _ i)
  exact fun hz => ht i (h.symm.trans hz)

theorem DefFnRep.ofTerminal_fiber_isomorphic
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0)
    (a : Fin n → K) (reg : RVRegularityInputs (baseAt S a))
    (U : MuRVObject M₀ (baseAt S a) k) (f : Fin U.arity ≃ F.tags)
    (hc : ∀ x, x ∈ U.carrier ↔ (a, x ∘ f.symm) ∈ F.carrier ∧ ∀ i, x (f.symm (F.select i)) ≠ 0)
    (hl : ∀ x : U.carrier, U.label x = x.val ∘ f.symm ∘ F.select)
    (hf : ∀ x : U.carrier, U.form x = x.val (f.symm j)) :
    U.Isomorphic ((DefFnRep.ofTerminal F e j hA hw).fiberComponent a k) := by
  classical
  let R := DefFnRep.ofTerminal F e j hA hw
  let V := R.fiberComponent a k
  have hn := DefFnRep.ofTerminal_labels_ne_zero F e j hA hw a
  change U.Isomorphic V
  let g (x : U.carrier) : V.carrier :=
    ⟨encodeTerminal e F.select (x.val ∘ f.symm), by
      let t : Fin (R.fiberLe a).arity → RV0 O := encodeTerminal e F.select (x.val ∘ f.symm)
      change t ∈ (R.fiberLe a).degreeSet R.m
      rw [(R.fiberLe a).degreeSet_self_of_ne_zero hn]
      exact ⟨x.val ∘ f.symm, ((hc _).mp x.property).1, ((hc _).mp x.property).2, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · intro x y he
      have h : x.val ∘ f.symm = y.val ∘ f.symm :=
        encodeTerminal_injective e F.select (congrArg Subtype.val he)
      apply Subtype.ext
      funext i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (f i)
    · intro y
      obtain ⟨t, ht, hn, he⟩ := y.property.1
      have htf : (t ∘ f) ∘ f.symm = t := funext fun i => congrArg t (f.apply_symm_apply i)
      have hmem : t ∘ f ∈ U.carrier := (hc _).mpr
        ⟨htf.symm ▸ ht, fun i => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hn i⟩
      exact ⟨⟨_, hmem⟩, Subtype.ext ((congrArg (encodeTerminal e F.select) htf).trans he)⟩
  let iso := Equiv.ofBijective g hg
  apply isomorphic_of_label_form reg U V iso
  · have h₁ := mixedPred_of_isRVSet (I := Empty) U.definable
      (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin (k + (l + l)))
    have h₂ := encodeTerminal_definable (S := baseAt S a) (V := Empty) e F.select
      (Sum.inl ∘ f.symm : F.tags → Fin U.arity ⊕ Fin (k + (l + l))) Sum.inr
    change isRVSet M₀ (baseAt S a)
      {t | ∃ x : U.carrier, x.val = t ∘ Sum.inl ∧ (iso x).val = t ∘ Sum.inr}
    have hgraph : MixedPred (O := O) (J := L) (P := P) (baseAt S a)
        (fun (_ : Empty → K) (t : Fin U.arity ⊕ Fin (k + (l + l)) → RV0 O) =>
          ∃ x : U.carrier, x.val = t ∘ Sum.inl ∧ (iso x).val = t ∘ Sum.inr) := by
      refine (h₁.and h₂).congr fun _ t => ?_
      change (t ∘ Sum.inl ∈ U.carrier ∧ encodeTerminal e F.select (t ∘ Sum.inl ∘ f.symm) = t ∘ Sum.inr) ↔ _
      constructor
      · rintro ⟨hm, h⟩
        exact ⟨⟨_, hm⟩, rfl, h⟩
      · rintro ⟨x, hx, he⟩
        exact ⟨hx ▸ x.property, (congrArg (fun z => encodeTerminal e F.select (z ∘ f.symm)) hx).symm.trans he⟩
    exact isRVSet_of_mixedPred hgraph
  · intro x
    let y : (R.fiberLe a).carrier := ⟨(g x).val, (g x).property.1⟩
    have hs := RVLeObject.support_eq_univ (hn y)
    have he := Finset.orderEmbOfFin_unique (s := RVLeObject.support ((R.fiberLe a).label y))
      (f := id) (g x).property.2 (fun i => hs.symm ▸ Finset.mem_univ i) strictMono_id
    rw [show V.label (iso x) = (R.fiberLe a).label y ∘
      (RVLeObject.support ((R.fiberLe a).label y)).orderEmbOfFin (g x).property.2 from rfl, ← he, hl]
    exact funext (Fin.append_left _ _)
  · intro x
    exact (hf x).trans ((DefFnRep.ofTerminal_form F e j hA hw
      ((hc _).mp x.property).1 ((hc _).mp x.property).2).symm)

/-- The encoded fiber represents the same measured class as any numbering of the terminal tags. -/
theorem DefFnRep.ofTerminal_fiberClass
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0)
    (a : Fin n → K) (reg : RVRegularityInputs (baseAt S a))
    (U : MuRVObject M₀ (baseAt S a) k) (f : Fin U.arity ≃ F.tags)
    (hc : ∀ x, x ∈ U.carrier ↔ (a, x ∘ f.symm) ∈ F.carrier ∧ ∀ i, x (f.symm (F.select i)) ≠ 0)
    (hl : ∀ x : U.carrier, U.label x = x.val ∘ f.symm ∘ F.select)
    (hf : ∀ x : U.carrier, U.form x = x.val (f.symm j)) :
    (∑ i : Fin (k + 1), (muRV M₀ (baseAt S a)).cls
      ((DefFnRep.ofTerminal F e j hA hw).fiberComponent a i)) = (muRV M₀ (baseAt S a)).cls U := by
  classical
  let R := DefFnRep.ofTerminal F e j hA hw
  rw [Finset.sum_eq_single (Fin.last k)]
  · exact (GradedScissors.cls_eq_of_iso (C := muRV M₀ (baseAt S a))
      (DefFnRep.ofTerminal_fiber_isomorphic F e j hA hw a reg U f hc hl hf)).symm
  · intro i _ hi
    apply GradedScissors.cls_eq_zero (C := muRV M₀ (baseAt S a))
    exact (R.fiberLe a).degreeSet_eq_empty_of_ne_zero
      (DefFnRep.ofTerminal_labels_ne_zero F e j hA hw a) (fun h => hi (Fin.ext h))
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem terminalCarrier_proper (hF : IsProperInvariant O F.carrier) :
    IsProperInvariant O (terminalCarrier F e) := by
  classical
  obtain ⟨b, hb, hbounded⟩ := (isBoundedVF_iff _).mp hF.bounded
  obtain ⟨d, hd, hdb⟩ := (isDoublyBoundedRV_iff _).mp hF.doublyBounded
  obtain ⟨r, hr, hinv⟩ := hF.radius
  have hmin : 0 < min d 1 := lt_min (zero_lt_iff.mpr hd) zero_lt_one
  refine ⟨(isBoundedVF_iff _).mpr ⟨b, hb, ?_⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨min d 1, hmin.ne', ?_⟩, r, hr, fun t => ?_⟩
  · rintro a ⟨p, ⟨t, ht, -, -⟩, rfl⟩
    exact hbounded p.1 ⟨(p.1, t), ht, rfl⟩
  · rintro _ ⟨p, ⟨t, ht, -, he⟩, rfl⟩
    rw [← he]
    have hcoord i : min d 1 ≤ unsignedValue O (t i) ∧ unsignedValue O (t i) ≤ (min d 1)⁻¹ :=
      ⟨(min_le_left _ _).trans (hdb _ ⟨_, ht, rfl⟩ i).1,
        (hdb _ ⟨_, ht, rfl⟩ i).2.trans (inv_anti₀ hmin (min_le_left _ _))⟩
    have hunit : min d 1 ≤ (1 : O.ValueGroup) ∧ (1 : O.ValueGroup) ≤ (min d 1)⁻¹ :=
      ⟨min_le_right _ _, by simpa using inv_anti₀ hmin (min_le_right d 1)⟩
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [encodeTerminal, Fin.append_left, Function.comp_apply] using hcoord (F.select i)
    | right i =>
      induction i using Fin.addCases with
      | left i =>
        simp only [encodeTerminal, Fin.append_right, Fin.append_left]
        split <;> simpa [unsignedValue_rv] using hunit
      | right i =>
        simp only [encodeTerminal, Fin.append_right]
        split
        · simpa using hunit
        · exact hcoord (e i)
  · refine (isInvariant_const_iff hr).mpr ?_
    rintro a ⟨u, hu, hn, he⟩ b hb
    exact ⟨u, (isInvariant_const_iff hr).mp (hinv u) a hu hb, hn, he⟩

/-- A proper terminal family retains its proper pair after encoding the tags. -/
theorem DefFnRep.ofTerminal_proper {F₀ : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F₀)
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0)
    (hF : IsProperInvariant O F.carrier) :
    let R := DefFnRep.ofTerminal F e j hA hw
    let i := Fin.natAdd k (Fin.natAdd l (e.symm j))
    (∀ p : R.carrier, p.val.2 i = R.form p) ∧
      IsProperInvariantPair (L := L) (P := P) R.carrier (fun p => p.2 i) := by
  classical
  let R := DefFnRep.ofTerminal F e j hA hw
  let i := Fin.natAdd k (Fin.natAdd l (e.symm j))
  have he (p : R.carrier) : p.val.2 i = R.form p := by
    let t : F.tags → RV0 O := p.property.choose
    have ht := p.property.choose_spec
    have hnj : t j ≠ 0 := hw (p.val.1, t) ht.1
    change p.val.2 i = t j
    calc
      _ = encodeTerminal e F.select t i := (congrFun ht.2.2 i).symm
      _ = _ := by simp only [i, encodeTerminal, Fin.append_right, Equiv.apply_symm_apply,
        ite_eq_right hnj]
  let w (p : (Fin n → K) × (Fin (k + (l + l)) → RV0 O)) := p.2 i
  have hp : IsProperInvariant O R.carrier := terminalCarrier_proper F e hF
  have hf : MapDefinable (L := L) (P := P) (formValue w) := by
    refine (MixedPred.eq_rv (.inl i) (.inr (0 : Fin 1))).congr fun a t => ?_
    change t (.inl i) = t (.inr 0) ↔
      ((Fin.elim0 : Fin 0 → K), fun _ : Fin 1 => t (.inl i)) = (a ∘ Sum.inr, t ∘ Sum.inr)
    exact ⟨fun h => Prod.ext (Subsingleton.elim _ _) (funext fun j => by
      rw [Fin.fin_one_eq_zero j]; exact h), fun h => congrFun (congrArg Prod.snd h) 0⟩
  obtain ⟨r, hr, hi⟩ := hp.radius
  have hd := IntegrationTCVF.Section4.MixedPred.toTop R.definable
  refine ⟨he, ?_⟩
  change IsProperInvariant O R.carrier ∧ IsProperCovariant (L := L) O P R.carrier (formValue w)
  exact ⟨hp, by
    apply isProperCovariant_formValue cov hd hf hp
    · intro p h h0
      exact R.form_ne_zero ⟨p, h⟩ ((he ⟨p, h⟩).symm.trans h0)
    · refine ⟨fun _ => r, fun _ => 1, valueGraphDefinable_const hd hf _,
        valueGraphDefinable_const hd hf _, fun t _ => ?_⟩
      refine ⟨hr, one_ne_zero, fun _ _ _ _ _ i => i.elim0, ?_, ?_⟩
      · exact (isInvariant_const_iff hr).mpr fun a ha b hb =>
          ⟨(isInvariant_const_iff hr).mp (hi (leftPart t)) a ha.1 hb, ha.2⟩
      · exact isInvariant_iff.mpr fun a b _ => by rw [Subsingleton.elim a b]⟩

end IntegrationTCVF.Section5

end
