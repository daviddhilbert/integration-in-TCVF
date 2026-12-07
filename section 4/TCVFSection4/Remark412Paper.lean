module
public import TCVFSection4.PaperSpecialPrepared
import all TCVFSection4.RelativeProperSpecial
import all TCVFSection4.CenterPreparation
import all TCVFSection4.Proposition413Core
import all TCVFSection4.PaperSpecialPrepared
/-! # Remark 4.12: pseudo and unary proper preparation -/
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
attribute [local instance] Preorder.topology
local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" n ", " r "]" => (Fin (n + 1) → K) × (Fin r → RV0 O)
local notation "Mask[" n ", " r "]" => (Pt[n, r] → Finset (Fin (n + 1)))
local notation:max "projectTags[" p "]" => Prod.map id (· ∘ p)
local notation "DefSet" => MixedPred (O := O) (J := L) (P := P)
local notation "AllLive" => fun _ => Finset.univ
private theorem pseudoDescendingStep {S : SortedSubstructure M₀}
    {n r : ℕ} {B : Set Pt[n, r]} {J : Mask[n, r]} {T : Centripetal O n r}
    (hT : T.Valid .pseudo B) (hdef : CentripetalDefinable S T)
    (hzero : ∀ y ∈ B, ∀ i ∉ J y, y.1 i = 0)
    (hnz : ∀ y ∈ B, T.InLocus y → y.1 T.coord ≠ 0) :
    ∃ J', IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) 1 B J T.lift J' ∧
      ∀ y ∈ T.lift '' B, ∀ i ∉ J' y, y.1 i = 0 := by
  classical
  have hinj := IntegrationTCVF.Section4.Centripetal.lift_injOn T hT
  let J' : Mask[n, r + 1] := fun z =>
    if h : ∃ y ∈ B, T.lift y = z then
      if T.Collapsed h.choose then (J h.choose).erase T.coord else J h.choose
    else ∅
  have hJ y (hy : y ∈ B) :
      J' (T.lift y) = if T.Collapsed y then (J y).erase T.coord else J y := by
    have h : ∃ x ∈ B, T.lift x = T.lift y := ⟨y, hy, rfl⟩
    simp only [J', dite_eq_left h, hinj h.choose_spec.1 hy h.choose_spec.2]
  refine ⟨J', .centripetal B T hT hdef trivial trivial ⟨?_, ?_⟩ hJ, ?_⟩
  · exact fun y hy hl => by_contra fun hi => hnz y hy hl (hzero y hy _ hi)
  · intro y hy z hz _ hm he
    have hv : y.1 = z.1 := funext fun i => by
      by_cases hi : i ∈ J y
      · have hi' : i ∈ J z := hm ▸ hi
        simpa [unliftPoint, hi, hi'] using congrFun (congrArg Prod.fst he) i
      · exact (hzero y hy i hi).trans (hzero z hz i (hm ▸ hi)).symm
    exact congrArg T.focus (Prod.ext hv (congrArg (fun w => w.2.2) he))
  · rintro _ ⟨y, hy, rfl⟩ i hi
    rw [hJ y hy] at hi
    by_cases he : i = T.coord
    · subst i
      by_cases hc : T.Collapsed y
      · have hf : y.1 T.coord = T.focus y := by
          simpa [Centripetal.collapseRadius, hT.kind_spec.1, sameClass_zero] using hc.2
        have hpt : T.liftPoint = 0 := (Valuation.zero_iff _).mp (by
          rw [← unsignedValue_rv, hT.liftPoint_rv, hT.center_value, hT.kind_spec.1])
        simp [Centripetal.lift, hc, hf, hpt]
      · have hiz := hzero y hy T.coord (by simpa [hc] using hi)
        have hl : ¬ T.InLocus y := fun h => hnz y hy h hiz
        simp [Centripetal.lift, hc, hl, hiz]
    · exact (Function.update_of_ne he _ _).trans (hzero y hy i (by split_ifs at hi <;>
        simpa [he] using hi))
private theorem translation_recovers_label {_S : SortedSubstructure M₀} {n : ℕ} {I : Type}
    (C : CoordinatePreparation O (Fin (n + 1)) I)
    {x z : PreparationPoint O (Fin (n + 1)) I}
    (he : preparationLabel (C.map x) = preparationLabel (C.map z)) :
    preparationLabel x = preparationLabel z := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · by_cases hi : i = C.coord
    · subst i
      exact congrFun (congrArg Prod.snd he) none
    · simpa only [preparationLabel, Function.comp_apply, C.untouched _ hi] using
        congrFun (congrArg Prod.fst he) i
  · exact congrFun (congrArg Prod.snd he) (some j)
private theorem pseudoDescendingTranslation {S : SortedSubstructure M₀}
    (F₀ : FieldTerms (convexLanguage L)) (m : L.Term Empty)
    (hm : m.realize (Empty.elim : Empty → K) = -1)
    (hF₀ : letI := convexStructure O L; InterpretsFieldTerms (K := K) F₀)
    (hz : (0 : K) ∈ S.carrier .vf) {n r : ℕ} {I : Type} [Finite I]
    {A : Set (PreparationPoint O (Fin (n + 1)) I)} {C : CoordinatePreparation O (Fin (n + 1)) I}
    (valid : C.ValidOn O A) (graph : TranslationGraph (S := S) A C)
    (pick : I → Fin r) {B : Set (Pt[n, r])}
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ B))
    (hmap : MapsTo (projectTags[pick]) B A) {J : Mask[n, r]}
    (hzero : ∀ y ∈ B, ∀ i ∉ J y, y.1 i = 0) :
    ∃ (s : ℕ) (g : Pt[n, r] → Pt[n, s]) (pick' : Option I → Fin s) (J' : Mask[n, s]),
      IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) 1 B J g J' ∧
      EqOn (projectTags[pick'] ∘ g) (C.map ∘ projectTags[pick]) B ∧
      (∀ y ∈ g '' B, ∀ i ∉ J' y, y.1 i = 0) ∧
      ∀ x ∈ B, ∀ z ∈ B, preparationLabel (C.map (projectTags[pick] x)) =
        preparationLabel (C.map (projectTags[pick] z)) → x.2 = z.2 → (g x).2 = (g z).2 := by
  classical
  let B' := regularize O '' B
  let lead := Fin.castAdd r C.coord
  let old (i : I) := Fin.natAdd (n + 1) (pick i)
  let tag (i : Option I) := i.elim lead old
  let label (p : (Fin (n + 1) → RV0 O) × (Fin ((n + 1) + r) → RV0 O)) :=
    Sum.elim p.1 (p.2 ∘ old)
  let f (x : Pt[n, (n + 1) + r]) :=
    focusValue A C (Function.update x.1 C.coord 0) (x.2 ∘ tag)
  let U : Centripetal O n ((n + 1) + r) :=
    ⟨C.coord, lead, {p ∈ polydiscRVMap O '' B' | C.LabelInLocus (label p)},
      f, fun _ => 0, fun _ => 0, 0, 0, 0⟩
  have hlead (x : Pt[n, r]) : (regularize O x).2 lead = rv O (x.1 C.coord) :=
    Fin.append_left (rv O ∘ x.1) x.2 _
  have hold (x : Pt[n, r]) (i : I) : (regularize O x).2 (old i) = x.2 (pick i) :=
    Fin.append_right (rv O ∘ x.1) x.2 _
  have hloc (x : Pt[n, r]) (hx : x ∈ B) :
      U.InLocus (regularize O x) ↔ C.LabelInLocus (packPullbackLabel (projectTags[pick] x)) := by
    have he : label (polydiscRVMap O (regularize O x)) =
        packPullbackLabel (projectTags[pick] x) := funext (Sum.rec (fun _ => rfl) (hold x))
    exact ⟨fun h => he ▸ h.2, fun h => ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, he.symm ▸ h⟩⟩
  have hf (x : Pt[n, r]) (hx : x ∈ B) : f (regularize O x) =
      C.translation.offset (C.splitSource (projectTags[pick] x)).1 (rv O (x.1 C.coord)) := by
    change focusValue A C (Function.update x.1 C.coord 0) ((regularize O x).2 ∘ tag) = _
    rw [show (regularize O x).2 ∘ tag =
      fun i => i.elim (rv O (x.1 C.coord)) (x.2 ∘ pick) from by
        funext i
        cases i with
        | none => exact hlead x
        | some i => exact hold x i]
    let y := (x.1, x.2 ∘ pick)
    obtain ⟨u, hu⟩ := mixedTuple_surjective (O := O) y
    obtain ⟨z, hz⟩ := mixedTuple_surjective (O := O) (C.map y)
    have hw : FocusWitness A C (Function.update x.1 C.coord 0)
        (fun i => i.elim (rv O (x.1 C.coord)) (x.2 ∘ pick)) u z := by
      exact ⟨⟨hu ▸ hmap hx, by rw [hu, hz]⟩,
        fun i => (congrFun (congrArg Prod.fst hu) i.val).trans
          (Function.update_of_ne i.property _ _).symm,
        fun i => congrFun (congrArg Prod.snd hu) i,
        (congrArg (rv O) (congrFun (congrArg Prod.fst hu) C.coord)).symm⟩
    rw [focusValue, ite_eq_left ⟨u, z, hw⟩, CoordinatePreparation.splitSource_fst]
    congr 2
    funext i
    exact Function.update_of_ne i.property _ _
  have hfocusRV (x : Pt[n, (n + 1) + r]) (hx : x ∈ B') (hl : U.InLocus x) :
      rv O (x.1 U.coord) ≠ 0 ∧ rv O (f x) = rv O (x.1 U.coord) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have h := (hloc y hy).mp hl
    obtain ⟨hn, hr⟩ := C.valid_at valid (subset_rvHull O A (hmap hy)) h
    refine ⟨hn, ?_⟩
    rw [hf y hy]
    change rv O (C.translation.offset _ (rv O ((projectTags[pick] y).1 C.coord))) = _
    rwa [C.offset_of_mem _ _ ((C.inLocus_iff _).mpr h)]
  have hvalid : U.Valid .pseudo B' := by
    refine ⟨?_, fun _ h => h.1, ?_, fun x hx hl => (hfocusRV x hx hl).2,
      ?_, ?_, by simp [U], ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact hlead x
    · intro y a
      simp [U, f]
    · intro p _
      simpa [U] using IntegrationTCVF.Section4.isInvariant_infty (O := O)
        {a : Fin (n + 1) → K | (a,p.2) ∈ B' ∧ rv O ∘ a = p.1}
    · intro p _
      simpa [U] using IntegrationTCVF.Section4.isCovariant_infty (O := O) (fun _ : Unit => 0)
        {a : Fin (n + 1) → K | (a,p.2) ∈ B' ∧ rv O ∘ a = p.1}
        (fun a (_ : Unit) => f (a,p.2))
    all_goals simp [U]
  have hB' : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ B') :=
    IntegrationTCVF.Section4.mixedPred_image
      ((hB.comap Sum.inl Sum.inl).and IntegrationTCVF.Section4.mixedPred_regularize_graph)
  have hfocus := IntegrationTCVF.Section4.pseudoFocus_definable F₀ m hm hF₀ hz graph tag
  have hne (x : Pt[n, (n + 1) + r]) (hx : x ∈ B') :
      U.InLocus x ↔ f x ≠ 0 := by
    refine ⟨fun hl he => (hfocusRV x hx hl).1 (by rw [← (hfocusRV x hx hl).2, he, map_zero]),
      fun h => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    by_contra hn
    exact h ((hf y hy).trans (C.offset_of_not _ _ (mt (C.inLocus_iff _).mp
      (mt (hloc y hy).mpr hn))))
  have hzdef : DefSet S (I := Fin (n + 1) ⊕ Unit) (R := Fin ((n + 1) + r))
      (fun v _ => v (.inr ()) = 0) :=
    SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
      (Var := VRVars (Fin (n + 1) ⊕ Unit) _) .vf (.inr ()) ⟨0, hz⟩
  have hmoved := ((hB'.comap Sum.inl id).and (hfocus.and hzdef.not)).exists_vf.congr
    (Q' := fun v t => (v,t) ∈ B' ∧ f (v,t) ≠ 0) (fun v t => by
      change (∃ y : Unit → K, (v,t) ∈ B' ∧ y () = f (v,t) ∧ y () ≠ 0) ↔ _
      exact ⟨fun ⟨y,h,he,hn⟩ => ⟨h,he ▸ hn⟩,
        fun ⟨h,hn⟩ => ⟨fun _ => f (v,t),h,rfl,hn⟩⟩)
  have hlocdef : DefSet S (I := Empty) (R := Fin (n + 1) ⊕ Fin ((n + 1) + r))
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ U.locus) := by
    refine (IntegrationTCVF.Section4.Centripetal.mixedPred_mem_polydiscImage
      (C := {x ∈ B' | f x ≠ 0}) hmoved).congr fun _ t => ?_
    refine ⟨fun ⟨x, ⟨hx, hn⟩, he⟩ => he ▸ (hne x hx).mpr hn, fun h => ?_⟩
    obtain ⟨x,hx,he⟩ := h.1
    have hxloc : U.InLocus x := (show polydiscRVMap O x ∈ U.locus from he.symm ▸ h)
    exact ⟨x, ⟨hx, (hne x hx).mp hxloc⟩, he⟩
  have hrad := IntegrationTCVF.Section4.mixedPred_centerStep_radius hlocdef hz
  rw [map_zero] at hrad
  have hdef : CentripetalDefinable S U :=
    ⟨hlocdef, hfocus, hrad, hrad, by
      rw [show U.center = 0 from rfl, ← map_zero (rv O),
        ← canonicalStructure_rvMap (L := L) O hO.out P]
      exact S.rvMap_mem hz, hz⟩
  let J₀ : Mask[n, (n + 1) + r] := fun y => J (y.1, y.2 ∘ Fin.natAdd (n + 1))
  have hJ₀ (x : Pt[n, r]) : J₀ (regularize O x) = J x := by
    simp [J₀, regularize, Function.comp_def]
  obtain ⟨J', hstep, hzero'⟩ := pseudoDescendingStep hvalid hdef
    (J := J₀) (by rintro _ ⟨x, hx, rfl⟩; rw [hJ₀]; exact hzero x hx)
    (fun x hx hl he => (hfocusRV x hx hl).1 (by rw [he, map_zero]))
  have hproject : EqOn (projectTags[fun i => (tag i).castSucc] ∘ (U.lift ∘ regularize O))
      (C.map ∘ projectTags[pick]) B := by
    intro x hx
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hi : i = C.coord
      · subst i
        change (U.lift (regularize O x)).1 C.coord = (C.map (projectTags[pick] x)).1 C.coord
        rw [C.map_coord]
        simp only [Centripetal.lift, U, Function.update_self, mul_one, sub_zero]
        split_ifs with hc hl
        · exact congrArg (x.1 C.coord - ·) (hf x hx)
        · exact congrArg (x.1 C.coord - ·) (hf x hx)
        · have hn := mt (C.inLocus_iff _).mp (mt (hloc x hx).mpr hl)
          exact (congrArg (x.1 C.coord - ·) (C.offset_of_not _ _ hn)).symm
      · change (U.lift (regularize O x)).1 i = (C.map (projectTags[pick] x)).1 i
        rw [C.untouched _ hi]
        exact Function.update_of_ne hi _ _
    · have hkeep (j : Fin ((n + 1) + r)) :
          (U.lift (regularize O x)).2 j.castSucc = (regularize O x).2 j := by
        simp only [Centripetal.lift, Fin.snoc_castSucc]
      cases i with
      | none => exact (hkeep lead).trans (hlead x)
      | some i => exact (hkeep (old i)).trans (hold x i)
  refine ⟨_, U.lift ∘ regularize O, fun i => (tag i).castSucc, J',
    .comp (.regularize B (show SpecialKind.pseudo.Domain O B from trivial)
      fun x _ => hJ₀ x) hstep, hproject, ?_, ?_⟩
  · simpa only [image_comp] using hzero'
  · intro x hx z hz' he ht
    have hOld := translation_recovers_label (_S := S) C he
    have hr : (regularize O x).2 = (regularize O z).2 :=
      congrArg₂ Fin.append (congrArg Prod.fst hOld) ht
    have hl : U.InLocus (regularize O x) ↔ U.InLocus (regularize O z) := by
      rw [hloc x hx, hloc z hz', pack_eq_of_label hOld]
    have hcl (y) (hy : y ∈ B) : U.Collapsed (regularize O y) ↔
        U.InLocus (regularize O y) ∧ rv O ((C.map (projectTags[pick] y)).1 C.coord) = 0 := by
      unfold Centripetal.Collapsed
      refine and_congr_right fun _ => ?_
      have hf' : f (regularize O y) = C.translation.offset (C.splitSource (projectTags[pick] y)).1
          (rv O ((projectTags[pick] y).1 C.coord)) := hf y hy
      rw [C.map_coord, ← hf']
      change SameClass O (O.valuation (y.1 C.coord) * 0) (y.1 C.coord) (f (regularize O y)) ↔ _
      simp [sameClass_zero, sub_eq_zero]
    have hc : U.Collapsed (regularize O x) ↔ U.Collapsed (regularize O z) := by
      rw [hcl x hx, hcl z hz', hl]
      exact and_congr_right fun _ =>
        (congrArg (· = (0 : RV0 O)) (congrFun (congrArg Prod.fst he) C.coord)).to_iff
    change (U.lift (regularize O x)).2 = (U.lift (regularize O z)).2
    simp only [Centripetal.lift, hr, propext hc]
private theorem pseudoDescendingChain {S : SortedSubstructure M₀}
    (hField : InterpretsOrderedFieldTerms (A := K) F)
    (F₀ : FieldTerms (convexLanguage L)) (m : L.Term Empty)
    (hm : m.realize (Empty.elim : Empty → K) = -1)
    (hF₀ : letI := convexStructure O L; InterpretsFieldTerms (K := K) F₀)
    (hz : (0 : K) ∈ S.carrier .vf) {n l : ℕ} {I J : Type}
    {A : Set (PreparationPoint O (Fin (n + 1)) I)}
    {f : PreparationPoint O (Fin (n + 1)) I → PreparationPoint O (Fin (n + 1)) J}
    (h : DefinableSpecialChainOfLength O hO.out P S (n + 1) l A f) :
    ∀ {r : ℕ} {B : Set Pt[n, r]} {live : Mask[n, r]} [Finite I] (pick : I → Fin r),
      DefSet S (fun v t => (v,t) ∈ B) → MapsTo (projectTags[pick]) B A →
      (∀ y ∈ B, ∀ i ∉ live y, y.1 i = 0) →
      (∀ x ∈ B, ∀ z ∈ B, preparationLabel (projectTags[pick] x) =
        preparationLabel (projectTags[pick] z) → x.2 = z.2) →
      ∃ (s : ℕ) (g : Pt[n, r] → Pt[n, s]) (pick' : J → Fin s) (live' : Mask[n, s]),
        IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) l B live g live' ∧
        EqOn (projectTags[pick'] ∘ g) (f ∘ projectTags[pick]) B ∧ Finite J ∧
        (∀ y ∈ g '' B, ∀ i ∉ live' y, y.1 i = 0) ∧
        ∀ x ∈ B, ∀ z ∈ B, preparationLabel (projectTags[pick'] (g x)) =
          preparationLabel (projectTags[pick'] (g z)) → (g x).2 = (g z).2 := by
  induction h with
  | id _ =>
    intro r B live hI pick hB hmap hz' htag
    refine ⟨r, id, pick, live, .id B trivial (fun _ _ => rfl), fun _ _ => rfl, hI, ?_, htag⟩
    simpa only [image_id] using hz'
  | translation A C valid graph =>
    intro r B live hI pick hB hmap hz' htag
    obtain ⟨s, g, p, live', hg, he, hz'', htag'⟩ :=
      pseudoDescendingTranslation F₀ m hm hF₀ hz valid graph pick hB hmap hz'
    refine ⟨s, g, p, live', hg, he, inferInstance, hz'', fun x hx z hz₁ hl => ?_⟩
    change preparationLabel ((projectTags[p] ∘ g) x) =
      preparationLabel ((projectTags[p] ∘ g) z) at hl
    rw [he hx, he hz₁] at hl
    exact htag' x hx z hz₁ hl (htag x hx z hz₁ (translation_recovers_label (_S := S) C hl))
  | regularization A source hJ recover =>
    intro r B live hI pick hB hmap hz' htag
    let p := Sum.elim (Fin.castAdd r) (Fin.natAdd (n + 1) ∘ pick) ∘ source
    let live' : Mask[n, (n + 1) + r] := fun y => live (y.1, y.2 ∘ Fin.natAdd (n + 1))
    have hmask (x : Pt[n, r]) : live' (regularize O x) = live x := by
      simp [live', regularize, Function.comp_def]
    have he : EqOn (projectTags[p] ∘ regularize O)
        (regularizeBy O source ∘ projectTags[pick]) B := by
      intro x hx
      refine Prod.ext rfl (funext fun j => ?_)
      change Fin.append (rv O ∘ x.1) x.2 (p j) =
        Sum.elim (rv O ∘ x.1) (x.2 ∘ pick) (source j)
      cases hsrc : source j <;> simp [p, hsrc]
    refine ⟨_, regularize O, p, live', .regularize B trivial fun x _ => hmask x, he, hJ, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [hmask]
      exact hz' x hx
    · intro x hx z hz₁ hl
      change preparationLabel ((projectTags[p] ∘ regularize O) x) =
        preparationLabel ((projectTags[p] ∘ regularize O) z) at hl
      rw [he hx, he hz₁] at hl
      have hv := congrArg Prod.fst hl
      exact congrArg₂ Fin.append hv
        (htag x hx z hz₁ (Prod.ext hv (recover _ (hmap hx) _ (hmap hz₁) hl)))
  | @append _ _ _ _ _ A₀ f₀ _ hf hg ihf ihg =>
    intro r B live hI pick hB hmap hz' htag
    obtain ⟨s, g, p, live', hg', heg, hJ, hz'', htag'⟩ := ihf pick hB hmap hz' htag
    let := hJ
    have hB' := IntegrationTCVF.Section4.mixedPred_image
      (IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hField
        ⟨_, IntegrationTCVF.Section4.IsDescendingSpecialOfLength.toOfLength hg'⟩ hB)
    have hmap' : MapsTo (projectTags[p]) (g '' B) (f₀ '' A₀) := by
      rintro _ ⟨x, hx, rfl⟩
      change (projectTags[p] ∘ g) x ∈ _
      rw [heg hx]
      exact mem_image_of_mem _ (hmap hx)
    have hconst : ∀ x ∈ g '' B, ∀ z ∈ g '' B, preparationLabel (projectTags[p] x) =
        preparationLabel (projectTags[p] z) → x.2 = z.2 := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz₁, rfl⟩
      exact htag' x hx z hz₁
    obtain ⟨t, g', p', live'', hg'', heg', hT, hz''', htag''⟩ := ihg p hB' hmap' hz'' hconst
    refine ⟨t, g' ∘ g, p', live'', .comp hg' hg'', ?_, hT, ?_, ?_⟩
    · exact fun x hx => (heg' (mem_image_of_mem g hx)).trans (congrArg _ (heg hx))
    · simpa only [image_comp] using hz'''
    · exact fun x hx z hz₁ =>
        htag'' (g x) (mem_image_of_mem g hx) (g z) (mem_image_of_mem g hz₁)
  | congr _ he ih =>
    intro r B live hI pick hB hmap hz' htag
    obtain ⟨s, g, p, live', hg, he', hJ, hz'', htag'⟩ := ih pick hB hmap hz' htag
    exact ⟨s, g, p, live', hg, fun x hx => (he' hx).trans (he (hmap hx)), hJ, hz'', htag'⟩

/-- **Remark 4.12, pseudo preparation.** A descending pseudo special covariant bijection on the
RV-hull of a definable set of positive field arity makes the set an RV-pullback and makes its
definable labels constant on the resulting polydiscs. The lift has Jacobian one generically. -/
theorem remark_4_12_pseudo {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Pin : PreparationInputs (L := L) (P := P) S) (Idim : VFDimensionInputs S)
    (reg : VFRegularity S) {n r : ℕ} {R : Type} [Finite R]
    (A : Set Pt[n, r]) (label : Pt[n, r] → R → RV0 O)
    (hG : PointTestsDefinable M₀ S {q | q.1 ∈ A ∧ q.2 = label q.1}) :
    ∃ (s len : ℕ) (T : Pt[n, r] → Pt[n, s]) (J : Mask[n, s]),
      IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) len (rvHull O A)
        AllLive T J ∧ IsUnimodularOn S (rvHull O A) T ∧ rvHull O (T '' A) = T '' A ∧
      ∀ x ∈ A, ∀ y ∈ A, preparationLabel (T x) = preparationLabel (T y) →
        label x = label y := by
  classical
  obtain ⟨Q, _, _, len, hsteps⟩ := Pin.prepare Idim reg _ hG
  have hA : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ A} := by
    simpa [testDomain] using testDomain_definable hG
  have hsteps := (IntegrationTCVF.Section4.definableSpecialChain_restrict hsteps
    (subset_univ _) (preparationHull_definable hA)).1
  have := Q.finiteTags
  obtain ⟨m, hm⟩ := Pin.minusOne
  obtain ⟨F₀, hF₀⟩ := Pin.fieldTerms
  have hH := IntegrationTCVF.Section4.mixedPred_rvHull
    (IntegrationTCVF.Section4.mixedPred_of_sorted (fun _ => Iff.rfl) hA)
  have hmaps : MapsTo (projectTags[id]) (rvHull O A) (preparationHull O A) := fun _ hx => hx
  obtain ⟨s, T, p, J, hT, he, _, _, htag⟩ := pseudoDescendingChain hF F₀ m hm hF₀
    (IntegrationTCVF.Section4.pseudo_zero_mem F₀ m hm hF₀ (S := S))
    hsteps (live := AllLive) id hH hmaps
    (fun _ _ i hi => (hi (Finset.mem_univ i)).elim)
    (fun _ _ _ _ h => congrArg (fun q => q.2) h)
  refine ⟨s, len, T, J, hT, IntegrationTCVF.Section4.IsSpecialCovariant.isUnimodularOn
    hF Idim reg ⟨_, IntegrationTCVF.Section4.IsDescendingSpecialOfLength.toOfLength hT⟩ hH,
    Subset.antisymm ?_ (subset_rvHull O _), ?_⟩
  · rintro y ⟨_, ⟨x, hx, rfl⟩, hy⟩
    have hx' := subset_rvHull O A hx
    have hproj : preparationLabel (projectTags[p] (T x)) = preparationLabel (projectTags[p] y) :=
      congrArg (Prod.map id (· ∘ p)) hy
    have hl : preparationLabel (projectTags[p] y) = preparationLabel (Q.map x) :=
      hproj.symm.trans (congrArg preparationLabel (he hx'))
    obtain ⟨z, hzy⟩ := (Q.whole (Q.map x) (projectTags[p] y) hl.symm).mp ⟨x, rfl⟩
    have hz : z ∈ A := ((Q.tests x z ((congrArg preparationLabel hzy).trans hl).symm
      (label x)).mp ⟨hx, rfl⟩).1
    have hz' := subset_rvHull O A hz
    have hez : projectTags[p] (T z) = projectTags[p] y := (he hz').trans hzy
    have hfz := congrArg Prod.fst hez
    have htx := congrArg Prod.snd hy
    exact ⟨z, hz, Prod.ext hfz
      ((htag z hz' x hx' ((congrArg preparationLabel hez).trans hproj.symm)).trans htx)⟩
  · intro x hx y hy hl
    have h : preparationLabel ((projectTags[p] ∘ T) x) =
      preparationLabel ((projectTags[p] ∘ T) y) := congrArg (Prod.map id (· ∘ p)) hl
    rw [he (subset_rvHull O A hx), he (subset_rvHull O A hy)] at h
    exact ((Q.tests x y h (label x)).mp ⟨hx, rfl⟩).2
section Unary
local notation "U[" r "]" => Pt[0, r]
local notation "TagDef" => fun S p => DefSet S (I := Empty) (fun _ => p)
private abbrev CommonAperture {_S : SortedSubstructure M₀} (b : K) {r : ℕ}
    (T : Centripetal O 0 r) (B : Set U[r]) : Prop :=
  ∀ y ∈ B, T.InLocus y →
    T.collapseRadius y = O.valuation b ∧ T.center * rv O (y.1 T.coord) = rv O b
open Classical in
private def unaryMask {_S : SortedSubstructure M₀} {r : ℕ}
    (live : (Fin r → RV0 O) → Prop) (y : U[r]) : Finset (Fin 1) :=
  if live y.2 then Finset.univ else ∅
private structure UnaryCenter {S : SortedSubstructure M₀} {r : ℕ}
    (c : (Fin r → RV0 O) → K) : Prop where
  finite_range : (range c).Finite
  base : ∀ t, c t ∈ S.carrier .vf
  fiber : ∀ a, TagDef S (fun t => c t = a)
private structure UnaryStage {S : SortedSubstructure M₀} (b : K) {r M : ℕ}
    (H : Set U[r]) (live : (Fin r → RV0 O) → Prop)
    (c : Fin M → (Fin r → RV0 O) → K) : Prop where
  definable : DefSet S (fun v t => (v,t) ∈ H)
  domain : SpecialKind.proper.Domain O H
  pullback : rvHull O H = H
  lower : ∀ y ∈ H, O.valuation b ≤ O.valuation (y.1 0)
  inactive : ∀ y ∈ H, ¬ live y.2 → O.valuation (y.1 0) = O.valuation b
  live_def : TagDef S live
  centers : ∀ j, UnaryCenter (S := S) (c j)
private theorem rv_in_base {S : SortedSubstructure M₀} {a : K} (ha : a ∈ S.carrier .vf) :
    rv O a ∈ S.carrier .rv := by
  rw [← canonicalStructure_rvMap (L := L) O hO.out P]
  exact S.rvMap_mem ha
private theorem unary_step {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {b a : K} (hb : b ∈ S.carrier .vf)
    (hb0 : b ≠ 0) (ha : a ∈ S.carrier .vf) (hba : O.valuation b ≤ O.valuation a)
    {r M : ℕ} {H : Set U[r]} {live c}
    (h : UnaryStage (S := S) (M := M + 1) b H live c) :
    ∃ (s : ℕ) (f : U[r] → U[s]) (live' : (Fin s → RV0 O) → Prop)
      (c' : Fin (M + 1) → (Fin s → RV0 O) → K),
      (∃ ℓ, IsDescendingSpecialOfLength S .proper (CommonAperture (_S := S) b) ℓ H
        (unaryMask (_S := S) live) f (unaryMask (_S := S) live')) ∧
      UnaryStage (S := S) b (f '' H) live' c' ∧
      (∀ B ⊆ H, IsCenterPullback 0 b (fun j y => c j y.2) B →
        IsCenterPullback 0 b (fun j y => c' j y.2) (f '' B)) ∧
      ∀ y ∈ H, live' (f y).2 →
        (c' 0 (f y).2 = c 0 y.2 ∧ c 0 y.2 ≠ a ∧ (f y).1 0 = y.1 0 ∧ live y.2) ∨
        (O.valuation (c' 0 (f y).2) < O.valuation b ∨
          rv O (c' 0 (f y).2) ≠ rv O ((f y).1 0)) := by
  classical
  let W := subfieldOfFieldSubstructure F I.section2.terms
    (vfReductOfSortedSubstructure O hO.out P S)
  have hW (x : K) : x ∈ W ↔ x ∈ S.carrier .vf :=
    mem_subfieldOfFieldSubstructure F I.section2.terms _ x
  have hbv := (map_ne_zero O.valuation).mpr hb0
  have hbp := zero_lt_iff.mpr hbv
  have ha0 : a ≠ 0 := (map_ne_zero _).mp (hbp.trans_le hba).ne'
  have hav := (map_ne_zero O.valuation).mpr ha0
  let e := b / a
  have he : e ∈ S.carrier .vf := (hW _).mp (W.div_mem ((hW _).mpr hb) ((hW _).mpr ha))
  have hev : O.valuation e = O.valuation b / O.valuation a := map_div₀ _ _ _
  have hae : a * e = b := by dsimp [e]; field_simp
  have hve : O.valuation a * O.valuation e = O.valuation b := by rw [← map_mul, hae]
  let H₀ := regularize O '' H
  let old (t : Fin (1 + r) → RV0 O) := t ∘ Fin.natAdd 1
  let lead : Fin (1 + r) := Fin.castAdd r 0
  let test (t : Fin (1 + r) → RV0 O) := live (old t) ∧ c 0 (old t) = a ∧ t lead = rv O a
  let T : Centripetal O 0 (1 + r) :=
    ⟨0, lead, {u ∈ polydiscRVMap O '' H₀ | test u.2}, fun _ => a,
      fun _ => O.valuation a, fun _ => O.valuation a, O.valuation e, rv O e, e⟩
  have hTreg (x : U[1 + r]) (hx : x ∈ H₀) : x.2 lead = rv O (x.1 0) := by
    obtain ⟨y, _, rfl⟩ := hx
    exact Fin.append_left (rv O ∘ y.1) y.2 0
  have hloc (x : U[1 + r]) (hx : x ∈ H₀) : T.InLocus x ↔ test x.2 :=
    ⟨And.right, fun ht => ⟨mem_image_of_mem _ hx, ht⟩⟩
  have hp := IntegrationTCVF.Section4.rvHull_regularize h.pullback
  have hT : T.Valid .proper H₀ := by
    refine ⟨hTreg, fun _ hl => hl.1, fun _ _ => rfl, ?_, ?_,
      fun _ _ _ _ _ _ _ _ => sameClass_refl _ _, ?_, ?_, unsignedValue_rv O e, rfl, ?_⟩
    · intro x hx hl
      exact ((hTreg x hx).symm.trans ((hloc x hx).mp hl).2.2).symm
    · rintro u ⟨⟨x, hx, rfl⟩, ht⟩
      have haV : O.valuation (x.1 0) = O.valuation a :=
        valuation_eq_of_same_rv ((hTreg x hx).symm.trans ht.2.2)
      simp only [T, Fin.fin_one_eq_zero, ite_true]
      refine (isInvariant_const_iff hav).mpr fun v hv w hw => ?_
      have hvV : O.valuation (v 0) = O.valuation a :=
        (valuation_eq_of_same_rv (congrFun hv.2 0)).trans haV
      have hrv : rv O ∘ w = rv O ∘ v := funext fun i => by
        rw [Fin.fin_one_eq_zero i]
        apply IntegrationTCVF.Section4.rv_eq_of_valuation_sub_lt
        exact hvV.symm ▸ mem_openPolydisc.mp hw 0
      exact ⟨hp.le ⟨(v, x.2), hv.1, Prod.ext hrv.symm rfl⟩, hrv.trans hv.2⟩
    · exact hev.trans_le ((div_le_iff₀ (zero_lt_iff.mpr hav)).mpr (by simpa using hba))
    · rintro u ⟨⟨x, hx, rfl⟩, ht⟩
      have hh := (hTreg x hx).symm.trans ht.2.2
      change unsignedValue O (rv O (x.1 0)) * O.valuation e ≤ O.valuation a
      rw [hh, unsignedValue_rv, hve]
      exact hba
    · exact ⟨(map_ne_zero _).mpr (div_ne_zero hb0 ha0), fun _ _ => ⟨hav, hav⟩,
        IntegrationTCVF.Section4.IsProperInvariant.regularize h.domain.1 h.domain.2.1,
        by
          rw [show Prod.fst '' H₀ = Prod.fst '' H from image_image ..]
          exact h.domain.2.1⟩
  have hH₀ : DefSet S (fun v t => (v,t) ∈ H₀) :=
    IntegrationTCVF.Section4.mixedPred_image
      ((h.definable.comap Sum.inl Sum.inl).and
        IntegrationTCVF.Section4.mixedPred_regularize_graph)
  have htest : TagDef S test :=
    ((h.live_def.comap id (Fin.natAdd 1)).and
      ((((h.centers 0).fiber a).comap id (Fin.natAdd 1)).and
        (mixedPred_rv_eq_param lead _ (rv_in_base ha)))).congr fun _ _ => Iff.rfl
  have hlDef : TagDef S (fun t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ T.locus) :=
    (IntegrationTCVF.Section4.Centripetal.mixedPred_mem_polydiscImage hH₀).and
      (htest.comap id Sum.inr)
  have hrDef := IntegrationTCVF.Section4.mixedPred_centerStep_radius hlDef ha
  have hdef : CentripetalDefinable S T := ⟨hlDef,
    (show DefSet S (I := Fin 1 ⊕ Unit) (R := Fin (1 + r)) (fun v _ => v (.inr ()) = a)
      from SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
        (Var := VRVars (Fin 1 ⊕ Unit) (Fin (1 + r))) .vf (.inr ()) ⟨a, ha⟩),
    hrDef, hrDef, rv_in_base he, he⟩
  have hgood : CommonAperture (_S := S) b T H₀ := by
    intro x hx hl
    have hr : rv O (x.1 0) = rv O a := (hT.focus_rv x hx hl).symm
    refine ⟨?_, ?_⟩
    · change O.valuation (x.1 0) * O.valuation e = _
      rw [valuation_eq_of_same_rv hr, hve]
    · change rv O e * rv O (x.1 0) = _
      rw [hr]
      exact ((rv O).map_mul e a).symm.trans (congrArg (rv O) ((mul_comm e a).trans hae))
  let f := T.lift ∘ regularize O
  let cap (t : Fin ((1 + r) + 1) → RV0 O) := t (Fin.last _) = rv O 2
  let live' (t : Fin ((1 + r) + 1) → RV0 O) := live (old (Fin.init t)) ∧ ¬ cap t
  let shift (t : Fin ((1 + r) + 1) → RV0 O) :=
    if cap t then a - b else if test (Fin.init t) then a else 0
  let c' (j : Fin (M + 1)) (t : Fin ((1 + r) + 1) → RV0 O) :=
    c j (old (Fin.init t)) - shift t
  have hcap x : cap (T.lift x).2 ↔ T.Collapsed x :=
    (IntegrationTCVF.Section4.Centripetal.collapsed_iff_tag T x).symm
  have hmask x (hx : x ∈ H₀) : unaryMask (_S := S) live' (T.lift x) =
      if T.Collapsed x then (unaryMask (_S := S) (live ∘ old) x).erase T.coord
        else unaryMask (_S := S) (live ∘ old) x := by
    have hinit : Fin.init (T.lift x).2 = x.2 := Fin.init_snoc ..
    by_cases hc : T.Collapsed x
    · have ht := (hcap x).mpr hc
      by_cases hl : live (old x.2) <;>
        simp [unaryMask, live', hinit, ht, hc, hl, show T.coord = 0 from rfl, Finset.univ_unique]
    · have ht := (hcap x).not.mpr hc
      simp [unaryMask, live', hinit, ht, hc]
  have hcoord (x : U[1 + r]) (hx : x ∈ H₀) :
      (T.lift x).1 0 = x.1 0 - shift (T.lift x).2 := by
    have hinit : Fin.init (T.lift x).2 = x.2 := Fin.init_snoc ..
    by_cases hc : T.Collapsed x
    · rw [show shift (T.lift x).2 = a - b from ite_eq_left ((hcap x).mpr hc)]
      change x.1 0 - (if T.Collapsed x then a * (1 - e) else _) = _
      rw [ite_eq_left hc, mul_sub, mul_one, hae]
    · have ht := (hcap x).not.mpr hc
      rw [show shift (T.lift x).2 = if test x.2 then a else 0 by simp [shift, ht, hinit] ]
      change x.1 0 - (if T.Collapsed x then _ else if T.InLocus x then a else 0) = _
      simp only [ite_eq_right hc, propext (hloc x hx)]
  have hrec x : old (regularize O x).2 = x.2 := funext fun i => Fin.append_right _ _ i
  have htag x : old (Fin.init (f x).2) = x.2 :=
    (congrArg old (show Fin.init (f x).2 = (regularize O x).2 from Fin.init_snoc ..)).trans (hrec x)
  have hinactive (x : U[1 + r]) (hx : x ∈ H₀) (hc : T.Collapsed x) :
      rv O ((T.lift x).1 0) = rv O b := by
    have hs := (sameClass_iff hbv).mp ((hgood x hx hc.1).1 ▸ hc.2)
    rw [hcoord x hx, show shift (T.lift x).2 = a - b from ite_eq_left ((hcap x).mpr hc)]
    apply (rv_eq_rv_iff_valuation O hb0).mpr
    rwa [show x.1 0 - (a - b) - b = x.1 0 - a by ring]
  have hbounds (x : U[1 + r]) (hx : x ∈ H₀) : O.valuation b ≤ O.valuation (x.1 0) := by
    rcases hx with ⟨y, hy, rfl⟩
    exact h.lower y hy
  have hnz (x : U[1 + r]) (hx : x ∈ H₀) : x.1 T.coord ≠ 0 :=
    (map_ne_zero O.valuation).mp (hbp.trans_le (hbounds x hx)).ne'
  have hfstep : IsDescendingSpecialOfLength S .proper (CommonAperture (_S := S) b) 1 H
      (unaryMask (_S := S) live) f (unaryMask (_S := S) live') :=
    .comp (.regularize H h.domain fun x _ => by simp only [unaryMask, Function.comp_apply, hrec])
      (.centripetal H₀ T hT hdef (IntegrationTCVF.Section4.Centripetal.Valid.domain T hT) hgood
        ⟨fun x hx hl => by simp [unaryMask, T, ((hloc x hx).mp hl).1],
          fun _ _ _ _ _ _ _ => rfl⟩ hmask)
  have hcapdef : TagDef S cap :=
    mixedPred_rv_eq_param (Fin.last _) _ (rv_in_base ((hW _).mp (natCast_mem W 2)))
  have htest' := htest.comap id Fin.castSucc
  have hbase (j : Fin (M + 1)) : UnaryCenter (S := S) (c' j) := by
    have hshift : range shift ⊆ ({a - b, a, 0} : Set K) := by
      rintro _ ⟨t, rfl⟩
      unfold shift
      split_ifs <;> simp
    have hfin : (range shift).Finite := (Set.toFinite _).subset hshift
    refine ⟨((h.centers j).finite_range.prod hfin |>.image
      (fun p : K × K => p.1 - p.2)).subset ?_, fun t => ?_, fun v => ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(c j (old (Fin.init t)), shift t), ⟨mem_range_self _, mem_range_self _⟩, rfl⟩
    · apply (hW _).mp (W.sub_mem ((hW _).mpr ((h.centers j).base _)) ?_)
      unfold shift
      split_ifs
      · exact W.sub_mem ((hW _).mpr ha) ((hW _).mpr hb)
      · exact (hW _).mpr ha
      · exact W.zero_mem
    · let p (w : K) := ((h.centers j).fiber (v + w)).comap id (Fin.castSucc ∘ Fin.natAdd 1)
      refine ((hcapdef.and (p (a - b))).or (hcapdef.not.and
        ((htest'.and (p a)).or (htest'.not.and (p 0))))).congr fun _ t => ?_
      change (cap t ∧ c j (old (Fin.init t)) = v + (a - b) ∨
        ¬ cap t ∧ (test (Fin.init t) ∧ c j (old (Fin.init t)) = v + a ∨
        ¬ test (Fin.init t) ∧ c j (old (Fin.init t)) = v + 0)) ↔ c' j t = v
      by_cases hc : cap t <;> by_cases ht : test (Fin.init t) <;>
        simp [c', shift, hc, ht, sub_eq_iff_eq_add]
  obtain ⟨hHi, hHdb⟩ :=
    IntegrationTCVF.Section4.Centripetal.isProperInvariant_lift_image I hT hdef
  have hfb : ∀ x ∈ H₀, O.valuation b ≤ O.valuation ((T.lift x).1 0) := by
    intro x hx
    by_cases hc : T.Collapsed x
    · exact (valuation_eq_of_same_rv (hinactive x hx hc)).ge
    · by_cases hl : T.InLocus x
      · have hs : ¬ O.valuation (x.1 0 - a) < O.valuation b := by
          intro hsmall
          exact hc ⟨hl, (hgood x hx hl).1.symm ▸ (sameClass_iff hbv).mpr hsmall⟩
        simpa only [Centripetal.lift, Function.update_self, T, ite_eq_right hc, ite_eq_left hl]
          using le_of_not_gt hs
      · simpa only [Centripetal.lift, Function.update_self, T, ite_eq_right hc, ite_eq_right hl,
          sub_zero] using hbounds x hx
  refine ⟨_, f, live', c', ⟨1, hfstep⟩, ?_, ?_, ?_⟩
  · rw [show f '' H = T.lift '' H₀ from image_comp ..]
    refine ⟨IntegrationTCVF.Section4.mixedPred_image ((hH₀.comap Sum.inl Sum.inl).and
      (IntegrationTCVF.Section4.Centripetal.mixedPred_lift_graph I.section2.terms hT hdef)),
      ⟨hHi, hHdb, hHi.doublyBounded⟩,
      IntegrationTCVF.Section4.Centripetal.isRVPullback_lift hT hp.le hnz,
      by rintro _ ⟨x, hx, rfl⟩; exact hfb x hx,
      ?_, (h.live_def.comap id (Fin.castSucc ∘ Fin.natAdd 1)).and hcapdef.not, hbase⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hn
    by_cases hc : T.Collapsed (regularize O x)
    · exact valuation_eq_of_same_rv (hinactive _ (mem_image_of_mem _ hx) hc)
    · have hl : ¬ live x.2 := fun hh => hn ⟨(htag x).symm ▸ hh, (hcap _).not.mpr hc⟩
      have hnot : ¬ T.InLocus (regularize O x) := fun hh =>
        hl (hrec x ▸ ((hloc _ (mem_image_of_mem _ hx)).mp hh).1)
      change O.valuation (x.1 0 -
        (if T.Collapsed (regularize O x) then a * (1 - e)
          else if T.InLocus (regularize O x) then a else 0)) = O.valuation b
      simpa only [ite_eq_right hc, ite_eq_right hnot, sub_zero] using h.inactive x hx hl
  · intro B hBH hB
    have hdisp (x : U[r]) (hx : x ∈ H) (j) :
        (f x).1 0 - c' j (f x).2 = x.1 0 - c j x.2 := by
      rw [show (f x).1 0 = x.1 0 - shift (f x).2 from hcoord _ (mem_image_of_mem _ hx)]
      simp only [c', htag, sub_sub_sub_cancel_right]
    rintro _ ⟨x, hx, rfl⟩ z hz hl
    obtain ⟨q, hq, rfl, hqold⟩ :=
      IntegrationTCVF.Section4.Centripetal.exists_preimage_of_polydisc hT hp.le hnz
        (mem_image_of_mem _ (hBH hx)) hz
    obtain ⟨y, hy, rfl⟩ := hq
    have hv := congrArg Prod.fst hqold
    have hyold : polydiscRVMap O y = polydiscRVMap O x :=
      Prod.ext hv ((hrec y).symm.trans ((congrArg (old ∘ Prod.snd) hqold).trans (hrec x)))
    exact ⟨y, hB x hx y hyold (fun j => by
      have he := hl j
      change truncRV O b ((f y).1 0 - c' j (f y).2) =
        truncRV O b ((f x).1 0 - c' j (f x).2) at he
      rwa [hdisp y hy j, hdisp x (hBH hx) j] at he), rfl⟩
  · intro x hx hl
    have hi : Fin.init (f x).2 = (regularize O x).2 := Fin.init_snoc ..
    have hs : shift (f x).2 = if test (regularize O x).2 then a else 0 := by
      simp only [shift, ite_eq_right hl.2, hi]
    have hcx : c' 0 (f x).2 = c 0 x.2 - shift (f x).2 :=
      congrArg (fun t => c 0 t - shift (f x).2) (htag x)
    by_cases ht : test (regularize O x).2
    · have hca : c 0 x.2 = a := hrec x ▸ ht.2.1
      exact Or.inr (Or.inl (by rw [hcx, hs, ite_eq_left ht, hca, sub_self, map_zero]; exact hbp))
    · have hf0 : (f x).1 0 = x.1 0 := by
        have hh := hcoord _ (mem_image_of_mem (regularize O) hx)
        change (f x).1 0 = x.1 0 - shift (f x).2 at hh
        rwa [hs, ite_eq_right ht, sub_zero] at hh
      have hL : live x.2 := htag x ▸ hl.1
      rw [hcx, hs, ite_eq_right ht, sub_zero, hf0]
      by_cases heq : c 0 x.2 = a
      · refine Or.inr (Or.inr fun hr => ht ⟨(hrec x).symm ▸ hL, (hrec x).symm ▸ heq, ?_⟩)
        exact (hTreg _ (mem_image_of_mem _ hx)).trans (hr.symm.trans (congrArg (rv O) heq))
      · exact Or.inl ⟨rfl, heq, rfl, hL⟩
private theorem unary_head {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {b : K} (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0)
    {M : ℕ} (D : Finset K)
    (hDbase : ∀ a ∈ D, a ∈ S.carrier .vf ∧ O.valuation b ≤ O.valuation a) :
    ∀ {r : ℕ} {H : Set U[r]} {live c},
      UnaryStage (S := S) (M := M + 1) b H live c →
      (∀ y ∈ H, live y.2 → rv O (c 0 y.2) = rv O (y.1 0) → c 0 y.2 ∈ D) →
      ∃ (s : ℕ) (f : U[r] → U[s]) (live' : (Fin s → RV0 O) → Prop)
        (c' : Fin M → (Fin s → RV0 O) → K),
        (∃ ℓ, IsDescendingSpecialOfLength S .proper (CommonAperture (_S := S) b) ℓ H
          (unaryMask (_S := S) live) f (unaryMask (_S := S) live')) ∧
        UnaryStage (S := S) b (f '' H) live' c' ∧
        ∀ B ⊆ H, IsCenterPullback 0 b (fun j y => c j y.2) B →
          IsCenterPullback 0 b (fun j y => c' j y.2) (f '' B) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro r H live c h hD
    refine ⟨r, id, live, fun j => c j.succ, ⟨0, .id H h.domain (fun _ _ => rfl)⟩, ?_, ?_⟩
    · simpa only [image_id] using
        (show UnaryStage (S := S) b H live (fun j => c j.succ) from
          ⟨h.definable, h.domain, h.pullback, h.lower, h.inactive, h.live_def,
            fun j => h.centers j.succ⟩)
    · simp only [image_id]
      intro B hBH hB x hx y hy hl
      have hxt := congrArg Prod.snd hy
      have hr : rv O (y.1 0) = rv O (x.1 0) := congrFun (congrArg Prod.fst hy) 0
      apply hB x hx y hy (Fin.cases ?_ hl)
      change truncRV O b (y.1 0 - c 0 y.2) = _
      rw [show y.2 = x.2 from hxt]
      by_cases hL : live x.2
      · exact IntegrationTCVF.Section4.truncRV_sub_eq_of_off hr rfl
          (Or.inr fun he => Finset.notMem_empty _ (hD x (hBH hx) hL (he.trans hr)))
      · have hx0 : x.1 0 ≠ 0 := (map_ne_zero O.valuation).mp
          ((h.inactive x (hBH hx) hL).trans_ne ((map_ne_zero _).mpr hb0))
        have hd := (rv_eq_rv_iff_valuation O hx0).mp hr
        rw [h.inactive x (hBH hx) hL] at hd
        simpa only [sub_add_sub_cancel'] using
          (IntegrationTCVF.Section4.truncRV_add_of_lt (z := x.1 0 - c 0 x.2) hd)
  | @insert a D ha ih =>
    intro r H live c h hD
    obtain ⟨haS, hva⟩ := hDbase a (Finset.mem_insert_self a D)
    obtain ⟨s, f, live', c', ⟨ℓ, hf⟩, hh, hB, ho⟩ := unary_step I hb hb0 haS hva h
    have hD' : ∀ y ∈ f '' H, live' y.2 → rv O (c' 0 y.2) = rv O (y.1 0) →
        c' 0 y.2 ∈ D := by
      rintro _ ⟨y, hy, rfl⟩ hL hr
      rcases ho y hy hL with ⟨hc, hn, hv, hL'⟩ | hs
      · rw [hc, hv] at hr
        rw [hc]
        exact (Finset.mem_insert.mp (hD y hy hL' hr)).resolve_left hn
      · exact (hs.elim (fun hv => hv.not_ge
          ((hh.lower _ (mem_image_of_mem _ hy)).trans_eq (valuation_eq_of_same_rv hr).symm))
          (fun hn => hn hr)).elim
    obtain ⟨t, g, live'', c'', ⟨m, hg⟩, hk, hC⟩ :=
      ih (fun z hz => hDbase z (Finset.mem_insert_of_mem hz)) hh hD'
    exact ⟨t, g ∘ f, live'', c'', ⟨ℓ + m, .comp hf hg⟩,
      by simpa only [image_comp] using hk, fun B hBH h =>
        by simpa only [image_comp] using hC (f '' B) (image_mono hBH) (hB B hBH h)⟩
private theorem unary_centers {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) {b : K} (hb : b ∈ S.carrier .vf) (hb0 : b ≠ 0) :
    ∀ (M : ℕ) {r : ℕ} {H : Set U[r]} {live c}, UnaryStage (S := S) (M := M) b H live c →
    ∃ (s : ℕ) (f : U[r] → U[s]) (live' : (Fin s → RV0 O) → Prop),
      (∃ ℓ, IsDescendingSpecialOfLength S .proper (CommonAperture (_S := S) b) ℓ H
        (unaryMask (_S := S) live) f (unaryMask (_S := S) live')) ∧
      SpecialKind.proper.Domain O (f '' H) ∧
      ∀ B ⊆ H, IsCenterPullback 0 b (fun j y => c j y.2) B → rvHull O (f '' B) = f '' B := by
  classical
  intro M
  induction M with
  | zero =>
    intro r H live c h
    refine ⟨r, id, live, ⟨0, .id H h.domain (fun _ _ => rfl)⟩, ?_, ?_⟩
    · simpa only [image_id] using h.domain
    · simpa only [image_id] using fun B (_ : B ⊆ H) hB =>
        Subset.antisymm ((IntegrationTCVF.Section4.isCenterPullback_zero_iff 0 b _ B).mp hB)
          (subset_rvHull O B)
  | succ M ih =>
    intro r H live c h
    obtain ⟨s, f, L', c', ⟨l, hf⟩, hs, hB⟩ :=
      unary_head I hb hb0 ((h.centers 0).finite_range.toFinset.filter
        (fun a => O.valuation b ≤ O.valuation a)) (by
          intro a ha
          obtain ⟨t, rfl⟩ := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp ha).1
          exact ⟨(h.centers 0).base t, (Finset.mem_filter.mp ha).2⟩) h
        (fun y hy _ he => by simp [(valuation_eq_of_same_rv he), h.lower y hy])
    obtain ⟨t, g, L'', ⟨m, hg⟩, ht, hC⟩ := ih hs
    refine ⟨t, g ∘ f, L'', ⟨l + m, .comp hf hg⟩, ?_, ?_⟩
    · simpa only [image_comp] using ht
    · intro B hBH hbc
      simpa only [image_comp] using hC (f '' B) (image_mono hBH) (hB B hBH hbc)

/-- **Remark 4.12, unary proper preparation.** One proper special covariant bijection on an
RV-pullback takes each member of a finite definable proper invariant cover to a doubly
bounded RV-pullback. All collapses use the effective aperture of one nonzero base point. -/
theorem remark_4_12_unary_proper {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs (L := L) (P := P) S)
    (pts : BaseVFPoints S) {r : ℕ} {ι : Type*} [Finite ι] {H : Set U[r]}
    (hHpb : rvHull O H = H) (A : ι → Set U[r])
    (hA : ∀ i, DefSet S (fun v t => (v,t) ∈ A i)) (hAi : ∀ i, IsProperInvariant O (A i))
    (hcov : ⋃ i, A i = H) :
    ∃ (b : K) (_ : b ∈ S.carrier .vf) (_ : b ≠ 0) (s : ℕ) (f : U[r] → U[s]),
      O.valuation b ≠ 0 ∧ rv O b ∈ S.carrier .rv ∧
      IsPaperProperSpecialCovariant S
        (fun T B => ∀ y ∈ B, T.InLocus y → T.collapseRadius y = O.valuation b ∧
          T.center * rv O (y.1 T.coord) = rv O b) H f ∧
      ∀ i, rvHull O (f '' A i) = f '' A i ∧ IsDoublyBoundedVF O (Prod.fst '' (f '' A i)) ∧
        IsDoublyBoundedRV O (Prod.snd '' (f '' A i)) := by
  classical
  let hF := I.section2.terms
  have hHi := hcov ▸ IntegrationTCVF.Section4.properInvariant_iUnion hAi
  have hAH : ∀ i, A i ⊆ H := fun i => hcov ▸ subset_iUnion A i
  have hH : DefSet S (fun v t => (v,t) ∈ H) :=
    hcov ▸ IntegrationTCVF.Section4.mixedPred_iUnion hA
  let Inv (B : Set U[r]) (d : K) :=
    ∀ t, IsInvariant O (fun _ : Fin 1 => O.valuation d) (vfFiber B t)
  obtain ⟨b, hb, hb0, hbH, hbA⟩ := IntegrationTCVF.Section4.exists_base_point_ne_zero pts hF
    (Φ := fun d => Inv H d ∧ ∀ i, Inv (A i) d)
    ((IntegrationTCVF.Section4.mixedPred_isInvariant_radius hF hH).and
      (MixedPred.iInter fun i => IntegrationTCVF.Section4.mixedPred_isInvariant_radius hF (hA i)))
    (by
      obtain ⟨γ, hγ, hγH⟩ := hHi.radius
      choose σ hσ hσA using fun i => (hAi i).radius
      obtain ⟨δ, hδ, hle⟩ := IntegrationTCVF.Section4.exists_common_radius σ hσ
      obtain ⟨e, he⟩ := O.valuation_surjective (min δ γ)
      have hn := (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hγ)).ne'
      exact ⟨e, (map_ne_zero _).mp (he.trans_ne hn),
        fun t => (hγH t).mono (fun _ => he.symm ▸ min_le_right _ _),
        fun i t => (hσA i t).mono (fun _ => he.symm ▸ (min_le_left _ _).trans (hle i))⟩)
  let D₀ (B : Set U[r]) (hd : DefSet S (fun v t => (v,t) ∈ B))
      (hi : IsProperInvariant O B) (hv : Inv B b) :
      ProperPreparationPartition (S := S) B 1 :=
    ⟨fun _ => B, fun _ => b, fun _ => hd, fun i j h => (h (Subsingleton.elim i j)).elim,
      by ext x; simp, fun _ => hi, fun _ => hb, fun _ => hb0, fun _ => hv⟩
  let D := D₀ H hH hHi hbH
  let p := IntegrationTCVF.Section4.partitionPreparation D
  let H' := p '' H
  let B i := p '' A i
  have happ {C : Set U[r]} (D' : ProperPreparationPartition (S := S) C 1)
      (hD' : D'.piece 0 = C) (hb' : D'.point 0 = b) (y) (hy : y ∈ C) :
      IntegrationTCVF.Section4.partitionPreparation D' y =
        ((boundedPreparation O b y).1,
          Fin.snoc (boundedPreparation O b y).2 (natRVEmbedding O hO.out 1)) := by
    simpa only [hb', Fin.val_zero, zero_add] using
      IntegrationTCVF.Section4.partitionPreparation_piece_eq D' (i := 0) (hD'.symm ▸ hy)
  obtain ⟨_, hpg, hpi, hpVF, hpRV, hpPieces⟩ :=
    IntegrationTCVF.Section4.remark_4_9_partition hF D
  have hpre (y) (hy : y ∈ H) : p y =
      ((boundedPreparation O b y).1, Fin.snoc (boundedPreparation O b y).2
        (natRVEmbedding O hO.out 1)) := happ D rfl rfl y hy
  have hBInv i : B i ∈ invClass O (O.valuation b) H' := by
    refine ⟨image_mono (hAH i), ?_⟩
    let D' := D₀ (A i) (hA i) (hAi i) (hbA i)
    have he : B i = partitionPreparation D' '' A i := EqOn.image_eq fun y hy =>
      (hpre y (hAH i hy)).trans (happ D' rfl rfl y hy).symm
    rw [he]
    exact IntegrationTCVF.Section4.partitionPreparation_piece_invariant D' 0
  have hB i : DefSet S (fun v t => (v,t) ∈ B i) :=
    IntegrationTCVF.Section4.mixedPred_image (((hA i).comap Sum.inl Sum.inl).and hpg |>.congr
      fun _ _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hAH i h.1, h.2⟩⟩)
  have hH' : DefSet S (fun v t => (v,t) ∈ H') := IntegrationTCVF.Section4.mixedPred_image hpg
  have hpb : rvHull O H' = H' := by
    refine Subset.antisymm ?_ (subset_rvHull O H')
    rintro y ⟨_, ⟨x, hx, rfl⟩, he⟩
    have hh := IntegrationTCVF.Section4.rvHull_boundedPreparation_image hb0 hHpb hbH
    obtain ⟨z, hz, hez⟩ : (y.1, Fin.init y.2) ∈ boundedPreparation O b '' H := hh.le
      ⟨_, mem_image_of_mem _ hx, by
        rw [hpre x hx] at he
        have hv := congrArg Prod.fst he
        have ht := congrArg (Fin.init ∘ Prod.snd) he
        exact Prod.ext (show _ from hv) (by
          simpa only [Function.comp_apply, polydiscRVMap, Fin.init_snoc] using ht)⟩
    refine ⟨z, hz, ?_⟩
    rw [hpre z hz, hez]
    have ht := congrArg (fun w => w.2 (Fin.last _)) he
    rw [hpre x hx] at ht
    simp only [polydiscRVMap, Fin.snoc_last] at ht
    exact Prod.ext rfl (by rw [ht, Fin.snoc_init_self])
  obtain ⟨N, ⟨enum⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨M, c, hc, _, hconst, hdecide⟩ :=
    IntegrationTCVF.Section4.exists_frozen_centers I Pin (k := (0 : Fin 1)) hb hb0 hH'
      (hpPieces 0).2.2.2.1 (p := fun _ => 0) (fun i _ => B (enum.symm i))
      (fun i => (hB (enum.symm i)).comap id Sum.inl) (fun i _ => hBInv (enum.symm i))
      (fun i w y hy z _ hv ht => (Prod.ext (funext fun j => hv j (Nat.zero_le _)) ht).symm ▸ hy)
  let c₀ (j : Fin M) := c j (0 : Fin 1 → K)
  have hc₀ j v : c j v = c₀ j := hconst j v _ fun i hi => by simp at hi
  let live (t : Fin ((r + 1) + 1) → RV0 O) := t (Fin.natAdd r 0).castSucc = rv O 1
  have hstage : UnaryStage (S := S) b H' live (fun j _ => c₀ j) := by
    refine ⟨hH', ⟨hpi, hpVF, hpRV⟩, hpb, ?_, ?_, ?_, fun j => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [hpre x hx]
      exact IntegrationTCVF.Section4.le_valuation_boundedPreparation b x 0
    · rintro _ ⟨x, hx, rfl⟩ hn
      rw [hpre x hx] at hn ⊢
      have hh : O.valuation (x.1 0) < O.valuation b := by
        by_contra hn'
        exact hn (by simp only [live, Fin.snoc_castSucc, boundedPreparation, Fin.append_right,
          ite_eq_right hn'])
      simp [IntegrationTCVF.Section4.valuation_boundedPreparation, hh]
    · exact mixedPred_rv_eq_param _ _ ((rv O).map_one ▸ one_mem_base)
    · have hG := (hc j).comap (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) id
      obtain ⟨v, hv, he⟩ := IntegrationTCVF.Section4.exists_base_point pts
        (Φ := fun v : Fin 2 → K => v 1 = c₀ j)
        (hG.congr fun _ _ => by simp only [Function.comp_apply, Sum.elim_inr, hc₀])
        ⟨fun _ => c₀ j, rfl⟩
      refine ⟨(finite_singleton (c₀ j)).subset (by simp), fun _ => he ▸ hv 1, fun a => ?_⟩
      by_cases ha : c₀ j = a
      · exact IntegrationTCVF.Section4.mixedPred_true.congr fun _ _ => iff_of_true trivial ha
      · exact IntegrationTCVF.Section4.mixedPred_true.not.congr fun _ _ =>
          iff_of_false (fun h => h trivial) ha
  obtain ⟨s, g, _, ⟨ℓ, hg⟩, hdom, htarget⟩ := unary_centers I hb hb0 M hstage
  have hm : unaryMask (_S := S) live = partitionPreparationMask D := by
    funext y
    ext j
    rw [Fin.fin_one_eq_zero j]
    by_cases hh : live y.2 <;>
      simp only [unaryMask, hh, ite_true, ite_false, partitionPreparationMask, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, live] at *
  refine ⟨b, hb, hb0, s, g ∘ p, (map_ne_zero _).mpr hb0, rv_in_base hb,
    .prepared D (hm ▸ hg) (fun _ _ => rfl), fun i => ?_⟩
  have hh := htarget (B i) (hBInv i).1 (by
    intro y hy z hz hl
    have ht := congrArg Prod.snd hz
    have hu : (Function.update y.1 0 (z.1 0), y.2) = z := by
      refine Prod.ext (funext fun j => ?_) ht.symm
      change Function.update y.1 0 (z.1 0) j = z.1 j
      rw [Fin.fin_one_eq_zero j, Function.update_self]
    have hh := (hdecide (enum i) Fin.elim0 y (z.1 0) (y.1 0) (fun j => by
      simpa only [hc₀] using hl j)).mpr (by simpa using hy)
    rwa [hu, Equiv.symm_apply_apply] at hh)
  have hsub : (g ∘ p) '' A i ⊆ g '' H' := by
    rw [image_comp]
    exact image_mono (hBInv i).1
  exact ⟨by simpa only [image_comp] using hh,
    IntegrationTCVF.Section4.isDoublyBoundedVF_mono hdom.2.1 (image_mono hsub),
    IntegrationTCVF.Section4.isDoublyBoundedRV_mono hdom.2.2 (image_mono hsub)⟩
end Unary
end IntegrationTCVF.Section4
