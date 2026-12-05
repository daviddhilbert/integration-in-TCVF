module

public import TCVFSection5.Lemma522Preparations
public import TCVFSection5.Lemma522Positioning
import all TCVFSection5.Lemma521Proper
import all TCVFSection5.Lemma514Heads
import all TCVFSection4.CenterPreparation
import all Section3.AffineSlopes

/-!
# The first heads of the proper contraction orders

Positioned foci, proper head preparation and numbered histories,
and unary centering on the active locus.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

/-! ## Relative preparation with a prescribed aperture -/

section

open Filter Topology

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n r : ℕ) => PreparationPoint O (Fin n) (Fin r)
attribute [local instance] Preorder.topology

variable {n r : ℕ}

/-- RV-affine positioning functions are continuous on their domain in the
order topology, as required of proper foci. -/
theorem continuousOn_rvAffine_position {D : Set K} {f : K → K} {u : RV O}
    (h : RVAffineOn O D f u) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) : ContinuousOn f D := by
  let : OrderTopology K := ⟨rfl⟩
  intro x hx
  refine (nhdsWithin_hasBasis (nhds_hasBasis_openDisc hO.out hε small x) D).tendsto_iff
    (nhds_hasBasis_openDisc hO.out hε small (f x)) |>.2 ?_
  intro γ hγ
  let v := unsignedValueUnit O u
  have hv : v ≠ 0 := ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero
  refine ⟨v⁻¹ * γ, mul_ne_zero (inv_ne_zero hv) hγ, fun y hy => ?_⟩
  change O.valuation (f y - f x) < γ
  rw [h.toValAffine O y hy.2 x hx]
  have hlt := mul_lt_mul_of_pos_left hy.1 (pos_iff_ne_zero.mpr hv)
  rwa [← mul_assoc, mul_inv_cancel₀ hv, one_mul] at hlt

/-- A single proper focus step followed by regularization, with the aperture
visible in the lifted coordinates. -/
@[expose] def prescribedProperLift (c : (Fin n → K) → (Fin r → RV0 O) → K) (d e : K) :
    Pt (n + 1) r → Pt (n + 1) (1 + ((1 + r) + 1)) :=
  (regularizeHead O ∘ headCenterLift O (fun a t => c a (t ∘ Fin.natAdd 1)) d e) ∘ regularizeHead O

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem prescribedProperLift_old (c : (Fin n → K) → (Fin r → RV0 O) → K) (d e : K)
    (p : Pt (n + 1) r) (i : Fin r) :
    (prescribedProperLift c d e p).2 (Fin.natAdd 1 ((Fin.natAdd 1 i).castSucc)) = p.2 i := by
  let c₀ (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c a (t ∘ Fin.natAdd 1)
  let T := headCenterLift O c₀ d e (regularizeHead O p)
  exact ((regularizeHead_old T _).trans (congrFun (headCenterLift_keeps c₀ d e (regularizeHead O p)).2 _)).trans
    (regularizeHead_old p i)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem prescribedProperLift_sourceLead (c : (Fin n → K) → (Fin r → RV0 O) → K) (d e : K)
    (p : Pt (n + 1) r) :
    (prescribedProperLift c d e p).2 (Fin.natAdd 1 (Fin.castAdd r (0 : Fin 1)).castSucc) = rv O (p.1 0) := by
  let c₀ (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c a (t ∘ Fin.natAdd 1)
  let T := headCenterLift O c₀ d e (regularizeHead O p)
  exact ((regularizeHead_old T _).trans (congrFun (headCenterLift_keeps c₀ d e (regularizeHead O p)).2 _)).trans
    (regularizeHead_lead p)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem prescribedProperLift_tags_eq_of_focus_eq
    (c : (Fin n → K) → (Fin r → RV0 O) → K) (d e : K) {p q : Pt (n + 1) r}
    (hx : p.1 0 = q.1 0) (ht : p.2 = q.2)
    (hc : c (p.1 ∘ Fin.succ) p.2 = c (q.1 ∘ Fin.succ) q.2) :
    (prescribedProperLift c d e p).2 = (prescribedProperLift c d e q).2 := by
  let c₀ (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c a (t ∘ Fin.natAdd 1)
  let R := regularizeHead (n := n) (r := r) O
  let T := headCenterLift O c₀ d e
  have hR : (R p).2 = (R q).2 := by
    change Fin.append (fun _ : Fin 1 => rv O (p.1 0)) p.2 =
      Fin.append (fun _ : Fin 1 => rv O (q.1 0)) q.2
    rw [hx, ht]
  have hr (z : Pt (n + 1) r) : (R z).2 ∘ Fin.natAdd 1 = z.2 := funext (regularizeHead_old z)
  have hcv : c₀ ((R p).1 ∘ Fin.succ) (R p).2 = c₀ ((R q).1 ∘ Fin.succ) (R q).2 := by
    change c (p.1 ∘ Fin.succ) ((R p).2 ∘ Fin.natAdd 1) = c (q.1 ∘ Fin.succ) ((R q).2 ∘ Fin.natAdd 1)
    rwa [hr p, hr q]
  have ha : headCenterActive O c₀ d ((R p).1 ∘ Fin.succ) (R p).2 ↔
      headCenterActive O c₀ d ((R q).1 ∘ Fin.succ) (R q).2 := by
    unfold headCenterActive
    rw [hcv, hR]
  have hcl : headCenterCollapsed O c₀ d e (R p) ↔ headCenterCollapsed O c₀ d e (R q) := by
    refine and_congr ha ?_
    change O.valuation (p.1 0 - c₀ ((R p).1 ∘ Fin.succ) (R p).2) < O.valuation (p.1 0) * O.valuation e ↔
      O.valuation (q.1 0 - c₀ ((R q).1 ∘ Fin.succ) (R q).2) < O.valuation (q.1 0) * O.valuation e
    rw [hx, hcv]
  have htag : (T (R p)).2 = (T (R q)).2 := by
    by_cases h : headCenterCollapsed O c₀ d e (R p)
    · simp only [T, headCenterLift, ite_eq_left h, ite_eq_left (hcl.mp h), hR]
    · simp only [T, headCenterLift, ite_eq_right h, ite_eq_right (hcl.not.mp h), hR]
  have hinit (z : Pt (n + 1) r) : Fin.init (T (R z)).2 = (R z).2 := by
    unfold T headCenterLift
    exact Fin.init_snoc _ _
  have hfield : (T (R p)).1 0 = (T (R q)).1 0 := by
    rw [headCenterLift_head, headCenterLift_head]
    unfold headCenterOffset
    dsimp only
    rw [hinit p, hinit q, hcv, show (R p).1 0 = (R q).1 0 from hx]
    refine congrArg (q.1 0 - c₀ ((R q).1 ∘ Fin.succ) (R q).2 * ·) ?_
    rw [show (headCenterLift O c₀ d e (R p)).2 (Fin.last (1 + r)) =
      (headCenterLift O c₀ d e (R q)).2 (Fin.last (1 + r)) from congrFun htag _]
    by_cases h : headCenterActive O c₀ d ((R p).1 ∘ Fin.succ) (R p).2
    · simp only [ite_eq_left h, ite_eq_left (ha.mp h)]
    · simp only [ite_eq_right h, ite_eq_right (ha.not.mp h)]
  change Fin.append (fun _ : Fin 1 => rv O ((T (R p)).1 0)) (T (R p)).2 =
    Fin.append (fun _ : Fin 1 => rv O ((T (R q)).1 0)) (T (R q)).2
  rw [hfield, htag]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem mem_contractHead_prescribedProperLift (c : (Fin n → K) → (Fin r → RV0 O) → K) (d e : K)
    (D : Set (Pt (n + 1) r)) (a : Fin n → K) (t : Fin (1 + ((1 + r) + 1)) → RV0 O) :
    (a,t) ∈ contractHead (prescribedProperLift c d e) '' D ↔
      ∃ x q, (Fin.cons x a,q) ∈ D ∧ (prescribedProperLift c d e (Fin.cons x a,q)).2 = t := by
  constructor
  · rintro ⟨p,hp,h⟩
    have ha : p.1 ∘ Fin.succ = a := congrArg Prod.fst h
    have hcons : Fin.cons (p.1 0) a = p.1 := ha ▸ Fin.cons_self_tail p.1
    refine ⟨p.1 0,p.2,?_⟩
    rw [hcons]
    exact ⟨hp, congrArg Prod.snd h⟩
  · rintro ⟨x,q,hp,ht⟩
    exact ⟨(Fin.cons x a,q),hp,Prod.ext (Fin.cons_comp_succ x a) ht⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- An active numbered preparation records the cap marker and the leading term
after translating about the chosen focus. -/
theorem prescribedProperLift_active_tags [CharZero K]
    {c : (Fin n → K) → (Fin r → RV0 O) → K} {d e : K} (p : Pt (n + 1) r)
    (hfocus : rv O (c (p.1 ∘ Fin.succ) p.2) = rv O (p.1 0))
    (hd : O.valuation d ≤ O.valuation (p.1 0)) (hd₀ : d ≠ 0) (he₀ : e ≠ 0) :
    let z := c (p.1 ∘ Fin.succ) p.2
    (prescribedProperLift c d e p).2 = Fin.append (fun _ : Fin 1 => cappedDiscLead O z (z * e) (p.1 0))
      (Fin.snoc ((regularizeHead O p).2)
        (if O.valuation (p.1 0 - z) < O.valuation (z * e) then rv O 2 else rv O 1)) := by
  let c₀ (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c a (t ∘ Fin.natAdd 1)
  let R := regularizeHead O p
  let T := headCenterLift O c₀ d e R
  let z := c (p.1 ∘ Fin.succ) p.2
  have hR : R.2 ∘ Fin.natAdd 1 = p.2 := funext (regularizeHead_old p)
  have hz : c₀ (R.1 ∘ Fin.succ) R.2 = z := congrArg _ hR
  have hv : O.valuation z = O.valuation (p.1 0) := by
    simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hfocus
  have ha : headCenterActive O c₀ d (R.1 ∘ Fin.succ) R.2 := by
    change ¬ O.valuation (c₀ (R.1 ∘ Fin.succ) R.2) < O.valuation d ∧
      rv O (c₀ (R.1 ∘ Fin.succ) R.2) = R.2 (Fin.castAdd r (0 : Fin 1))
    rw [hz, hv, regularizeHead_lead]
    exact ⟨not_lt_of_ge hd, hfocus⟩
  have hcut : headCenterCollapsed O c₀ d e R ↔ O.valuation (p.1 0 - z) < O.valuation (z * e) := by
    change (headCenterActive O c₀ d (R.1 ∘ Fin.succ) R.2 ∧
      O.valuation (p.1 0 - c₀ (R.1 ∘ Fin.succ) R.2) < O.valuation (p.1 0) * O.valuation e) ↔ _
    rw [hz, map_mul, hv, and_iff_right ha]
  have hrv : rv O (T.1 0) = cappedDiscLead O z (z * e) (p.1 0) := by
    have hh := headCenterLift_cappedDiscLead (regularizeHead_lead p) ha hd₀ he₀
    change rv O (T.1 0) = cappedDiscLead O (c₀ (R.1 ∘ Fin.succ) R.2)
      (c₀ (R.1 ∘ Fin.succ) R.2 * e) (p.1 0) at hh
    rwa [hz] at hh
  change Fin.append (fun _ : Fin 1 => rv O (T.1 0)) T.2 =
    Fin.append (fun _ : Fin 1 => cappedDiscLead O z (z * e) (p.1 0))
      (Fin.snoc R.2 (if O.valuation (p.1 0 - z) < O.valuation (z * e) then rv O 2 else rv O 1))
  rw [hrv]
  by_cases h : O.valuation (p.1 0 - z) < O.valuation (z * e)
  · simp only [T, headCenterLift, ite_eq_left h, ite_eq_left (hcut.mpr h)]
  · simp only [T, headCenterLift, ite_eq_right h, ite_eq_right (hcut.not.mpr h)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- An inactive head leaves the field coordinates unchanged and records the
original leading term with the non-cap marker. -/
theorem prescribedProperLift_of_inactive [CharZero K]
    {c : (Fin n → K) → (Fin r → RV0 O) → K} {d e : K} (p : Pt (n + 1) r)
    (hoff : O.valuation (c (p.1 ∘ Fin.succ) p.2) < O.valuation d ∨
      rv O (c (p.1 ∘ Fin.succ) p.2) ≠ rv O (p.1 0)) :
    (prescribedProperLift c d e p).1 = p.1 ∧
    (prescribedProperLift c d e p).2 = Fin.append (fun _ : Fin 1 => rv O (p.1 0))
      (Fin.snoc ((regularizeHead O p).2) (rv O 1)) := by
  let c₀ (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c a (t ∘ Fin.natAdd 1)
  let R := regularizeHead O p
  let T := headCenterLift O c₀ d e R
  have hR : R.2 ∘ Fin.natAdd 1 = p.2 := funext (regularizeHead_old p)
  have hc : c₀ (R.1 ∘ Fin.succ) R.2 = c (p.1 ∘ Fin.succ) p.2 := congrArg _ hR
  have ha : ¬ headCenterActive O c₀ d (R.1 ∘ Fin.succ) R.2 := by
    intro h
    rw [headCenterActive, hc, regularizeHead_lead] at h
    exact hoff.elim h.1 (fun hr => hr h.2)
  have hn : ¬ headCenterCollapsed O c₀ d e R := fun h => ha h.1
  have ht : T.2 = Fin.snoc R.2 (rv O 1) := by simp only [T, headCenterLift, ite_eq_right hn]
  have hT₀ : T.1 0 = p.1 0 := by
    rw [headCenterLift_head, ht]
    change p.1 0 - headCenterOffset O c₀ d e (R.1 ∘ Fin.succ) (Fin.snoc R.2 (rv O 1)) = _
    have hOff : headCenterOffset O c₀ d e (R.1 ∘ Fin.succ) (Fin.snoc R.2 (rv O 1)) = 0 := by
      unfold headCenterOffset
      dsimp only
      rw [Fin.init_snoc, Fin.snoc_last,
        ite_eq_right (Ne.symm (IntegrationTCVF.Section4.rv_two_ne_rv_one O)), ite_eq_right ha, mul_zero]
    rw [hOff, sub_zero]
  have hT : T.1 = p.1 := funext fun i => Fin.cases hT₀ (fun _ => rfl) i
  exact ⟨hT, by change Fin.append (fun _ : Fin 1 => rv O (T.1 0)) T.2 = _; rw [hT₀, ht]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- On a fiber whose paradigm is above the aperture, an active prescribed
preparation is an exact translation with the non-cap marker. -/
theorem prescribedProperLift_of_uncapped [CharZero K]
    {c : (Fin n → K) → (Fin r → RV0 O) → K} {d e : K} (p : Pt (n + 1) r)
    (hfocus : rv O (c (p.1 ∘ Fin.succ) p.2) = rv O (p.1 0))
    (hd : O.valuation d ≤ O.valuation (p.1 0))
    (he : O.valuation (p.1 0) * O.valuation e ≤ O.valuation (p.1 0 - c (p.1 ∘ Fin.succ) p.2)) :
    (prescribedProperLift c d e p).1 = Fin.cons (p.1 0 - c (p.1 ∘ Fin.succ) p.2) (p.1 ∘ Fin.succ) ∧
    (prescribedProperLift c d e p).2 = Fin.append (fun _ : Fin 1 => rv O (p.1 0 - c (p.1 ∘ Fin.succ) p.2))
      (Fin.snoc ((regularizeHead O p).2) (rv O 1)) := by
  let c₀ (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c a (t ∘ Fin.natAdd 1)
  let R := regularizeHead O p
  let T := headCenterLift O c₀ d e R
  have hR : R.2 ∘ Fin.natAdd 1 = p.2 := funext (regularizeHead_old p)
  have hc : c₀ (p.1 ∘ Fin.succ) R.2 = c (p.1 ∘ Fin.succ) p.2 := congrArg _ hR
  have hv : O.valuation (c (p.1 ∘ Fin.succ) p.2) = O.valuation (p.1 0) := by
    simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hfocus
  have ha : headCenterActive O c₀ d (R.1 ∘ Fin.succ) R.2 := by
    change ¬ O.valuation (c₀ (p.1 ∘ Fin.succ) R.2) < O.valuation d ∧
      rv O (c₀ (p.1 ∘ Fin.succ) R.2) = R.2 (Fin.castAdd r (0 : Fin 1))
    rw [hc, hv, regularizeHead_lead]
    exact ⟨not_lt_of_ge hd, hfocus⟩
  have hn : ¬ headCenterCollapsed O c₀ d e R := by
    intro h
    apply not_lt_of_ge he
    simpa only [show R.1 = p.1 from rfl, hc] using h.2
  have ht : T.2 = Fin.snoc R.2 (rv O 1) := by simp only [T, headCenterLift, ite_eq_right hn]
  have hT₀ : T.1 0 = p.1 0 - c (p.1 ∘ Fin.succ) p.2 := by
    rw [headCenterLift_head, ht]
    change p.1 0 - headCenterOffset O c₀ d e (R.1 ∘ Fin.succ) (Fin.snoc R.2 (rv O 1)) = _
    have hOff : headCenterOffset O c₀ d e (R.1 ∘ Fin.succ) (Fin.snoc R.2 (rv O 1)) =
        c (p.1 ∘ Fin.succ) p.2 := by
      unfold headCenterOffset
      dsimp only
      rw [Fin.init_snoc, Fin.snoc_last,
        ite_eq_right (Ne.symm (IntegrationTCVF.Section4.rv_two_ne_rv_one O)), ite_eq_left ha, mul_one]
      exact hc
    rw [hOff]
  have hT : T.1 = Fin.cons (p.1 0 - c (p.1 ∘ Fin.succ) p.2) (p.1 ∘ Fin.succ) :=
    funext fun i => Fin.cases hT₀ (fun _ => rfl) i
  exact ⟨hT, by change Fin.append (fun _ : Fin 1 => rv O (T.1 0)) T.2 = _; rw [hT₀, ht]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A positioned fiber of a proper cell is above the cap threshold, so its
first head records the paradigm itself. -/
theorem prescribedProperLift_of_positioned [CharZero K]
    {D : Set (Pt (n + 1) r)} {c : (Fin n → K) → (Fin r → RV0 O) → K} {d e : K}
    {p : Pt (n + 1) r} (hp : p ∈ D) {s : RV0 O}
    (hshape : ∀ x, (Fin.cons x (p.1 ∘ Fin.succ),p.2) ∈ D ↔ rv O (x - c (p.1 ∘ Fin.succ) p.2) = s)
    (hfocus : rv O (c (p.1 ∘ Fin.succ) p.2) = rv O (p.1 0))
    (hd₀ : d ≠ 0) (hd : O.valuation d ≤ O.valuation (p.1 0))
    (hinv : IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber D p.2))
    (he : O.valuation (p.1 0) * O.valuation e < O.valuation d)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    (prescribedProperLift c d e p).1 = Fin.cons (p.1 0 - c (p.1 ∘ Fin.succ) p.2) (p.1 ∘ Fin.succ) ∧
    (prescribedProperLift c d e p).2 = Fin.append (fun _ : Fin 1 => s)
      (Fin.snoc ((regularizeHead O p).2) (rv O 1)) := by
  have hp' : (Fin.cons (p.1 0) (p.1 ∘ Fin.succ),p.2) ∈ D := by
    rwa [show Fin.cons (p.1 0) (p.1 ∘ Fin.succ) = p.1 from Fin.cons_self_tail p.1, Prod.eta]
  have hs := (hshape _).mp hp'
  have hpar := invariant_head_paradigm_value ((map_ne_zero O.valuation).mpr hd₀) hinv hshape hε small
  have hle : O.valuation (p.1 0) * O.valuation e ≤ O.valuation (p.1 0 - c (p.1 ∘ Fin.succ) p.2) := by
    rw [← unsignedValue_rv O (p.1 0 - c (p.1 ∘ Fin.succ) p.2), hs]
    exact he.le.trans hpar
  simpa only [hs] using prescribedProperLift_of_uncapped p hfocus hd hle

/-- A one-focus pullback admits a proper first head with any sufficiently small
prescribed aperture. The head retains the cap marker and the prepared leading term. -/
theorem exists_properContractionHead_prescribed_aperture {k : ℕ}
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    (A : Fam (n + 1) k) (hA : IsProperInvariant O A.carrier) (src : Fin r ≃ A.tags)
    {d e : K} (hd : d ∈ S.carrier .vf) (hd₀ : d ≠ 0) (he : e ∈ S.carrier .vf) (he₀ : e ≠ 0)
    (he₁ : O.valuation e ≤ 1)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber (numberedFamily A src) t))
    (hlower : ∀ p ∈ numberedFamily A src, O.valuation d ≤ O.valuation (p.1 0))
    (hap : ∀ p ∈ numberedFamily A src, O.valuation (p.1 0) * O.valuation e < O.valuation d)
    (c : (Fin n → K) → (Fin r → RV0 O) → K) (hc : HeadFocusGraph (S := S) c)
    (hcc : ∀ t, ContinuousOn (fun a => c a t) ((fun v => v ∘ Fin.succ) '' vfFiber (numberedFamily A src) t))
    (hPull : ∀ a, IsCenterPullback (0 : Fin 1) d (fun (_ : Fin 1) p => c a p.2)
      (headFiber (numberedFamily A src) a)) :
    ∃ (B : Fam n (k + 1)) (g : PreparationPoint O (Fin (n + 1)) A.tags →
        PreparationPoint O (Fin (n + 1)) B.tags) (dst : Fin (1 + ((1 + r) + 1)) ≃ B.tags),
      Nonempty (ProperContractionHead A B g) ∧ numberedMap src dst g = prescribedProperLift c d e ∧
      numberedFamily B dst = contractHead (prescribedProperLift c d e) '' numberedFamily A src ∧
      dst.symm (B.select (Fin.last k)) = Fin.castAdd ((1 + r) + 1) (0 : Fin 1) ∧
      ∀ j : Fin k, dst.symm (B.select j.castSucc) = Fin.natAdd 1 ((Fin.natAdd 1 (src.symm (A.select j))).castSucc) := by
  have hF := I.section2.terms
  obtain ⟨ε, hε, hsmall⟩ := I.section2.nontrivial
  let D := numberedFamily A src
  let W := headHull O D
  let R := regularizeHead (n := n) (r := r) O
  let W₀ := R '' W
  let D₀ := R '' D
  let c₀ (a : Fin n → K) (t : Fin (1 + r) → RV0 O) := c a (t ∘ Fin.natAdd 1)
  let T := headCenterLift O c₀ d e
  let D₁ := T '' D₀
  have hdv := (map_ne_zero O.valuation).mpr hd₀
  have hsub : D₀ ⊆ W₀ := image_mono subset_headHull
  have hWp := isProperInvariant_headHull (numberedFamily_isProperInvariant A src hA) hdv hinv hlower
  have hWinv := isInvariant_headHull hdv hinv hlower
  have hWlower := headHull_head_lower hlower
  have hD : MixedPred S (fun v t => (v, t) ∈ D) := by
    have h : MixedPred S (fun v t => (v, t) ∈ A.carrier) := A.definable
    exact h.comap id src.symm
  have hW₀ := mixedPred_image (regularize_head_graphOn (mixedPred_headHull hD))
  have hD₀ := mixedPred_image (regularize_head_graphOn hD)
  have hW₀p := isProperInvariant_regularizeHead_image hWp hdv hWlower
  have hD₀p := isProperInvariant_regularizeHead_image (numberedFamily_isProperInvariant A src hA) hdv hlower
  have hW₀inv := isInvariant_regularizeHead_image hdv hWinv hWlower hdv le_rfl le_rfl
  have hD₀inv := isInvariant_regularizeHead_image hdv hinv hlower hdv le_rfl le_rfl
  have hW₀lower (p) (hp : p ∈ W₀) : O.valuation d ≤ O.valuation (p.1 0) := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact hWlower q hq
  have hreg (p) (hp : p ∈ W₀) : p.2 (Fin.castAdd r (0 : Fin 1)) = rv O (p.1 0) := by
    obtain ⟨q, _, rfl⟩ := hp
    exact regularizeHead_lead q
  have hW₀ap (p) (hp : p ∈ W₀) : O.valuation (p.1 0) * O.valuation e < O.valuation d := by
    obtain ⟨q, ⟨x, hx, hrv⟩, rfl⟩ := hp
    have hv : O.valuation x = O.valuation (q.1 0) := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hrv
    exact hv ▸ hap (Fin.cons x (q.1 ∘ Fin.succ),q.2) hx
  have hc₀ : HeadFocusGraph (S := S) c₀ := hc.comap id (Fin.natAdd 1)
  have hcc₀ (t : Fin (1 + r) → RV0 O) : ContinuousOn (fun a => c₀ a t)
      ((fun v => v ∘ Fin.succ) '' vfFiber W₀ t) := by
    apply (hcc (t ∘ Fin.natAdd 1)).mono
    rintro _ ⟨v, ⟨q, ⟨x, hx, _⟩, eq⟩, rfl⟩
    have hv : q.1 = v := congrArg Prod.fst eq
    have htt : t ∘ Fin.natAdd 1 = q.2 :=
      (congrArg (· ∘ Fin.natAdd 1) (congrArg Prod.snd eq).symm).trans (funext (regularizeHead_old q))
    exact ⟨Fin.cons x (q.1 ∘ Fin.succ), by rw [show _ ∈ vfFiber D _ ↔ (_,_) ∈ D from Iff.rfl, htt]; exact hx,
      (Fin.cons_comp_succ _ _).trans (congrArg (· ∘ Fin.succ) hv)⟩
  let C₀ (p : Pt (n + 1) (1 + r)) := c₀ (p.1 ∘ Fin.succ) p.2
  have hfocus : CenterGraph (S := S) C₀ := ((hc₀).comap (Sum.map Fin.succ id) id).congr fun _ _ => Iff.rfl
  have hcont (t) : ContinuousOn (fun v : Fin (n + 1) → K => c₀ (v ∘ Fin.succ) t) (vfFiber W₀ t) :=
    (hcc₀ t).comp (continuous_pi fun j => continuous_apply j.succ).continuousOn (mapsTo_image _ _)
  obtain ⟨α, hα, hα₀, hαd, hcov⟩ := exists_center_radius I pts hd hd₀
    (c := C₀) hW₀ hW₀p hW₀inv hfocus hcont
  obtain ⟨β, hβ, hβ₀, hβα, hβe⟩ := exists_center_image_radius pts hF hα hα₀ hd hd₀ he he₀
  have hβv := (map_ne_zero O.valuation).mpr hβ₀
  have hlocal p (hp : p ∈ W₀) a (ha : (Fin.cons (p.1 0) a,p.2) ∈ W₀)
      (h : ∀ i : Fin n, O.valuation (a i - p.1 i.succ) < O.valuation α) :
      O.valuation (c₀ a p.2 - c₀ (p.1 ∘ Fin.succ) p.2) < O.valuation d := by
    apply (sameClass_iff hdv).mp
    apply SameClass.symm (hcov p hp (Fin.cons (p.1 0) a) ha ?_)
    exact fun i => Fin.cases (by simpa using pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hα₀)) h i
  have hD₁inv := isInvariant_headCenterLift_image (c := c₀) hsub hdv hβv hαd le_rfl hβα hβe he₁
    hW₀inv hD₀inv hW₀lower hlocal
  have hD₁p := isProperInvariant_headCenterLift_image hD₀p he₁ (fun p hp => hreg p (hsub hp))
    ⟨_, hβv, hD₁inv⟩
  have hgrT : MixedPred S (GraphOn D₀ T) := headCenterLift_graph hF hc₀ hd he hD₀
  have hD₁ := mixedPred_image hgrT
  have hD₁lower (p) (hp : p ∈ D₁) : O.valuation β ≤ O.valuation (p.1 0) := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact hβe.trans (headCenterLift_lower he₁ (hreg q (hsub hq)) (hW₀lower q (hsub hq)))
  let cs (_ : Fin 1) := c
  let cs₀ (_ : Fin 1) := c₀
  have hs a := headCenterLift_on_headFiber hF hsub hW₀ hD₀ hW₀p hd hd hα he hd₀ hd₀ hα₀ he₀
    hαd he₁ hW₀inv hD₀inv hW₀lower (fun p hp => ⟨hW₀ap p hp, (hW₀ap p hp).le⟩)
    hreg (c := cs₀) (fun _ => hc₀) a
    (by rw [headFiber_regularizeHead_image, headFiber_headHull]
        exact rvHull_regularize (rvHull_idem _ _))
    (regularize_head_centerPullback cs hPull a)
  have hfullT (p : Pt (n + 1) ((1 + r) + 1)) (hp : p ∈ D₁) (y : K)
      (hy : rv O y = rv O (p.1 0)) : (Fin.cons y (p.1 ∘ Fin.succ),p.2) ∈ D₁ := by
    obtain ⟨x, hx, rfl⟩ := hp
    have hm : (T x) ∈ T '' W₀ := mem_image_of_mem T (hsub hx)
    obtain ⟨q, hq, hq'⟩ := full_head_image (fun a => (hs a).2.1) _ hm y hy
    have htags := congrArg (fun v : Pt (n + 1) ((1 + r) + 1) => v.2) hq'
    have ht : (T q).2 = (T x).2 := htags
    have hq₁ : (T q).1 ∘ Fin.succ = (T x).1 ∘ Fin.succ := by
      rw [congrArg Prod.fst hq', Fin.cons_comp_succ]
    have ha : q.1 ∘ Fin.succ = x.1 ∘ Fin.succ := hq₁
    have hv : rv O ((T q).1 0) = rv O ((T x).1 0) :=
      (congrArg (fun v : Pt (n + 1) ((1 + r) + 1) => rv O (v.1 0)) hq').trans hy
    have ht' : q.2 = x.2 := ((headCenterLift_keeps c₀ d e q).2).symm.trans
      ((congrArg (· ∘ Fin.castSucc) ht).trans (headCenterLift_keeps c₀ d e x).2)
    have hlead := (hreg q hq).symm.trans ((congrFun ht' _).trans (hreg x (hsub hx)))
    have hl := headCenterLift_truncatedLabel (hreg q hq) (hreg x (hsub hx)) ha
      (hW₀ap q hq) (hW₀ap x (hsub hx)) ht hv
    let a := x.1 ∘ Fin.succ
    let p₀ : Pt 1 (1 + r) := (fun _ => x.1 0, x.2)
    let p₁ : Pt 1 (1 + r) := (fun _ => q.1 0, q.2)
    have hp₀ : p₀ ∈ headFiber D₀ a := by
      change (Fin.cons (x.1 0) (x.1 ∘ Fin.succ), x.2) ∈ D₀
      rwa [show Fin.cons (x.1 0) (x.1 ∘ Fin.succ) = x.1 from Fin.cons_self_tail x.1, Prod.eta]
    have heq : polydiscRVMap O p₁ = polydiscRVMap O p₀ := Prod.ext (funext fun _ => hlead) ht'
    have hp₁ := regularize_head_centerPullback cs hPull a p₀ hp₀ p₁ heq (fun _ => by
      simpa only [p₁, p₀, cs, c₀, a, ha] using hl)
    have hq₀ : q ∈ D₀ := by
      change (Fin.cons (q.1 0) (x.1 ∘ Fin.succ), q.2) ∈ D₀ at hp₁
      rwa [← ha, show Fin.cons (q.1 0) (q.1 ∘ Fin.succ) = q.1 from Fin.cons_self_tail q.1, Prod.eta] at hp₁
    exact ⟨q, hq₀, hq'⟩
  have hFull (a) : rvHull O (headFiber D₁ a) = headFiber D₁ a := by
    apply Subset.antisymm _ (subset_rvHull O _)
    rintro q ⟨p,hp,eq⟩
    have h : (Fin.cons (p.1 0) a,p.2) ∈ D₁ := hp
    have ht : p.2 = q.2 := congrArg (fun z : (Fin 1 → RV0 O) × (Fin ((1 + r) + 1) → RV0 O) => z.2) eq
    have hv : rv O (q.1 0) = rv O (p.1 0) := (congrFun (congrArg Prod.fst eq) 0).symm
    change (Fin.cons (q.1 0) a,q.2) ∈ D₁
    simpa only [Fin.cons_comp_succ, ht] using hfullT _ h (q.1 0) hv
  let g := prescribedProperLift c d e
  let lead := Fin.castAdd ((1 + r) + 1) (0 : Fin 1)
  let old : Fin r → Fin (1 + ((1 + r) + 1)) := Fin.natAdd 1 ∘ Fin.castSucc ∘ Fin.natAdd 1
  have hg : MixedPred S (GraphOn D g) := mixedPred_graph_comp (regularize_head_graphOn hD)
    (mixedPred_graph_comp hgrT (regularize_head_graphOn hD₁))
  have hginv : IsProperInvariant O (g '' D) := by
    simp only [g, prescribedProperLift, image_comp]
    exact isProperInvariant_regularizeHead_image hD₁p hβv hD₁lower
  have hgkeep (p : Pt (n + 1) r) (_ : p ∈ D) : (g p).1 ∘ Fin.succ = p.1 ∘ Fin.succ ∧ (g p).2 ∘ old = p.2 :=
    ⟨rfl, funext (prescribedProperLift_old c d e p)⟩
  have hgspecial : UnarySpecial (S := S) D g := unarySpecial_comp (fun _ _ => rfl)
    (unarySpecial_regularize (numberedFamily_isProperInvariant A src hA) hdv hlower)
    (unarySpecial_comp (fun p _ => (headCenterLift_keeps c₀ d e p).1) (fun a => (hs a).1)
      (unarySpecial_regularize hD₁p hβv hD₁lower))
  have hgnz {q : K} {δ : O.ValueGroup} (hδ : δ ≠ 0) (hq : δ ≤ O.valuation q) : q ≠ 0 :=
    (map_ne_zero O.valuation).mp ((pos_iff_ne_zero.mpr hδ).trans_le hq).ne'
  have hgcont : HeadComponents D g := head_fiber_components_comp
    (regularizeHead_continuousOn_fiber hε hsmall (fun p hp => hgnz hdv (hlower p hp)))
    (head_fiber_components_comp (headCenterLift_continuousOn_fiber hε hsmall hd₀ he₀
      (fun p hp => hgnz hdv (hW₀lower p (hsub hp))) (fun t => (hcc₀ t).mono (image_mono (fun _ hp => hsub hp))))
      (regularizeHead_continuousOn_fiber hε hsmall (fun p hp => hgnz hβv (hD₁lower p hp))))
  have hfull p (hp : p ∈ g '' D) x (hx : rv O x = p.2 lead) : (Fin.cons x (p.1 ∘ Fin.succ),p.2) ∈ g '' D := by
    have hF (a : Fin n → K) : rvHull O (headFiber (g '' D) a) = headFiber (g '' D) a := by
      simp only [g, prescribedProperLift, image_comp, headFiber_regularizeHead_image]
      exact rvHull_regularize (hFull a)
    refine full_head_image hF p hp x ?_
    obtain ⟨p, _, rfl⟩ := hp
    exact hx.trans (regularizeHead_lead (T (R p)))
  have Hspec (a) : IsContProperSpecialCovariant (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a))
      (headFiber D a) (headFiberMap g a) := .special (hgspecial a)
  have hginj := headwise_injective (S := S) (fun p hp => (hgkeep p hp).1) Hspec
  exact exists_properContractionHead_numbered_data I Pin A hA src g old lead hgkeep
    (fun p _ => (regularizeHead_lead (T (R p))).symm) hginv hfull hg
    (fun t u => (hgcont t).1.mono fun _ h => h.1)
    (properCovariant_of_head_components I (numberedFamily_isProperInvariant A src hA) hginv hginj hg old
      (fun p hp => (hgkeep p hp).2) hgcont) Hspec

end

/-! ## Continuous positioning foci -/

section

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Invariance takes care of the truncated-zero label of a stable translated fiber. -/
theorem headFiber_isCenterPullback_of_stable [CharZero K] {n r : ℕ}
    {D : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {d : K} (hd : d ≠ 0) (c : (Fin n → K) → (Fin r → RV0 O) → K)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (vfFiber D t))
    (hstable : ∀ a t x y, rv O (x - c a t) = rv O (y - c a t) →
      ((Fin.cons x a,t) ∈ D ↔ (Fin.cons y a,t) ∈ D))
    (a : Fin n → K) :
    IsCenterPullback (0 : Fin 1) d (fun (_ : Fin 1) p => c a p.2) (headFiber D a) := by
  intro p hp q hr hlabel
  have ht := congrArg (fun v : (Fin 1 → RV0 O) × (Fin r → RV0 O) => v.2) hr
  change q.2 = p.2 at ht
  have he := hlabel (0 : Fin 1)
  change truncRV O d (q.1 0 - c a q.2) = truncRV O d (p.1 0 - c a p.2) at he
  rw [ht] at he
  change (Fin.cons (q.1 0) a,q.2) ∈ D
  rw [ht]
  rcases truncRV_eq_truncRV_iff.mp he with ⟨hql,hpl⟩ | ⟨_,h⟩
  · refine (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hd)).mp (hinv p.2) _ hp ?_
    refine Fin.cases ?_ (fun j => ?_)
    · simpa only [Fin.cons_zero,sub_sub_sub_cancel_right] using O.valuation.map_sub_lt hql hpl
    · rw [Fin.cons_succ,Fin.cons_succ,sub_self,map_zero]
      exact pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hd)
  · exact (hstable a p.2 _ _ h).mpr hp

namespace ContractionPair

open Classical in
/-- The set of allowed translated labels for the first move, with the corresponding
projection on product tags and the specified paradigm on balanced tags. -/
@[expose] def firstPositionedLabel (A : ContractionPair S 2 m 0) (i : Fin 2)
    (c : (A.graphFamily.tags → RV0 O) → K) (paradigm : (A.graphFamily.tags → RV0 O) → RV0 O)
    (q : A.graphFamily.tags → RV0 O) (u : RV0 O) : Prop :=
  if q ∈ A.graphFamily.productFibers then A.translatedProjection i c q u else u = paradigm q

open Classical in
/-- The constant product focus and the varying balanced focus on their respective tags. -/
@[expose] def firstPositionedMap (A : ContractionPair S 2 m 0)
    (c : (A.graphFamily.tags → RV0 O) → K) (f : K → (A.graphFamily.tags → RV0 O) → K)
    (a : Fin 1 → K) (q : A.graphFamily.tags → RV0 O) : K :=
  if q ∈ A.graphFamily.productFibers then c q else f (a 0) q

/-- The data needed to use a continuous first focus in either order. -/
structure FirstPositionedFocus (A : ContractionPair S 2 m 0) (σ : Equiv.Perm (Fin 2))
    (test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop) where
  focus : (Fin 1 → K) → (A.graphFamily.tags → RV0 O) → K
  graph : MixedPred S (fun (v : Fin 1 ⊕ Unit → K) (q : A.graphFamily.tags → RV0 O) =>
    v (.inr ()) = focus (v ∘ Sum.inl) q)
  finite : ∀ a, (range (focus a)).Finite
  continuous : ∀ q, ContinuousOn (fun a => focus a q)
    {a | (a 0,q) ∈ A.graphFamily.factorProjection (σ 1)}
  shape : ∀ x a q, (x,a,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔
    (a 0,q) ∈ A.graphFamily.factorProjection (σ 1) ∧ test q (rv O (x - focus a q))

namespace FirstPositionedFocus

variable {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
  {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} (H : A.FirstPositionedFocus σ test)

theorem numbered_vertical_mem {r : ℕ} (src : Fin r ≃ A.graphFamily.tags)
    {p : (Fin 2 → K) × (Fin r → RV0 O)} (hp : p ∈ numberedFamily (A.graphFamily.permuteVF σ) src) :
    (p.1 0,p.1 ∘ Fin.succ,p.2 ∘ src.symm) ∈ (A.graphFamily.permuteVF σ).verticalCarrier := by
  have h : (p.1,p.2 ∘ src.symm) ∈ (A.graphFamily.permuteVF σ).carrier := hp
  have e : (Fin.cons (p.1 0) (p.1 ∘ Fin.succ) : Fin 2 → K) = p.1 := Fin.cons_self_tail p.1
  exact e.symm ▸ h

theorem numbered_graph {r : ℕ} (src : Fin r ≃ A.graphFamily.tags) :
    HeadFocusGraph (S := S) (fun a t => H.focus a (t ∘ src.symm)) :=
  H.graph.comap id src.symm

theorem numbered_continuous {r : ℕ} (src : Fin r ≃ A.graphFamily.tags) (t : Fin r → RV0 O) :
    ContinuousOn (fun a => H.focus a (t ∘ src.symm))
      ((fun v => v ∘ Fin.succ) '' vfFiber (numberedFamily (A.graphFamily.permuteVF σ) src) t) := by
  refine (H.continuous (t ∘ src.symm)).mono ?_
  rintro _ ⟨v,hv,rfl⟩
  have hm : (v 0,v ∘ Fin.succ,t ∘ src.symm) ∈ (A.graphFamily.permuteVF σ).verticalCarrier := by
    change (Fin.cons (v 0) (v ∘ Fin.succ),t ∘ src.symm) ∈ (A.graphFamily.permuteVF σ).carrier
    have e : (Fin.cons (v 0) (v ∘ Fin.succ) : Fin 2 → K) = v := Fin.cons_self_tail v
    exact e.symm ▸ (show (v,t ∘ src.symm) ∈ (A.graphFamily.permuteVF σ).carrier from hv)
  exact ((H.shape _ _ _).mp hm).1

theorem numbered_pullback {r : ℕ} (src : Fin r ≃ A.graphFamily.tags) {d : K} (hd : d ≠ 0)
    (hinv : ∀ t, IsInvariant O (fun _ : Fin 2 => O.valuation d)
      (vfFiber (numberedFamily (A.graphFamily.permuteVF σ) src) t)) (a : Fin 1 → K) :
    IsCenterPullback (0 : Fin 1) d (fun (_ : Fin 1) p => H.focus a (p.2 ∘ src.symm))
      (headFiber (numberedFamily (A.graphFamily.permuteVF σ) src) a) := by
  refine headFiber_isCenterPullback_of_stable hd (fun a t => H.focus a (t ∘ src.symm)) hinv ?_ a
  intro a t x y h
  change (x,a,t ∘ src.symm) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔
    (y,a,t ∘ src.symm) ∈ (A.graphFamily.permuteVF σ).verticalCarrier
  exact (H.shape x a (t ∘ src.symm)).trans
    ((and_congr_right fun _ => iff_of_eq (congrArg (test (t ∘ src.symm)) h)).trans
      (H.shape y a (t ∘ src.symm)).symm)

end FirstPositionedFocus

private theorem positioningFocus_graph {I : Type} (f : (Fin 1 → K) → (I → RV0 O) → K)
    (hf : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 I))
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf) (a .rv) = b .vf 0)) :
    MixedPred S (fun (v : Fin 1 ⊕ Unit → K) (q : I → RV0 O) => v (.inr ()) = f (v ∘ Sum.inl) q) := by
  let take : ∀ s, SumVariables (MixedVariables 1 I) (MixedVariables 1 Empty) s →
      VRVars (Fin 1 ⊕ Unit) I s
    | .vf => Sum.elim Sum.inl (fun _ => .inr ())
    | .rv => Sum.elim id Empty.elim
  have h : MixedPred S (fun (v : Fin 1 ⊕ Unit → K) (q : I → RV0 O) => f (v ∘ Sum.inl) q = v (.inr ())) :=
    hf.pullback_relabel take
  exact h.congr fun _ _ => eq_comm

private theorem projection_mem_iff_translated (A : ContractionPair S 2 m 0) (i : Fin 2)
    (c : (A.graphFamily.tags → RV0 O) → K) (q : A.graphFamily.tags → RV0 O)
    (hc : CentersFiber O (A.graphFamily.factorProjection i) q (c q)) (x : K) :
    (x,q) ∈ A.graphFamily.factorProjection i ↔
      A.translatedProjection i c q (rv O (x - c q)) :=
  ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,h⟩ => (hc y x h).mp hy⟩

private theorem positioningFocus_definable (A : ContractionPair S 2 m 0)
    (c : (A.graphFamily.tags → RV0 O) → K) (f : K → (A.graphFamily.tags → RV0 O) → K)
    (hc : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0))
    (hf : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf 0) (a .rv) = b .vf 0)) :
    DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) =>
        A.firstPositionedMap c f (a .vf) (a .rv) = b .vf 0) := by
  classical
  let take : ∀ s, RVVariables A.graphFamily.tags s → MixedVariables 1 A.graphFamily.tags s
    | .vf => PEmpty.elim
    | .rv => id
  exact DefinableRelation.cases_graph (A.graphFamily.productFibers_definable.pullback_relabel take)
    (fun a => if a .rv ∈ A.graphFamily.productFibers then c (a .rv) else f (a .vf 0) (a .rv))
    (fun a => c (a .rv)) (fun a => f (a .vf 0) (a .rv))
    (tag_function_mixed_graph c id hc) hf (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h)

/-- The forward positioning map on each balanced first projection is continuous.
On product tags the moving coordinate uses a constant focus. -/
theorem first_positioned_focus_order21
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    {G : TwoCellFamily A.nonproductFamily} (B : TwoCellCenterData G)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (c : (A.graphFamily.tags → RV0 O) → K)
    (hc : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0))
    (hstable : ∀ q ∈ A.graphFamily.productFibers, CentersFiber O (A.graphFamily.factorProjection 1) q (c q)) :
    ∃ H : A.FirstPositionedFocus order21 (A.firstPositionedLabel 1 c G.paradigm),
      H.focus = A.firstPositionedMap c G.position := by
  classical
  let X := A.graphFamily
  let f := A.firstPositionedMap c G.position
  have hf := positioningFocus_definable A c G.position hc G.positionDef
  let : Finite X.tags := X.finiteTags
  refine ⟨⟨f,positioningFocus_graph f hf,finite_tagged_center_range O hO.out P S head hε small f hf,?_,?_⟩,rfl⟩
  · intro q
    by_cases hq : q ∈ A.graphFamily.productFibers
    · simpa only [f,firstPositionedMap,ite_eq_left hq] using (continuousOn_const (c := c q) :
        ContinuousOn (fun _ : Fin 1 → K => c q) _)
    · obtain ⟨H⟩ := exists_balancedTagGeometry B hq
      refine ((continuousOn_rvAffine_position H.affine hε small).comp
        (continuous_apply 0).continuousOn ?_).congr ?_
      · intro x hx
        have h : (x 0,q) ∈ X.factorProjection 0 := hx
        exact H.sourceDisc ▸ (A.nonproduct_factorProjection q hq 0 _).mpr h
      · intro x _
        exact ite_eq_right hq
  · intro x a q
    change X.tags → RV0 O at q
    change (x,a,q) ∈ (X.permuteVF (Equiv.swap 0 1)).verticalCarrier ↔ _
    rw [X.swapped_verticalCarrier_pairFiber]
    by_cases hq : q ∈ A.graphFamily.productFibers
    · rw [X.pairFiber_iff_product hq]
      exact and_congr_right fun _ => by
        simpa only [firstPositionedLabel,firstPositionedMap,f,ite_eq_left hq] using
          projection_mem_iff_translated A 1 c q (hstable _ hq) x
    · rw [← A.nonproduct_pairFiber q hq,G.shapes q]
      change ((a 0,q) ∈ A.nonproductFamily.factorProjection 0 ∧ _) ↔
        (a 0,q) ∈ X.factorProjection 0 ∧ _
      exact and_congr (A.nonproduct_factorProjection q hq 0 _) (by
        simp only [firstPositionedLabel,firstPositionedMap,f,ite_eq_right hq])

/-- The inverse positioning is RV-affine with reciprocal slope on the second projection. -/
theorem BalancedTagGeometry.inverse_affine {A : ContractionPair S 2 m 0}
    {G : TwoCellFamily A.nonproductFamily} {B : TwoCellCenterData G} {q : A.graphFamily.tags → RV0 O}
    (H : A.BalancedTagGeometry B q) (hq : q ∉ A.graphFamily.productFibers) :
    RVAffineOn O (openDisc O H.target H.targetRadius) (fun x => B.inverse x q) H.slope⁻¹ := by
  intro x hx y hy
  obtain ⟨h₁,e₁⟩ := B.onto q (A.nonproduct_not_product q hq) x ((H.targetDisc _).mpr hx)
  obtain ⟨h₂,e₂⟩ := B.onto q (A.nonproduct_not_product q hq) y ((H.targetDisc _).mpr hy)
  have h₁' : B.inverse x q ∈ A.nonproductFamily.firstDomain q := h₁
  have h₂' : B.inverse y q ∈ A.nonproductFamily.firstDomain q := h₂
  have e := H.affine _ (H.sourceDisc ▸ h₁') _ (H.sourceDisc ▸ h₂')
  change rv O (G.position (B.inverse x q) q - G.position (B.inverse y q) q) = _ at e
  rw [e₁,e₂] at e
  let a : RV0 O := rv O (B.inverse x q - B.inverse y q)
  change rv O (x - y) = (H.slope : RV0 O) * a at e
  change a = (H.slope⁻¹ : RV O) * rv O (x - y)
  rw [e,WithZero.coe_inv,← mul_assoc (G := RV0 O),inv_mul_cancel₀ (G₀ := RV0 O) WithZero.coe_ne_zero,
    one_mul (M := RV0 O)]

/-- The reverse positioning map on each balanced second projection is continuous.
On product tags the moving coordinate uses a constant focus. -/
theorem first_positioned_focus_order12
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    {G : TwoCellFamily A.nonproductFamily} (B : TwoCellCenterData G)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (c : (A.graphFamily.tags → RV0 O) → K)
    (hc : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0))
    (hstable : ∀ q ∈ A.graphFamily.productFibers, CentersFiber O (A.graphFamily.factorProjection 0) q (c q)) :
    ∃ H : A.FirstPositionedFocus order12 (A.firstPositionedLabel 0 c B.opposite),
      H.focus = A.firstPositionedMap c B.inverse := by
  classical
  let X := A.graphFamily
  let f := A.firstPositionedMap c B.inverse
  have hf := positioningFocus_definable A c B.inverse hc B.inverseDef
  let : Finite X.tags := X.finiteTags
  refine ⟨⟨f,positioningFocus_graph f hf,finite_tagged_center_range O hO.out P S head hε small f hf,?_,?_⟩,rfl⟩
  · intro q
    by_cases hq : q ∈ A.graphFamily.productFibers
    · simpa only [f,firstPositionedMap,ite_eq_left hq] using (continuousOn_const (c := c q) :
        ContinuousOn (fun _ : Fin 1 → K => c q) _)
    · obtain ⟨H⟩ := exists_balancedTagGeometry B hq
      refine ((continuousOn_rvAffine_position (H.inverse_affine hq) hε small).comp
        (continuous_apply 0).continuousOn ?_).congr ?_
      · intro x hx
        have h : (x 0,q) ∈ X.factorProjection 1 := hx
        exact (H.targetDisc _).mp ((A.nonproduct_factorProjection q hq 1 _).mpr h)
      · intro x _
        exact ite_eq_right hq
  · intro x a q
    change X.tags → RV0 O at q
    change (x,a,q) ∈ X.verticalCarrier ↔ _
    rw [X.verticalCarrier_pairFiber]
    by_cases hq : q ∈ A.graphFamily.productFibers
    · rw [X.pairFiber_iff_product hq,and_comm]
      exact and_congr_right fun _ => by
        simpa only [firstPositionedLabel,firstPositionedMap,f,ite_eq_left hq] using
          projection_mem_iff_translated A 0 c q (hstable _ hq) x
    · rw [← A.nonproduct_pairFiber q hq,B.reverse q (A.nonproduct_not_product q hq)]
      exact and_congr (A.nonproduct_factorProjection q hq 1 _) (by
        simp only [firstPositionedLabel,firstPositionedMap,f,ite_eq_right hq])

/-- Definability of a projection focus depending only on the retained tags. -/
abbrev ProjectionFocusGraph (A : ContractionPair S 2 m 0)
    (c : (A.graphFamily.tags → RV0 O) → K) : Prop :=
  DefinableRelation M₀ S.carrier (fun
    (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
    (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0)

/-- The first foci in both orders and their compatible projection foci. -/
structure PositionedFocusPair (A : ContractionPair S 2 m 0) {G : TwoCellFamily A.nonproductFamily}
    (B : TwoCellCenterData G) where
  centerD : (A.graphFamily.tags → RV0 O) → K
  centerE : (A.graphFamily.tags → RV0 O) → K
  centerDGraph : A.ProjectionFocusGraph centerD
  centerEGraph : A.ProjectionFocusGraph centerE
  centerDStable : ∀ q, CentersFiber O (A.graphFamily.factorProjection 0) q (centerD q)
  centerEStable : ∀ q, CentersFiber O (A.graphFamily.factorProjection 1) q (centerE q)
  centerDNonproduct : ∀ q ∉ A.graphFamily.productFibers, centerD q = B.centerD q
  centerENonproduct : ∀ q ∉ A.graphFamily.productFibers, centerE q = B.centerE q
  first21 : A.FirstPositionedFocus order21 (A.firstPositionedLabel 1 centerE G.paradigm)
  first12 : A.FirstPositionedFocus order12 (A.firstPositionedLabel 0 centerD B.opposite)
  first21_focus : first21.focus = A.firstPositionedMap centerE G.position
  first12_focus : first12.focus = A.firstPositionedMap centerD B.inverse

/-- Choose definable projection foci on the product tags and use the compatible
balanced centers on the other tags. -/
theorem exists_positioned_focus_pair_of_tag_form (charts : PositioningChartHypotheses S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    {w : (Fin m → RV0 O) → RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w p.2) (cell : IsTwoCellFamily S A.planeFamily)
    {G : TwoCellFamily A.nonproductFamily} (B : TwoCellCenterData G)
    (default : S.carrier .vf) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    Nonempty (A.PositionedFocusPair B) := by
  classical
  let X := A.graphFamily
  have center (i : Fin 2) (b : (X.tags → RV0 O) → K) (hb : A.ProjectionFocusGraph b)
      (hs : ∀ q, CentersFiber O (A.nonproductFamily.factorProjection i) q (b q)) :
      ∃ c : (X.tags → RV0 O) → K, A.ProjectionFocusGraph c ∧
        (∀ q, CentersFiber O (X.factorProjection i) q (c q)) ∧
        ∀ q ∉ X.productFibers, c q = b q := by
    obtain ⟨d,hd,hds⟩ := tagged_definable_center O hO.out P S head
      (charts.saturatedCenters X.tags X.finiteTags) charts.immediate hε small default
      (X.factorProjection i) (X.factorProjection_mixed_definable i) (A.projection_shapes_of_tag_form hw cell i)
    let c (q : X.tags → RV0 O) := if q ∈ X.productFibers then d q else b q
    refine ⟨c,DefinableRelation.cases_graph X.productFibers_definable (fun a => c (a .rv))
      (fun a => d (a .rv)) (fun a => b (a .rv)) hd hb
      (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h),?_,fun _ h => ite_eq_right h⟩
    intro q
    by_cases hq : q ∈ X.productFibers
    · simpa only [c,ite_eq_left hq] using hds q
    · intro x y e
      rw [← A.nonproduct_factorProjection q hq i x,← A.nonproduct_factorProjection q hq i y]
      exact hs q x y (by simpa only [c,ite_eq_right hq] using e)
  obtain ⟨d,hd,hds,hdn⟩ := center 0 B.centerD B.centerDDef B.centersD
  obtain ⟨e,he,hes,hen⟩ := center 1 B.centerE B.centerEDef B.centersE
  obtain ⟨x,hx⟩ := A.first_positioned_focus_order21 head B hε small e he (fun q _ => hes q)
  obtain ⟨y,hy⟩ := A.first_positioned_focus_order12 head B hε small d hd (fun q _ => hds q)
  exact ⟨⟨d,e,hd,he,hds,hes,hdn,hen,x,y,hx,hy⟩⟩

theorem exists_positioned_focus_pair (charts : PositioningChartHypotheses S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w) (cell : IsTwoCellFamily S A.planeFamily)
    {G : TwoCellFamily A.nonproductFamily} (B : TwoCellCenterData G)
    (default : S.carrier .vf) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    Nonempty (A.PositionedFocusPair B) :=
  exists_positioned_focus_pair_of_tag_form charts head A (w := fun _ => w) hw cell B default hε small

/-- At a fixed tag, each projection of the form graph lies in one leading-term fiber. -/
theorem projection_rv_eq (A : ContractionPair S 2 m 0) (cell : IsTwoCellFamily S A.planeFamily)
    {q : A.graphFamily.tags → RV0 O} {i : Fin 2} {x y : K}
    (hx : (x,q) ∈ A.graphFamily.factorProjection i) (hy : (y,q) ∈ A.graphFamily.factorProjection i) :
    rv O x = rv O y := by
  change Fin (m + 1) → RV0 O at q
  have plane (v : Fin 2 → K) (hv : (v,q) ∈ A.graphFamily.carrier) :
      ((v 0,v 1),Fin.init q) ∈ A.planeFamily := by
    obtain ⟨⟨a,t⟩,ha,he⟩ := hv
    have eV : a = v := congrArg Prod.fst he
    have eT : Fin.snoc t (A.form (a,t)) = q := congrArg Prod.snd he
    have eta : (![v 0,v 1] : Fin 2 → K) = v := by
      funext j
      fin_cases j <;> rfl
    change (![v 0,v 1],Fin.init q) ∈ A.carrier
    rw [eta,← eT,Fin.init_snoc,← eV]
    exact ha
  obtain ⟨a,ha,hax⟩ := hx
  obtain ⟨b,hb,hby⟩ := hy
  obtain ⟨f,t,h⟩ := cell _ (mem_image_of_mem Prod.snd (plane a ha))
  obtain ⟨l₁,l₂,poly⟩ := h.polydisc
  have ap := poly (plane a ha)
  have bp := poly (plane b hb)
  change a i = x at hax
  change b i = y at hby
  rw [← hax,← hby]
  fin_cases i
  · exact (mem_singleton_iff.mp ap.1).trans (mem_singleton_iff.mp bp.1).symm
  · exact (mem_singleton_iff.mp ap.2).trans (mem_singleton_iff.mp bp.2).symm

namespace PositionedFocusPair

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (H : A.PositionedFocusPair B)

/-- The balanced focus is in the moved projection in order `21`. -/
theorem first21_rv_eq (cell : IsTwoCellFamily S A.planeFamily) {x : K} {a : Fin 1 → K}
    {q : A.graphFamily.tags → RV0 O} (hq : q ∉ A.graphFamily.productFibers)
    (hp : (x,a,q) ∈ (A.graphFamily.permuteVF order21).verticalCarrier) :
    rv O (H.first21.focus a q) = rv O x := by
  have ha := ((H.first21.shape x a q).mp hp).1
  have ha' := (A.nonproduct_factorProjection q hq 0 (a 0)).mpr ha
  have hfocus := B.maps q (A.nonproduct_not_product q hq) (a 0) ha'
  have hp' := (A.graphFamily.swapped_verticalCarrier_pairFiber q a x).mp hp
  have he : H.first21.focus a q = G.position (a 0) q :=
    (congrFun (congrFun H.first21_focus a) q).trans (ite_eq_right hq)
  rw [he]
  exact A.projection_rv_eq cell ((A.nonproduct_factorProjection q hq 1 _).mp hfocus)
    ((A.graphFamily.secondDomain_iff_pair q x).mpr ⟨a 0,hp'⟩)

/-- The balanced focus is in the moved projection in order `12`. -/
theorem first12_rv_eq (cell : IsTwoCellFamily S A.planeFamily) {x : K} {a : Fin 1 → K}
    {q : A.graphFamily.tags → RV0 O} (hq : q ∉ A.graphFamily.productFibers)
    (hp : (x,a,q) ∈ (A.graphFamily.permuteVF order12).verticalCarrier) :
    rv O (H.first12.focus a q) = rv O x := by
  have ha := ((H.first12.shape x a q).mp hp).1
  have ha' := (A.nonproduct_factorProjection q hq 1 (a 0)).mpr ha
  have hfocus := (B.onto q (A.nonproduct_not_product q hq) (a 0) ha').1
  have hp' := (A.graphFamily.verticalCarrier_pairFiber q a x).mp hp
  have he : H.first12.focus a q = B.inverse (a 0) q :=
    (congrFun (congrFun H.first12_focus a) q).trans (ite_eq_right hq)
  rw [he]
  exact A.projection_rv_eq cell ((A.nonproduct_factorProjection q hq 0 _).mp hfocus)
    ((A.graphFamily.firstDomain_iff_pair q x).mpr ⟨a 0,hp'⟩)

end PositionedFocusPair

end ContractionPair

end

/-! ## First heads prepared with the positioning functions -/

section

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped IntegrationTCVF.Section3

variable {m n k : ℕ} {kind : SpecialKind}

namespace ContractionPair

/-- The numbered outcome of a proper first head with the prescribed focus and aperture. -/
structure PreparedFirstHead (A : ContractionPair S 2 m 0) {σ : Equiv.Perm (Fin 2)}
    {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} (H : A.FirstPositionedFocus σ test)
    {r : ℕ} (src : Fin r ≃ A.graphFamily.tags) (d e : K) where
  target : Fam 1 1
  liftPoint : Pt 2 A.graphFamily.tags → Pt 2 target.tags
  dst : Fin (1 + ((1 + r) + 1)) ≃ target.tags
  head : ProperContractionHead (A.graphFamily.permuteVF σ) target liftPoint
  lift_eq : numberedMap src dst liftPoint =
    prescribedProperLift (fun a t => H.focus a (t ∘ src.symm)) d e
  image_eq : numberedFamily target dst =
    contractHead (prescribedProperLift (fun a t => H.focus a (t ∘ src.symm)) d e) ''
      numberedFamily (A.graphFamily.permuteVF σ) src
  lead_eq : dst.symm (target.select 0) = Fin.castAdd ((1 + r) + 1) (0 : Fin 1)
  invariant : ∀ t, IsInvariant O (fun _ : Fin 2 => O.valuation d)
    (vfFiber (numberedFamily (A.graphFamily.permuteVF σ) src) t)
  lower : ∀ p ∈ numberedFamily (A.graphFamily.permuteVF σ) src, O.valuation d ≤ O.valuation (p.1 0)
  aperture : ∀ p ∈ numberedFamily (A.graphFamily.permuteVF σ) src,
    O.valuation (p.1 0) * O.valuation e < O.valuation d

namespace PreparedFirstHead

theorem exists_of_focus {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
    {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} (H : A.FirstPositionedFocus σ test)
    {r : ℕ} (src : Fin r ≃ A.graphFamily.tags) {d e : K}
    (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) (he : e ∈ S.carrier .vf) (he0 : e ≠ 0)
    (he1 : O.valuation e ≤ 1)
    (hparams : let Y := A.graphFamily.permuteVF σ
      let D := numberedFamily Y src
      IsProperInvariant O Y.carrier ∧
      (∀ t, IsInvariant O (fun _ : Fin 2 => O.valuation d) (vfFiber D t)) ∧
      (∀ p ∈ D, O.valuation d ≤ O.valuation (p.1 0)) ∧
      ∀ p ∈ D, O.valuation (p.1 0) * O.valuation e < O.valuation d) :
    Nonempty (A.PreparedFirstHead H src d e) := by
  obtain ⟨B,g,dst,⟨head⟩,hmap,himage,hsel,_⟩ :=
    exists_properContractionHead_prescribed_aperture Icov Pin pts (A.graphFamily.permuteVF σ)
      hparams.1 src hd hd0 he he0 he1 hparams.2.1 hparams.2.2.1 hparams.2.2.2
      (fun a t => H.focus a (t ∘ src.symm)) (H.numbered_graph src) (H.numbered_continuous src)
      (H.numbered_pullback src hd0 hparams.2.1)
  exact ⟨⟨B,g,dst,head,hmap,himage,hsel,hparams.2.1,hparams.2.2.1,hparams.2.2.2⟩⟩

/-- The same base invariance radius and aperture can be used for two continuous first foci. -/
theorem exists_both {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    {A : ContractionPair S 2 m 0}
    {lx ly : (A.graphFamily.tags → RV0 O) → RV0 O → Prop}
    (Lh : A.FirstPositionedFocus order12 lx) (Rh : A.FirstPositionedFocus order21 ly)
    {r : ℕ} (src : Fin r ≃ A.graphFamily.tags)
    (hp : IsProperInvariant O A.graphFamily.carrier)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.graphFamily.carrier)) :
    ∃ d ∈ S.carrier .vf, d ≠ 0 ∧ ∃ e ∈ S.carrier .vf, e ≠ 0 ∧ O.valuation e ≤ 1 ∧
      Nonempty (A.PreparedFirstHead Lh src d e) ∧ Nonempty (A.PreparedFirstHead Rh src d e) := by
  obtain ⟨d, hd, hd0, e, he, he0, he1, hparams⟩ :=
    exists_two_head_base_parameters Icov pts A.graphFamily src hp hdb
  exact ⟨d, hd, hd0, e, he, he0, he1,
    exists_of_focus Icov Pin pts Lh src hd hd0 he he0 he1 (hparams order12),
    exists_of_focus Icov Pin pts Rh src hd hd0 he he0 he1 (hparams order21)⟩

section Second

variable {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
  {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} {H : A.FirstPositionedFocus σ test}
  {r : ℕ} {src : Fin r ≃ A.graphFamily.tags} {d e : K} (C : A.PreparedFirstHead H src d e)

local notation "qArity" => (1 + ((1 + r) + 1))
local notation "W" => numberedFamily C.target C.dst
local notation "X" => numberedFamily (A.graphFamily.permuteVF σ) src
local notation "lift₁" => prescribedProperLift (fun a t => H.focus a (t ∘ src.symm)) d e

/-- The numbering of the original tags after one centered proper preparation. -/
def initialTagIndex : Fin r → Fin qArity :=
  Fin.natAdd 1 ∘ Fin.castSucc ∘ Fin.natAdd 1

@[expose] def initialTags (t : Fin qArity → RV0 O) : A.graphFamily.tags → RV0 O :=
  t ∘ initialTagIndex (r := r) ∘ src.symm

private theorem initialTags_lift (p : Pt 2 (Fin r)) :
    initialTags (src := src) (lift₁ p).2 = p.2 ∘ src.symm := by
  funext i
  change (lift₁ p).2 (Fin.natAdd 1 ((Fin.natAdd 1 (src.symm i)).castSucc)) = p.2 (src.symm i)
  exact prescribedProperLift_old (fun a t => H.focus a (t ∘ src.symm)) d e p (src.symm i)

include H in
private theorem input_tail_mem {p : Pt 2 (Fin r)} (hp : p ∈ X) :
    (p.1 1, p.2 ∘ src.symm) ∈ A.graphFamily.factorProjection (σ 1) :=
  ((H.shape _ _ _).mp (FirstPositionedFocus.numbered_vertical_mem src hp)).1

/-- If the first history can be reproduced at every point of the remaining
projection, it leaves that projection unchanged when its output tags are fixed. -/
theorem numbered_target_fiber_eq_projection
    (replaceTail : ∀ p ∈ X, ∀ a : Fin 1 → K,
      (a 0,p.2 ∘ src.symm) ∈ A.graphFamily.factorProjection (σ 1) →
      ∃ x, (Fin.cons x a,p.2) ∈ X ∧ (lift₁ (Fin.cons x a,p.2)).2 = (lift₁ p).2)
    {a₀ : Fin 1 → K} {t : Fin qArity → RV0 O} (h₀ : (a₀,t) ∈ W) (a : Fin 1 → K) :
    (a,t) ∈ W ↔ (a 0,initialTags (src := src) t) ∈ A.graphFamily.factorProjection (σ 1) := by
  constructor
  · intro ha
    rw [C.image_eq] at ha
    obtain ⟨p, hp, hp'⟩ := ha
    have ht : (lift₁ p).2 = t := congrArg Prod.snd hp'
    have htail : p.1 ∘ Fin.succ = a := congrArg Prod.fst hp'
    rw [← ht, initialTags_lift, ← htail]
    exact input_tail_mem (H := H) hp
  · intro ha
    rw [C.image_eq] at h₀ ⊢
    obtain ⟨p, hp, hp'⟩ := h₀
    have ht : (lift₁ p).2 = t := congrArg Prod.snd hp'
    rw [← ht, initialTags_lift] at ha
    obtain ⟨x, hx, hx'⟩ := replaceTail p hp a ha
    exact ⟨(Fin.cons x a,p.2),hx,Prod.ext (Fin.cons_comp_succ x a) (hx'.trans ht)⟩

theorem exists_prepared_second {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) (he : e ∈ S.carrier .vf) (he0 : e ≠ 0)
    (he1 : O.valuation e ≤ 1)
    (hbound : ∀ p ∈ X, O.valuation d ≤ O.valuation (p.1 1) ∧
      O.valuation (p.1 1) * O.valuation e < O.valuation d)
    (c : (A.graphFamily.tags → RV0 O) → K) (hc : A.ProjectionFocusGraph c)
    (stable : ∀ q, CentersFiber O (A.graphFamily.factorProjection (σ 1)) q (c q))
    (replaceTail : ∀ p ∈ X, ∀ a : Fin 1 → K,
      (a 0,p.2 ∘ src.symm) ∈ A.graphFamily.factorProjection (σ 1) →
      ∃ x, (Fin.cons x a,p.2) ∈ X ∧ (lift₁ (Fin.cons x a,p.2)).2 = (lift₁ p).2) :
    ∃ (Z : Fam 0 2) (g : Pt 1 C.target.tags → Pt 1 Z.tags)
      (idx : Fin (1 + ((1 + qArity) + 1)) ≃ Z.tags),
      Nonempty (ProperContractionHead C.target Z g) ∧
      numberedMap C.dst idx g = prescribedProperLift (fun _ t => c (initialTags (src := src) t)) d e := by
  let c' (_ : Fin 0 → K) (t : Fin qArity → RV0 O) := c (initialTags (src := src) t)
  have hgraph : HeadFocusGraph (S := S) c' := by
    let ren : (s : TCsort) → SumVariables (RVVariables A.graphFamily.tags) (MixedVariables 1 Empty) s →
        VRVars (Fin 0 ⊕ Unit) (Fin qArity) s
      | .vf => Sum.elim PEmpty.elim (fun _ => .inr ())
      | .rv => Sum.elim (initialTagIndex ∘ src.symm) Empty.elim
    exact (show MixedPred S (fun a t => c' (a ∘ Sum.inl) t = a (.inr ())) from hc.pullback_relabel ren).congr
      fun _ _ => eq_comm
  have hinv (t : Fin qArity → RV0 O) :
      IsInvariant O (fun _ : Fin 1 => O.valuation d) (vfFiber W t) := by
    refine (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hd0)).mpr ?_
    intro a ha b hab
    obtain ⟨p, hp, hp'⟩ := (Set.ext_iff.mp C.image_eq (a,t)).mp ha
    have ht : (lift₁ p).2 = t := congrArg Prod.snd hp'
    have ha' : p.1 ∘ Fin.succ = a := congrArg Prod.fst hp'
    have hy : (Fin.cons (p.1 0) b,p.2) ∈ X := by
      refine (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hd0)).mp (C.invariant p.2) p.1 hp ?_
      refine mem_openPolydisc.mpr fun i => Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero, sub_self, map_zero] using pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hd0)
      · have hj : p.1 j.succ = a j := congrFun ha' j
        rw [Fin.cons_succ, hj]
        exact mem_openPolydisc.mp hab j
    apply (C.numbered_target_fiber_eq_projection replaceTail ha b).mpr
    rw [← ht, initialTags_lift]
    exact input_tail_mem (H := H) (p := (Fin.cons (p.1 0) b,p.2)) hy
  have hb (p : Pt 1 (Fin qArity)) (hp : p ∈ W) :
      O.valuation d ≤ O.valuation (p.1 0) ∧
        O.valuation (p.1 0) * O.valuation e < O.valuation d := by
    rw [C.image_eq] at hp
    obtain ⟨q, hq, e⟩ := hp
    have htail : q.1 ∘ Fin.succ = p.1 := congrArg Prod.fst e
    exact congrFun htail 0 ▸ hbound q hq
  have pull (a : Fin 0 → K) :=
    headFiber_isCenterPullback_of_stable hd0 c' hinv (fun a t x y h => by
      by_cases hx : (Fin.cons x a,t) ∈ W
      · have hx' := C.numbered_target_fiber_eq_projection replaceTail hx (Fin.cons x a)
        have hy' := C.numbered_target_fiber_eq_projection replaceTail hx (Fin.cons y a)
        simpa only [Fin.cons_zero] using hx'.trans ((stable (initialTags (src := src) t) x y h).trans hy'.symm)
      · refine ⟨fun h' => (hx h').elim, fun hy => ?_⟩
        have hx' := C.numbered_target_fiber_eq_projection replaceTail hy (Fin.cons x a)
        have hy' := C.numbered_target_fiber_eq_projection replaceTail hy (Fin.cons y a)
        exact hx'.mpr ((stable (initialTags (src := src) t) x y h).mpr (hy'.mp hy))) a
  obtain ⟨Z, g, idx, J, hmap, _, _, _⟩ := exists_properContractionHead_prescribed_aperture
    Icov Pin pts C.target C.head.targetProper C.dst hd hd0 he he0 he1 hinv
    (fun p hp => (hb p hp).1) (fun p hp => (hb p hp).2) c' hgraph
    (fun _ => continuousOn_const) pull
  exact ⟨Z, g, idx, J, hmap⟩

private theorem input_head_mem {p : Pt 2 (Fin r)} (hp : p ∈ X) :
    (p.1 0, p.2 ∘ src.symm) ∈ A.graphFamily.factorProjection (σ 0) := by
  refine ⟨p.1 ∘ σ.symm, hp, ?_⟩
  change p.1 (σ.symm (σ 0)) = _
  rw [σ.symm_apply_apply]

include C in
/-- The first history is constant across the remaining projection at fixed tags:
on product tags the focus is constant, and on balanced tags the paradigm is
above the aperture. -/
theorem replace_tail_of_positioned
    (cell : IsTwoCellFamily S A.planeFamily) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (hd0 : d ≠ 0) (c : (A.graphFamily.tags → RV0 O) → K)
    (f : K → (A.graphFamily.tags → RV0 O) → K) (s : (A.graphFamily.tags → RV0 O) → RV0 O)
    (htest : test = A.firstPositionedLabel (σ 0) c s)
    (hf : H.focus = A.firstPositionedMap c f)
    (active : ∀ p ∈ X, p.2 ∘ src.symm ∉ A.graphFamily.productFibers →
      rv O (H.focus (p.1 ∘ Fin.succ) (p.2 ∘ src.symm)) = rv O (p.1 0))
    (p : Pt 2 (Fin r)) (hp : p ∈ X) (a : Fin 1 → K)
    (ha : (a 0,p.2 ∘ src.symm) ∈ A.graphFamily.factorProjection (σ 1)) :
    ∃ x, (Fin.cons x a,p.2) ∈ X ∧ (lift₁ (Fin.cons x a,p.2)).2 = (lift₁ p).2 := by
  classical
  let q := p.2 ∘ src.symm
  have hshape (x : K) (b : Fin 1 → K) :
      (Fin.cons x b,p.2) ∈ X ↔
        (b 0,q) ∈ A.graphFamily.factorProjection (σ 1) ∧ test q (rv O (x - H.focus b q)) :=
    H.shape x b q
  by_cases hq : q ∈ A.graphFamily.productFibers
  · have eq (b : Fin 1 → K) : H.focus b q = c q :=
      (congrFun (congrFun hf b) q).trans (ite_eq_left hq)
    have hp' := (H.shape _ _ _).mp (FirstPositionedFocus.numbered_vertical_mem src hp)
    have h : test q (rv O (p.1 0 - H.focus a q)) := by
      rw [eq a, ← eq (p.1 ∘ Fin.succ)]
      exact hp'.2
    refine ⟨p.1 0, (hshape _ _).mpr ⟨ha,h⟩,
      prescribedProperLift_tags_eq_of_focus_eq _ d e rfl rfl ?_⟩
    change H.focus (Fin.cons (p.1 0) a ∘ Fin.succ) q = H.focus (p.1 ∘ Fin.succ) q
    exact (eq _).trans (eq _).symm
  · have test_eq (t : RV0 O) : test q t ↔ t = s q := by
      rw [htest]
      exact Iff.of_eq (ite_eq_right hq)
    obtain ⟨z,hz⟩ := rv_surjective O (s q)
    let x := z + H.focus a q
    have hx : (Fin.cons x a,p.2) ∈ X := (hshape _ _).mpr ⟨ha,(test_eq _).mpr
      ((congrArg (rv O) (add_sub_cancel_right z (H.focus a q))).trans hz)⟩
    let tags (v : Pt 2 (Fin r)) :=
      Fin.append (fun _ : Fin 1 => s q) (Fin.snoc ((regularizeHead O v).2) (rv O 1))
    have eq (v : Pt 2 (Fin r)) (hv : v ∈ X) (hvq : v.2 = p.2) : (lift₁ v).2 = tags v := by
      have hq' : v.2 ∘ src.symm ∉ A.graphFamily.productFibers := hvq.symm ▸ hq
      have hshape' (y : K) :
          (Fin.cons y (v.1 ∘ Fin.succ),v.2) ∈ X ↔
            rv O (y - H.focus (v.1 ∘ Fin.succ) (v.2 ∘ src.symm)) = s q := by
        have hm := input_tail_mem (H := H) hv
        rw [hvq] at hm
        rw [hvq, hshape]
        exact (and_iff_right hm).trans (test_eq _)
      exact (prescribedProperLift_of_positioned hv hshape' (active v hv hq')
        hd0 (C.lower v hv) (C.invariant v.2) (C.aperture v hv) hε small).2
    let v : Pt 2 (Fin r) := (Fin.cons x a,p.2)
    have rv_eq : rv O (v.1 0) = rv O (p.1 0) :=
      A.projection_rv_eq cell (input_head_mem (src := src) (σ := σ) hx) (input_head_mem (src := src) (σ := σ) hp)
    refine ⟨x, hx, (eq v hx rfl).trans ((?_ : tags v = tags p).trans (eq p hp rfl).symm)⟩
    change Fin.append (fun _ : Fin 1 => s q)
        (Fin.snoc (Fin.append (fun _ : Fin 1 => rv O (v.1 0)) p.2) (rv O 1)) =
      Fin.append (fun _ : Fin 1 => s q) (Fin.snoc (Fin.append (fun _ : Fin 1 => rv O (p.1 0)) p.2) (rv O 1))
    rw [rv_eq]

/-- The coordinate left after the first head is bounded by the same chosen
parameters as the coordinate moved first in the other order. -/
theorem second_bounds_of_other_order
    {τ : Equiv.Perm (Fin 2)} {test' : (A.graphFamily.tags → RV0 O) → RV0 O → Prop}
    {J : A.FirstPositionedFocus τ test'} (D : A.PreparedFirstHead J src d e)
    (hστ : τ 0 = σ 1) (p : Pt 2 (Fin r)) (hp : p ∈ X) :
    O.valuation d ≤ O.valuation (p.1 1) ∧
      O.valuation (p.1 1) * O.valuation e < O.valuation d := by
  let a := p.1 ∘ σ.symm
  let q : Pt 2 (Fin r) := (a ∘ τ,p.2)
  have hq : q ∈ numberedFamily (A.graphFamily.permuteVF τ) src := by
    change ((a ∘ τ) ∘ τ.symm,p.2 ∘ src.symm) ∈ A.graphFamily.carrier
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    exact hp
  have h : q.1 0 = p.1 1 := by
    change p.1 (σ.symm (τ 0)) = p.1 1
    rw [hστ, σ.symm_apply_apply]
  exact h ▸ (show O.valuation d ≤ O.valuation (q.1 0) ∧
    O.valuation (q.1 0) * O.valuation e < O.valuation d from ⟨D.lower q hq, D.aperture q hq⟩)

end Second
end PreparedFirstHead

namespace PositionedFocusPair

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (H : A.PositionedFocusPair B)
  {r : ℕ} {src : Fin r ≃ A.graphFamily.tags} {d e : K}

/-- Prepare the remaining coordinate in order `12` about the second projection's focus. -/
theorem exists_second12 {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    (cell : IsTwoCellFamily S A.planeFamily)
    (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) (he : e ∈ S.carrier .vf) (he0 : e ≠ 0)
    (he1 : O.valuation e ≤ 1)
    (C : A.PreparedFirstHead H.first12 src d e) (D : A.PreparedFirstHead H.first21 src d e) :
    ∃ (Z : Fam 0 2) (g : Pt 1 C.target.tags → Pt 1 Z.tags)
      (idx : Fin (1 + ((1 + (1 + ((1 + r) + 1))) + 1)) ≃ Z.tags),
      Nonempty (ProperContractionHead C.target Z g) ∧
      numberedMap C.dst idx g =
        prescribedProperLift (fun _ t => H.centerE (PreparedFirstHead.initialTags (src := src) t)) d e := by
  obtain ⟨ε, hε, small⟩ := Icov.section2.nontrivial
  have hbound := PreparedFirstHead.second_bounds_of_other_order (σ := order12) D
    (show order21 0 = order12 1 from Equiv.swap_apply_left _ _)
  exact C.exists_prepared_second Icov Pin pts hd hd0 he he0 he1 hbound H.centerE H.centerEGraph H.centerEStable
    (C.replace_tail_of_positioned cell hε small hd0 H.centerD B.inverse B.opposite rfl H.first12_focus
      (fun p hp hq => H.first12_rv_eq cell hq (FirstPositionedFocus.numbered_vertical_mem src hp)))

/-- Prepare the remaining coordinate in order `21` about the first projection's focus. -/
theorem exists_second21 {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    (cell : IsTwoCellFamily S A.planeFamily)
    (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) (he : e ∈ S.carrier .vf) (he0 : e ≠ 0)
    (he1 : O.valuation e ≤ 1)
    (C : A.PreparedFirstHead H.first12 src d e) (D : A.PreparedFirstHead H.first21 src d e) :
    ∃ (Z : Fam 0 2) (g : Pt 1 D.target.tags → Pt 1 Z.tags)
      (idx : Fin (1 + ((1 + (1 + ((1 + r) + 1))) + 1)) ≃ Z.tags),
      Nonempty (ProperContractionHead D.target Z g) ∧
      numberedMap D.dst idx g =
        prescribedProperLift (fun _ t => H.centerD (PreparedFirstHead.initialTags (src := src) t)) d e := by
  obtain ⟨ε, hε, small⟩ := Icov.section2.nontrivial
  have hbound := PreparedFirstHead.second_bounds_of_other_order (σ := order21) C
    (show order12 0 = order21 1 from (Equiv.swap_apply_right _ _).symm)
  have hstable : ∀ q, CentersFiber O (A.graphFamily.factorProjection (order21 1)) q (H.centerD q) := by
    rw [show order21 1 = 0 from Equiv.swap_apply_right _ _]
    exact H.centerDStable
  exact D.exists_prepared_second Icov Pin pts hd hd0 he he0 he1 hbound H.centerD H.centerDGraph hstable
    (D.replace_tail_of_positioned cell hε small hd0 H.centerE G.position G.paradigm
      (congrArg (fun i => A.firstPositionedLabel i H.centerE G.paradigm)
        (show order21 0 = 1 from Equiv.swap_apply_left _ _)).symm H.first21_focus
      (fun p hp hq => H.first21_rv_eq cell hq (FirstPositionedFocus.numbered_vertical_mem src hp)))

end PositionedFocusPair
end ContractionPair
end

/-! ## Reading the numbered first-head history -/

section

variable {K : Type u} [Field K] {O : ValuationSubring K}

open Classical in
variable (O) in
/-- The prepared leading term of a proper move, including an inactive focus. -/
@[expose] def properApertureLead (c e x : K) : RV0 O :=
  if rv O c = rv O x then cappedDiscLead O c (c * e) x else rv O x

open Classical in
variable (O) in
/-- The marker records whether the point was in the cap of an active focus. -/
@[expose] def properApertureMarker (c e x : K) : RV0 O :=
  if rv O c = rv O x ∧ O.valuation (x - c) < O.valuation (c * e) then rv O 2 else rv O 1

variable (O) in
/-- A centered proper head retains its prepared leading term, original leading
term, input tags and cap marker, in that order. -/
@[expose] def properHeadHistory {r : ℕ} (lead original marker : RV0 O) (q : Fin r → RV0 O) :
    Fin (1 + ((1 + r) + 1)) → RV0 O :=
  Fin.append (fun _ : Fin 1 => lead) (Fin.snoc (Fin.append (fun _ : Fin 1 => original) q) marker)

@[simp] theorem properHeadHistory_lead {r : ℕ} (lead original marker : RV0 O) (q : Fin r → RV0 O) :
    properHeadHistory O lead original marker q (Fin.castAdd ((1 + r) + 1) (0 : Fin 1)) = lead := by
  simp only [properHeadHistory,Fin.append_left]

@[simp] theorem properHeadHistory_original {r : ℕ} (lead original marker : RV0 O) (q : Fin r → RV0 O) :
    properHeadHistory O lead original marker q (Fin.natAdd 1 (Fin.castAdd r (0 : Fin 1)).castSucc) = original := by
  simp only [properHeadHistory,Fin.append_right,Fin.snoc_castSucc,Fin.append_left]

@[simp] theorem properHeadHistory_old {r : ℕ} (lead original marker : RV0 O) (q : Fin r → RV0 O) (i : Fin r) :
    properHeadHistory O lead original marker q (Fin.natAdd 1 (Fin.natAdd 1 i).castSucc) = q i := by
  simp only [properHeadHistory,Fin.append_right,Fin.snoc_castSucc]

@[simp] theorem properHeadHistory_marker {r : ℕ} (lead original marker : RV0 O) (q : Fin r → RV0 O) :
    properHeadHistory O lead original marker q (Fin.natAdd 1 (Fin.last (1 + r))) = marker := by
  simp only [properHeadHistory,Fin.append_right,Fin.snoc_last]

theorem properHeadHistory_eq_iff {r : ℕ} {a a' b b' k k' : RV0 O} {q q' : Fin r → RV0 O} :
    properHeadHistory O a b k q = properHeadHistory O a' b' k' q' ↔
      a = a' ∧ b = b' ∧ k = k' ∧ q = q' := by
  refine ⟨fun h => ⟨?_,?_,?_,funext fun i => ?_⟩,?_⟩
  · simpa only [properHeadHistory_lead] using congrFun h (Fin.castAdd ((1 + r) + 1) (0 : Fin 1))
  · simpa only [properHeadHistory_original] using congrFun h (Fin.natAdd 1 (Fin.castAdd r (0 : Fin 1)).castSucc)
  · simpa only [properHeadHistory_marker] using congrFun h (Fin.natAdd 1 (Fin.last (1 + r)))
  · simpa only [properHeadHistory_old] using congrFun h (Fin.natAdd 1 (Fin.natAdd 1 i).castSucc)
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem prescribedProperLift_read [CharZero K] {n r : ℕ}
    {c : (Fin n → K) → (Fin r → RV0 O) → K} {d e : K}
    (p : PreparationPoint O (Fin (n + 1)) (Fin r))
    (hd₀ : d ≠ 0) (he₀ : e ≠ 0) (hd : O.valuation d ≤ O.valuation (p.1 0)) :
    let z := c (p.1 ∘ Fin.succ) p.2
    (prescribedProperLift c d e p).2 =
      properHeadHistory O (properApertureLead O z e (p.1 0)) (rv O (p.1 0))
        (properApertureMarker O z e (p.1 0)) p.2 := by
  let z := c (p.1 ∘ Fin.succ) p.2
  change _ = properHeadHistory O (properApertureLead O z e (p.1 0)) (rv O (p.1 0))
    (properApertureMarker O z e (p.1 0)) p.2
  by_cases hz : rv O z = rv O (p.1 0)
  · simpa only [properHeadHistory,properApertureLead,properApertureMarker,ite_eq_left hz,
      true_and,hz,ite_true,regularizeHead] using prescribedProperLift_active_tags p hz hd hd₀ he₀
  · simpa only [properHeadHistory,properApertureLead,properApertureMarker,ite_eq_right hz,
      false_and,hz,ite_false,regularizeHead] using
        (prescribedProperLift_of_inactive (c := c) (d := d) (e := e) p (Or.inr hz)).2

namespace ContractionPair.PreparedFirstHead

variable [LinearOrder K] [IsStrictOrderedRing K] [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m r : ℕ}
  {A : ContractionPair S 2 m 0} {src : Fin r ≃ A.graphFamily.tags}
  {σ : Equiv.Perm (Fin 2)} {d e : K}
  {test : (A.graphFamily.tags → RV0 O) → RV0 O → Prop} {H : A.FirstPositionedFocus σ test}
  (C : A.PreparedFirstHead H src d e)

local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

/-- A point of the original form graph gives a point in the numbered run order. -/
theorem source_mem (p : Pt 2 A.graphFamily.tags) (hp : p ∈ A.graphFamily.carrier) :
    (p.1 ∘ σ,p.2 ∘ src) ∈ numberedFamily (A.graphFamily.permuteVF σ) src := by
  change ((p.1 ∘ σ) ∘ σ.symm,(p.2 ∘ src) ∘ src.symm) ∈ A.graphFamily.carrier
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hp

open Classical in
/-- The first output on product tags uses the proper aperture at the fixed projection focus.
On balanced tags the first output is the paradigm and carries the non-cap marker. -/
theorem positioned_tags (hd₀ : d ≠ 0) (he₀ : e ≠ 0) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (c : (A.graphFamily.tags → RV0 O) → K) (f : K → (A.graphFamily.tags → RV0 O) → K)
    (s : (A.graphFamily.tags → RV0 O) → RV0 O)
    (htest : test = A.firstPositionedLabel (σ 0) c s) (hf : H.focus = A.firstPositionedMap c f)
    (active : ∀ x a q, q ∉ A.graphFamily.productFibers → (x,a,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier →
      rv O (H.focus a q) = rv O x)
    (p : Pt 2 A.graphFamily.tags) (hp : p ∈ A.graphFamily.carrier) :
    let q := p.2
    let x := p.1 (σ 0)
    let v := (p.1 ∘ σ,q ∘ src)
    (numberedMap src C.dst C.liftPoint v).2 =
      if q ∈ A.graphFamily.productFibers then
        properHeadHistory O (properApertureLead O (c q) e x) (rv O x)
          (properApertureMarker O (c q) e x) (q ∘ src)
      else properHeadHistory O (s q) (rv O x) (rv O 1) (q ∘ src) := by
  classical
  let q := p.2
  let x := p.1 (σ 0)
  let v : Pt 2 (Fin r) := (p.1 ∘ σ,q ∘ src)
  let c' (a : Fin 1 → K) (t : Fin r → RV0 O) := H.focus a (t ∘ src.symm)
  have hv : v ∈ numberedFamily (A.graphFamily.permuteVF σ) src := source_mem p hp
  have ht : v.2 ∘ src.symm = q := by simp only [v,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  have hmem := FirstPositionedFocus.numbered_vertical_mem src hv
  change (numberedMap src C.dst C.liftPoint v).2 = _
  rw [C.lift_eq]
  change (prescribedProperLift c' d e v).2 = _
  by_cases hq : q ∈ A.graphFamily.productFibers
  · rw [ite_eq_left hq]
    have he : c' (v.1 ∘ Fin.succ) v.2 = c q := by
      change H.focus (v.1 ∘ Fin.succ) (v.2 ∘ src.symm) = c q
      simp only [ht,hf,firstPositionedMap,ite_eq_left hq]
    have hr := prescribedProperLift_read (c := c') v hd₀ he₀ (C.lower v hv)
    rw [he] at hr
    exact hr
  · rw [ite_eq_right hq]
    have hshape (y : K) : (Fin.cons y (v.1 ∘ Fin.succ),v.2) ∈
        numberedFamily (A.graphFamily.permuteVF σ) src ↔
        rv O (y - c' (v.1 ∘ Fin.succ) v.2) = s q := by
      have htail := ((H.shape _ _ _).mp hmem).1
      change (y,v.1 ∘ Fin.succ,v.2 ∘ src.symm) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔ _
      refine (H.shape y (v.1 ∘ Fin.succ) (v.2 ∘ src.symm)).trans ((and_iff_right htail).trans ?_)
      let u := rv O (y - c' (v.1 ∘ Fin.succ) v.2)
      change test (v.2 ∘ src.symm) u ↔ u = s q
      rw [congrFun (congrFun htest (v.2 ∘ src.symm)) u, ht, firstPositionedLabel, ite_eq_right hq]
    have ha := active (v.1 0) (v.1 ∘ Fin.succ) (v.2 ∘ src.symm) (ht.symm ▸ hq) hmem
    exact (prescribedProperLift_of_positioned hv hshape ha hd₀ (C.lower v hv) (C.invariant v.2)
      (C.aperture v hv) hε small).2

end ContractionPair.PreparedFirstHead

namespace ContractionPair.PositionedFocusPair

variable [LinearOrder K] [IsStrictOrderedRing K] [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m r : ℕ}
  {A : ContractionPair S 2 m 0} {src : Fin r ≃ A.graphFamily.tags}
  {G : TwoCellFamily A.nonproductFamily} {B : TwoCellCenterData G} (H : A.PositionedFocusPair B)
  {d e : K}

open Classical in
theorem first12_tags (C : A.PreparedFirstHead H.first12 src d e)
    (cell : IsTwoCellFamily S A.planeFamily)
    (hd₀ : d ≠ 0) (he₀ : e ≠ 0) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (p : PreparationPoint O (Fin 2) A.graphFamily.tags) (hp : p ∈ A.graphFamily.carrier) :
    (numberedMap src C.dst C.liftPoint (p.1,p.2 ∘ src)).2 =
      if p.2 ∈ A.graphFamily.productFibers then
        properHeadHistory O (properApertureLead O (H.centerD p.2) e (p.1 0)) (rv O (p.1 0))
          (properApertureMarker O (H.centerD p.2) e (p.1 0)) (p.2 ∘ src)
      else properHeadHistory O (B.opposite p.2) (rv O (p.1 0)) (rv O 1) (p.2 ∘ src) :=
  C.positioned_tags hd₀ he₀ hε small H.centerD B.inverse B.opposite rfl H.first12_focus
    (fun _ _ _ hq hm => H.first12_rv_eq cell hq hm) p hp

open Classical in
theorem first21_tags (C : A.PreparedFirstHead H.first21 src d e)
    (cell : IsTwoCellFamily S A.planeFamily)
    (hd₀ : d ≠ 0) (he₀ : e ≠ 0) {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (p : PreparationPoint O (Fin 2) A.graphFamily.tags) (hp : p ∈ A.graphFamily.carrier) :
    (numberedMap src C.dst C.liftPoint (p.1 ∘ order21,p.2 ∘ src)).2 =
      if p.2 ∈ A.graphFamily.productFibers then
        properHeadHistory O (properApertureLead O (H.centerE p.2) e (p.1 1)) (rv O (p.1 1))
          (properApertureMarker O (H.centerE p.2) e (p.1 1)) (p.2 ∘ src)
      else properHeadHistory O (G.paradigm p.2) (rv O (p.1 1)) (rv O 1) (p.2 ∘ src) := by
  have hi : order21 0 = 1 := Equiv.swap_apply_left _ _
  simpa only [hi] using C.positioned_tags hd₀ he₀ hε small H.centerE G.position G.paradigm
    (congrArg (fun i => A.firstPositionedLabel i H.centerE G.paradigm) hi).symm H.first21_focus
    (fun _ _ _ hq hm => H.first21_rv_eq cell hq hm) p hp

end ContractionPair.PositionedFocusPair

end

/-! ## Centering on the active tags -/

section

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {F : OrderedFieldTerms L}

local notation "Pt" r => (Fin 1 → K) × (Fin r → RV0 O)
attribute [local instance] Preorder.topology

/-- A unary centripetal move may have a prescribed aperture on its active tags.
The invariance and aperture tests only concern those tags, so steps supported on
disjoint tag sets can use different apertures. -/
theorem exists_proper_unary_center_on_locus {r : ℕ}
    (I : CovarianceInputs (L := L) O P F) {A : Set (Pt r)} (lead : Fin r)
    (hA : MixedPred S (fun a t => (a,t) ∈ A)) (hAp : IsProperInvariant O A)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A)) (hreg : ∀ p ∈ A, p.2 lead = rv O (p.1 0))
    (c : (Fin r → RV0 O) → K)
    (hc : MixedPred S (I := Fin 1 ⊕ Unit) (R := Fin r) (fun v t => v (.inr ()) = c t))
    {d ρ e : K} (hd : d ∈ S.carrier .vf) (hρ : ρ ∈ S.carrier .vf) (hρ₀ : ρ ≠ 0)
    (he : e ∈ S.carrier .vf) (he₀ : e ≠ 0) (he₁ : O.valuation e ≤ 1)
    (hi : ∀ t, O.valuation d ≤ O.valuation (c t) →
      IsInvariant O (fun _ : Fin 1 => O.valuation ρ) (vfFiber A t))
    (hval : ∀ p ∈ A, O.valuation d ≤ O.valuation (c p.2) → O.valuation ρ ≤ O.valuation (p.1 0))
    (hap : ∀ p ∈ A, O.valuation d ≤ O.valuation (c p.2) →
      O.valuation (p.1 0) * O.valuation e ≤ O.valuation ρ) :
    ∃ T : Centripetal O 0 r, T.Valid .proper A ∧ CentripetalDefinable S T ∧
      T.focus = (fun p => c p.2) ∧ T.liftPoint = e ∧
      ∀ p ∈ A, T.InLocus p ↔ O.valuation d ≤ O.valuation (c p.2) ∧ rv O (c p.2) = rv O (p.1 0) := by
  let T := centerStep (0 : Fin 1) lead A (fun p => c p.2) d ρ ρ e
  have hρv := (map_ne_zero O.valuation).mpr hρ₀
  have hloc (p : Pt r) (hp : p ∈ A) :
      T.InLocus p ↔ O.valuation d ≤ O.valuation (c p.2) ∧ rv O (c p.2) = rv O (p.1 0) := by
    constructor
    · rintro ⟨q, hq, hq', hqc, hqrv⟩
      have ht : q.2 = p.2 := congrArg (fun v : (Fin 1 → RV0 O) × (Fin r → RV0 O) => v.2) hq'
      exact ⟨ht ▸ le_of_not_gt hqc, ht ▸ hqrv⟩
    · rintro ⟨hv, hr⟩
      exact ⟨p, hp, rfl, not_lt_of_ge hv, hr⟩
  have hvalid : T.Valid .proper A := by
    refine ⟨hreg, (fun _ ⟨p,hp,h,_,_⟩ => ⟨p,hp,h⟩), (fun _ _ => rfl),
      (fun p hp h => ((hloc p hp).mp h).2), ?_, ?_, he₁, ?_, unsignedValue_rv O e, rfl,
      ⟨(map_ne_zero O.valuation).mpr he₀, fun _ _ => ⟨hρv,hρv⟩, hAp, hdb⟩⟩
    · intro u hu
      obtain ⟨p, hp, hpu, hpc, _⟩ := hu
      have ht : p.2 = u.2 := congrArg (fun v : (Fin 1 → RV0 O) × (Fin r → RV0 O) => v.2) hpu
      have hc' : O.valuation d ≤ O.valuation (c u.2) := ht ▸ le_of_not_gt hpc
      have heq : (fun i => if i = T.coord then T.radiusFocus u else T.radiusOther u) =
          fun _ : Fin 1 => O.valuation ρ := by funext i; change (if i = 0 then _ else _) = _; split_ifs <;> rfl
      rw [heq]
      refine (isInvariant_const_iff hρv).mpr fun a ha b hab => ⟨?_, ?_⟩
      · exact (isInvariant_const_iff hρv).mp (hi u.2 hc') _ ha.1 hab
      · funext i
        have hv : O.valuation ρ ≤ O.valuation (a i) := Fin.eq_zero i ▸ hval (a,u.2) ha.1 hc'
        exact (rv_eq_of_valuation_sub_lt ((hab i).trans_le hv)).trans (congrFun ha.2 i)
    · intro u hu a ha b hb he i
      exact sameClass_refl _ _
    · intro u hu
      obtain ⟨p, hp, hpu, hc', _⟩ := hu
      have h₀ : rv O (p.1 0) = u.1 0 := congrFun (congrArg Prod.fst hpu) 0
      change unsignedValue O (u.1 0) * O.valuation e ≤ O.valuation ρ
      rw [← h₀, unsignedValue_rv]
      exact hap p hp (le_of_not_gt hc')
  have hm := mixedPred_centerStep_locus (ρ := ρ) (α := ρ) (e := e) (k := (0 : Fin 1))
    (c := fun p : Pt r => c p.2) (lead := lead) I.section2.terms hd hA hc
  have her : rv O e ∈ S.carrier .rv := by
    rw [← canonicalStructure_rvMap (L := L) O hO.out P]
    exact S.rvMap_mem he
  exact ⟨T,hvalid,⟨hm,hc,mixedPred_centerStep_radius hm hρ,mixedPred_centerStep_radius hm hρ,her,he⟩,
    rfl,rfl,hloc⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A tag disjoint from the locus keeps its exact field fiber and acquires only
the constant non-cap marker. This preserves its radius for a later step. -/
theorem vfFiber_lift_eq_of_off_locus {r : ℕ} (T : Centripetal O 0 r) {A : Set (Pt r)}
    {t : Fin r → RV0 O} (hoff : ∀ a, (a,t) ∈ A → ¬ T.InLocus (a,t)) :
    vfFiber (T.lift '' A) (Fin.snoc t (rv O 1)) = vfFiber A t := by
  have move (a : Fin 1 → K) (ha : (a,t) ∈ A) : T.lift (a,t) = (a,Fin.snoc t (rv O 1)) := by
    have hc : ¬ T.Collapsed (a,t) := fun h => hoff a ha h.1
    simp only [Centripetal.lift, ite_eq_right hc, ite_eq_right (hoff a ha), sub_zero,
      Function.update_eq_self]
  ext x
  constructor
  · rintro ⟨⟨a,s⟩,ha,h⟩
    have hs : s = t := by
      have hh := congrArg (fun q : Pt (r + 1) => Fin.init q.2) h
      simpa only [Centripetal.lift, Fin.init_snoc] using hh
    subst s
    rw [move a ha] at h
    have he : a = x := congrArg Prod.fst h
    change (x,t) ∈ A
    rw [← he]
    exact ha
  · intro hx
    exact ⟨(x,t),hx,move x hx⟩

end

end IntegrationTCVF.Section5
