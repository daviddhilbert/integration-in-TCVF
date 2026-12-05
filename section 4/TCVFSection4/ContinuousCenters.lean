module

public import TCVFSection4.ContinuousSpecial
public import TCVFSection4.LiftSurjective
public import TCVFSection2.FiberContinuity
public import Section5.VerticalCenters

/-!
# Continuous centres

The first paper's preparation of one field coordinate (`finite_vertical_centers`): membership of
a definable set `D` in the head coordinate `x` is decided by the leading terms `rv(x - c_j)` for
finitely many centres `c_j`, terms in the other field coordinates. When the fibers of `D` in
`(x, y)` are `δ`-invariant, the centres can be chosen continuous in `y`
(`exists_continuous_centers`): by induction on the number of coordinates of `y`, Lemma 2.38 makes
the centres continuous off finitely many values of the first coordinate `y₁`, and inside the open
disc of radius `δ` around such a value, `y₁` is replaced by the least of these values in that disc
(no point has to be chosen). The decision is unchanged by `δ`-invariance.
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

/-- Finite vertical preparation gives definable centres when there are no varying coordinates. -/
private theorem exists_continuous_centers_zero {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) {q : ℕ} {I : Type} [Finite I]
    (D : Set (K × (Fin q → K) × (Fin 0 → K) × (I → RV0 O)))
    (Y : Set ((Fin q → K) × (Fin 0 → K)))
    (hD : MixedPred (O := O) (J := L) (P := P) S (I := Unit ⊕ Fin q ⊕ Fin 0) (R := I)
      (fun v ξ =>
        (v (Sum.inl ()), v ∘ (Sum.inr ∘ Sum.inl), v ∘ (Sum.inr ∘ Sum.inr), ξ) ∈ D)) :
    ∃ (M : ℕ) (c : Fin M → (Fin q → K) → (Fin 0 → K) → K),
      (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := (Fin q ⊕ Fin 0) ⊕ Unit) (R := Empty)
        (fun v _ => v (Sum.inr ()) =
          c j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr))) ∧
      (∀ j z, ContinuousOn (c j z) {y | (z, y) ∈ Y}) ∧
      ∀ z y x x' ξ, (∀ j, rv O (x - c j z y) = rv O (x' - c j z y)) →
        ((x, z, y, ξ) ∈ D ↔ (x', z, y, ξ) ∈ D) := by
  classical
  let A : Set (K × (Fin q → K) × (I → RV0 O)) := {a | (a.1, a.2.1, Fin.elim0, a.2.2) ∈ D}
  let ρ : ∀ s, VRVars (Unit ⊕ Fin q ⊕ Fin 0) I s → VerticalVariables q I s
    | .vf => Sum.elim Sum.inl (Sum.elim Sum.inr Fin.elim0)
    | .rv => id
  have hA : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment (CanonicalSort O) (VerticalVariables q I) |
        (a .vf (.inl ()), a .vf ∘ Sum.inr, a .rv) ∈ A} := by
    convert SortedDefinableOver.pullback_relabel hD ρ using 1
    ext a
    have hempty : a .vf ∘ ρ .vf ∘ (Sum.inr ∘ Sum.inr) = (Fin.elim0 : Fin 0 → K) :=
      Subsingleton.elim _ _
    change (a .vf (.inl ()), a .vf ∘ Sum.inr, Fin.elim0, a .rv) ∈ D ↔
      (a .vf (.inl ()), a .vf ∘ Sum.inr, a .vf ∘ ρ .vf ∘ (Sum.inr ∘ Sum.inr), a .rv) ∈ D
    rw [hempty]
  obtain ⟨t, ht⟩ := Pin.minusOne
  obtain ⟨F, hF⟩ := Pin.fieldTerms
  obtain ⟨C, hC⟩ := finite_vertical_centers O hO.out P S t ht F hF
    (Pin.sat q I inferInstance) (Pin.immediate q) A hA
  let e := (Fintype.equivFin {t // t ∈ C}).symm
  refine ⟨_, fun j z _ => (e j).val.realize M₀ (centerAssignment O hO.out P S z),
    fun j => ?_, fun _ _ => continuous_const.continuousOn, ?_⟩
  · let σ : ∀ s, WithBase S.carrier (MixedVariables q Empty) s →
        WithBase S.carrier (VRVars ((Fin q ⊕ Fin 0) ⊕ Unit) Empty) s
      | .vf => Sum.map id (Sum.inl ∘ Sum.inl)
      | .rv => id
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars ((Fin q ⊕ Fin 0) ⊕ Unit) Empty) .vf (Sum.inr ())
      ((e j).val.relabel σ)
    unfold MixedPred
    convert h using 1
    ext a
    simp only [mem_ofPred_eq, SortedTerm.realize_relabel]
    have hσ : (fun s => Sum.elim Subtype.val (a s) ∘ σ s) =
        centerAssignment O hO.out P S (a .vf ∘ Sum.inl ∘ Sum.inl) := by
      funext s i
      cases s with
      | vf => cases i <;> rfl
      | rv => cases i with
        | inl => rfl
        | inr i => exact i.elim
    rw [hσ]
  · intro z y x x' ξ he
    rw [show y = Fin.elim0 from Subsingleton.elim _ _]
    refine hC z x x' ξ fun t ht => ?_
    simpa using he (e.symm ⟨t, ht⟩)

/-- Fixing field and RV parameters gives a fiber definable in the convex language. -/
theorem def_fixFiberParams {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    {Y : (X → K) → (R → RV0 O) → Set (Fin n → K)}
    (hY : MixedPred (J := L) S (I := X ⊕ Fin n) (R := R)
      (fun v t => v ∘ Sum.inr ∈ Y (v ∘ Sum.inl) t)) (z : X → K) (t : R → RV0 O) :
    letI := convexStructure O L
    Def (convexLanguage L) (Y z t) := by
  let := convexStructure O L
  let ρ : ∀ s, VRVars (X ⊕ Fin n) R s → (MixedVariables n Empty s ⊕ VRVars X R s)
    | .vf => Sum.elim Sum.inr Sum.inl
    | .rv => Sum.inr
  exact I.toConvex (Y z t) (((SortedDefinableOver.pullback_relabel (MixedPred.toTop hY)
    ρ).fix_right (vrPoint z t)).mono (fun _ => subset_univ _))

/-- Fixing field and RV parameters in a scalar graph yields a graph in the convex language. -/
theorem def_scalarFiberGraph {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    {Y : (X → K) → (R → RV0 O) → Set (Fin n → K)}
    {f : (X → K) → (R → RV0 O) → (Fin n → K) → K}
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := (X ⊕ Fin n) ⊕ Unit) (R := R)
      (fun v t => v ∘ Sum.inl ∘ Sum.inr ∈ Y (v ∘ Sum.inl ∘ Sum.inl) t ∧
        v (Sum.inr ()) = f (v ∘ Sum.inl ∘ Sum.inl) t (v ∘ Sum.inl ∘ Sum.inr)))
    (z : X → K) (t : R → RV0 O) :
    letI := convexStructure O L
    Def (convexLanguage L)
      {w : Option (Fin n) → K | w ∘ some ∈ Y z t ∧ f z t (w ∘ some) = w none} := by
  let := convexStructure O L
  have hd := IntegrationTCVF.Section4.def_fixFiberParams I
    (Y := fun z t => {v : Fin (n + 1) → K |
      v ∘ Fin.castSucc ∈ Y z t ∧ v (Fin.last n) = f z t (v ∘ Fin.castSucc)})
    (hg.comap (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Fin.castSucc))
      (fun _ => Sum.inr (Fin.last n))) id) z t
  simpa [Function.comp_def, eq_comm] using Def.preimage hd (Fin.lastCases none some)

/-- Fixing the parameters of a field-valued graph gives a graph definable in the convex language. -/
private theorem def_centerFiberGraph {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {q n : ℕ} {Y : Set ((Fin q → K) × (Fin n → K))}
    {f : (Fin q → K) → (Fin n → K) → K}
    (hY : MixedPred (J := L) S (R := Empty)
      (fun v _ => (v ∘ (Sum.inl : Fin q → Fin q ⊕ Fin n), v ∘ Sum.inr) ∈ Y))
    (hf : MixedPred (J := L) S (I := (Fin q ⊕ Fin n) ⊕ Unit) (R := Empty)
      (fun v _ => v (Sum.inr ()) = f (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)))
    (z : Fin q → K) :
    letI := convexStructure O L
    Def (convexLanguage L) {w : Option (Fin n) → K |
      (z, w ∘ some) ∈ Y ∧ f z (w ∘ some) = w none} :=
  IntegrationTCVF.Section4.def_scalarFiberGraph Icov
    (Y := fun z _ => {y | (z, y) ∈ Y}) (f := fun z _ => f z)
    ((hY.comap Sum.inl id).and hf) z Empty.elim

/-- The first coordinates of the points where a centre is discontinuous in its fiber over `z`. -/
private def continuousCenterBad {p q M : ℕ} (Y : Set ((Fin q → K) × (Fin (p + 1) → K)))
    (f : Fin M → (Fin q → K) → (Fin (p + 1) → K) → K) (z : Fin q → K) : Set K :=
  {a | ∃ y, (z, y) ∈ Y ∧ y 0 = a ∧ ∃ j, ¬ ContinuousWithinAt (f j z) {y | (z, y) ∈ Y} y}

/-- Only finitely many first coordinates can carry discontinuities of the centres. -/
private theorem continuousCenterBad_finite {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {p q M : ℕ}
    {Y : Set ((Fin q → K) × (Fin (p + 1) → K))}
    {f : Fin M → (Fin q → K) → (Fin (p + 1) → K) → K}
    (hY : MixedPred (J := L) S (I := Fin q ⊕ Fin (p + 1)) (R := Empty)
      (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y))
    (hf : ∀ j, MixedPred (J := L) S (I := (Fin q ⊕ Fin (p + 1)) ⊕ Unit) (R := Empty)
      (fun v _ => v (Sum.inr ()) = f j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)))
    (hcont : ∀ j z a, ContinuousOn (fun y => f j z (Fin.cons a y))
      {y | (z, Fin.cons a y) ∈ Y}) (z : Fin q → K) :
    (continuousCenterBad Y f z).Finite := by
  classical
  have : OrderTopology K := ⟨rfl⟩
  choose B hB _ hBc using fun j => lemma_2_38 Icov.section2
    (A := {y | (z, y) ∈ Y}) (f := f j z) (def_centerFiberGraph Icov hY (hf j) z) (hcont j z)
  refine (Set.finite_iUnion hB).subset ?_
  rintro a ⟨y, hy, rfl, j, hnot⟩
  by_contra ha
  have havoid : y 0 ∉ B j := fun hm => ha (mem_iUnion.mpr ⟨j, hm⟩)
  apply hnot
  refine (hBc j y ⟨hy, havoid⟩).mono_of_mem_nhdsWithin ?_
  have hopen : IsOpen {w : Fin (p + 1) → K | w 0 ∉ B j} :=
    (hB j).isClosed.isOpen_compl.preimage
      (continuous_apply 0 : Continuous (fun w : Fin (p + 1) → K => w 0))
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds havoid))

/-- On the graph domain, continuity within a definable subset of each fiber is definable. -/
theorem mixedPred_scalarContinuousWithinAt {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    {X R : Type} {n : ℕ}
    {D Y : (X → K) → (R → RV0 O) → Set (Fin n → K)}
    {f : (X → K) → (R → RV0 O) → (Fin n → K) → K}
    (hsub : ∀ z t, Y z t ⊆ D z t)
    (hD : MixedPred (J := L) S (I := X ⊕ Fin n) (R := R)
      (fun v t => v ∘ Sum.inr ∈ D (v ∘ Sum.inl) t))
    (hY : MixedPred (O := O) (J := L) (P := P) S (I := X ⊕ Fin n) (R := R)
      (fun v t => v ∘ Sum.inr ∈ Y (v ∘ Sum.inl) t))
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := (X ⊕ Fin n) ⊕ Unit) (R := R)
      (fun v t => v ∘ Sum.inl ∘ Sum.inr ∈ D (v ∘ Sum.inl ∘ Sum.inl) t ∧
        v (Sum.inr ()) = f (v ∘ Sum.inl ∘ Sum.inl) t (v ∘ Sum.inl ∘ Sum.inr))) :
    MixedPred (O := O) (J := L) (P := P) S (I := X ⊕ Fin n) (R := R)
      (fun v t => v ∘ Sum.inr ∈ D (v ∘ Sum.inl) t ∧
        ContinuousWithinAt (f (v ∘ Sum.inl) t) (Y (v ∘ Sum.inl) t) (v ∘ Sum.inr)) := by
  have : OrderTopology K := ⟨rfl⟩
  let A := X ⊕ Fin n
  let B := A ⊕ Unit
  let C := B ⊕ Unit
  let Bpt := C ⊕ Fin n
  let J := Bpt ⊕ (Unit ⊕ Unit)
  let ix : A → J := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let iy : Fin n → J := Sum.inl ∘ Sum.inr
  let ie : J := .inl (.inl (.inl (.inr ())))
  let idel : J := .inl (.inl (.inr ()))
  let ifx : Unit → J := Sum.inr ∘ Sum.inl
  let ify : Unit → J := Sum.inr ∘ Sum.inr
  have hbox (i j l : J) :
      MixedPred (O := O) (J := L) (P := P) S (I := J) (R := R)
        (fun v _ => |v i - v j| < v l) :=
    (MixedPred.abs_sub_lt hF i j l).congr fun _ _ => by rw [abs_sub_lt_iff]
  have hstep := (((hY.comap (Sum.elim (ix ∘ Sum.inl) iy) id).and
    (hg.comap (Sum.elim ix ifx) id)).and
    (hg.comap (Sum.elim (Sum.elim (ix ∘ Sum.inl) iy) ify) id)).and
      (MixedPred.iInter fun i => hbox (iy i) (ix (Sum.inr i)) idel)
  have hn := ((hstep.imp (hbox (ify ()) (ifx ()) ie)).forall_vf (I := Bpt) (Y := Unit ⊕ Unit))
    |>.forall_vf (I := C) (Y := Fin n)
  have hδ := ((MixedPred.pos hF (S := S) (I := C) (R := R) (Sum.inr ())).and hn).exists_vf
    (I := B) (Y := Unit)
  have hε := ((MixedPred.pos hF (S := S) (I := B) (R := R) (Sum.inr ())).imp hδ).forall_vf
    (I := A) (Y := Unit)
  refine (hD.and hε).congr fun v t => and_congr_right fun hmem => ?_
  rw [continuousWithinAt_iff_box]
  constructor
  · intro h ε hε
    obtain ⟨δ, hp, hδ⟩ := h (fun _ => ε) hε
    refine ⟨δ (), hp, fun y hy hxy => ?_⟩
    exact hδ y (Sum.elim (fun _ => f (v ∘ Sum.inl) t (v ∘ Sum.inr))
      (fun _ => f (v ∘ Sum.inl) t y)) ⟨⟨⟨hy, ⟨hmem, rfl⟩⟩, ⟨hsub _ _ hy, rfl⟩⟩, hxy⟩
  · intro h ε hε
    obtain ⟨δ, hp, hδ⟩ := h (ε ()) hε
    refine ⟨fun _ => δ, hp, fun y a ha => ?_⟩
    have hx : a (Sum.inl ()) = f (v ∘ Sum.inl) t (v ∘ Sum.inr) := ha.1.1.2.2
    have hy : a (Sum.inr ()) = f (v ∘ Sum.inl) t y := ha.1.2.2
    change |a (Sum.inr ()) - a (Sum.inl ())| < ε ()
    rw [hx, hy]
    exact hδ y ha.1.1.1 ha.2

/-- Continuity within a definable fiber is expressed by the open-box condition on the graph. -/
private theorem mixedPred_centerContinuousWithinAt {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {q n : ℕ} {Y : Set ((Fin q → K) × (Fin n → K))}
    {f : (Fin q → K) → (Fin n → K) → K}
    (hY : MixedPred (J := L) S (I := Fin q ⊕ Fin n) (R := Empty)
      (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y))
    (hf : MixedPred (J := L) S (I := (Fin q ⊕ Fin n) ⊕ Unit) (R := Empty)
      (fun v _ => v (Sum.inr ()) = f (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr))) :
    MixedPred (J := L) S (I := Fin q ⊕ Fin n) (R := Empty) (fun v _ =>
      ContinuousWithinAt (f (v ∘ Sum.inl)) {y | (v ∘ Sum.inl, y) ∈ Y} (v ∘ Sum.inr)) := by
  have hD : MixedPred (J := L) S (I := Fin q ⊕ Fin n) (R := Empty)
      (fun v _ => v ∘ Sum.inr ∈ (univ : Set (Fin n → K))) :=
    IntegrationTCVF.Section4.mixedPred_true
  refine (IntegrationTCVF.Section4.mixedPred_scalarContinuousWithinAt hF
    (Y := fun z _ => {y | (z, y) ∈ Y}) (f := fun z _ => f z)
    (fun _ _ => subset_univ _) hD hY ((hD.comap Sum.inl id).and hf)).congr fun _ _ => ?_
  exact ⟨And.right, fun h => ⟨mem_univ _, h⟩⟩

/-- The first-coordinate bad set of the centres is definable over their base. -/
private theorem mixedPred_continuousCenterBad {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} {p q M : ℕ}
    {Y : Set ((Fin q → K) × (Fin (p + 1) → K))}
    {f : Fin M → (Fin q → K) → (Fin (p + 1) → K) → K}
    (hY : MixedPred (J := L) S (I := Fin q ⊕ Fin (p + 1)) (R := Empty)
      (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y))
    (hf : ∀ j, MixedPred (J := L) S (I := (Fin q ⊕ Fin (p + 1)) ⊕ Unit) (R := Empty)
      (fun v _ => v (Sum.inr ()) = f j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr))) :
    MixedPred (J := L) S (I := Fin q ⊕ Unit) (R := Empty) (fun v _ =>
      v (Sum.inr ()) ∈ continuousCenterBad Y f (v ∘ Sum.inl)) := by
  classical
  let ρ : Fin q ⊕ Fin (p + 1) → (Fin q ⊕ Unit) ⊕ Fin (p + 1) :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hcont := MixedPred.iInter fun j => mixedPred_centerContinuousWithinAt hF hY (hf j)
  have heq := MixedPred.eq_vf (S := S) (I := (Fin q ⊕ Unit) ⊕ Fin (p + 1))
    (R := Empty) (Sum.inr 0) (Sum.inl (Sum.inr ()))
  refine ((hY.comap ρ id).and (heq.and (hcont.comap ρ id).not)).exists_vf.congr fun _ _ => ?_
  simp only [continuousCenterBad, mem_ofPred_eq, not_forall]
  rfl

/-- Membership in an open disc is definable when its radius is the value of a base element. -/
theorem mixedPred_mem_openDisc_param {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    {X R : Type} {d : K} (hd : d ∈ S.carrier .vf) (x y : X) :
    MixedPred (J := L) S (I := X) (R := R)
      (fun v _ => v y ∈ openDisc O (v x) (O.valuation d)) := by
  have he : MixedPred (J := L) S (I := X ⊕ Unit) (R := R) (fun v _ => v (.inr ()) = d) :=
    SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
      (Var := VRVars (X ⊕ Unit) R) .vf (.inr ()) ⟨d, hd⟩
  have hlt := IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (S := S) (R := R)
    (Sum.inl y) (Sum.inl x) (Sum.inr ())
  exact (he.and hlt).exists_vf.congr fun _ _ =>
    ⟨fun ⟨_, hw, hv⟩ => hw ▸ hv, fun h => ⟨fun _ => d, rfl, h⟩⟩

/-- Being the least point of a definable family of field sets is definable in the parameters. -/
theorem mixedPred_isLeast {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀} {X R : Type}
    {B : (X → K) → (R → RV0 O) → Set K}
    (hB : MixedPred (J := L) S (I := X ⊕ Unit) (R := R)
      (fun v t => v (.inr ()) ∈ B (v ∘ Sum.inl) t)) (b : X) :
    MixedPred (J := L) S (fun v t => IsLeast (B v t) (v b)) :=
  ((hB.comap (Sum.elim id fun _ => b) id).and
    ((hB.imp (MixedPred.lt_vf hF (I := X ⊕ Unit) (Sum.inr ()) (Sum.inl b)).not).forall_vf)).congr
    fun _ _ => and_congr_right fun _ =>
      ⟨fun h x hx => le_of_not_gt (h (fun _ => x) hx),
        fun h _ hw => not_lt_of_ge (h hw)⟩

/-- The replacement of a point is the least point of `B` in its disc, or the point itself
if its disc misses `B`. -/
private def CenterReplacement (O : ValuationSubring K) (δ : O.ValueGroup) (B : Set K)
    (a b : K) : Prop :=
  (b = a ∧ ¬ (B ∩ openDisc O a δ).Nonempty) ∨ IsLeast (B ∩ openDisc O a δ) b

omit [IsStrictOrderedRing K] hO in
/-- Replacing the first coordinate by a point of its disc preserves its valuative class. -/
private theorem centerReplacement_sameClass {δ : O.ValueGroup} {B : Set K} {a b : K}
    (h : CenterReplacement O δ B a b) : SameClass O δ a b := by
  rcases h with ⟨rfl, _⟩ | h
  · exact sameClass_refl _ _
  · exact (show SameClass O δ b a from Or.inl h.1.2).symm

/-- The least-point replacement for a definable family of finite sets has a definable graph. -/
private theorem exists_center_replacement {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    {d : K} (hd : d ∈ S.carrier .vf) {q : ℕ} {B : (Fin q → K) → Set K}
    (hB : MixedPred (O := O) (J := L) (P := P) S (I := Fin q ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) ∈ B (v ∘ Sum.inl))) (hfinite : ∀ z, (B z).Finite) :
    ∃ ρ : (Fin q → K) → K → K,
      MixedPred (O := O) (J := L) (P := P) S (I := (Fin q ⊕ Unit) ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = ρ (v ∘ Sum.inl ∘ Sum.inl) (v (.inl (.inr ())))) ∧
      ∀ z a, CenterReplacement O (O.valuation d) (B z) a (ρ z a) := by
  classical
  have hspec (z : Fin q → K) (a : K) : ∃ b, CenterReplacement O (O.valuation d) (B z) a b := by
    by_cases hn : (B z ∩ openDisc O a (O.valuation d)).Nonempty
    · obtain ⟨b, hb, hmin⟩ := exists_min_image _ id
        ((hfinite z).subset inter_subset_left) hn
      exact ⟨b, Or.inr ⟨hb, hmin⟩⟩
    · exact ⟨a, Or.inl ⟨rfl, hn⟩⟩
  choose ρ hρ using hspec
  refine ⟨ρ, ?_, hρ⟩
  have hnear {X : Type} (z : Fin q → X) (a b : X) :
      MixedPred (O := O) (J := L) (P := P) S (I := X) (R := Empty)
        (fun v _ => v b ∈ B (v ∘ z) ∩ openDisc O (v a) (O.valuation d)) :=
    (hB.comap (Sum.elim z fun _ => b) id).and
      (IntegrationTCVF.Section4.mixedPred_mem_openDisc_param hF hd a b)
  let X := (Fin q ⊕ Unit) ⊕ Unit
  let z : Fin q → X := Sum.inl ∘ Sum.inl
  let a : X := .inl (.inr ())
  let b : X := .inr ()
  have hnear' := hnear (Sum.inl ∘ z) (Sum.inl a) (Sum.inr ())
  have hnone : MixedPred (O := O) (J := L) (P := P) S (I := X) (R := Empty)
      (fun v _ => ¬ (B (v ∘ z) ∩ openDisc O (v a) (O.valuation d)).Nonempty) :=
    hnear'.exists_vf.not.congr fun v _ => not_congr
      ⟨fun ⟨w, hw⟩ => ⟨w (), hw⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩
  have hleast := IntegrationTCVF.Section4.mixedPred_isLeast hF
    (B := fun v _ => B (v ∘ z) ∩ openDisc O (v a) (O.valuation d)) hnear' b
  refine (((MixedPred.eq_vf b a).and hnone).or hleast).congr
    fun v _ => ?_
  change CenterReplacement O (O.valuation d) (B (v ∘ z)) (v a) (v b) ↔
    v b = ρ (v ∘ z) (v a)
  refine ⟨fun h => ?_, fun h => h.symm ▸ hρ _ _⟩
  rcases h with ⟨hb, hn⟩ | hb <;> rcases hρ (v ∘ z) (v a) with ⟨hr, hrn⟩ | hr
  · exact hb.trans hr.symm
  · exact (hn ⟨_, hr.1⟩).elim
  · exact (hrn ⟨_, hb.1⟩).elim
  · exact hb.unique hr

/-- Substituting a definable replacement into the first coordinate preserves definability of
the center graph. -/
private theorem mixedPred_replaced_center {S : SortedSubstructure M₀} {q p : ℕ}
    {ρ : (Fin q → K) → K → K} {f : (Fin q → K) → (Fin (p + 1) → K) → K}
    (hρ : MixedPred (O := O) (J := L) (P := P) S (I := (Fin q ⊕ Unit) ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = ρ (v ∘ Sum.inl ∘ Sum.inl) (v (.inl (.inr ())))))
    (hf : MixedPred (O := O) (J := L) (P := P) S
      (I := (Fin q ⊕ Fin (p + 1)) ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr))) :
    MixedPred (O := O) (J := L) (P := P) S (I := (Fin q ⊕ Fin (p + 1)) ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f (v ∘ Sum.inl ∘ Sum.inl)
        (Fin.cons (ρ (v ∘ Sum.inl ∘ Sum.inl) (v (.inl (.inr 0))))
          (Fin.tail (v ∘ Sum.inl ∘ Sum.inr)))) := by
  let X := (Fin q ⊕ Fin (p + 1)) ⊕ Unit
  let e : ((Fin q ⊕ Unit) ⊕ Unit) → X ⊕ Unit :=
    Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) (fun _ => .inl (.inl (.inr 0)))) Sum.inr
  let g : X → X ⊕ Unit := Sum.elim
    (Sum.elim (fun i => .inl (.inl (.inl i)))
      (Fin.cases (.inr ()) fun i => .inl (.inl (.inr i.succ))))
    (fun _ => .inl (.inr ()))
  refine ((hρ.comap e id).and (hf.comap g id)).exists_vf.congr fun v _ => ?_
  have hg (w : Unit → K) :
      (Sum.elim v w ∘ g) ∘ Sum.inl ∘ Sum.inr =
        Fin.cons (w ()) (Fin.tail (v ∘ Sum.inl ∘ Sum.inr)) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [g]
    · simp [g, Fin.tail]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [hg] at h
    change w () = ρ (v ∘ Sum.inl ∘ Sum.inl) (v (.inl (.inr 0))) at hw
    exact hw ▸ h
  · intro h
    refine ⟨fun _ => ρ (v ∘ Sum.inl ∘ Sum.inl) (v (.inl (.inr 0))), rfl, ?_⟩
    rwa [hg]

/-- Replacing the head on discs that meet the bad set gives continuity on the invariant domain
from continuity along the tail fibers and continuity away from the bad set. -/
private theorem continuousOn_replaced_center {q p : ℕ} {c d : K}
    (hc0 : c ≠ 0) (hc : O.valuation c < 1) (hd0 : d ≠ 0)
    {Y : Set ((Fin q → K) × (Fin (p + 1) → K))}
    {B : (Fin q → K) → Set K} {ρ : (Fin q → K) → K → K}
    {f : (Fin q → K) → (Fin (p + 1) → K) → K}
    (hρ : ∀ z a, CenterReplacement O (O.valuation d) (B z) a (ρ z a))
    (hinv : ∀ z, IsInvariant O (fun _ : Fin (p + 1) => O.valuation d) {y | (z, y) ∈ Y})
    (htail : ∀ z a, ContinuousOn (fun t => f z (Fin.cons a t)) {t | (z, Fin.cons a t) ∈ Y})
    (hoff : ∀ z y, (z, y) ∈ Y → y 0 ∉ B z → ContinuousWithinAt (f z) {w | (z, w) ∈ Y} y)
    (z : Fin q → K) :
    ContinuousOn (fun y => f z (Fin.cons (ρ z (y 0)) (Fin.tail y))) {y | (z, y) ∈ Y} := by
  have : OrderTopology K := ⟨rfl⟩
  intro y hy
  let A := {w : Fin (p + 1) → K | (z, w) ∈ Y}
  let G := {w : Fin (p + 1) → K | w 0 ∈ openDisc O (y 0) (O.valuation d)}
  have hδ : O.valuation d ≠ 0 := (map_ne_zero O.valuation).mpr hd0
  have hyG : y ∈ G := mem_openDisc_center O hδ _
  have hG : G ∈ 𝓝 y := ((isOpen_openDisc hO.out hc0 hc _ hδ).preimage
    (continuous_apply 0)).mem_nhds hyG
  have hdisc {w : Fin (p + 1) → K} (hw : w ∈ G) :
      openDisc O (w 0) (O.valuation d) = openDisc O (y 0) (O.valuation d) :=
    openDisc_change_center O hw
  have hfiber : ∀ w ∈ A ∩ G, (z, Fin.cons (ρ z (y 0)) (Fin.tail w)) ∈ Y := by
    rintro w ⟨hwA, hwG⟩
    refine (isInvariant_iff.mp (hinv z) w _ fun i => Fin.cases ?_ (fun k => ?_) i).mp hwA
    · exact SameClass.trans (Or.inl hwG)
        (centerReplacement_sameClass (hρ z (y 0)))
    · exact Or.inr rfl
  rcases hρ z (y 0) with ⟨_, hn⟩ | hb
  · have hyB : y 0 ∉ B z := fun hyB => hn ⟨_, hyB, hyG⟩
    refine (hoff z y hy hyB).congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds hG (t := A)] with w hw
    have h := hρ z (w 0)
    unfold CenterReplacement at h
    rw [hdisc hw] at h
    rcases h with ⟨hw, _⟩ | h
    · change f z (Fin.cons (ρ z (w 0)) (Fin.tail w)) = f z w
      rw [hw, Fin.cons_self_tail]
    · exact (hn ⟨_, h.1⟩).elim
  · have htail' : Continuous (Fin.tail : (Fin (p + 1) → K) → Fin p → K) :=
      continuous_pi fun i => continuous_apply i.succ
    have hcomp : ContinuousOn (fun w => f z (Fin.cons (ρ z (y 0)) (Fin.tail w))) (A ∩ G) :=
      (htail z (ρ z (y 0))).comp htail'.continuousOn hfiber
    have hcont := (continuousWithinAt_inter hG).mp (hcomp y ⟨hy, hyG⟩)
    refine hcont.congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds hG (t := A)] with w hw
    have h := hρ z (w 0)
    unfold CenterReplacement at h
    rw [hdisc hw] at h
    rcases h with ⟨_, hn⟩ | h
    · exact (hn ⟨_, hb.1⟩).elim
    · change f z (Fin.cons (ρ z (w 0)) (Fin.tail w)) =
        f z (Fin.cons (ρ z (y 0)) (Fin.tail w))
      rw [h.unique hb]

/-- **Continuous centres.** Let `D ⊆ VF × VF^q × VF^p × RV^I` be definable over the base, with
`δ`-invariant fibers in `(x, y)` (`δ = v(d)`, `d ≠ 0` in the base), and `Y ⊆ VF^q × VF^p`
definable with `δ`-invariant fibers `Y_z`. Then finitely many centres `c_j(z, y)`, definable over
the base and continuous in `y` on `Y_z`, decide membership in `D` through the leading terms
`rv(x - c_j(z, y))`. -/
theorem exists_continuous_centers {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S) {d : K}
    (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) :
    ∀ (p q : ℕ) {I : Type} [Finite I] (D : Set (K × (Fin q → K) × (Fin p → K) × (I → RV0 O)))
      (Y : Set ((Fin q → K) × (Fin p → K))),
      MixedPred (O := O) (J := L) (P := P) S (I := Unit ⊕ Fin q ⊕ Fin p) (R := I)
        (fun v ξ => (v (Sum.inl ()), v ∘ (Sum.inr ∘ Sum.inl), v ∘ (Sum.inr ∘ Sum.inr), ξ) ∈ D) →
      MixedPred (O := O) (J := L) (P := P) S (I := Fin q ⊕ Fin p) (R := Empty)
        (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y) →
      (∀ z ξ, IsInvariant O (fun _ : Unit ⊕ Fin p => O.valuation d)
        {w | (w (Sum.inl ()), z, w ∘ Sum.inr, ξ) ∈ D}) →
      (∀ z, IsInvariant O (fun _ : Fin p => O.valuation d) {y | (z, y) ∈ Y}) →
      ∃ (M : ℕ) (c : Fin M → (Fin q → K) → (Fin p → K) → K),
        (∀ j, MixedPred (O := O) (J := L) (P := P) S (I := (Fin q ⊕ Fin p) ⊕ Unit) (R := Empty)
          (fun v _ => v (Sum.inr ()) = c j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr))) ∧
        (∀ j z, ContinuousOn (c j z) {y | (z, y) ∈ Y}) ∧
        ∀ z y x x' ξ, (∀ j, rv O (x - c j z y) = rv O (x' - c j z y)) →
          ((x, z, y, ξ) ∈ D ↔ (x', z, y, ξ) ∈ D) := by
  have hF := Icov.section2.terms
  intro p
  induction p with
  | zero =>
    intro q I _ D Y hD _ _ _
    exact exists_continuous_centers_zero Pin D Y hD
  | succ p ih =>
    intro q I _ D Y hD hY hDinv hYinv
    classical
    -- Treat the first varying coordinate as one more parameter.
    let relabel : Fin q ⊕ Fin (p + 1) → Fin (q + 1) ⊕ Fin p :=
      Sum.elim (Sum.inl ∘ Fin.succ) (Fin.cons (.inl 0) Sum.inr)
    let D' : Set (K × (Fin (q + 1) → K) × (Fin p → K) × (I → RV0 O)) :=
      {w | (w.1, Fin.tail w.2.1, Fin.cons (w.2.1 0) w.2.2.1, w.2.2.2) ∈ D}
    let Y' : Set ((Fin (q + 1) → K) × (Fin p → K)) :=
      {w | (Fin.tail w.1, Fin.cons (w.1 0) w.2) ∈ Y}
    have split (v : Fin (q + 1) ⊕ Fin p → K) :
        v ∘ relabel ∘ Sum.inr = Fin.cons (v (.inl 0)) (v ∘ Sum.inr) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [relabel]
    have hD' : MixedPred (O := O) (J := L) (P := P) S (I := Unit ⊕ Fin (q + 1) ⊕ Fin p) (R := I)
        (fun v ξ =>
          (v (Sum.inl ()), v ∘ (Sum.inr ∘ Sum.inl), v ∘ (Sum.inr ∘ Sum.inr), ξ) ∈ D') := by
      refine (hD.comap (Sum.map id relabel) id).congr fun v ξ => ?_
      have e := split (v ∘ Sum.inr)
      change (v (.inl ()), Fin.tail (v ∘ Sum.inr ∘ Sum.inl),
        (v ∘ Sum.inr) ∘ relabel ∘ Sum.inr, ξ) ∈ D ↔ _
      rw [e]
      rfl
    have hY' : MixedPred (O := O) (J := L) (P := P) S (I := Fin (q + 1) ⊕ Fin p) (R := Empty)
        (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y') := by
      refine (hY.comap relabel id).congr fun v _ => ?_
      change (Fin.tail (v ∘ Sum.inl), v ∘ relabel ∘ Sum.inr) ∈ Y ↔ _
      rw [split]
      rfl
    have cons_sameClass {a b : K} {s t : Fin p → K}
        (h₀ : SameClass O (O.valuation d) a b)
        (h : ∀ i, SameClass O (O.valuation d) (s i) (t i)) (i : Fin (p + 1)) :
        SameClass O (O.valuation d) ((Fin.cons a s : Fin (p + 1) → K) i)
          ((Fin.cons b t : Fin (p + 1) → K) i) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using h₀
      · simpa only [Fin.cons_succ] using h j
    have hDinv' (z : Fin (q + 1) → K) (ξ : I → RV0 O) :
        IsInvariant O (fun _ : Unit ⊕ Fin p => O.valuation d)
          {w | (w (.inl ()), z, w ∘ Sum.inr, ξ) ∈ D'} := by
      refine isInvariant_iff.mpr fun a b h => ?_
      let extend (w : Unit ⊕ Fin p → K) : Unit ⊕ Fin (p + 1) → K :=
        Sum.elim (w ∘ Sum.inl) (Fin.cons (z 0) (w ∘ Sum.inr))
      refine isInvariant_iff.mp (hDinv (Fin.tail z) ξ) (extend a) (extend b) ?_
      rintro (_ | i)
      · exact h (.inl _)
      · exact cons_sameClass (sameClass_refl _ _) (fun j => h (.inr j)) i
    have hYinv' (z : Fin (q + 1) → K) :
        IsInvariant O (fun _ : Fin p => O.valuation d) {y | (z, y) ∈ Y'} := by
      refine isInvariant_iff.mpr fun a b h =>
        isInvariant_iff.mp (hYinv (Fin.tail z)) (Fin.cons (z 0) a) (Fin.cons (z 0) b)
          (cons_sameClass (sameClass_refl _ _) h)
    obtain ⟨M, c', hgraph', hcont', hdec'⟩ := ih (q + 1) D' Y' hD' hY' hDinv' hYinv'
    let c (j : Fin M) (z : Fin q → K) (y : Fin (p + 1) → K) :=
      c' j (Fin.cons (y 0) z) (Fin.tail y)
    have hgraph (j : Fin M) :
        MixedPred (O := O) (J := L) (P := P) S
          (I := (Fin q ⊕ Fin (p + 1)) ⊕ Unit) (R := Empty)
          (fun v _ => v (.inr ()) = c j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) := by
      let gather : Fin (q + 1) ⊕ Fin p → Fin q ⊕ Fin (p + 1) :=
        Sum.elim (Fin.cons (.inr 0) Sum.inl) (Sum.inr ∘ Fin.succ)
      refine ((hgraph' j).comap (Sum.map gather id) id).congr fun v _ => ?_
      have e : v ∘ Sum.inl ∘ gather ∘ Sum.inl =
          Fin.cons (v (.inl (.inr 0))) (v ∘ Sum.inl ∘ Sum.inl) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [gather]
      change (v (.inr ()) = c' j (v ∘ Sum.inl ∘ gather ∘ Sum.inl)
        (Fin.tail (v ∘ Sum.inl ∘ Sum.inr))) ↔ _
      rw [e]
      rfl
    have htail (j : Fin M) (z : Fin q → K) (a : K) :
        ContinuousOn (fun t => c j z (Fin.cons a t)) {t | (z, Fin.cons a t) ∈ Y} := by
      simpa only [c, Y', Fin.cons_zero, Fin.tail_cons, mem_ofPred_eq] using hcont' j (Fin.cons a z)
    have hdec (z : Fin q → K) (y : Fin (p + 1) → K) (x x' : K) (ξ : I → RV0 O)
        (h : ∀ j, rv O (x - c j z y) = rv O (x' - c j z y)) :
        (x, z, y, ξ) ∈ D ↔ (x', z, y, ξ) ∈ D := by
      simpa only [D', mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero, Fin.cons_self_tail] using
        hdec' (Fin.cons (y 0) z) (Fin.tail y) x x' ξ h
    obtain ⟨ρ, hρgraph, hρ⟩ := exists_center_replacement hF hd
      (mixedPred_continuousCenterBad hF hY hgraph) (continuousCenterBad_finite Icov hY hgraph htail)
    let cNew (j : Fin M) (z : Fin q → K) (y : Fin (p + 1) → K) :=
      c j z (Fin.cons (ρ z (y 0)) (Fin.tail y))
    refine ⟨M, cNew, fun j => mixedPred_replaced_center hρgraph (hgraph j), ?_, ?_⟩
    · obtain ⟨e, he0, he⟩ := Icov.section2.nontrivial
      intro j z
      refine continuousOn_replaced_center he0 he hd0 hρ hYinv (htail j) ?_ z
      intro z y hy hgood
      by_contra hnot
      exact hgood ⟨y, hy, rfl, j, hnot⟩
    · intro z y x x' ξ he
      let y' := Fin.cons (ρ z (y 0)) (Fin.tail y)
      have hy : ∀ i, SameClass O (O.valuation d) (y i) (y' i) := by
        simpa only [Fin.cons_self_tail] using
          cons_sameClass (s := Fin.tail y) (t := Fin.tail y)
            (centerReplacement_sameClass (hρ z (y 0))) (fun i => sameClass_refl _ _)
      have hmove (w : K) : (w, z, y, ξ) ∈ D ↔ (w, z, y', ξ) ∈ D := by
        refine isInvariant_iff.mp (hDinv z ξ) (Sum.elim (fun _ => w) y)
          (Sum.elim (fun _ => w) y') ?_
        rintro (_ | i)
        · exact sameClass_refl _ _
        · exact hy i
      exact (hmove x).trans ((hdec z y' x x' ξ he).trans (hmove x').symm)

end IntegrationTCVF.Section4
