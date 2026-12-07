module

public import TCVFSection4.SpecialCovariantChain

/-!
# Definition 4.8 in the paper's form: lifts of unlifted special covariant transformations

In Definition 4.8 a special covariant transformation `T` is an alternating composition of
centripetal transformations and regularizations acting on *unlifted* sets: on the collapsed
branch of a centripetal transformation the moved field coordinate is replaced by the `RV`-point
`t_𝔭`, so later transformations act on a finite disjoint union of sets of smaller field arity and
see that coordinate only through `t_𝔭`. The special covariant bijection `T^♭` is the lift of `T`.

We represent the unlifted sets inside the lifted ones. Each lifted point `x` carries the set
`J x` of its *live* field coordinates: those that are still field coordinates of the corresponding
unlifted point. A coordinate outside `J x` was collapsed by an earlier step; its lifted value lies
in the `RV`-disc `t_𝔭^♯`, and the unlifted point records only `t_𝔭`. The unlifted point of `x` is
`unliftPoint (J x) x`: the live field coordinates, the leading terms of the collapsed ones and the
`RV`-coordinates.

`IsLiftedSpecialChain S kind ℓ A J f J'` says that `f` is the lift of an alternating special
covariant transformation of length `ℓ` on `A` whose input points have live coordinates `J` and
whose output points have live coordinates `J'`: every centripetal step is valid and definable
(`Centripetal.Valid`, `CentripetalDefinable`) and descends to the unlifted set
(`Centripetal.DescendsOn`): it moves only a live coordinate, and its focus depends only on the
unlifted point. `IsLiftedSpecialChain.unliftPoint_eq` shows that `f` lies over a map of unlifted
points, and `IsLiftedSpecialChain.toChain` forgets the live coordinates.

For a set all of whose field coordinates are field coordinates (the usual case),
`IsPaperSpecialCovariant S kind A f` says that `f` is the lift of a special covariant
transformation of the given kind on `A` in the sense of Definition 4.8.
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
  {E : Type u} {P : E → RV0 O → RV0 O} {n : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" r "]" => ((Fin (n + 1) → K) × (Fin r → RV0 O))

/-- The unlifted point of a lifted point `y` with live field coordinates `J`: the live field
coordinates, the leading terms `rv(y_i)` of the collapsed ones (the `RV`-points `t_𝔭` that replaced
them), and the `RV`-coordinates; the entries at the other coordinates are `0`. -/
@[expose]
def unliftPoint {r : ℕ} (J : Finset (Fin (n + 1))) (y : Pt[r]) :
    (Fin (n + 1) → K) × ((Fin (n + 1) → RV0 O) × (Fin r → RV0 O)) :=
  (fun i => if i ∈ J then y.1 i else 0, (fun i => if i ∈ J then 0 else rv O (y.1 i), y.2))

namespace Centripetal

variable {r : ℕ}

/-- A lifted centripetal transformation **descends** to the unlifted set: on `B`, whose points `y`
have live field coordinates `J y`, it moves only a live coordinate, and its focus depends only on
the unlifted point. (The locus, the radii and the clause depend on the `RV`-polydisc of the point
and on the moved coordinate, hence also only on the unlifted point.) -/
structure DescendsOn (T : Centripetal O n r) (B : Set Pt[r]) (J : Pt[r] → Finset (Fin (n + 1))) :
    Prop where
  /-- The moved coordinate is live wherever the transformation acts. -/
  live_coord : ∀ y ∈ B, T.InLocus y → T.coord ∈ J y
  /-- The focus is a function of the unlifted point. -/
  focus_eq : ∀ y ∈ B, ∀ z ∈ B, T.InLocus y → J y = J z →
    unliftPoint (J y) y = unliftPoint (J z) z → T.focus y = T.focus z

end Centripetal

open Classical in
/-- **Definition 4.8.** `f` is the lift of an alternating special covariant transformation of
length `ℓ` and the given kind on `A`, where the points `x ∈ A` have live field coordinates `J x`
and the points `f x` have live field coordinates `J' (f x)`. Each step is a valid centripetal
transformation, definable over `S` and descending to the unlifted set, followed by the
regularization; a collapse removes the moved coordinate from the live ones. -/
inductive IsLiftedSpecialChain (S : SortedSubstructure M₀) (kind : SpecialKind) :
    ℕ → {r r' : ℕ} → Set Pt[r] → (Pt[r] → Finset (Fin (n + 1))) → (Pt[r] → Pt[r']) →
      (Pt[r'] → Finset (Fin (n + 1))) → Prop
  | nil {r : ℕ} (A : Set Pt[r]) (J : Pt[r] → Finset (Fin (n + 1))) (hA : kind.Domain O A) :
      IsLiftedSpecialChain S kind 0 A J id J
  | cons {ℓ r r' : ℕ} {A : Set Pt[r]} {J : Pt[r] → Finset (Fin (n + 1))} {f : Pt[r] → Pt[r']}
      {J' : Pt[r'] → Finset (Fin (n + 1))}
      (hf : IsLiftedSpecialChain S kind ℓ A J f J') (T : Centripetal O n r')
      (hT : T.Valid kind (f '' A)) (hdef : CentripetalDefinable S T)
      (hA : kind.Domain O (f '' A)) (hdesc : T.DescendsOn (f '' A) J')
      (J'' : Pt[(n + 1) + (r' + 1)] → Finset (Fin (n + 1)))
      (hJ'' : ∀ y ∈ f '' A, J'' (regularize O (T.lift y)) =
        if T.Collapsed y then (J' y).erase T.coord else J' y) :
      IsLiftedSpecialChain S kind (ℓ + 1) A J (regularize O ∘ T.lift ∘ f) J''

/-- **Definition 4.8.** `f` is the lift `T^♭` of a special covariant transformation `T` of the
given kind and length `ℓ` on `A`, all of whose field coordinates are field coordinates. -/
@[expose]
def IsPaperSpecialCovariantOfLength (S : SortedSubstructure M₀) (kind : SpecialKind) (ℓ : ℕ)
    {r r' : ℕ} (A : Set Pt[r]) (f : Pt[r] → Pt[r']) : Prop :=
  ∃ J' : Pt[r'] → Finset (Fin (n + 1)),
    IsLiftedSpecialChain (L := L) (P := P) S kind ℓ A (fun _ => Finset.univ) f J'

/-- **Definition 4.8.** `f` is the lift of a special covariant transformation of the given kind
on `A`. -/
@[expose]
def IsPaperSpecialCovariant (S : SortedSubstructure M₀) (kind : SpecialKind) {r r' : ℕ}
    (A : Set Pt[r]) (f : Pt[r] → Pt[r']) : Prop :=
  ∃ ℓ, IsPaperSpecialCovariantOfLength (L := L) (P := P) S kind ℓ A f

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Points with the same unlifted point have the same `RV`-polydisc. -/
theorem polydiscRVMap_eq_of_unliftPoint {r : ℕ} {J : Finset (Fin (n + 1))} {x y : Pt[r]}
    (h : unliftPoint J x = unliftPoint J y) : polydiscRVMap O x = polydiscRVMap O y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun z => z.2.1) h
  have h3 := congrArg (fun z => z.2.2) h
  simp only [unliftPoint] at h1 h2 h3
  simp only [polydiscRVMap]
  refine Prod.ext (funext fun i => ?_) h3
  change rv O (x.1 i) = rv O (y.1 i)
  by_cases hi : i ∈ J
  · simpa [hi] using congrArg (rv O) (congrFun h1 i)
  · simpa [hi] using congrFun h2 i

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Points with the same unlifted point agree at the live coordinates. -/
theorem coord_eq_of_unliftPoint {r : ℕ} {J : Finset (Fin (n + 1))} {x y : Pt[r]}
    (h : unliftPoint J x = unliftPoint J y) {i : Fin (n + 1)} (hi : i ∈ J) : x.1 i = y.1 i := by
  simpa [unliftPoint, hi] using congrFun (congrArg Prod.fst h) i

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Points with the same unlifted point have the same leading terms at every coordinate. -/
theorem rv_coord_eq_of_unliftPoint {r : ℕ} {J : Finset (Fin (n + 1))} {x y : Pt[r]}
    (h : unliftPoint J x = unliftPoint J y) (i : Fin (n + 1)) : rv O (x.1 i) = rv O (y.1 i) :=
  congrFun (congrArg Prod.fst (polydiscRVMap_eq_of_unliftPoint h)) i

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Points with the same unlifted point have the same `RV`-coordinates. -/
theorem snd_eq_of_unliftPoint {r : ℕ} {J : Finset (Fin (n + 1))} {x y : Pt[r]}
    (h : unliftPoint J x = unliftPoint J y) : x.2 = y.2 :=
  congrArg (fun z => z.2.2) h

namespace IsLiftedSpecialChain

/-- Forgetting the live coordinates gives an alternating chain of lifted transformations. -/
theorem toChain {S : SortedSubstructure M₀} {kind : SpecialKind} {ℓ r r' : ℕ} {A : Set Pt[r]}
    {J : Pt[r] → Finset (Fin (n + 1))}
    {f : Pt[r] → Pt[r']} {J' : Pt[r'] → Finset (Fin (n + 1))}
    (h : IsLiftedSpecialChain (L := L) (P := P) S kind ℓ A J f J') :
    IsSpecialCovariantChain (L := L) (P := P) S kind ℓ A f := by
  induction h with
  | nil A J hA => exact IsSpecialCovariantChain.nil A hA
  | cons hf T hT hdef hA hdesc J'' hJ'' ih =>
    exact IsSpecialCovariantChain.cons ih T hT hdef hA

open Classical in
/-- **The lift lies over the unlifted transformation.** Two points of `A` with the same live
coordinates and the same unlifted point are sent by `f` to points with the same live coordinates
and the same unlifted point; so `f` induces the map `unliftPoint (J x) x ↦ unliftPoint (J' (f x))
(f x)` of unlifted points. -/
theorem unliftPoint_eq {S : SortedSubstructure M₀} {kind : SpecialKind} {ℓ r r' : ℕ}
    {A : Set Pt[r]} {J : Pt[r] → Finset (Fin (n + 1))} {f : Pt[r] → Pt[r']}
    {J' : Pt[r'] → Finset (Fin (n + 1))}
    (h : IsLiftedSpecialChain (L := L) (P := P) S kind ℓ A J f J') {x y : Pt[r]} (hx : x ∈ A)
    (hy : y ∈ A) (hJ : J x = J y) (hu : unliftPoint (J x) x = unliftPoint (J y) y) :
    J' (f x) = J' (f y) ∧ unliftPoint (J' (f x)) (f x) = unliftPoint (J' (f y)) (f y) := by
  induction h with
  | nil A J hA => exact ⟨hJ, hu⟩
  | @cons ℓ r r' A J f J' hf T hT hdef hA hdesc J'' hJ'' ih =>
    obtain ⟨hJ1, hu1⟩ := ih hx hy hJ hu
    set x' := f x
    set y' := f y
    have hx' : x' ∈ f '' A := mem_image_of_mem f hx
    have hy' : y' ∈ f '' A := mem_image_of_mem f hy
    rw [← hJ1] at hu1
    have hpoly := polydiscRVMap_eq_of_unliftPoint hu1
    have hloc : T.InLocus x' ↔ T.InLocus y' := by
      simp only [Centripetal.InLocus, hpoly]
    -- the lifted field coordinates and the clause agree
    have key : (T.Collapsed x' ↔ T.Collapsed y') ∧
        (∀ i, rv O ((T.lift x').1 i) = rv O ((T.lift y').1 i)) ∧
        (∀ i ∈ J' x', (T.lift x').1 i = (T.lift y').1 i) ∧
        (T.Collapsed x' → (T.lift x').1 T.coord = (T.lift y').1 T.coord) ∧
        (T.lift x').2 = (T.lift y').2 := by
      by_cases hin : T.InLocus x'
      · have hc : T.coord ∈ J' x' := hdesc.live_coord x' hx' hin
        have hcx : x'.1 T.coord = y'.1 T.coord := coord_eq_of_unliftPoint hu1 hc
        have hfoc : T.focus x' = T.focus y' :=
          hdesc.focus_eq x' hx' y' hy' hin hJ1 (by rw [← hJ1]; exact hu1)
        have hcol : T.Collapsed x' ↔ T.Collapsed y' := by
          simp only [Centripetal.Collapsed, Centripetal.collapseRadius, hloc, hcx, hfoc]
        have hin' : T.InLocus y' := hloc.mp hin
        have hval : (T.lift x').1 T.coord = (T.lift y').1 T.coord := by
          simp only [Centripetal.lift, Function.update_self, hcol, hcx, hfoc, hin, hin']
        have hcoord (i : Fin (n + 1)) (hi : i ≠ T.coord) :
            (T.lift x').1 i = x'.1 i ∧ (T.lift y').1 i = y'.1 i := by
          simp [Centripetal.lift, Function.update_of_ne hi]
        refine ⟨hcol, fun i => ?_, fun i hi => ?_, fun _ => hval, ?_⟩
        · by_cases hic : i = T.coord
          · rw [hic, hval]
          · rw [(hcoord i hic).1, (hcoord i hic).2]
            exact rv_coord_eq_of_unliftPoint hu1 i
        · by_cases hic : i = T.coord
          · rw [hic, hval]
          · rw [(hcoord i hic).1, (hcoord i hic).2]
            exact coord_eq_of_unliftPoint hu1 hi
        · simp only [Centripetal.lift, hcol, snd_eq_of_unliftPoint hu1]
      · have hin' : ¬ T.InLocus y' := fun h => hin (hloc.mpr h)
        have hnc : ¬ T.Collapsed x' := fun h => hin h.1
        have hnc' : ¬ T.Collapsed y' := fun h => hin' h.1
        have hfix (z : Pt[r']) (hz : ¬ T.InLocus z) (hz' : ¬ T.Collapsed z) :
            (T.lift z).1 = z.1 := by
          funext i
          simp [Centripetal.lift, hz, hz']
        refine ⟨iff_of_false hnc hnc', fun i => ?_, fun i hi => ?_, fun h => absurd h hnc, ?_⟩
        · rw [hfix x' hin hnc, hfix y' hin' hnc']
          exact rv_coord_eq_of_unliftPoint hu1 i
        · rw [hfix x' hin hnc, hfix y' hin' hnc']
          exact coord_eq_of_unliftPoint hu1 hi
        · simp only [Centripetal.lift, hnc, hnc', snd_eq_of_unliftPoint hu1]
    obtain ⟨hcol, hrv, hlive, hcolv, hsnd⟩ := key
    have hJ2 : J'' (regularize O (T.lift x')) = J'' (regularize O (T.lift y')) := by
      rw [hJ'' x' hx', hJ'' y' hy', hJ1]
      simp only [hcol]
    have hsub : ∀ i ∈ J'' (regularize O (T.lift x')), (T.lift x').1 i = (T.lift y').1 i := by
      intro i hi
      rw [hJ'' x' hx'] at hi
      split_ifs at hi with hc
      · exact hlive i (Finset.mem_of_mem_erase hi)
      · exact hlive i hi
    refine ⟨hJ2, ?_⟩
    show unliftPoint (J'' (regularize O (T.lift x'))) (regularize O (T.lift x')) =
      unliftPoint (J'' (regularize O (T.lift y'))) (regularize O (T.lift y'))
    rw [← hJ2]
    generalize J'' (regularize O (T.lift x')) = Jn at hsub ⊢
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · simp only [unliftPoint, regularize]
      split_ifs with hi
      · exact hsub i hi
      · rfl
    · simp only [unliftPoint, regularize]
      split_ifs with hi
      · rfl
      · exact hrv i
    · simp only [unliftPoint, regularize]
      rw [hsnd]
      congr 1
      exact funext fun i => by simp only [Function.comp_apply, hrv i]

end IsLiftedSpecialChain

end IntegrationTCVF.Section4
