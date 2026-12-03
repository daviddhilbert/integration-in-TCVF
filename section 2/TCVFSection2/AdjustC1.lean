module

public import TCVFSection2.ValuativeDerivative
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Lemma 2.42 · Making a function `C¹` on finitely many discs

Lemma 2.42: for `f : A → B` as in Lemma 2.41 there are finitely many definable open discs
`𝔞ᵢ ⊆ A` and a definable `C¹` bijection `f* : A → B` with `f* = f` off `⋃ 𝔞ᵢ`, with
`val ∘ (f*)' = val ∘ f'` wherever `f'` exists, and with `(f*)'` constant on each `𝔞ᵢ`.

In the proof, `f` is `C¹` off finitely many definable points `aᵢ`; around them one takes open
discs `𝔞ᵢ` inside the intervals of Lemma 2.41, on which `val ∘ f'` is constant away from `aᵢ` and
whose images `𝔟ᵢ = f(𝔞ᵢ)` are open discs; `dᵢ` is the limit of `f'` at `aᵢ⁺`, and `f*` is the
affine bijection `𝔞ᵢ → 𝔟ᵢ` of slope `dᵢ` through `(aᵢ, f(aᵢ))` on `𝔞ᵢ` and `f` elsewhere.
"The claim follows" is checked here (`adjust_C1`): given the discs, their images, the points and
slopes (with `val(dᵢ)` the value of `f'` on `𝔞ᵢ`, so that `𝔟ᵢ = 𝔬(f(aᵢ), rad(𝔞ᵢ) · val(dᵢ))` by the
estimate of Lemma 2.41), the function `f*` is a bijection from `A` onto `f(A)`, agrees with `f`
off the discs, has derivative `dᵢ` on `𝔞ᵢ` and the derivative of `f` at the other points, so it
is `C¹` where `f` is and has the values of `f'`. The choice of the discs (o-minimal: `f` is `C¹`
off a finite definable set) and of `dᵢ` (a limit of a definable function) is the input.

Derivatives are taken in the order topology (`HasOrderDerivAt`), which for a nontrivial
order-convex valuation agrees with Definition 2.39 (`hasValDerivAt₁_iff_tendsto`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open GeneralizedEuler.Section2 Set Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {O : ValuationSubring K}

/-- The derivative in the order topology: the difference quotients converge to `d`. -/
@[expose]
def HasOrderDerivAt (f : K → K) (d x : K) : Prop :=
  Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 d)

theorem HasOrderDerivAt.congr_of_eventuallyEq {f g : K → K} {d x : K} (hf : HasOrderDerivAt f d x)
    (hfg : f =ᶠ[𝓝 x] g) : HasOrderDerivAt g d x := by
  have hx : f x = g x := hfg.self_of_nhds
  have hshift : Tendsto (fun h : K => x + h) (𝓝[≠] 0) (𝓝 x) := by
    have : Tendsto (fun h : K => x + h) (𝓝 0) (𝓝 (x + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hf.congr' ?_
  filter_upwards [hshift.eventually hfg] with h hh
  rw [hh, hx]

/-- An affine function has its slope as derivative at every point where it agrees with `f`
nearby. -/
theorem hasOrderDerivAt_of_eventuallyEq_affine {f : K → K} {c e d x : K}
    (hfg : f =ᶠ[𝓝 x] fun y => c + d * (y - e)) : HasOrderDerivAt f d x := by
  have h : HasOrderDerivAt (fun y => c + d * (y - e)) d x := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    field_simp
    ring
  exact h.congr_of_eventuallyEq hfg.symm

section Discs

variable (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
include hO hc0 hc

theorem isOpen_openDisc (a : K) {ρ : O.ValueGroup} (hρ : ρ ≠ 0) : IsOpen (openDisc O a ρ) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  refine (nhds_hasBasis_openDisc hO hc0 hc y).mem_iff.mpr ⟨ρ, hρ, fun z hz => ?_⟩
  rw [← openDisc_change_center O hy]
  exact hz

theorem isClosed_openDisc (a : K) {ρ : O.ValueGroup} (hρ : ρ ≠ 0) :
    IsClosed (openDisc O a ρ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  refine (nhds_hasBasis_openDisc hO hc0 hc y).mem_iff.mpr ⟨ρ, hρ, fun z hz hza => hy ?_⟩
  have hyz : y ∈ openDisc O z ρ := by
    change O.valuation (y - z) < ρ
    rw [← neg_sub, Valuation.map_neg]
    exact hz
  rw [← openDisc_change_center O hza]
  exact hyz

end Discs

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- An affine map of nonzero slope maps an open disc onto the open disc around the image of the
center whose radius is multiplied by the value of the slope. -/
theorem image_openDisc_affine {a b d : K} (hd : d ≠ 0) (ρ : O.ValueGroup) :
    (fun x => b + d * (x - a)) '' openDisc O a ρ = openDisc O b (ρ * O.valuation d) := by
  have hvd : 0 < O.valuation d := zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hd)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change O.valuation (b + d * (x - a) - b) < ρ * O.valuation d
    rw [add_sub_cancel_left, map_mul, mul_comm]
    exact mul_lt_mul_of_pos_right hx hvd
  · intro hy
    change O.valuation (y - b) < ρ * O.valuation d at hy
    refine ⟨a + (y - b) / d, ?_, ?_⟩
    · change O.valuation (a + (y - b) / d - a) < ρ
      rw [add_sub_cancel_left, map_div₀, div_lt_iff₀ hvd]
      exact hy
    · change b + d * (a + (y - b) / d - a) = y
      field_simp
      ring

/-- **Lemma 2.42**, the construction. Let `f` be injective on `A`, and let `𝔞ᵢ = 𝔬(aᵢ, ρᵢ)` be
finitely many pairwise disjoint open discs in `A` with `f(𝔞ᵢ) = 𝔬(f(aᵢ), ρᵢ · val(dᵢ))` for
nonzero slopes `dᵢ`. Then there is `f*` that is affine of slope `dᵢ` through `(aᵢ, f(aᵢ))` on
each `𝔞ᵢ`, equals `f` elsewhere, is a bijection from `A` onto `f(A)`, has derivative `dᵢ` on
`𝔞ᵢ`, and has the derivatives of `f` at the points of `A` off the discs. -/
theorem adjust_C1 (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {ι : Type*} [Finite ι] {A : Set K} {f : K → K} (a : ι → K) (ρ : ι → O.ValueGroup) (d : ι → K)
    (hρ : ∀ i, ρ i ≠ 0) (hd : ∀ i, d i ≠ 0) (hsub : ∀ i, openDisc O (a i) (ρ i) ⊆ A)
    (hdisj : Pairwise fun i j => Disjoint (openDisc O (a i) (ρ i)) (openDisc O (a j) (ρ j)))
    (hinj : InjOn f A)
    (himg : ∀ i, f '' openDisc O (a i) (ρ i) = openDisc O (f (a i)) (ρ i * O.valuation (d i))) :
    ∃ fs : K → K,
      (∀ i, ∀ x ∈ openDisc O (a i) (ρ i), fs x = f (a i) + d i * (x - a i)) ∧
      (∀ x, (∀ i, x ∉ openDisc O (a i) (ρ i)) → fs x = f x) ∧
      BijOn fs A (f '' A) ∧
      (∀ i, ∀ x ∈ openDisc O (a i) (ρ i), HasOrderDerivAt fs (d i) x) ∧
      (∀ x ∈ A, (∀ i, x ∉ openDisc O (a i) (ρ i)) → ∀ e, HasOrderDerivAt f e x →
        HasOrderDerivAt fs e x) := by
  classical
  let disc (i : ι) := openDisc O (a i) (ρ i)
  let aff (i : ι) (x : K) := f (a i) + d i * (x - a i)
  let fs : K → K := fun x => if h : ∃ i, x ∈ disc i then aff h.choose x else f x
  have hfs_in (i : ι) (x : K) (hx : x ∈ disc i) : fs x = aff i x := by
    have h : ∃ j, x ∈ disc j := ⟨i, hx⟩
    have hj : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) h.choose_spec hx
    rw [show fs x = aff h.choose x from dite_eq_left h, hj]
  have hfs_out (x : K) (hx : ∀ i, x ∉ disc i) : fs x = f x := by
    have h : ¬ ∃ i, x ∈ disc i := fun ⟨i, hi⟩ => hx i hi
    exact dite_eq_right h
  have haff_img (i : ι) : aff i '' disc i = f '' disc i := by
    rw [himg i]
    exact image_openDisc_affine (hd i) (ρ i)
  have haff_inj (i : ι) : InjOn (aff i) (disc i) := by
    intro x _ y _ hxy
    have := mul_left_cancel₀ (hd i) (add_left_cancel hxy)
    linarith
  -- the images of the pieces
  have hmap : MapsTo fs A (f '' A) := by
    intro x hx
    by_cases h : ∃ i, x ∈ disc i
    · obtain ⟨i, hi⟩ := h
      rw [hfs_in i x hi]
      have : aff i x ∈ f '' disc i := haff_img i ▸ mem_image_of_mem (aff i) hi
      obtain ⟨y, hy, hfy⟩ := this
      exact ⟨y, hsub i hy, hfy⟩
    · push Not at h
      rw [hfs_out x h]
      exact mem_image_of_mem f hx
  -- `fs x` lies in `f(𝔞ᵢ)` exactly when `x ∈ 𝔞ᵢ`, for `x ∈ A`
  have hloc (x : K) (hx : x ∈ A) (i : ι) : fs x ∈ f '' disc i ↔ x ∈ disc i := by
    constructor
    · intro hfx
      by_contra hxi
      obtain ⟨y, hy, hfy⟩ := hfx
      by_cases h : ∃ j, x ∈ disc j
      · obtain ⟨j, hj⟩ := h
        rw [hfs_in j x hj] at hfy
        have : aff j x ∈ f '' disc j := haff_img j ▸ mem_image_of_mem (aff j) hj
        obtain ⟨z, hz, hfz⟩ := this
        have hyz : y = z := hinj (hsub i hy) (hsub j hz) (hfy.trans hfz.symm)
        have hij : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) hy (hyz ▸ hz)
        exact hxi (hij ▸ hj)
      · push Not at h
        rw [hfs_out x h] at hfy
        have : y = x := hinj (hsub i hy) hx hfy
        exact hxi (this ▸ hy)
    · intro hxi
      rw [hfs_in i x hxi, ← haff_img i]
      exact mem_image_of_mem (aff i) hxi
  have hinjfs : InjOn fs A := by
    intro x hx y hy hxy
    by_cases h : ∃ i, x ∈ disc i
    · obtain ⟨i, hi⟩ := h
      have hyi : y ∈ disc i := (hloc y hy i).mp (hxy ▸ (hloc x hx i).mpr hi)
      rw [hfs_in i x hi, hfs_in i y hyi] at hxy
      exact haff_inj i hi hyi hxy
    · push Not at h
      have hy' : ∀ i, y ∉ disc i := fun i hyi => h i ((hloc x hx i).mp (hxy ▸ (hloc y hy i).mpr hyi))
      rw [hfs_out x h, hfs_out y hy'] at hxy
      exact hinj hx hy hxy
  have hsurj : SurjOn fs A (f '' A) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : ∃ i, x ∈ disc i
    · obtain ⟨i, hi⟩ := h
      have : f x ∈ aff i '' disc i := haff_img i ▸ mem_image_of_mem f hi
      obtain ⟨y, hy, hfy⟩ := this
      exact ⟨y, hsub i hy, (hfs_in i y hy).trans hfy⟩
    · push Not at h
      exact ⟨x, hx, hfs_out x h⟩
  refine ⟨fs, hfs_in, hfs_out, ⟨hmap, hinjfs, hsurj⟩, fun i x hx => ?_, fun x _ hxo e he => ?_⟩
  · -- on a disc, `fs` is affine near `x`
    apply hasOrderDerivAt_of_eventuallyEq_affine (c := f (a i)) (e := a i)
    filter_upwards [(isOpen_openDisc hO hc0 hc (a i) (hρ i)).mem_nhds hx] with y hy
    exact hfs_in i y hy
  · -- off the discs, `fs = f` near `x`, since the discs are closed
    apply he.congr_of_eventuallyEq
    have hcl : IsClosed (⋃ i, disc i) := isClosed_iUnion_of_finite fun i =>
      isClosed_openDisc hO hc0 hc (a i) (hρ i)
    have hxn : x ∉ ⋃ i, disc i := by
      simp only [mem_iUnion, not_exists]
      exact hxo
    filter_upwards [hcl.isOpen_compl.mem_nhds hxn] with y hy
    have hy' : ∀ i, y ∉ disc i := by
      simpa only [mem_compl_iff, mem_iUnion, not_exists] using hy
    exact (hfs_out y hy').symm

theorem HasOrderDerivAt.unique {f : K → K} {d e x : K} (hd : HasOrderDerivAt f d x)
    (he : HasOrderDerivAt f e x) : d = e := by
  have : (𝓝[≠] (0 : K)).NeBot :=
    Filter.NeBot.mono (inferInstanceAs (𝓝[>] (0 : K)).NeBot)
      (nhdsWithin_mono (0 : K) fun y (hy : 0 < y) => hy.ne')
  exact tendsto_nhds_unique hd he

/-- **Lemma 2.42**, the remaining claims. If moreover `A` is open, `f` has a derivative `f'` that is
continuous on `A` off the discs, and the derivatives of `f` on `𝔞ᵢ` (where they exist) have the
value of `dᵢ`, then `f*` has a derivative on `A` that is continuous on `A`, equal to `dᵢ` on `𝔞ᵢ`
and to `f'` elsewhere, and with the value of the derivative of `f` wherever that exists. -/
theorem adjust_C1_deriv (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    {ι : Type*} [Finite ι] {A : Set K} (hA : IsOpen A) {f f' : K → K} (a : ι → K)
    (ρ : ι → O.ValueGroup) (d : ι → K) (hρ : ∀ i, ρ i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hsub : ∀ i, openDisc O (a i) (ρ i) ⊆ A)
    (hdisj : Pairwise fun i j => Disjoint (openDisc O (a i) (ρ i)) (openDisc O (a j) (ρ j)))
    (hinj : InjOn f A)
    (himg : ∀ i, f '' openDisc O (a i) (ρ i) = openDisc O (f (a i)) (ρ i * O.valuation (d i)))
    (hf' : ∀ x ∈ A, (∀ i, x ∉ openDisc O (a i) (ρ i)) → HasOrderDerivAt f (f' x) x)
    (hf'c : ContinuousOn f' (A \ ⋃ i, openDisc O (a i) (ρ i)))
    (hval : ∀ i, ∀ x ∈ openDisc O (a i) (ρ i), ∀ e, HasOrderDerivAt f e x →
      O.valuation e = O.valuation (d i)) :
    ∃ fs fs' : K → K,
      (∀ i, ∀ x ∈ openDisc O (a i) (ρ i), fs x = f (a i) + d i * (x - a i)) ∧
      (∀ x, (∀ i, x ∉ openDisc O (a i) (ρ i)) → fs x = f x) ∧ BijOn fs A (f '' A) ∧
      (∀ x ∈ A, HasOrderDerivAt fs (fs' x) x) ∧ ContinuousOn fs' A ∧
      (∀ i, ∀ x ∈ openDisc O (a i) (ρ i), fs' x = d i) ∧
      (∀ x ∈ A, ∀ e, HasOrderDerivAt f e x → O.valuation (fs' x) = O.valuation e) := by
  classical
  obtain ⟨fs, hfsin, hout, hbij, hdin, hdout⟩ :=
    adjust_C1 hO hc0 hc a ρ d hρ hd hsub hdisj hinj himg
  let D := ⋃ i, openDisc O (a i) (ρ i)
  have hD : IsClosed D := isClosed_iUnion_of_finite fun i => isClosed_openDisc hO hc0 hc (a i) (hρ i)
  let fs' : K → K := fun x => if h : ∃ i, x ∈ openDisc O (a i) (ρ i) then d h.choose else f' x
  have hin (i : ι) (x : K) (hx : x ∈ openDisc O (a i) (ρ i)) : fs' x = d i := by
    have h : ∃ j, x ∈ openDisc O (a j) (ρ j) := ⟨i, hx⟩
    have hj : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) h.choose_spec hx
    rw [show fs' x = d h.choose from dite_eq_left h, hj]
  have hout' (x : K) (hx : ∀ i, x ∉ openDisc O (a i) (ρ i)) : fs' x = f' x := by
    have h : ¬ ∃ i, x ∈ openDisc O (a i) (ρ i) := fun ⟨i, hi⟩ => hx i hi
    exact dite_eq_right h
  have hnotD (x : K) : x ∉ D ↔ ∀ i, x ∉ openDisc O (a i) (ρ i) := by
    simp [D]
  refine ⟨fs, fs', hfsin, hout, hbij, fun x hx => ?_, fun x hx => ?_, hin, fun x hx e he => ?_⟩
  · by_cases h : ∃ i, x ∈ openDisc O (a i) (ρ i)
    · obtain ⟨i, hi⟩ := h
      rw [hin i x hi]
      exact hdin i x hi
    · push Not at h
      rw [hout' x h]
      exact hdout x hx h (f' x) (hf' x hx h)
  · by_cases h : ∃ i, x ∈ openDisc O (a i) (ρ i)
    · obtain ⟨i, hi⟩ := h
      apply ContinuousAt.continuousWithinAt
      have hev : fs' =ᶠ[𝓝 x] fun _ => d i := by
        filter_upwards [(isOpen_openDisc hO hc0 hc (a i) (hρ i)).mem_nhds hi] with y hy
        exact hin i y hy
      exact (continuousAt_const).congr hev.symm
    · push Not at h
      have hxD : x ∈ A \ D := ⟨hx, (hnotD x).mpr h⟩
      have hnhds : A \ D ∈ 𝓝 x := (hA.sdiff hD).mem_nhds hxD
      apply ContinuousAt.continuousWithinAt
      have hcont : ContinuousAt f' x := (hf'c x hxD).continuousAt hnhds
      have hev : f' =ᶠ[𝓝 x] fs' := by
        filter_upwards [hnhds] with y hy
        exact (hout' y ((hnotD y).mp hy.2)).symm
      exact hcont.congr hev
  · by_cases h : ∃ i, x ∈ openDisc O (a i) (ρ i)
    · obtain ⟨i, hi⟩ := h
      rw [hin i x hi, hval i x hi e he]
    · push Not at h
      rw [hout' x h, (hf' x hx h).unique he]

end IntegrationTCVF.Section2
