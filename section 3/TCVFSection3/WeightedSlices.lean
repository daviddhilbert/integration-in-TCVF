module

public import TCVFSection3.WeightedCovers
public import Section4.HomogeneousMatchedPieces
import all Section4.RectangleFiberFamilies
import all Section4.RectangleLabelMatching
import all Section4.HomogeneousMatchedPieces
import all Section4.MatchedRectangleWeights
import all Section4.Subrectangles
import all Section4.NormalRectangles
import all Section4.SignedValueGeneration
import all Section4.TaggedFiberMatching

/-!
# Matched slices of two covers

The first paper's comparison of two families of rectangles (`concrete_matching_slices`) cuts the
pairs of whole fibres matched by a bijection into *slices*: a definable bijection `η` of value
sets and a definable bijection `q` of residue sets such that the bijection carries the whole fibre
over `(u, a)` onto the whole fibre over `(q u, η a)` (`slice_point`).

For the bijection read in two covers of an isomorphism `Φ` of `μΓRV[k]`, the slice gives two
weighted subrectangles with the same tensor when the residue degree is positive
(`slice_tens_eq`): the residue factors have the same class by the orientation of residue bijections
(`cls_res_eq_of_bijection`); the value factors are compared by the total weights of `Φ`
(`chart_weight_identity`) along `η`, up to the sign of the volume form, which the residue factor
absorbs (`[-1]` acts trivially on `K₊ μΓRES[m]`, `m > 0`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section FiberMoves

variable {F' T V : Type*} [Field F'] [AddCommGroup T] [Module F' T] [AddCommGroup V] [Module F' V]
  (v' : T →ₗ[F'] V) (G' : Submodule F' V)

theorem FiberFamily.move_eq_of {A : FiberFamily V} {L : (V ⧸ G') →ₗ[F'] v'.ker} {i : A.Tag}
    {y y' : Fin (A.height i) → T} {hy : v' ∘ y ∈ A.domain i} {hy' : v' ∘ y' ∈ A.domain i}
    (h : shear v' G' L ∘ y = y') : A.move v' G' L ⟨i, ⟨y, hy⟩⟩ = ⟨i, ⟨y', hy'⟩⟩ := by
  unfold FiberFamily.move
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))

/-- **A bijection of fibre families commuting with the shears is affine on an independent
fibre.** -/
theorem FiberFamily.affine_of_comm {A B : FiberFamily V} (e : A.Lift v' ≃ B.Lift v')
    (comm : ∀ L x, e (A.move v' G' L x) = B.move v' G' L (e x)) {i : A.Tag} {j : B.Tag}
    (x : Fin (A.height i) → T) (hx : v' ∘ x ∈ A.domain i) (y : Fin (B.height j) → T)
    (hy : v' ∘ y ∈ B.domain j) (hex : e ⟨i, ⟨x, hx⟩⟩ = ⟨j, ⟨y, hy⟩⟩)
    (ind : LinearIndependent F' (G'.mkQ ∘ v' ∘ x))
    (Am : Matrix (Fin (B.height j)) (Fin (A.height i)) F')
    (hA : ∀ a, G'.mkQ (v' (y a)) = ∑ b, Am a b • G'.mkQ (v' (x b)))
    (z : Fin (A.height i) → T) (hz : ∀ b, v' (z b) = 0) (hxz : v' ∘ (x + z) ∈ A.domain i)
    (hyz : v' ∘ (y + actRows Am z) ∈ B.domain j) :
    e ⟨i, ⟨x + z, hxz⟩⟩ = ⟨j, ⟨y + actRows Am z, hyz⟩⟩ := by
  have hvz : v' ∘ x = v' ∘ (x + z) := funext fun b => by
    simp only [Function.comp_apply, Pi.add_apply, map_add, hz b, add_zero]
  obtain ⟨L, hL⟩ := transitive_independent_fiber v' G' x (x + z) ind hvz
  have hshx : ∀ b, (L (G'.mkQ (v' (x b)))).val = z b := fun b => by
    have h := congrFun hL b
    rw [Function.comp_apply, shear_def] at h
    exact add_left_cancel (h.trans (Pi.add_apply x z b))
  have hshy : shear v' G' L ∘ y = y + actRows Am z := funext fun a => by
    rw [Function.comp_apply, shear_def, hA a, map_sum]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, hshx]
    rfl
  have h1 : A.move v' G' L ⟨i, ⟨x, hx⟩⟩ = ⟨i, ⟨x + z, hxz⟩⟩ := FiberFamily.move_eq_of v' G' hL
  have h2 : B.move v' G' L ⟨j, ⟨y, hy⟩⟩ = ⟨j, ⟨y + actRows Am z, hyz⟩⟩ :=
    FiberFamily.move_eq_of v' G' hshy
  rw [← h1, comm, hex, h2]

end FiberMoves

section Slices

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JG : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  {P : F → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)}

local instance wsliceAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

variable {k : ℕ} {I H : Type} [Finite I] [Finite H]
  (c : I → NormalRectangle (JG := JG) (G := G) O v hO.out P S k)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)) (hs : v.comp s = LinearMap.id)
  (d : H → NormalRectangle (JG := JG) (G := G) O v hO.out P S k)
  (f : (rvFamily c pull).Points ≃ (rvFamily d pull).Points)


/-- **A slice carries whole fibres onto whole fibres**: the point with unit coordinates `u` and
value coordinates `x` goes to a point with unit coordinates `w` and value coordinates over `b`
whenever `(v ∘ x, b)` and `(u, w)` are matched by the slice. -/
theorem slice_point (i : I) (j : H)
    (q : MatchingSlice (Fin (c i).r → Additive O.ValueGroupˣ) (Fin (d j).r → Additive O.ValueGroupˣ)
      (Fin (c i).m → Residue O) (Fin (d j).m → Residue O))
    (slice : ∀ a b, (a, b) ∈ q.values → ∀ u w, (u, w) ∈ q.residues ↔
      ((a, b), u, w) ∈ labelMatching c pull (linearValueSection v hv s hs) d f i j)
    (u : Fin (c i).m → v.ker) (hu : u ∈ (c i).units)
    (x : Fin (c i).r → Additive (PositiveRV O)) (hx : v ∘ x ∈ (c i).values)
    (b : Fin (d j).r → Additive O.ValueGroupˣ) (hb : b ∈ (d j).values)
    (w : Fin (d j).m → v.ker) (hw : w ∈ (d j).units)
    (hab : (v ∘ x, b) ∈ q.values)
    (huw : (kernelResidue v ∘ u, kernelResidue v ∘ w) ∈ q.residues) :
    ∃ (y : Fin (d j).r → Additive (PositiveRV O)) (hy : v ∘ y ∈ (d j).values), v ∘ y = b ∧
      f (pack c pull ⟨⟨i, ⟨u, hu⟩⟩, ⟨x, hx⟩⟩) = pack d pull ⟨⟨j, ⟨w, hw⟩⟩, ⟨y, hy⟩⟩ := by
  let a' : (fiberFamily c).Label := ⟨⟨i, ⟨u, hu⟩⟩, ⟨v ∘ x, hx⟩⟩
  let b' : (fiberFamily d).Label := ⟨⟨j, ⟨w, hw⟩⟩, ⟨b, hb⟩⟩
  have hkey : keyMatch c pull hv s hs d f a' b' := (slice _ _ hab _ _).mp huw
  have hwm := (keyMatch_iff c pull hv s hs d f a' b').mp hkey
  let t : (fiberFamily c).Lift (T := Additive (PositiveRV O)) v := ⟨⟨i, ⟨u, hu⟩⟩, ⟨x, hx⟩⟩
  have hlab : (fiberFamily d).label (T := Additive (PositiveRV O)) v (onFibers c pull d f t) = b' :=
    ((wholeMatch_iff _ _ _ _ _).mp hwm t).mp rfl
  have hf : f (pack c pull t) = pack d pull (onFibers c pull d f t) := by
    change f (fiberEquiv c pull t) = fiberEquiv d pull (onFibers c pull d f t)
    unfold onFibers
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  generalize onFibers c pull d f t = t' at hlab hf
  obtain ⟨⟨j', w'⟩, y⟩ := t'
  have htag : (⟨j', w'⟩ : (j : H) × (d j).units) = ⟨j, ⟨w, hw⟩⟩ := congrArg Sigma.fst hlab
  obtain ⟨rfl, hw'⟩ := Sigma.mk.inj_iff.mp htag
  obtain rfl : w' = ⟨w, hw⟩ := eq_of_heq hw'
  have hyb : v ∘ y.val = b := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp hlab).2)
  exact ⟨y.val, y.property, hyb, hf⟩

variable (graph : ∀ i j, isRVSet (canonicalStructure (L := J) O hO.out P) S
    (RVFamily.graphPiece _ _ f i j))
  (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (base : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).1 ∈ G)
  (qe : ∀ {N : Type} [Finite N] (φ : SortedFormula J F (FullRVVariables S N)),
    ∃ q : SortedFormula J F (FullRVVariables S N), q.IsQF ∧ ∀ x,
      q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)

include graph agrees units clamp powers base qe in
/-- **On an independent fibre the bijection is affine** in the additive coordinates of the
positive part of `RV`: if the values of `f(x)` are `A` times those of `x` modulo the base, then
`f(x + z) = f(x) + A z` for every `z` of trivial value (shear equivariance, as in the first
paper's comparison of fibres). -/
theorem slice_shear (i : I) (j : H) (u : Fin (c i).m → v.ker) (hu : u ∈ (c i).units)
    (x : Fin (c i).r → Additive (PositiveRV O)) (hx : v ∘ x ∈ (c i).values)
    (ind : LinearIndependent F (G.mkQ ∘ v ∘ x))
    (w : Fin (d j).m → v.ker) (hw : w ∈ (d j).units)
    (y : Fin (d j).r → Additive (PositiveRV O)) (hy : v ∘ y ∈ (d j).values)
    (hfx : f (pack c pull ⟨⟨i, ⟨u, hu⟩⟩, ⟨x, hx⟩⟩) = pack d pull ⟨⟨j, ⟨w, hw⟩⟩, ⟨y, hy⟩⟩)
    (Am : Matrix (Fin (d j).r) (Fin (c i).r) F)
    (hA : ∀ a, G.mkQ (v (y a)) = ∑ b, Am a b • G.mkQ (v (x b)))
    (z : Fin (c i).r → Additive (PositiveRV O)) (hz : ∀ b, v (z b) = 0) :
    ∃ (hxz : v ∘ (x + z) ∈ (c i).values) (hyz : v ∘ (y + actRows Am z) ∈ (d j).values),
      f (pack c pull ⟨⟨i, ⟨u, hu⟩⟩, ⟨x + z, hxz⟩⟩) =
        pack d pull ⟨⟨j, ⟨w, hw⟩⟩, ⟨y + actRows Am z, hyz⟩⟩ := by
  have hvz : v ∘ (x + z) = v ∘ x := funext fun b => by
    simp only [Function.comp_apply, Pi.add_apply, map_add, hz b, add_zero]
  have hxz : v ∘ (x + z) ∈ (c i).values := by rw [hvz]; exact hx
  let t : (fiberFamily c).Lift (T := Additive (PositiveRV O)) v := ⟨⟨i, ⟨u, hu⟩⟩, ⟨x, hx⟩⟩
  have hfib (t₀ : (fiberFamily c).Lift (T := Additive (PositiveRV O)) v) :
      f (pack c pull t₀) = pack d pull (onFibers c pull d f t₀) := by
    change f (fiberEquiv c pull t₀) = fiberEquiv d pull (onFibers c pull d f t₀)
    unfold onFibers
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hot : onFibers c pull d f t = ⟨⟨j, ⟨w, hw⟩⟩, ⟨y, hy⟩⟩ := by
    apply (fiberEquiv d pull).injective
    change pack d pull (onFibers c pull d f t) = pack d pull ⟨⟨j, ⟨w, hw⟩⟩, ⟨y, hy⟩⟩
    rw [← hfib t]
    exact hfx
  have hyz : v ∘ (y + actRows Am z) ∈ (d j).values := by
    have hvy : v ∘ (y + actRows Am z) = v ∘ y := funext fun a => by
      simp only [Function.comp_apply, Pi.add_apply, map_add, actRows, map_sum, map_smul, hz,
        smul_zero, Finset.sum_const_zero, add_zero]
    rw [hvy]
    exact hy
  have key0 := @FiberFamily.affine_of_comm F (Additive (PositiveRV O)) (Additive O.ValueGroupˣ)
    _ _ _ _ _ v G (fiberFamily c) (fiberFamily d)
  have key1 := key0 (onFibers c pull d f)
  have key2' := @key1 (onFibers_commutes c pull hv s hs d f graph g agrees units clamp powers base qe)
  have key3 := @key2' ⟨i, ⟨u, hu⟩⟩ ⟨j, ⟨w, hw⟩⟩ x hx y hy hot
  have key2 := key3 ind Am hA z hz hxz hyz
  refine ⟨hxz, hyz, ?_⟩
  rw [hfib, key2]

end Slices

section Weighted

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance wsliceAdditiveStructure' : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance wsliceSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem signedSet_mono {r : ℕ} {D D' : Set (Fin r → Additive O.ValueGroupˣ)} (h : D ⊆ D') :
    signedSet D ⊆ signedSet D' := Set.image_mono h

/-- **A weighted subrectangle**: a subrectangle of the normal rectangle with the restricted
volume form. -/
@[expose]
def WRect.sub {k : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (p : Subrectangle R.rect) : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k where
  rect := ⟨R.rect.m, R.rect.r, R.rect.degree, p.units, p.values, p.unitsDef, p.valuesDef⟩
  form := R.form
  form_def := by
    have h := R.form_def.inter ((signedSet_definable interpret p.valuesDef).preimage_comp
      (Fin.castSucc : Fin R.rect.r → Fin (R.rect.r + 1)))
    convert h using 1
    ext w
    constructor
    · rintro ⟨x, hx, hw⟩
      refine ⟨⟨⟨x.val, signedSet_mono p.valuesSub x.property⟩, hx, hw⟩, ?_⟩
      change Fin.init w ∈ signedSet p.values
      rw [← hx]
      exact x.property
    · rintro ⟨⟨x, hx, hw⟩, hmem⟩
      have hmem' : x.val ∈ signedSet p.values := by
        rw [hx]
        exact hmem
      exact ⟨⟨x.val, hmem'⟩, hx, hw⟩

omit [IsStrictOrderedRing F] in
/-- The product of the signed values of a point of a rectangle, read in a chart: the unit
coordinates contribute `1`. -/
theorem WChart.prod_sl (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
    {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
    {k : ℕ} {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    {X : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k} (g : WChart R X)
    {p : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O} (hp : p ∈ R.rect.points) :
    ∏ i, g.sl p i = ∏ j, signedLabel O hO.out (p (Sum.inr j)) := by
  unfold WChart.sl
  rw [Equiv.prod_comp R.canon.symm (fun c => signedLabel O hO.out (p c)), Fintype.prod_sum_type]
  have h1 : ∀ j, signedLabel O hO.out (p (Sum.inl j)) = 1 := fun j =>
    signedLabel_of_positiveResidue (unitSet_mem_positiveResidues hv hs hp.1 j)
  simp only [h1, Finset.prod_const_one, one_mul]

include interpret in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] in
/-- The positive signed points of a definable set of pairs of values. -/
theorem signed_paired_definable {r r' : ℕ}
    {Q : Set ((Fin r → Additive O.ValueGroupˣ) × (Fin r' → Additive O.ValueGroupˣ))}
    (dv : (G : Set (Additive O.ValueGroupˣ)).Definable JG (pairedSet Q)) :
    A.Definable JS (signInsert (fun _ => (1 : SignTypeˣ)) '' pairedSet Q) := by
  apply (interpret _).mpr
  intro b
  by_cases h : (fun _ => (1 : SignTypeˣ)) = b
  · subst h
    simpa [(signInsert_inj (V := Additive O.ValueGroupˣ) _).preimage_image] using dv
  · have e : signInsert b ⁻¹' (signInsert (fun _ => (1 : SignTypeˣ)) '' pairedSet Q) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, eq⟩ =>
        h (funext fun i => congrArg Prod.fst (congrFun eq i))
    rw [e]
    exact definable_empty

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem comp_positiveValueLabel_injective {r : ℕ} :
    Function.Injective fun a : Fin r → Additive O.ValueGroupˣ => positiveValueLabel O ∘ a :=
  fun _ _ h => funext fun i => positiveValueLabel_injective (congrFun h i)

/-- The signed first projections of a set of pairs of values. -/
@[expose]
def signedFst {r r' : ℕ}
    (Q : Set ((Fin r → Additive O.ValueGroupˣ) × (Fin r' → Additive O.ValueGroupˣ)))
    (a : {a // ∃ b, (a, b) ∈ Q}) : signedSet (Prod.fst '' Q) :=
  ⟨positiveValueLabel O ∘ a.val, a.val, a.property.elim fun b hb => ⟨(a.val, b), hb, rfl⟩, rfl⟩

/-- The signed second projections of a set of pairs of values. -/
@[expose]
def signedSnd {r r' : ℕ}
    (Q : Set ((Fin r → Additive O.ValueGroupˣ) × (Fin r' → Additive O.ValueGroupˣ)))
    (b : {b // ∃ a, (a, b) ∈ Q}) : signedSet (Prod.snd '' Q) :=
  ⟨positiveValueLabel O ∘ b.val, b.val, b.property.elim fun a ha => ⟨(a, b.val), ha, rfl⟩, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem signedFst_bijective {r r' : ℕ}
    (Q : Set ((Fin r → Additive O.ValueGroupˣ) × (Fin r' → Additive O.ValueGroupˣ))) :
    Function.Bijective (signedFst Q) := by
  refine ⟨fun a a' h => Subtype.ext (comp_positiveValueLabel_injective
    (congrArg Subtype.val h)), ?_⟩
  rintro ⟨_, _, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
  exact ⟨⟨a, b, hab⟩, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem signedSnd_bijective {r r' : ℕ}
    (Q : Set ((Fin r → Additive O.ValueGroupˣ) × (Fin r' → Additive O.ValueGroupˣ))) :
    Function.Bijective (signedSnd Q) := by
  refine ⟨fun a a' h => Subtype.ext (comp_positiveValueLabel_injective
    (congrArg Subtype.val h)), ?_⟩
  rintro ⟨_, _, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
  exact ⟨⟨b, a, hab⟩, rfl⟩

/-- **The value bijection of a slice, on signed values.** -/
@[expose]
def signedValueEquiv {r r' : ℕ}
    (Q : Set ((Fin r → Additive O.ValueGroupˣ) × (Fin r' → Additive O.ValueGroupˣ)))
    (η : {a // ∃ b, (a, b) ∈ Q} ≃ {b // ∃ a, (a, b) ∈ Q}) :
    signedSet (Prod.fst '' Q) ≃ signedSet (Prod.snd '' Q) :=
  (Equiv.ofBijective _ (signedFst_bijective Q)).symm.trans
    (η.trans (Equiv.ofBijective _ (signedSnd_bijective Q)))

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem signedValueEquiv_signedFst {r r' : ℕ}
    (Q : Set ((Fin r → Additive O.ValueGroupˣ) × (Fin r' → Additive O.ValueGroupˣ)))
    (η : {a // ∃ b, (a, b) ∈ Q} ≃ {b // ∃ a, (a, b) ∈ Q}) (a : {a // ∃ b, (a, b) ∈ Q}) :
    signedValueEquiv Q η (signedFst Q a) = signedSnd Q (η a) := by
  unfold signedValueEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply]
  have : (Equiv.ofBijective _ (signedFst_bijective Q)).symm (signedFst Q a) = a :=
    (Equiv.ofBijective _ (signedFst_bijective Q)).symm_apply_apply a
  rw [this]
  rfl

include interpret in
omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] in
theorem signedValueEquiv_graph {r r' : ℕ}
    {Q : Set ((Fin r → Additive O.ValueGroupˣ) × (Fin r' → Additive O.ValueGroupˣ))}
    (dv : (G : Set (Additive O.ValueGroupˣ)).Definable JG (pairedSet Q))
    (η : {a // ∃ b, (a, b) ∈ Q} ≃ {b // ∃ a, (a, b) ∈ Q})
    (hη : ∀ a b, (a.val, b.val) ∈ Q ↔ η a = b) :
    A.Definable JS {w : Fin r ⊕ Fin r' → SignedValueGroup O |
      ∃ x : signedSet (Prod.fst '' Q), x.val = w ∘ Sum.inl ∧
        (signedValueEquiv Q η x).val = w ∘ Sum.inr} := by
  convert signed_paired_definable interpret dv using 1
  ext w
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨a, rfl⟩ := (signedFst_bijective Q).2 x
    rw [signedValueEquiv_signedFst] at hy
    refine ⟨Sum.elim a.val (η a).val, ?_, ?_⟩
    · exact (hη a (η a)).mpr rfl
    · funext t
      rcases t with t | t
      · exact (congrFun hx t)
      · exact (congrFun hy t)
  · rintro ⟨z, hz, rfl⟩
    let a : {a // ∃ b, (a, b) ∈ Q} := ⟨z ∘ Sum.inl, z ∘ Sum.inr, hz⟩
    have hb : η a = ⟨z ∘ Sum.inr, z ∘ Sum.inl, hz⟩ := (hη a ⟨z ∘ Sum.inr, z ∘ Sum.inl, hz⟩).mp hz
    refine ⟨signedFst Q a, rfl, ?_⟩
    rw [signedValueEquiv_signedFst, hb]
    rfl

end Weighted

section SliceEquality

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance wsliceAdditiveStructure'' : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance wsliceSignedStructure' : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (Tsec : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => Tsec.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (omin : IsOMinimal (K := Residue O) J)
  (orient : HasPeterzilStarchenkoOrientation (k := Residue O) J)
  {Tg : Type*} [Semiring Tg]
  (res : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+* Tg)
  (val : (muGamma (J := JS) A F).Semiring →+* Tg)
  (balNeg : res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
      ⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩) =
    val ((muGamma (J := JS) A F).cls (minusOnePointGamma hmul)))

include laws sat hres trace cells smooth separate witness balNeg in
omit [Module F (Additive (PositiveRV O))] in
/-- **The residue factor of positive degree absorbs the sign of the volume form of the value
factor**: `[U] ⊗ [(Z, -τ)] = [U] ⊗ [(Z, τ)]` when `U` has positive degree. -/
theorem res_mul_val_neg {m : ℕ} (hm : 0 < m)
    (U : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj m) {h : ℕ}
    {Z : Set (Fin h → SignedValueGroup O)} (hZ : A.Definable JS Z) (τ : Z → SignedValueGroup O)
    (hτ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = τ x}) :
    res ((muGammaRES M₀ S).cls U) * val ((muGamma (J := JS) A F).cls (MuValueObject.single Z hZ
      (fun z => signElement O (-1) * τ z) (form_def_const_mul hmul hτ (gdef_neg_one hmul)))) =
    res ((muGammaRES M₀ S).cls U) * val ((muGamma (J := JS) A F).cls
      (MuValueObject.single Z hZ τ hτ)) := by
  rw [cls_single_const_mul hmul hZ τ hτ (gdef_neg_one hmul), map_mul, ← mul_assoc]
  have hpt : (muGamma (J := JS) A F).cls (MuValueObject.point (signElement O (-1))
      (gdef_neg_one hmul)) = (muGamma (J := JS) A F).cls (minusOnePointGamma hmul) := rfl
  rw [hpt, ← balNeg, ← map_mul]
  congr 2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [cls_res_mul_comm laws sat neg hres trace cells smooth Tsec separate witness]
  obtain ⟨W, hW⟩ := U
  exact cls_res_minusOne_mul_eq laws sat neg hres trace cells smooth Tsec separate witness W hW

variable (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  {k : ℕ} {X Y : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}
  {X' : Set (Fin X.arity → RV0 O)} {Y' : Set (Fin Y.arity → RV0 O)}

omit [IsStrictOrderedRing F] in
/-- **The value bijection of a matched slice preserves the total weights**, by the identity of
total weights of the isomorphism and of the charts at a point of the slice. -/
theorem slice_weight (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y')
    (i : Fin C.n) (j : Fin D.n)
    (q : MatchingSlice (Fin (C.family i).r → Additive O.ValueGroupˣ)
      (Fin (D.family j).r → Additive O.ValueGroupˣ) (Fin (C.family i).m → Residue O)
      (Fin (D.family j).m → Residue O))
    (slice : ∀ a b, (a, b) ∈ q.values → ∀ u w, (u, w) ∈ q.residues ↔
      ((a, b), u, w) ∈ labelMatching C.family pull (linearValueSection v hv s hs) D.family
        (coverMap Φ hΦ C D) i j)
    (x : signedSet (Prod.fst '' q.values)) :
    ((C.rect i).form x.val).2 = ((D.rect j).form (signedValueEquiv q.values q.valueMap x).val).2 *
      ((∏ t, x.val t)⁻¹ * ∏ t, (signedValueEquiv q.values q.valueMap x).val t).2 := by
  obtain ⟨⟨a₀, b₀⟩, h₀⟩ := q.values_nonempty
  obtain ⟨⟨u₀, w₀⟩, r₀⟩ := q.residues_nonempty
  have actual (u w) (h : (u, w) ∈ q.residues) :=
    matched_residues_in_units C.family pull hv s hs D.family (coverMap Φ hΦ C D) i j a₀ b₀ u w
      ((slice _ _ h₀ _ _).mp h)
  have inside (a b) (h : (a, b) ∈ q.values) :=
    matched_values_in_domains C.family pull hv s hs D.family (coverMap Φ hΦ C D) i j a b u₀ w₀
      ((slice _ _ h _ _).mp r₀)
  obtain ⟨a, rfl⟩ := (signedFst_bijective q.values).2 x
  rw [signedValueEquiv_signedFst]
  obtain ⟨l, hl, el⟩ := (actual u₀ w₀ r₀).1
  obtain ⟨rr, hrr, err⟩ := (actual u₀ w₀ r₀).2
  have hxa : v ∘ (s ∘ a.val) = a.val := by
    funext t
    exact LinearMap.congr_fun hs (a.val t)
  have hx' : v ∘ (s ∘ a.val) ∈ (C.family i).values := by
    rw [hxa]
    obtain ⟨b, hb⟩ := a.property
    exact (inside _ _ hb).1
  have hab : (v ∘ (s ∘ a.val), (q.valueMap a).val) ∈ q.values := by
    rw [hxa]
    exact (q.value_graph a (q.valueMap a)).mpr rfl
  have hbmem : (q.valueMap a).val ∈ (D.family j).values := (inside _ _ hab).2
  have huw : (kernelResidue v ∘ l, kernelResidue v ∘ rr) ∈ q.residues := by
    rw [el, err]
    exact r₀
  obtain ⟨y, hy, hyb, hfy⟩ := slice_point C.family pull hv s hs D.family (coverMap Φ hΦ C D) i j
    q slice l hl (s ∘ a.val) hx' (q.valueMap a).val hbmem rr hrr hab huw
  have hspec := (coverMap_spec Φ hΦ C D _ _).mp hfy
  have hwt := chart_weight_identity Φ (C.chart i) (D.chart j) _ _ hspec
  have hsrc : (C.rect i).formAt (pack C.family pull ⟨⟨i, ⟨l, hl⟩⟩, ⟨s ∘ a.val, hx'⟩⟩).2.val =
      (C.rect i).form (signedFst q.values a).val := by
    unfold WRect.formAt
    congr 1
    funext t
    change signedLabel O hO.out (codeTuple O (s ∘ a.val) t) = positiveValueLabel O (a.val t)
    rw [signedLabel_codeTuple v hv]
    exact congrArg (positiveValueLabel O) (congrFun hxa t)
  have htgt : (D.rect j).formAt (pack D.family pull ⟨⟨j, ⟨rr, hrr⟩⟩, ⟨y, hy⟩⟩).2.val =
      (D.rect j).form (signedSnd q.values (q.valueMap a)).val := by
    unfold WRect.formAt
    congr 1
    funext t
    change signedLabel O hO.out (codeTuple O y t) = positiveValueLabel O ((q.valueMap a).val t)
    rw [signedLabel_codeTuple v hv]
    exact congrArg (positiveValueLabel O) (congrFun hyb t)
  have hp1 := WChart.prod_sl hv hs (C.chart i)
    (pack C.family pull ⟨⟨i, ⟨l, hl⟩⟩, ⟨s ∘ a.val, hx'⟩⟩).2.property
  have hp2 := WChart.prod_sl hv hs (D.chart j)
    (pack D.family pull ⟨⟨j, ⟨rr, hrr⟩⟩, ⟨y, hy⟩⟩).2.property
  have hq1 : ∏ t, signedLabel O hO.out
      ((pack C.family pull ⟨⟨i, ⟨l, hl⟩⟩, ⟨s ∘ a.val, hx'⟩⟩).2.val (Sum.inr t)) =
      ∏ t, (signedFst q.values a).val t := by
    refine Finset.prod_congr rfl fun t _ => ?_
    change signedLabel O hO.out (codeTuple O (s ∘ a.val) t) = positiveValueLabel O (a.val t)
    rw [signedLabel_codeTuple v hv]
    exact congrArg (positiveValueLabel O) (congrFun hxa t)
  have hq2 : ∏ t, signedLabel O hO.out
      ((pack D.family pull ⟨⟨j, ⟨rr, hrr⟩⟩, ⟨y, hy⟩⟩).2.val (Sum.inr t)) =
      ∏ t, (signedSnd q.values (q.valueMap a)).val t := by
    refine Finset.prod_congr rfl fun t _ => ?_
    change signedLabel O hO.out (codeTuple O y t) = positiveValueLabel O ((q.valueMap a).val t)
    rw [signedLabel_codeTuple v hv]
    exact congrArg (positiveValueLabel O) (congrFun hyb t)
  rw [← hsrc, ← htgt, hwt]
  congr 2
  simp only [valueJacobian]
  rw [hp1, hp2]
  exact congrArg₂ (fun x y => x⁻¹ * y) hq1 hq2

include interpret affine laws sat hres trace cells smooth separate witness omin orient balNeg in
/-- **A matched slice of two covers of an isomorphism gives two weighted subrectangles with the
same tensor**, when the residue degree is positive. -/
theorem slice_tens_eq (Φ : X.Hom Y) (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y')
    (i : Fin C.n) (j : Fin D.n) (hm : 0 < (C.family i).m)
    (q : MatchingSlice (Fin (C.family i).r → Additive O.ValueGroupˣ)
      (Fin (D.family j).r → Additive O.ValueGroupˣ) (Fin (C.family i).m → Residue O)
      (Fin (D.family j).m → Residue O))
    (height : (C.family i).r = (D.family j).r)
    (dv : (G : Set (Additive O.ValueGroupˣ)).Definable JG (pairedSet q.values))
    (dr : isRVSet M₀ S (residueGraphCode q.residues))
    (slice : ∀ a b, (a, b) ∈ q.values → ∀ u w, (u, w) ∈ q.residues ↔
      ((a, b), u, w) ∈ labelMatching C.family pull (linearValueSection v hv s hs) D.family
        (coverMap Φ hΦ C D) i j) :
    ∃ (left : Subrectangle (C.family i)) (right : Subrectangle (D.family j)),
      ((C.rect i).sub interpret left).tens interpret hv hs res val =
        ((D.rect j).sub interpret right).tens interpret hv hs res val ∧
      (∀ u a, (u.val, a.val) ∈ left.labels ↔ ∃ w b, withinSlice C.family D.family i j q u a w b) ∧
      (∀ w b, (w.val, b.val) ∈ right.labels ↔ ∃ u a, withinSlice C.family D.family i j q u a w b) := by
  classical
  have sameM : (C.family i).m = (D.family j).m := by
    have h1 := (C.family i).degree
    have h2 := (D.family j).degree
    omega
  obtain ⟨⟨a₀, b₀⟩, h₀⟩ := q.values_nonempty
  obtain ⟨⟨u₀, w₀⟩, r₀⟩ := q.residues_nonempty
  have actual (u w) (h : (u, w) ∈ q.residues) :=
    matched_residues_in_units C.family pull hv s hs D.family (coverMap Φ hΦ C D) i j a₀ b₀ u w
      ((slice _ _ h₀ _ _).mp h)
  have inside (a b) (h : (a, b) ∈ q.values) :=
    matched_values_in_domains C.family pull hv s hs D.family (coverMap Φ hΦ C D) i j a b u₀ w₀
      ((slice _ _ h _ _).mp r₀)
  have eA := unitSet_match_projection hv s hs (C.family i).units {u | ∃ w, (u, w) ∈ q.residues}
    (fun x ⟨w, hw⟩ => (actual x w hw).1)
  have eB := unitSet_match_projection hv s hs (D.family j).units {w | ∃ u, (u, w) ∈ q.residues}
    (fun x ⟨u, hu⟩ => (actual u x hu).2)
  have iso := residueGraph_equivalent q.residues dr q.residueMap q.residue_graph
  rw [← eA, ← eB] at iso
  have hu := rv_equivalent_target_definable iso.symm
  have hw := rv_equivalent_target_definable iso
  let left : Subrectangle (C.family i) := ⟨_, _, hu, matchedDomain_definable dv,
    Set.inter_subset_left, fun _ ⟨⟨a, b⟩, h, e⟩ => e ▸ (inside a b h).1⟩
  let right : Subrectangle (D.family j) := ⟨_, _, hw, matchedRange_definable dv,
    Set.inter_subset_left, fun _ ⟨⟨a, b⟩, h, e⟩ => e ▸ (inside a b h).2⟩
  refine ⟨left, right, ?_, ?_, ?_⟩
  rotate_left
  · intro u a
    constructor
    · rintro ⟨⟨_, w, hw⟩, ⟨⟨a', b⟩, h, e⟩⟩
      have ab : (a.val, b) ∈ q.values := (show a' = a.val from e) ▸ h
      obtain ⟨r, hr, eq⟩ := (actual _ w hw).2
      exact ⟨⟨r, hr⟩, ⟨b, (inside _ _ ab).2⟩, ab, eq.symm ▸ hw⟩
    · rintro ⟨w, b, h, r⟩
      exact ⟨⟨u.property, _, r⟩, ⟨_, h, rfl⟩⟩
  · intro w b
    constructor
    · rintro ⟨⟨_, u, hu⟩, ⟨⟨a, b'⟩, h, e⟩⟩
      have ab : (a, b.val) ∈ q.values := (show b' = b.val from e) ▸ h
      obtain ⟨r, hr, eq⟩ := (actual u _ hu).1
      exact ⟨⟨r, hr⟩, ⟨a, (inside _ _ ab).1⟩, ab, eq.symm ▸ hu⟩
    · rintro ⟨u, a, h, r⟩
      exact ⟨⟨w.property, _, r⟩, ⟨_, h, rfl⟩⟩
  -- the tensors
  unfold WRect.tens
  have hres_eq : (muGammaRES M₀ S).cls (((C.rect i).sub interpret left).unitObj hv hs) =
      (muGammaRES M₀ S).cls (((D.rect j).sub interpret right).unitObj hv hs) := by
    obtain ⟨e, he⟩ := iso
    exact cls_res_eq_of_bijection_cast laws sat hres neg trace cells smooth Tsec separate witness
      omin orient sameM hm hu hw (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i)
      (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i) e he
  rw [hres_eq]
  let φ : (muGamma (J := JS) A F).Semiring →+ Tg :=
    (AddMonoidHom.mulLeft (res ((muGammaRES M₀ S).cls
      (((D.rect j).sub interpret right).unitObj hv hs)))).comp val.toAddMonoidHom
  have hEpos : ∀ y ∈ signedSet (Prod.snd '' q.values), ∀ t, (y t).1 = 1 := by
    rintro _ ⟨b, -, rfl⟩ t
    rfl
  have hweight := slice_weight hv hs pull Φ hΦ C D i j q slice
  have hneg : ∀ (Z : Set (Fin (D.family j).r → SignedValueGroup O)) (hZ : A.Definable JS Z)
      (hZE : Z ⊆ signedSet (Prod.snd '' q.values)),
      φ ((muGamma (J := JS) A F).cls (MuValueObject.single Z hZ
        (fun z => signElement O (-1) * (D.rect j).form (⟨z.val, hZE z.property⟩ :
          signedSet (Prod.snd '' q.values)).val)
        (form_def_const_mul hmul (form_def_restrict ((D.rect j).sub interpret right).form_def hZ hZE)
          (gdef_neg_one hmul)))) =
      φ ((muGamma (J := JS) A F).cls (MuValueObject.single Z hZ
        (fun z => (D.rect j).form (⟨z.val, hZE z.property⟩ :
          signedSet (Prod.snd '' q.values)).val)
        (form_def_restrict ((D.rect j).sub interpret right).form_def hZ hZE))) := by
    intro Z hZ hZE
    exact res_mul_val_neg hmul laws sat neg hres trace cells smooth Tsec separate witness res val
      balNeg (sameM ▸ hm) _ hZ _ _
  exact transfer_of_weights_cast hmul interpret affine height
    (signedSet_definable interpret (matchedDomain_definable dv))
    (signedSet_definable interpret (matchedRange_definable dv))
    (fun x => (C.rect i).form x.val) (fun y => (D.rect j).form y.val)
    ((C.rect i).sub interpret left).form_def ((D.rect j).sub interpret right).form_def
    (signedValueEquiv q.values q.valueMap)
    (signedValueEquiv_graph interpret dv q.valueMap q.value_graph) hEpos hweight φ hneg

end SliceEquality

end IntegrationTCVF.Section3
