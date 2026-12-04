module

public import TCVFSection3.ProductLevels
public import TCVFSection3.DoublyBounded
public import TCVFSection3.LevelPlusGraded

/-!
# The homogeneous parts of `K₊ μΓRV[*]`, `K₊ μΓRES[*]` and `K₊ μΓRV^db[*]`

The products of objects of `μΓRV` are compatible with isomorphisms, cuts, empty objects, units and
the product relation in the Grothendieck semigroups `K₊ μΓRV[k]`
(`muGammaRVPlusProducts`, a `GradedScissors.PlusProducts`), and so are those of every full
subcategory of `μΓRV` that is closed under products and restrictions to definable subsets and
contains the point with the volume form `1` (`muGammaRVFullPlusProducts`). This covers `μΓRES`
and `μΓRV^db` (`muGammaRESPlusProducts`, `muGammaRVdbPlusProducts`). So by module
`LevelPlusGraded` the semirings `K₊ μΓRV[*]`, `K₊ μΓRES[*]` and `K₊ μΓRV^db[*]` are graded
semirings, internal direct sums of their homogeneous parts, and the homogeneous part of degree `k`
is the Grothendieck semigroup of the category in degree `k`.

The proofs are those of module `ProductLevels`, with the semigroups `K₊ C[k]` in place of the
groups `K C[k]`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := L) O hO.out P))
  (sat : RVCountableSaturation S)
include laws sat

omit laws sat in
/-- In `μΓRV`, an object moved to an equal degree is isomorphic to every object to which the
object with its label composed with the cast is isomorphic. -/
theorem iso_objCast_muGammaRV {m n : ℕ} (h : m = n) (W : (muGammaRV M₀ S).Obj m)
    (V : (muGammaRV M₀ S).Obj n) (hW : (W.relabel (finCongr h)).Isomorphic V) :
    (muGammaRV M₀ S).Iso (GradedScissors.objCast h W) V := by
  subst h
  exact hW

/-- The products of `μΓRV`, for the semigroups `K₊ μΓRV[k]`. -/
@[expose]
def muGammaRVPlusProducts : (muGammaRV M₀ S).PlusProducts where
  prod U V := U.prod V
  isProduct U V := MuGammaRVObject.isomorphic_refl laws sat (U.prod V)
  unit := onePoint
  isUnit := onePoint_isUnit
  iso_left V h := by
    obtain ⟨F⟩ := h
    obtain ⟨G⟩ := MuGammaRVObject.isomorphic_refl laws sat V
    exact GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F G)
  iso_right {k l} U {V V'} h := by
    obtain ⟨F⟩ := MuGammaRVObject.isomorphic_refl laws sat U
    obtain ⟨G⟩ := h
    exact GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F G)
  cut_left {k l U U₁ U₂} V h := by
    obtain ⟨A, B, hA, hB, hAU, hBU, hAB, hcover, ⟨F⟩, ⟨G⟩⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat V
    have hcut := MuGammaRVObject.isCut_prod_left laws sat U V A B hA hB hAU hBU hAB hcover
    have h1 : (muGammaRV M₀ S).lpcls ((U.restrict A hA hAU).prod V) =
        (muGammaRV M₀ S).lpcls (U₁.prod V) :=
      GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : (muGammaRV M₀ S).lpcls ((U.restrict B hB hBU).prod V) =
        (muGammaRV M₀ S).lpcls (U₂.prod V) :=
      GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat G I)
    exact (GradedScissors.lpcls_eq_add hcut).trans (by rw [h1, h2])
  cut_right {k l} U {V V₁ V₂} h := by
    obtain ⟨A, B, hA, hB, hAV, hBV, hAB, hcover, ⟨F⟩, ⟨G⟩⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat U
    have hcut := MuGammaRVObject.isCut_prod_right laws sat U V A B hA hB hAV hBV hAB hcover
    have h1 : (muGammaRV M₀ S).lpcls (U.prod (V.restrict A hA hAV)) =
        (muGammaRV M₀ S).lpcls (U.prod V₁) :=
      GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat I F)
    have h2 : (muGammaRV M₀ S).lpcls (U.prod (V.restrict B hB hBV)) =
        (muGammaRV M₀ S).lpcls (U.prod V₂) :=
      GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat I G)
    exact (GradedScissors.lpcls_eq_add hcut).trans (by rw [h1, h2])
  empty_left V h := GradedScissors.lpcls_eq_zero (MuGammaRVObject.prod_carrier_eq_empty_left V h)
  empty_right {k l} U {V} h :=
    GradedScissors.lpcls_eq_zero (MuGammaRVObject.prod_carrier_eq_empty_right U h)
  unit_left {l E} V hE := by
    obtain ⟨F⟩ := MuGammaRVObject.isomorphic_onePoint laws sat hE
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat V
    have h1 : (muGammaRV M₀ S).Iso (GradedScissors.objCast (Nat.zero_add l) (E.prod V))
        (GradedScissors.objCast (Nat.zero_add l) (onePoint.prod V)) :=
      GradedScissors.iso_objCast (C := muGammaRV M₀ S) _
        (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : (muGammaRV M₀ S).Iso (GradedScissors.objCast (Nat.zero_add l) (onePoint.prod V)) V :=
      iso_objCast_muGammaRV _ _ V (MuGammaRVObject.isomorphic_onePoint_prod laws sat V)
    exact (GradedScissors.lpcls_eq_of_iso h1).trans (GradedScissors.lpcls_eq_of_iso h2)
  unit_right {k} U :=
    GradedScissors.lpcls_eq_of_iso
      (iso_objCast_muGammaRV _ _ U (MuGammaRVObject.isomorphic_prod_onePoint laws sat U))
  assoc {k l m U V W} X h := by
    obtain ⟨F⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat X
    have h1 : (muGammaRV M₀ S).Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ((U.prod V).prod X))
        (GradedScissors.objCast (Nat.add_assoc k l m) (W.prod X)) :=
      GradedScissors.iso_objCast (C := muGammaRV M₀ S) _
        (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : (muGammaRV M₀ S).Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ((U.prod V).prod X)) (U.prod (V.prod X)) :=
      iso_objCast_muGammaRV _ _ _ (MuGammaRVObject.isomorphic_prod_assoc laws sat U V X)
    exact (GradedScissors.lpcls_eq_of_iso h1).symm.trans (GradedScissors.lpcls_eq_of_iso h2)

/-- The products of a full subcategory of `μΓRV` that is closed under products and restrictions to
definable subsets and contains the point with the volume form `1`, for the semigroups `K₊`. -/
@[expose]
def muGammaRVFullPlusProducts
    (Q : ∀ {k : ℕ}, MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S k → Prop)
    (hprod : ∀ {k l : ℕ} {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l},
      Q U → Q V → Q (U.prod V))
    (hres : ∀ {k : ℕ} {U : MuGammaRVObject M₀ S k} (A : Set (Fin U.arity → RV0 O))
      (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier), Q U → Q (U.restrict A hA hAU))
    (hone : Q (onePoint (S := S))) : ((muGammaRV M₀ S).full Q).PlusProducts where
  prod U V := ⟨U.1.prod V.1, hprod U.2 V.2⟩
  isProduct U V := MuGammaRVObject.isomorphic_refl laws sat (U.1.prod V.1)
  unit := ⟨onePoint, hone⟩
  isUnit := onePoint_isUnit
  iso_left V h := by
    obtain ⟨F⟩ := h
    obtain ⟨G⟩ := MuGammaRVObject.isomorphic_refl laws sat V.1
    exact GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F G)
  iso_right {k l} U {V V'} h := by
    obtain ⟨F⟩ := MuGammaRVObject.isomorphic_refl laws sat U.1
    obtain ⟨G⟩ := h
    exact GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F G)
  cut_left {k l U U₁ U₂} V h := by
    obtain ⟨A, B, hA, hB, hAU, hBU, hAB, hcover, ⟨F⟩, ⟨G⟩⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat V.1
    let C := (muGammaRV M₀ S).full Q
    let UA : C.Obj (k + l) := ⟨(U.1.restrict A hA hAU).prod V.1, hprod (hres A hA hAU U.2) V.2⟩
    let UB : C.Obj (k + l) := ⟨(U.1.restrict B hB hBU).prod V.1, hprod (hres B hB hBU U.2) V.2⟩
    have hcut : C.IsCut ⟨U.1.prod V.1, hprod U.2 V.2⟩ UA UB :=
      MuGammaRVObject.isCut_prod_left laws sat U.1 V.1 A B hA hB hAU hBU hAB hcover
    have h1 : C.lpcls UA = C.lpcls (⟨U₁.1.prod V.1, hprod U₁.2 V.2⟩ : C.Obj (k + l)) :=
      GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : C.lpcls UB = C.lpcls (⟨U₂.1.prod V.1, hprod U₂.2 V.2⟩ : C.Obj (k + l)) :=
      GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat G I)
    exact (GradedScissors.lpcls_eq_add hcut).trans (by rw [h1, h2])
  cut_right {k l} U {V V₁ V₂} h := by
    obtain ⟨A, B, hA, hB, hAV, hBV, hAB, hcover, ⟨F⟩, ⟨G⟩⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat U.1
    let C := (muGammaRV M₀ S).full Q
    let VA : C.Obj (k + l) := ⟨U.1.prod (V.1.restrict A hA hAV), hprod U.2 (hres A hA hAV V.2)⟩
    let VB : C.Obj (k + l) := ⟨U.1.prod (V.1.restrict B hB hBV), hprod U.2 (hres B hB hBV V.2)⟩
    have hcut : C.IsCut ⟨U.1.prod V.1, hprod U.2 V.2⟩ VA VB :=
      MuGammaRVObject.isCut_prod_right laws sat U.1 V.1 A B hA hB hAV hBV hAB hcover
    have h1 : C.lpcls VA = C.lpcls (⟨U.1.prod V₁.1, hprod U.2 V₁.2⟩ : C.Obj (k + l)) :=
      GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat I F)
    have h2 : C.lpcls VB = C.lpcls (⟨U.1.prod V₂.1, hprod U.2 V₂.2⟩ : C.Obj (k + l)) :=
      GradedScissors.lpcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat I G)
    exact (GradedScissors.lpcls_eq_add hcut).trans (by rw [h1, h2])
  empty_left V h :=
    GradedScissors.lpcls_eq_zero (MuGammaRVObject.prod_carrier_eq_empty_left V.1 h)
  empty_right {k l} U {V} h :=
    GradedScissors.lpcls_eq_zero (MuGammaRVObject.prod_carrier_eq_empty_right U.1 h)
  unit_left {l E} V hE := by
    let C := (muGammaRV M₀ S).full Q
    obtain ⟨F⟩ := MuGammaRVObject.isomorphic_onePoint laws sat hE
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat V.1
    have h1 : C.Iso (GradedScissors.objCast (Nat.zero_add l) ⟨E.1.prod V.1, hprod E.2 V.2⟩)
        (GradedScissors.objCast (Nat.zero_add l) ⟨onePoint.prod V.1, hprod hone V.2⟩) :=
      GradedScissors.iso_objCast (C := C) _ (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : C.Iso (GradedScissors.objCast (Nat.zero_add l) ⟨onePoint.prod V.1, hprod hone V.2⟩)
        V :=
      iso_objCast_full Q _ ⟨onePoint.prod V.1, hprod hone V.2⟩ V
        (MuGammaRVObject.isomorphic_onePoint_prod laws sat V.1)
    exact (GradedScissors.lpcls_eq_of_iso h1).trans (GradedScissors.lpcls_eq_of_iso h2)
  unit_right {k} U :=
    GradedScissors.lpcls_eq_of_iso (iso_objCast_full Q _ ⟨U.1.prod onePoint, hprod U.2 hone⟩ U
      (MuGammaRVObject.isomorphic_prod_onePoint laws sat U.1))
  assoc {k l m U V W} X h := by
    let C := (muGammaRV M₀ S).full Q
    obtain ⟨F⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat X.1
    have h1 : C.Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩)
        (GradedScissors.objCast (Nat.add_assoc k l m) ⟨W.1.prod X.1, hprod W.2 X.2⟩) :=
      GradedScissors.iso_objCast (C := C) _ (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : C.Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩)
        ⟨U.1.prod (V.1.prod X.1), hprod U.2 (hprod V.2 X.2)⟩ :=
      iso_objCast_full Q _ ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩
        ⟨U.1.prod (V.1.prod X.1), hprod U.2 (hprod V.2 X.2)⟩
        (MuGammaRVObject.isomorphic_prod_assoc laws sat U.1 V.1 X.1)
    exact (GradedScissors.lpcls_eq_of_iso h1).symm.trans (GradedScissors.lpcls_eq_of_iso h2)

/-- The products of `μΓRES`, for the semigroups `K₊ μΓRES[k]`. -/
@[expose]
def muGammaRESPlusProducts : (muGammaRES M₀ S).PlusProducts :=
  muGammaRVFullPlusProducts laws sat (fun U => U.IsResidue)
    (fun hU hV => MuGammaRVObject.prod_isResidue hU hV)
    (fun A hA hAU hU => MuGammaRVObject.restrict_isResidue hU A hA hAU) onePoint_isResidue

/-- The products of `μΓRV^db`, for the semigroups `K₊ μΓRV^db[k]`. -/
@[expose]
def muGammaRVdbPlusProducts : (muGammaRVdb M₀ S).PlusProducts :=
  muGammaRVFullPlusProducts laws sat (fun U => MuGammaRVObject.IsDoublyBounded U)
    (fun hU hV => MuGammaRVObject.prod_isDoublyBounded hU hV)
    (fun A hA hAU hU => MuGammaRVObject.restrict_isDoublyBounded hU A hA hAU)
    (MuGammaRVObject.isDoublyBounded_of_degree_zero _)

end Canonical

end IntegrationTCVF.Section3
