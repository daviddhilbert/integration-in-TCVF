module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Group.Even

/-!
# The sign of the exchange of two blocks of coordinates

The exchange of the factors of a product of objects of degrees `k` and `l` permutes the
coordinates by the block exchange of `Fin (k + l)`; its sign is `(-1)^{kl}`
(`sign_blockSwap`). This is the Jacobian of the exchange in the paragraph after
Definition 3.14.
-/

public section

namespace IntegrationTCVF.Section3

open Equiv

/-- The exchange of the two blocks of coordinates of `Fin (k + l)`: a coordinate `j` of the second
factor of `Fin (l + k)` goes to the first block. As a permutation of `Fin (k + l)` it sends the
value `v` to `v + k` if `v < l` and to `v - l` otherwise. -/
@[expose]
def blockSwap (k l : ℕ) : Perm (Fin (k + l)) :=
  (finCongr (Nat.add_comm k l)).trans
    (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin l) (Fin k)).trans finSumFinEquiv))

theorem blockSwap_castAdd (k l : ℕ) (a : Fin l) :
    blockSwap k l ((finCongr (Nat.add_comm k l)).symm (Fin.castAdd k a)) = Fin.natAdd k a := by
  simp [blockSwap]

theorem blockSwap_natAdd (k l : ℕ) (b : Fin k) :
    blockSwap k l ((finCongr (Nat.add_comm k l)).symm (Fin.natAdd l b)) = Fin.castAdd l b := by
  simp [blockSwap]

theorem finRotate_val (m : ℕ) (x : Fin (m + 1)) :
    (finRotate (m + 1) x).val = (x.val + 1) % (m + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp
  · have : x.val ≠ m := fun he => h (Fin.ext he)
    rw [Nat.mod_eq_of_lt (by omega)]

theorem finRotate_pow_val (m j : ℕ) (i : Fin (m + 1)) :
    ((finRotate (m + 1) ^ j) i).val = (i.val + j) % (m + 1) := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, finRotate_val, ih, Nat.mod_add_mod, add_assoc]

theorem finRotate_pow_val' {n : ℕ} (hn : 0 < n) (j : ℕ) (i : Fin n) :
    ((finRotate n ^ j) i).val = (i.val + j) % n := by
  cases n with
  | zero => omega
  | succ m => exact finRotate_pow_val m j i

/-- The block exchange is the rotation by `k`. -/
theorem blockSwap_eq_pow (k l : ℕ) : blockSwap k l = (finRotate (k + l)) ^ k := by
  rcases Nat.eq_zero_or_pos (k + l) with h | h
  · ext i
    exact absurd i.isLt (by omega)
  ext i
  obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm k l)).symm.surjective i
  rw [finRotate_pow_val' h]
  induction j using Fin.addCases with
  | left a =>
    rw [blockSwap_castAdd]
    simp only [Fin.val_natAdd, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | right b =>
    rw [blockSwap_natAdd]
    simp only [Fin.val_castAdd, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    rw [show l + b.val + k = b.val + (k + l) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- The sign of the block exchange is `(-1)^{kl}`. -/
theorem sign_blockSwap (k l : ℕ) : Perm.sign (blockSwap k l) = (-1) ^ (k * l) := by
  rw [blockSwap_eq_pow, map_pow, sign_finRotate, ← pow_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [show (k + 1 + l - 1) * (k + 1) = (k + 1) * l + k * (k + 1) by
      rw [show k + 1 + l - 1 = k + l by omega]; ring, pow_add]
    rw [(Nat.even_mul_succ_self k).neg_one_pow, mul_one]

end IntegrationTCVF.Section3
