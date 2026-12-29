import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
An integral Milnor K₂ identity for the twisted Legendre curve.
The generators indexed by pairs with a zero entry are killed, solely to make
the symbol total as a function on a field.
-/

noncomputable section
namespace BoydK2

universe u v
variable {F : Type u} [Field F]

def gen (x y : F) : FreeAbelianGroup (F × F) := FreeAbelianGroup.of (x, y)

inductive Rel (F : Type u) [Field F] : FreeAbelianGroup (F × F) → Prop where
  | zeroL (t : F) : Rel F (gen 0 t)
  | zeroR (t : F) : Rel F (gen t 0)
  | mulL {x y : F} (z : F) (hx : x ≠ 0) (hy : y ≠ 0) :
      Rel F (gen (x*y) z - (gen x z + gen y z))
  | mulR (x : F) {y z : F} (hy : y ≠ 0) (hz : z ≠ 0) :
      Rel F (gen x (y*z) - (gen x y + gen x z))
  | stein (x : F) : Rel F (gen x (1-x))

def relations (F : Type u) [Field F] : AddSubgroup (FreeAbelianGroup (F × F)) :=
  AddSubgroup.closure {a | Rel F a}

abbrev K₂ (F : Type u) [Field F] := FreeAbelianGroup (F × F) ⧸ relations F

def symb (x y : F) : K₂ F := QuotientAddGroup.mk' (relations F) (gen x y)

theorem of_rel {a : FreeAbelianGroup (F × F)} (h : Rel F a) :
    QuotientAddGroup.mk' (relations F) a = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure h)

@[simp] theorem symb_zero_left (t : F) : symb 0 t = 0 := of_rel (.zeroL t)
@[simp] theorem symb_zero_right (t : F) : symb t 0 = 0 := of_rel (.zeroR t)
@[simp] theorem steinberg (x : F) : symb x (1-x) = 0 := of_rel (.stein x)

theorem mul_left {x y : F} (z : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    symb (x*y) z = symb x z + symb y z := by
  have h := of_rel (.mulL z hx hy)
  rw [map_sub, map_add, sub_eq_zero] at h
  exact h

theorem mul_right (x : F) {y z : F} (hy : y ≠ 0) (hz : z ≠ 0) :
    symb x (y*z) = symb x y + symb x z := by
  have h := of_rel (.mulR x hy hz)
  rw [map_sub, map_add, sub_eq_zero] at h
  exact h

@[simp] theorem symb_one_left (y : F) : symb 1 y = 0 := by
  have h := mul_left y one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact (left_eq_add.mp h)

@[simp] theorem symb_one_right (x : F) : symb x 1 = 0 := by
  have h := mul_right x one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact (left_eq_add.mp h)

theorem div_left {x y : F} (z : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    symb (x/y) z = symb x z - symb y z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← mul_left z (div_ne_zero hx hy) hy, div_mul_cancel₀ x hy]

theorem div_right (x : F) {y z : F} (hy : y ≠ 0) (hz : z ≠ 0) :
    symb x (y/z) = symb x y - symb x z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← mul_right x (div_ne_zero hy hz) hz, div_mul_cancel₀ y hz]

theorem sq_right (x y : F) (hy : y ≠ 0) :
    symb x (y^2) = symb x y + symb x y := by
  rw [sq, mul_right x hy hy]

theorem negative_one_2torsion (z : F) : symb (-1) z + symb (-1) z = 0 := by
  rw [← mul_left z (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)]
  simp

theorem signed_steinberg (z : F) (hz : z ≠ 0) :
    symb z (1+z) = symb (-1) (1+z) := by
  have h := steinberg (-z)
  rw [sub_neg_eq_add, show -z = (-1)*z by ring] at h
  rw [mul_left (1+z) (neg_ne_zero.mpr one_ne_zero) hz] at h
  exact add_left_cancel (h.trans (negative_one_2torsion _).symm)

end BoydK2
