import BoydCover.Laurent
import BoydCover.BoydIdentity

/-! Milnor symbol pullback including the sign terms. -/
noncomputable section
namespace MahlerTwist
open BoydK2
variable {F : Type*} [Field F]

theorem diagonal {a : F} (ha : a ≠ 0) : symb a a = symb a (-1) := by
  by_cases h : a = 1
  · simp [h]
  have hh : a-1 ≠ 0 := sub_ne_zero.mpr h
  have h₁ := steinberg (1/a)
  rw [div_left _ one_ne_zero ha, symb_one_left, zero_sub, neg_eq_zero,
    show 1-1/a = (a-1)/a by field_simp, div_right _ hh ha, sub_eq_zero] at h₁
  rw [← h₁, show a-1 = (-1)*(1-a) by ring,
      mul_right _ (neg_ne_zero.mpr one_ne_zero) (sub_ne_zero.mpr (Ne.symm h)),
      steinberg, add_zero]

theorem skew {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    symb x y = -symb y x := by
  have h := diagonal (mul_ne_zero hx hy)
  rw [mul_left _ hx hy,mul_left _ hx hy,mul_right _ hx hy,mul_right _ hx hy,
      diagonal hx,diagonal hy] at h
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (symb x (-1) + symb x y + (symb y x + symb y (-1))) -
        (symb x (-1) + symb y (-1)) := by abel
    _ = 0 := sub_eq_zero.mpr h

lemma torus_symbol {v w : F} (hv : v≠0) (hw : w≠0) :
    symb (v*w) (-(v/w)) = -(2 • symb v w) := by
  have hneg : (-1:F)≠0 := neg_ne_zero.mpr one_ne_zero
  have h2 : symb v (-1) + symb v (-1)=0 := by
    rw [skew hv hneg,← neg_add,negative_one_2torsion,neg_zero]
  rw [show -(v/w)=(-1)*(v/w) by ring,mul_left _ hv hw,
    mul_right _ hneg (div_ne_zero hv hw),mul_right _ hneg (div_ne_zero hv hw),
    div_right _ hv hw,div_right _ hv hw,diagonal hv,diagonal hw,skew hw hv]
  calc
    _ = symb v (-1)+symb v (-1) - (symb v w+symb v w) := by abel
    _ = _ := by rw [h2,zero_sub,two_nsmul]

theorem symbol_pullback {u x y : F} (h : Good u x y) :
    symb (R u x y) (S u x y) = -(2 • alpha u x y) := by
  unfold R S
  rw [torus_symbol h.nzvw.1 h.nzvw.2]
  unfold v w alpha
  rw [two_nsmul,two_nsmul,add_add_add_comm _ (symb (-1) _),negative_one_2torsion,add_zero]

end MahlerTwist
end
