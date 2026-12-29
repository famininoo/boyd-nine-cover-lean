import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Arithmetic of the rational points on the degree-nine cover. The two
finite Thue lists are explicit hypotheses, corresponding to Hoshi's Table 1. -/
namespace BoydBelyi

variable {A B C k : ℤ}

def cubic (x y : ℤ) : ℤ := x^3-3*x*y^2-y^3

structure HoshiTable : Prop where
  one : ∀ x y : ℤ, x*y*(x+y) ≠ 0 → cubic x y = 1 →
    (x=2 ∧ y=1) ∨ (x=1 ∧ y= -3) ∨ (x= -3 ∧ y=2)
  three : ∀ x y : ℤ, x*y*(x+y) ≠ 0 → cubic x y = 3 →
    (x= -1 ∧ y= -1) ∨ (x= -1 ∧ y=2) ∨ (x=2 ∧ y= -1)

theorem ordinate_dvd (h : B^2=A^3+9*A^2*C^2-27*C^6)
    (hg : k*B^3=27*A^3*(A+2*C^2)*C) (hc : IsCoprime B C) :
    B^2 ∣ 243 := by
  have h1 : IsCoprime B (A+2*C^2) := by
    have hh : IsCoprime B (-(C^6)+B*B) := hc.pow_right.neg_right.add_mul_left_right B
    rw [show -(C^6)+B*B=(A+2*C^2)*(A^2+7*A*C^2-14*C^4) by
      linear_combination h] at hh
    exact hh.of_mul_right_left
  have hd : B ∣ 3*A := by
    apply (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    apply (IsCoprime.mul_right h1 hc).pow_left.dvd_of_dvd_mul_right
    rw [show (3*A)^3*((A+2*C^2)*C)=k*B^3 by rw [hg]; ring]
    exact dvd_mul_left _ _
  have hsq : B^2 ∣ (3*A)^2 := pow_dvd_pow_of_dvd hd 2
  apply (show IsCoprime (B^2) (C^6) from hc.pow).dvd_of_dvd_mul_right
  rw [show 243*C^6=(3*A)^2*(A+9*C^2)-9*B^2 by linear_combination 9*h]
  exact dvd_sub (dvd_mul_of_dvd_left hsq _) (dvd_mul_left _ _)

theorem possible_ordinate (hb : B^2 ∣ 243) :
    B=1 ∨ B= -1 ∨ B=3 ∨ B= -3 ∨ B=9 ∨ B= -9 := by
  obtain ⟨d,hd⟩ := hb
  have hh := congrArg Int.natAbs hd
  rw [Int.natAbs_mul,Int.natAbs_pow] at hh
  have hv : B.natAbs^2 ∣ 243 := ⟨_,hh⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 243) hv
  have hl : B.natAbs < 16 := by nlinarith
  have hf : ∀ i : Fin 16, i.val^2 ∣ 243 → i.val=1 ∨ i.val=3 ∨ i.val=9 := by decide
  have : B.natAbs=1 ∨ B.natAbs=3 ∨ B.natAbs=9 := hf ⟨_,hl⟩ hv
  omega

theorem ordinate_cases (h : B^2=A^3+9*A^2*C^2-27*C^6)
    (hg : k*B^3=27*A^3*(A+2*C^2)*C) (hc : IsCoprime B C) :
    (B=1 ∨ B= -1) ∨ ((B=9 ∨ B= -9) ∧ 3 ∣ A) := by
  have hb := possible_ordinate (ordinate_dvd h hg hc)
  by_cases ht : B=1 ∨ B= -1
  · exact Or.inl ht
  have he : 3 ∣ B := by omega
  have hA : 3 ∣ A := by
    apply @Int.Prime.dvd_pow' _ 3 _ Nat.prime_three
    rw [show A^3=B*B+3*(9*C^6-3*A^2*C^2) by linear_combination -h]
    exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hA
  have hv : 27 ∣ B^2 := by
    refine ⟨d^3+3*d^2*C^2-C^6,?_⟩
    rw [h,hd]
    ring
  have h9 : B=9 ∨ B= -9 := by
    by_contra hh
    have : B=3 ∨ B= -3 := by omega
    rcases this with rfl|rfl <;> norm_num at hv
  exact Or.inr ⟨h9,⟨d,hd⟩⟩

private theorem cube_bounds {y : ℤ} (hy : y ≤ -2) : y^3 ≤ -8 := by
  have ht : 4 ≤ y^2 := by nlinarith
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show y+2 ≤ 0 by omega) (show 0≤y^2-4 by omega)]

theorem thue_one (H : HoshiTable) (hc : 0 < C)
    (h : cubic (A+3*C^2) (-(3*C^2)) = 1) : C=1 ∧ A= -2 := by
  have hp : 1 ≤ C^2 := by nlinarith
  have hy : -(3*C^2) ≤ -3 := by omega
  have hn : (A+3*C^2)*(-(3*C^2))*((A+3*C^2)+(-(3*C^2))) ≠ 0 := by
    intro he
    rcases mul_eq_zero.mp he with h0|h0
    · rcases mul_eq_zero.mp h0 with h0|h0
      · rw [h0] at h
        unfold cubic at h
        nlinarith only [h,cube_bounds (show -(3*C^2)≤ -2 by omega)]
      · omega
    · rw [eq_neg_of_add_eq_zero_left h0] at h
      unfold cubic at h
      nlinarith only [h,cube_bounds (show -(3*C^2)≤ -2 by omega)]
  have hh := H.one _ _ hn h
  have h1 : C^2=1 ∧ A= -2 := by omega
  exact ⟨by nlinarith [h1.1],h1.2⟩

theorem thue_three (H : HoshiTable) (hc : 0 < C)
    (h : cubic (A+C^2) (-(C^2)) = 3) : C=1 ∧ (A= -2 ∨ A=1) := by
  have hp : 1 ≤ C^2 := by nlinarith
  by_cases h1 : C=1
  · rw [h1] at h
    norm_num at h
    have hn : (A+1)*(-1)*((A+1)+(-1)) ≠ 0 := by
      intro he
      have ha : A= -1 ∨ A=0 := by simp only [mul_eq_zero] at he; omega
      rcases ha with rfl|rfl <;> norm_num [cubic] at h
    have hh := H.three _ _ hn h
    exact ⟨h1,by omega⟩
  have hy : -(C^2) ≤ -2 := by nlinarith [show 2 ≤ C by omega]
  have hn : (A+C^2)*(-(C^2))*((A+C^2)+(-(C^2))) ≠ 0 := by
    intro he
    rcases mul_eq_zero.mp he with h0|h0
    · rcases mul_eq_zero.mp h0 with h0|h0
      · rw [h0] at h
        unfold cubic at h
        nlinarith only [h,cube_bounds hy]
      · omega
    · rw [eq_neg_of_add_eq_zero_left h0] at h
      unfold cubic at h
      nlinarith only [h,cube_bounds hy]
  have hh := H.three _ _ hn h
  omega

theorem exceptional (H : HoshiTable) (hk : 5 ≤ k) (hc : 0 < C)
    (h : B^2=A^3+9*A^2*C^2-27*C^6)
    (hg : k*B^3=27*A^3*(A+2*C^2)*C) (hgcd : IsCoprime B C) :
    k=5 ∨ k=32 := by
  rcases ordinate_cases h hg hgcd with hb|⟨hb, D, hd⟩
  · have hf : cubic (A+3*C^2) (-(3*C^2)) = 1 := by
      unfold cubic
      rcases hb with rfl|rfl <;> linear_combination -h
    obtain ⟨rfl,rfl⟩ := thue_one H hc hf
    rcases hb with rfl|rfl <;> norm_num at hg <;> omega
  · have hf : cubic (D+C^2) (-(C^2)) = 3 := by
      unfold cubic
      apply mul_left_cancel₀ (by norm_num : (27:ℤ)≠0)
      rw [hd] at h
      rcases hb with rfl|rfl <;> linear_combination -h
    obtain ⟨rfl,hD⟩ := thue_three H hc hf
    rw [hd] at hg
    rcases hD with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at hg <;> omega

end BoydBelyi
