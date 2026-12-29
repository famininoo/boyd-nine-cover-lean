import BoydCover.Cyclo
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The degree-nine map for arbitrary rational parameters, including
the nonsquare integral arguments of the square-root family. -/
namespace Wide

def fibre (m x : ℚ) := m*(x^3+9*x^2-27)^3 = 729*x^6*(x+2)^2

def F (a c : ℤ) := a^3+9*a^2*c-27*c^3
def V (d c : ℤ) := d^3+3*d^2*c-c^3
def R (a c : ℤ) := (a+2*c)^2*c

variable {m x : ℚ} {a c d n s b t : ℤ}

lemma homogeneous (h : fibre m x) :
    m.num*(F x.num x.den)^3=(m.den:ℤ)*(9*x.num^2)^3*R x.num x.den := by
  have hx : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have hm : (m.den:ℚ)≠0 := by exact_mod_cast m.den_ne_zero
  unfold fibre at h
  rw [← Rat.num_div_den x,← Rat.num_div_den m] at h
  field_simp at h
  unfold F R
  apply Int.cast_injective (α:=ℚ)
  push_cast
  linear_combination h

lemma extra (hc : IsCoprime a c) : IsCoprime (F a c) (R a c) := by
  have hfc : IsCoprime (F a c) c := by
    rw [show F a c=a^3+c*(9*a^2-27*c^2) by unfold F;ring]
    exact hc.pow_left.add_mul_left_left _
  have he : IsCoprime (a+2*c) c := hc.add_mul_right_left 2
  have h1 := (he.pow_right (n:=3)).add_mul_left_right (a^2+7*a*c-14*c^2)
  rw [show c^3+(a+2*c)*(a^2+7*a*c-14*c^2)=F a c by unfold F;ring] at h1
  exact h1.symm.pow_right.mul_right hfc

lemma three_prime : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three

lemma nonmult (hc : IsCoprime a c) (ha : ¬3∣a) :
    IsCoprime (F a c) (9*a^2) ∧ ¬3∣F a c := by
  have h3a := three_prime.coprime_iff_not_dvd.mpr ha
  have h3 : IsCoprime 3 (F a c) := by
    rw [show F a c=a^3+3*(3*a^2*c-9*c^3) by unfold F;ring]
    exact h3a.pow_right.add_mul_left_right _
  have ha' : IsCoprime a (F a c) := by
    rw [show F a c= -((3*c)^3)+a*(a^2+9*a*c) by unfold F;ring]
    exact (h3a.symm.mul_right hc).pow_right.neg_right.add_mul_left_right _
  rw [show (9:ℤ)=3^2 by decide]
  exact ⟨h3.symm.pow_right.mul_right ha'.symm.pow_right,
    three_prime.coprime_iff_not_dvd.mp h3⟩

lemma f_v (d c : ℤ) : F (3*d) c = 27*V d c := by unfold F V;ring

lemma v_d (hc : IsCoprime (3*d) c) : IsCoprime (V d c) d := by
  rw [show V d c= -(c^3)+d*(d^2+3*d*c) by unfold V;ring]
  exact (hc.of_mul_left_right.pow_right.neg_right.add_mul_left_right _).symm

lemma divide27 (he : n*F (3*d) c ^ 3=s*(9*(3*d)^2)^3*R (3*d) c) :
    n*V d c^3=s*(3*d^2)^3*R (3*d) c := by
  rw [f_v] at he
  apply mul_left_cancel₀ (by decide : (19683:ℤ)≠0)
  linear_combination he

set_option maxHeartbeats 600000 in
private lemma no_nine (x y : ZMod 9) (hy : 3*y≠0) (hx : x^3+3*x^2*y-y^3=0) : False := by
  revert x y
  decide

lemma no_extra_three (hc : IsCoprime (3*d) c) : ¬9∣V d c := by
  intro he
  have hc3 := three_prime.coprime_iff_not_dvd.mp hc.of_mul_left_left
  have hc' : 3*(c:ZMod 9)≠0 := by
    intro hz
    have hd : 9∣3*c := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast;exact hz
    omega
  apply no_nine d c hc'
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr he
  unfold V at hz
  push_cast at hz
  exact hz

lemma normalized (hc : IsCoprime a c) (he : n*F a c ^ 3=s*(9*a^2)^3*R a c) :
    ∃ b t : ℤ, IsCoprime b t ∧ ¬3∣b ∧ b∣F a c ∧ n*b^3=s*t^3*R a c := by
  by_cases ha : 3∣a
  · obtain ⟨d,rfl⟩ := ha
    have hh := divide27 he
    have h1 := v_d hc
    have h2 := no_extra_three hc
    by_cases h : 3∣V d c
    · obtain ⟨b,hb⟩ := h
      rw [hb] at h1 hh
      refine ⟨b,d^2,h1.of_mul_left_right.pow_right,by omega,?_,?_⟩
      · rw [f_v,hb]
        exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · apply mul_left_cancel₀ (by decide : (27:ℤ)≠0)
        linear_combination hh
    · refine ⟨V d c,3*d^2,?_,h,?_,hh⟩
      · exact (three_prime.coprime_iff_not_dvd.mpr h).symm.mul_right h1.pow_right
      · rw [f_v];exact dvd_mul_left _ _
  · obtain ⟨h1,h2⟩ := nonmult hc ha
    exact ⟨F a c,9*a^2,h1,h2,dvd_refl _,he⟩

lemma denominator (h : fibre m x) :
    ∃ b : ℤ, m.den=b.natAbs^3 ∧ ¬3∣b ∧ b∣F x.num x.den := by
  obtain ⟨b,t,ht,hb3,hb,he⟩ := normalized x.isCoprime_num_den (homogeneous h)
  have hr : IsCoprime b (R x.num x.den) := by
    obtain ⟨z,hz⟩ := hb
    have hx := extra x.isCoprime_num_den
    rw [hz] at hx
    exact hx.of_mul_left_left
  have hd : (m.den:ℤ)∣b^3 := m.isCoprime_num_den.symm.dvd_of_dvd_mul_left
    (by rw [he,mul_assoc];exact dvd_mul_right _ _)
  have hz : b^3∣(m.den:ℤ) := (ht.pow.mul_right hr.pow_left).dvd_of_dvd_mul_right
    (by rw [← mul_assoc,← he];exact dvd_mul_left _ _)
  have heq := Int.associated_iff_natAbs.mp (associated_of_dvd_dvd hd hz)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at heq
  exact ⟨b,heq,hb3,hb⟩

end Wide
