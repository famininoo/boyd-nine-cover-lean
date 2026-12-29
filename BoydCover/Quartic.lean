import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Excluding a rational invariant pair among the four directions. -/
namespace CoverPlane.Axis
variable {F : Type*} [Field F]

def quartic (m y : F) := y^4-6*y^2+(8-m)*y-3

/-- The elementary relations imposed by two roots. -/
theorem pair_eq {x y m : F} (hx : quartic m x=0) (hy : quartic m y=0) (hd : x≠y) :
    let s := x+y
    let b := x*y
    let d := s^2-b-6
    b*d= -3 ∧ s*(b-d)=8-m := by
  dsimp only
  unfold quartic at hx hy
  have h : (x+y)*(x*y-((x+y)^2-x*y-6))=8-m := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination hy-hx
  exact ⟨by linear_combination -hx-x*h,h⟩

private lemma int_of_pow {s : ℚ} (n : ℕ) (hd : (s.den:ℤ)∣s.num^n) :
    ∃ t : ℤ, s=(t:ℚ) := by
  have hh : (s.den:ℤ)∣1 :=
    s.isCoprime_num_den.symm.pow_right.dvd_of_dvd_mul_left (by rw [mul_one];exact hd)
  have h1 := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hh)
  rw [Int.natAbs_natCast] at h1
  exact ⟨s.num,by simpa [h1] using s.num_div_den.symm⟩

lemma sum_integral {m : ℤ} {s b d : ℚ} (h : s^2=b+d+6) (he : b*d= -3)
    (hs : s*(b-d)=8-m) : ∃ t : ℤ, s=(t:ℚ) := by
  have hm : s^2*((s^2-6)^2+12)=(8-m)^2 := by
    rw [← hs,mul_pow,show s^2-6=b+d by linear_combination h]
    linear_combination (4*s^2)*he
  have hd : (s.den:ℚ)≠0 := by exact_mod_cast s.den_ne_zero
  rw [← s.num_div_den] at hm
  field_simp at hm
  apply int_of_pow 6
  refine ⟨12*s.num^4*s.den-48*s.num^2*(s.den:ℤ)^3+(8-m)^2*(s.den:ℤ)^5,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  linear_combination hm

lemma product_integral {s : ℤ} {b d : ℚ} (h : (s:ℚ)^2=b+d+6) (he : b*d= -3) :
    ∃ t : ℤ, b=(t:ℚ) := by
  have hm : b^2=(s^2-6:ℚ)*b+3 := by linear_combination -b*h-he
  have hd : (b.den:ℚ)≠0 := by exact_mod_cast b.den_ne_zero
  rw [← b.num_div_den] at hm
  field_simp at hm
  apply int_of_pow 2
  refine ⟨(s^2-6)*b.num+3*b.den,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  linear_combination hm

lemma signs {b d : ℤ} (he : b*d= -3) :
    (b= -3 ∧ d=1) ∨ (b=3 ∧ d= -1) ∨ (b= -1 ∧ d=3) ∨ (b=1 ∧ d= -3) := by
  have hd : b∣3 := by refine ⟨-d,?_⟩;linear_combination he
  have hn := (Nat.dvd_prime Nat.prime_three).mp (Int.natAbs_dvd_natAbs.mpr hd)
  have hh : b= -3 ∨ b=3 ∨ b= -1 ∨ b=1 := by omega
  rcases hh with rfl|rfl|rfl|rfl <;> omega

theorem rational_pair {m : ℤ} {s b d : ℚ} (h : s^2=b+d+6) (he : b*d= -3)
    (hs : s*(b-d)=8-m) : m=0 ∨ m=16 := by
  obtain ⟨a,rfl⟩ := sum_integral h he hs
  obtain ⟨b,rfl⟩ := product_integral h he
  obtain ⟨d,rfl⟩ := product_integral (s:=a) (b:=d) (d:=b)
    (by rw [add_comm d];exact h) (by rw [mul_comm];exact he)
  norm_cast at h he hs
  have hh := signs he
  have hlo : -2≤a ∧ a≤2 := by
    have hu : a^2≤8 := by omega
    constructor <;> nlinarith
  have ha : a=2 ∨ a= -2 := by
    have ha' : 4≤a^2 := by omega
    by_contra hn
    have h1 : a≤1 := by omega
    have h2 : -1≤a := by omega
    nlinarith
  rcases ha with rfl|rfl <;> omega

end CoverPlane.Axis
