import BoydCover.WideSplit
import BoydCover.SolvedOne
import BoydCover.SolvedThree

/-! Exact classification of all integral (or restricted rational)
parameters with a rational lift, without assuming a square parameter. -/
namespace Wide
open BoydBelyi (cubic)
open CubicThue (solve_one solve_three)

lemma list_one {x y : ℤ} (h : cubic x y ∣ 1) :
    (x=1 ∧ y=0) ∨ (x=0 ∧ y= -1) ∨ (x= -1 ∧ y=1) ∨
    (x=2 ∧ y=1) ∨ (x=1 ∧ y= -3) ∨ (x= -3 ∧ y=2) ∨
    (x= -1 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=1 ∧ y= -1) ∨
    (x= -2 ∧ y= -1) ∨ (x= -1 ∧ y=3) ∨ (x=3 ∧ y= -2) := by
  have ha := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr h)
  have hb : cubic x y=1 ∨ cubic x y= -1 := by omega
  rcases hb with h|h
  · rcases (solve_one x y).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · have hh : cubic (-x) (-y)=1 := by unfold cubic at *;linear_combination -h
    rcases (solve_one (-x) (-y)).mp hh with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩ <;>
      rw [show x= -(-x) by ring,show y= -(-y) by ring,hx,hy] <;> decide

lemma list_three {x y : ℤ} (h : cubic x y ∣ 3) :
    cubic x y ∣ 1 ∨ (x= -1 ∧ y= -1) ∨ (x= -1 ∧ y=2) ∨ (x=2 ∧ y= -1) ∨
      (x=1 ∧ y=1) ∨ (x=1 ∧ y= -2) ∨ (x= -2 ∧ y=1) := by
  by_cases h1 : cubic x y∣1
  · exact Or.inl h1
  right
  have hpos := Int.natAbs_dvd_natAbs.mpr h
  rcases (Nat.dvd_prime Nat.prime_three).mp hpos with he|he
  · exact False.elim (h1 (Int.natAbs_dvd_natAbs.mp (by rw [he];exact one_dvd _)))
  have hh : cubic x y=3 ∨ cubic x y= -3 := by omega
  rcases hh with hh|hh
  · have := (solve_three x y).mp hh;omega
  · have hs : cubic (-x) (-y)=3 := by unfold cubic at *;linear_combination -hh
    have := (solve_three (-x) (-y)).mp hs;omega

lemma one_case {a c : ℤ} (h : F a c ∣ 1) (hc : c>0) : a= -2 ∧ c=1 := by
  rw [show F a c=cubic (a+3*c) (-3*c) by unfold F cubic;ring] at h
  have := list_one h
  omega

lemma three_case {d c : ℤ} (h : V d c ∣ 3) (hc : c>0) (hc3 : ¬3∣c) :
    (c=1 ∧ (d= -3 ∨ d= -2 ∨ d= -1 ∨ d=0 ∨ d=1)) ∨
    (c=2 ∧ (d= -1 ∨ d=1)) := by
  rw [show V d c=cubic (d+c) (-c) by unfold V cubic;ring] at h
  rcases list_three h with h1|h1
  · have := list_one h1;omega
  · omega

lemma coord {a c n : ℤ} (hc : IsCoprime a c) (hp : c>0)
    (he : n*F a c ^ 3=1*(9*a^2)^3*R a c) :
    (c=1 ∧ (a= -9 ∨ a= -6 ∨ a= -3 ∨ a= -2 ∨ a=0 ∨ a=3)) ∨
    (c=2 ∧ (a= -3 ∨ a=3)) := by
  have hf := extra hc
  by_cases ha : 3∣a
  · obtain ⟨d,rfl⟩ := ha
    have hg : IsCoprime (V d c) (R (3*d) c) := by
      rw [f_v] at hf
      exact hf.of_mul_left_right
    have h1 := divide27 he
    rw [one_mul] at h1
    have hd : V d c ∣ 3*d^2 := by
      apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
      apply hg.pow_left.dvd_of_dvd_mul_right
      rw [← h1];exact dvd_mul_left _ _
    have := three_case ((v_d hc).pow_right.dvd_of_dvd_mul_right hd) hp
      (three_prime.coprime_iff_not_dvd.mp hc.of_mul_left_left)
    omega
  · rw [one_mul] at he
    have hd : F a c ∣ 9*a^2 := by
      apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
      apply hf.pow_left.dvd_of_dvd_mul_right
      rw [← he];exact dvd_mul_left _ _
    have h1 : F a c ∣ 1 := (nonmult hc ha).1.dvd_of_dvd_mul_left (by rw [mul_one];exact hd)
    have := one_case h1 hp
    omega

def table (m x : ℚ) :=
  (m= -964467 ∧ x= -9) ∨ (m= -2646 ∧ x=3/2) ∨
  (m= -2 ∧ x= -3/2) ∨ (m=0 ∧ (x=0 ∨ x= -2)) ∨
  (m=25 ∧ x=3) ∨ (m=27 ∧ x= -3) ∨ (m=1024 ∧ x= -6)

lemma realizes {m x : ℚ} (h : table m x) : fibre m x := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [fibre]

lemma classify {m x : ℚ} (hm : m.den=1) (h : fibre m x) : table m x := by
  have he := homogeneous h
  rw [hm,Nat.cast_one] at he
  have hp : (x.den:ℤ)>0 := by exact_mod_cast x.den_pos
  have hx : x=(x.num:ℚ)/((x.den:ℤ):ℚ) := by
    rw [Int.cast_natCast];exact x.num_div_den.symm
  have hv : x= -9 ∨ x= -6 ∨ x= -3 ∨ x= -2 ∨ x=0 ∨ x=3 ∨ x= -3/2 ∨ x=3/2 := by
    rw [hx]
    rcases coord x.isCoprime_num_den hp he with ⟨hc,ha|ha|ha|ha|ha|ha⟩|⟨hc,ha|ha⟩ <;>
      rw [ha,hc] <;> norm_num
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [fibre] at h <;> norm_num [table] <;> linarith

theorem small {m x : ℚ} (hm : m.den < 4913) : fibre m x ↔ table m x := by
  refine ⟨fun h => classify ?_ h,realizes⟩
  exact Classical.byContradiction (fun hn => (not_le.mpr hm) (denominator_gap h hn))

theorem integral (m : ℤ) (x : ℚ) : fibre m x ↔ table m x := by
  refine ⟨fun h => classify ?_ h,realizes⟩
  simp

theorem s_integer {m x : ℚ}
    (hs : ∀ p : ℕ, p.Prime → p∣m.den → p%9≠1 ∧ p%9≠8) :
    fibre m x ↔ table m x := by
  refine ⟨fun h => classify ?_ h,realizes⟩
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨_,_,hs'⟩ := denominator_split h
  exact (hs p hp hd).2 ((hs' p hp hd).resolve_left (hs p hp hd).1)

end Wide
