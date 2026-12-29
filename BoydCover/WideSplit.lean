import BoydCover.WideNorm
import Mathlib.Tactic.IntervalCases

/-! All rational fibres satisfy a sharp denominator obstruction. -/
namespace Wide

theorem prime_condition {A C b : ℤ} (hc : IsCoprime A C) (hb3 : ¬3∣b) (hb : b∣F A C)
    {p : ℕ} (hp : p.Prime) (hd : p∣b.natAbs) :
    p%9=1 ∨ p%9=8 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hpB : (p:ℤ)∣F A C := dvd_trans (Int.natCast_dvd.mpr hd) hb
  have h3 : (3:ZMod p)≠0 := by
    intro he
    have h3' : p∣3 := by
      apply (CharP.cast_eq_zero_iff (ZMod p) p 3).mp
      exact_mod_cast he
    have h3'' := (Nat.dvd_prime Nat.prime_three).mp h3'
    have hp3 : p=3 := h3''.resolve_left hp.ne_one
    apply hb3
    rw [hp3] at hd
    exact Int.natCast_dvd.mpr hd
  have hB := (ZMod.intCast_zmod_eq_zero_iff_dvd (F A C) p).mpr hpB
  have hC : (C:ZMod p)≠0 := by
    intro hz
    have hfc : IsCoprime (F A C) C := (extra hc).of_mul_right_right
    obtain ⟨m,n,hg⟩ := hfc
    have hh := congrArg (fun z : ℤ => (z:ZMod p)) hg
    push_cast at hh
    rw [hB,hz,mul_zero,mul_zero,add_zero] at hh
    exact zero_ne_one hh
  have hd' : (-3*(C:ZMod p))≠0 := mul_ne_zero (neg_ne_zero.mpr h3) hC
  unfold F at hB
  push_cast at hB
  apply CubicThue.root_mod_nine p h3 (((A:ZMod p)+3*C)/(-3*C))
  let a := (A:ZMod p)+3*C
  let t := -3*(C:ZMod p)
  change (a/t)^3-3*(a/t)-1=0
  apply mul_right_cancel₀ (pow_ne_zero 3 hd')
  change ((a/t)^3-3*(a/t)-1)*t^3=0*t^3
  have ht : t≠0 := hd'
  rw [zero_mul,sub_mul,sub_mul,← mul_pow,div_mul_cancel₀ _ ht,one_mul,
    show 3*(a/t)*t^3=3*a*t^2 by rw [pow_succ',← mul_assoc, mul_assoc 3,
      div_mul_cancel₀ _ ht]]
  dsimp only [a,t]
  linear_combination hB

theorem denominator_split {k x : ℚ} (h : fibre k x) :
    ∃ b : ℕ, k.den=b^3 ∧ ∀ p : ℕ, p.Prime → p∣k.den → p%9=1 ∨ p%9=8 := by
  obtain ⟨b,hb,h3,hb'⟩ := denominator h
  refine ⟨b.natAbs,hb,?_⟩
  intro p hp hd
  rw [hb] at hd
  exact prime_condition x.isCoprime_num_den h3 hb' hp (hp.dvd_of_dvd_pow hd)

theorem denominator_gap {k x : ℚ} (h : fibre k x) (hn : k.den≠1) : 4913≤k.den := by
  obtain ⟨b,hb,hpr⟩ := denominator_split h
  have hn' : b≠1 := by intro he;rw [he,one_pow] at hb;contradiction
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn'
  have hpc := hpr p hp (by rw [hb];exact dvd_pow hd (by decide))
  have h17 : 17≤p := by
    by_contra! ht
    have h1 := hp.two_le
    have hp' : p=8 ∨ p=10 := by omega
    rcases hp' with rfl|rfl
    · exact (by decide : ¬Nat.Prime 8) hp
    · exact (by decide : ¬Nat.Prime 10) hp
  have hb0 : 0<b := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,zero_pow (by decide : (3:ℕ)≠0)] at hb
    exact k.den_ne_zero hb)
  have hl := h17.trans (Nat.le_of_dvd hb0 hd)
  rw [hb]
  exact Nat.pow_le_pow_left hl 3

theorem sharp_gap :
    (746496/4913:ℚ).den=4913 ∧ fibre (746496/4913) 2 := by
  refine ⟨?_,by norm_num [fibre]⟩
  have hh := Rat.den_div_eq_of_coprime (a:=746496) (b:=4913) (by decide) (by decide)
  have he : ((746496/4913:ℚ).den:ℤ)=4913 := by simpa using hh
  omega

end Wide
