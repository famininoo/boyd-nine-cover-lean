import BoydCover.Rational

/-! Exact cancellation and the shape of the reduced denominator. -/
namespace Nine

variable {A B C n d : ℤ}

lemma coprime_extra (h : B^2=A^3+9*A^2*C^2-27*C^6) (hc : IsCoprime B C) :
    IsCoprime B ((A+2*C^2)*C) := by
  have hh : IsCoprime B (-(C^6)+B*B) := hc.pow_right.neg_right.add_mul_left_right B
  rw [show -(C^6)+B*B=(A+2*C^2)*(A^2+7*A*C^2-14*C^4) by
    linear_combination h] at hh
  exact hh.of_mul_right_left.mul_right hc

private lemma repr (h : B^2=A^3+9*A^2*C^2-27*C^6) (hb : 3∣B) :
    ∃ a b : ℤ, A=3*a ∧ B=9*b ∧ 3*b^2=a^3+3*a^2*C^2-C^6 := by
  have ha : 3 ∣ A := by
    apply @Int.Prime.dvd_pow' _ 3 _ Nat.prime_three
    rw [show A^3=B*B+3*(9*C^6-3*A^2*C^2) by linear_combination -h]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_right _ _)
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨z,rfl⟩ := hb
  have hh : z^2=3*(a^3+3*a^2*C^2-C^6) := by
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination h
  obtain ⟨b,hb⟩ := @Int.Prime.dvd_pow' z 2 _ Nat.prime_three (by rw [hh];exact dvd_mul_right _ _)
  rw [hb] at hh
  refine ⟨a,b,rfl,by omega,?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination hh

set_option maxHeartbeats 800000 in
private lemma mod9 (x y : ZMod 9) (hy : 3*y≠0) (he : x^3+3*x^2*y^2-y^6=0) : False := by
  revert x y
  decide

private lemma mod9_lift {a b : ℤ} (h : 3*b^2=a^3+3*a^2*C^2-C^6) (hc : ¬3∣C) :
    ¬3∣b := by
  rintro ⟨z,hz⟩
  have hc' : 3*(C:ZMod 9)≠0 := by
    intro hC
    have ht : 9∣3*C := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast;exact hC
    omega
  apply mod9 a C hc'
  have hd : 9∣a^3+3*a^2*C^2-C^6 := ⟨3*z^2,by rw [← h,hz];ring⟩
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hd
  push_cast at hz'
  exact hz'

theorem normalized (h : B^2=A^3+9*A^2*C^2-27*C^6) (hc : IsCoprime B C) :
    ∃ a b : ℤ, IsCoprime b a ∧ ¬3∣b ∧ b∣B ∧
      ((b=B ∧ a=3*A) ∨ (B=9*b ∧ A=3*a)) := by
  have hp3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  by_cases hb : 3∣B
  · obtain ⟨a,b,rfl,rfl,he⟩ := repr h hb
    have hc3 : ¬3∣C := by
      apply hp3.coprime_iff_not_dvd.mp
      rw [show 9*b=3*(3*b) by ring] at hc
      exact hc.of_mul_left_left
    have ha : IsCoprime b a := by
      have hh : IsCoprime b (C^6+b*(3*b)) :=
        hc.of_mul_left_right.pow_right.add_mul_left_right (3*b)
      rw [show C^6+b*(3*b)=a*(a*(a+3*C^2)) by linear_combination he] at hh
      exact hh.of_mul_right_left
    exact ⟨a,b,ha,mod9_lift he hc3,dvd_mul_left _ _,Or.inr ⟨rfl,rfl⟩⟩
  · have h3 := (hp3.coprime_iff_not_dvd.mpr hb).symm
    have ha : IsCoprime B A := by
      have hp : IsCoprime B (3^3*C^6) := h3.pow_right.mul_right hc.pow_right
      have hh := hp.add_mul_left_right B
      rw [show 3^3*C^6+B*B=A*(A*(A+9*C^2)) by linear_combination h] at hh
      exact hh.of_mul_right_left
    exact ⟨3*A,B,h3.mul_right ha,hb,dvd_refl _,Or.inl ⟨rfl,rfl⟩⟩

theorem denominator (h : B^2=A^3+9*A^2*C^2-27*C^6) (hc : IsCoprime B C)
    (hn : IsCoprime n d) (he : n*B^3=27*d*A^3*(A+2*C^2)*C) :
    ∃ b : ℤ, d.natAbs=b.natAbs^3 ∧ ¬3∣b ∧ b∣B := by
  obtain ⟨a,b,hba,hb3,hb,hA⟩ := normalized h hc
  let R := (A+2*C^2)*C
  have hr : IsCoprime b R := by
    obtain ⟨z,hz⟩ := hb
    have hx := coprime_extra h hc
    rw [hz] at hx
    exact hx.of_mul_left_left
  have h1 : n*b^3=d*(a^3*R) := by
    dsimp only [R]
    rcases hA with ⟨rfl,rfl⟩|⟨hh,hl⟩
    · linear_combination he
    · rw [hl]
      rw [hh,hl] at he
      apply mul_left_cancel₀ (by decide : (729:ℤ)≠0)
      linear_combination he
  have hd : d∣b^3 := hn.symm.dvd_of_dvd_mul_left (by rw [h1];exact dvd_mul_right _ _)
  have h2 : b^3∣d := (hba.pow.mul_right hr.pow_left).dvd_of_dvd_mul_right
    (by rw [← h1];exact dvd_mul_left _ _)
  have heq := Int.associated_iff_natAbs.mp (associated_of_dvd_dvd hd h2)
  rw [Int.natAbs_pow] at heq
  exact ⟨b,heq,hb3,hb⟩

end Nine
