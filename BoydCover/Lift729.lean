import BoydCover.Lift27

/-! Unit-coordinate and reciprocal-coordinate charts at three. -/
namespace LocalNine
open Polynomial
noncomputable section

def pc (s : ℤ_[3]) : Polynomial ℤ_[3] :=
    C (-1+3*s)*(X^3+9*X^2-27)^3-X^6*(X+2)^2
def rc (s : ℤ_[3]) : Polynomial ℤ_[3] :=
    C (3*s)*(1+9*X-27*X^3)^3-X*(1+2*X)^2

lemma easy_zero (a : ℤ_[3]) (h : red a=0) : ‖a‖<1 := (red_norm a).mp h

lemma lift_minus (s : ℤ_[3]) : ∃ x : ℤ_[3], P (-729+2187*s) x=0 := by
  have h0 : ‖aeval (-1:ℤ_[3]) (pc s)‖<1 := by
    apply easy_zero
    norm_num [pc,map_ofNat]
    generalize red s=t
    revert t;decide
  have h1 : ‖aeval (-1:ℤ_[3]) (derivative (pc s))‖=1 := by
    apply red_unit
    norm_num [pc,derivative_pow,map_ofNat]
    generalize red s=t
    revert t;decide
  obtain ⟨x,hx⟩ := lift_simple _ _ h0 h1
  refine ⟨x,?_⟩
  simp [pc] at hx
  unfold P
  linear_combination 729*hx

lemma lift_zero (s : ℤ_[3]) : ∃ x : ℤ_[3], Pstar (2187*s) x=0 := by
  have h0 : ‖aeval (0:ℤ_[3]) (rc s)‖<1 := by
    apply easy_zero
    norm_num [rc,map_ofNat]
    generalize red s=t
    revert t;decide
  have h1 : ‖aeval (0:ℤ_[3]) (derivative (rc s))‖=1 := by
    apply red_unit
    norm_num [rc,derivative_pow,map_ofNat]
    generalize red s=t
    revert t;decide
  obtain ⟨x,hx⟩ := lift_simple _ _ h0 h1
  refine ⟨x,?_⟩
  simp [rc] at hx
  unfold Pstar
  linear_combination 729*hx

lemma rec_iff {m x : ℚ_[3]} (hx : x≠0) : P m x=0 ↔ Pstar m x⁻¹=0 := by
  have he : P m x=x^9*Pstar m x⁻¹ := by
    unfold P Pstar;field_simp
  rw [he,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hx)

lemma rec_root {m : ℤ_[3]} (hm : 2187∣m) :
    ∃ x : ℚ_[3], P (m:ℚ_[3]) x=0 := by
  by_cases h : m=0
  · exact ⟨0,by simp [h,P]⟩
  obtain ⟨s,hs⟩ := hm
  obtain ⟨z,hz⟩ := lift_zero s
  rw [← hs] at hz
  have hn : z≠0 := by intro h0;apply h;simpa [Pstar,h0] using hz
  have hp : (z:ℚ_[3])≠0 := fun hc => hn (PadicInt.coe_eq_zero.mp hc)
  exact ⟨(z:ℚ_[3])⁻¹,(rec_iff (inv_ne_zero hp)).mpr (by
    rw [inv_inv,← coe_star,hz,PadicInt.coe_zero])⟩

end
end LocalNine
