import BoydCover.Local25

/-! The second nonsingular lifting chart at three. -/
namespace LocalNine
open Polynomial
noncomputable section

def denom {R : Type*} [CommRing R] (u : R) := u^3+3*u^2-1
def numr {R : Type*} [CommRing R] (u : R) := u^6*(3*u+2)^2
def strip {R : Type*} [CommRing R] (m u : R) := m*denom u^3-27*numr u
def off {R : Type*} [CommRing R] (w : R) := -1+3*w

lemma scaled (m u : ℤ_[3]) : P m (3*u)=19683*strip m u := by
  unfold P strip denom numr;ring

def corr {R : Type*} [CommRing R] (s w : R) :=
  11*w^2-140*w^3+864*w^4-2727*w^5+4563*w^6-4131*w^7+2187*w^8-729*w^9 -
    9*s*((-w+3*w^3)+9*(-w+3*w^3)^2+27*(-w+3*w^3)^3)
def chart (s : ℤ_[3]) := -X-C s+3*corr (C s) X

lemma eval_chart (s w : ℤ_[3]) :
    aeval w (chart s)= -w-s+3*corr s w := by simp [chart,corr]

lemma chart_eq (s w : ℤ_[3]) :
    strip (27+243*s) (off w)= -243*aeval w (chart s) := by
  rw [eval_chart]
  unfold strip off denom numr corr
  ring

lemma chart_derivative (s w : ℤ_[3]) : ‖aeval w (derivative (chart s))‖=1 := by
  apply red_unit
  have h : derivative (3:Polynomial ℤ_[3])=0 := by
    rw [show (3:Polynomial ℤ_[3])=C 3 by rw [map_ofNat],derivative_C]
  rw [chart,derivative_add,derivative_sub,derivative_neg,derivative_X,derivative_C,
    derivative_mul,h,zero_mul,zero_add]
  norm_num [map_ofNat]
  rw [show (3:ZMod 3)=0 by decide,zero_mul,add_zero]
  decide

lemma lift_simple {p : ℕ} [Fact p.Prime] (f : Polynomial ℤ_[p]) (w : ℤ_[p])
    (h1 : ‖aeval w f‖<1) (h2 : ‖aeval w (derivative f)‖=1) :
    ∃ t : ℤ_[p], aeval t f=0 := by
  have h : ‖aeval w f‖<‖aeval w (derivative f)‖^2 := by rw [h2,one_pow];exact h1
  obtain ⟨t,ht,_⟩ := hensels_lemma h
  exact ⟨t,ht⟩

theorem lift27 (s : ℤ_[3]) : ∃ x : ℤ_[3], P (27+243*s) x=0 := by
  have h : red (aeval (-s) (chart s))=0 := by
    rw [eval_chart,neg_neg,sub_self,zero_add,map_mul,map_ofNat,show (3:ZMod 3)=0 by decide,zero_mul]
  obtain ⟨w,hw⟩ := lift_simple _ _ ((red_norm _).mp h) (chart_derivative _ _)
  exact ⟨3*off w,by rw [scaled,chart_eq,hw,mul_zero,mul_zero]⟩

lemma cancel_unit {a x y : ℤ_[3]} (hy : red y≠0) (he : a∣x*y) : a∣x := by
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp (PadicInt.isUnit_iff.mpr (red_unit hy))
  have hh := dvd_mul_of_dvd_left he z
  rwa [mul_assoc,←hz,mul_one] at hh

lemma lift27_necessary {w m : ℤ_[3]} (he : strip m (off w)=0) : 243∣m-27 := by
  have hu : red (denom (off w)^3)≠0 := by
    unfold denom off
    simp only [map_pow,map_add,map_mul,map_neg,map_sub,map_one,map_ofNat,
      show (3:ZMod 3)=0 by decide,zero_mul,add_zero]
    decide
  apply cancel_unit hu
  have hh := chart_eq 0 w
  unfold strip at hh he
  exact ⟨aeval w (chart 0),by linear_combination he-hh⟩

end
end LocalNine
