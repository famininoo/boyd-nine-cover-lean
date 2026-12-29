import BoydCover.Hensel25
import Mathlib.Tactic.FieldSimp

/-! Exact local roots of the degree-nine equation for 3-adic unit parameters. -/
namespace LocalNine
noncomputable section

def P {R : Type} [CommRing R] (m x : R) :=
  m*(x^3+9*x^2-27)^3-729*x^6*(x+2)^2

def Pstar {R : Type} [CommRing R] (m x : R) :=
  m*(1+9*x-27*x^3)^3-729*x*(1+2*x)^2

def mark (w : ℤ_[3]) := 3*(1+3*w)

lemma identity (m w : ℤ_[3]) :
    P m (mark w) = -531441*spec m w := by
  unfold mark P spec T
  ring

lemma coe_P (m x : ℤ_[3]) : ((P m x:ℤ_[3]):ℚ_[3])=P (m:ℚ_[3]) (x:ℚ_[3]) := by
  simp [P]
  rfl

lemma coe_star (m x : ℤ_[3]) : ((Pstar m x:ℤ_[3]):ℚ_[3])=Pstar (m:ℚ_[3]) (x:ℚ_[3]) := by
  simp [Pstar]
  rfl

lemma integral {m : ℤ_[3]} {x : ℚ_[3]} (hm : red m≠0)
    (h : P (m:ℚ_[3]) x=0) : ∃ z : ℤ_[3], (z:ℚ_[3])=x ∧ P m z=0 := by
  by_cases hx : ‖x‖≤1
  · let t : ℤ_[3] := ⟨x,hx⟩
    exact ⟨t,rfl,PadicInt.coe_eq_zero.mp ((coe_P m t).trans h)⟩
  have hn : x≠0 := fun he => hx (by rw [he,norm_zero];norm_num)
  have ht : ‖x⁻¹‖<1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ (not_le.mp hx)
  let t : ℤ_[3] := ⟨x⁻¹,ht.le⟩
  have hz : red t=0 := (red_norm _).mpr ht
  have hh : Pstar m t=0 := by
    apply PadicInt.coe_eq_zero.mp
    rw [coe_star,show (t:ℚ_[3])=x⁻¹ from rfl]
    unfold Pstar;unfold P at h
    field_simp
    linear_combination h
  have ha := congrArg red hh
  unfold Pstar at ha
  simp only [map_add,map_sub,map_mul,map_pow,map_zero,map_one,map_ofNat,hz] at ha
  exact False.elim (hm (by simpa using ha))

lemma reduced {m z : ℤ_[3]} (hm : red m≠0) (h : P m z=0) :
    ∃ w : ℤ_[3], z=mark w ∧ spec m w=0 := by
  have hz : red z=0 := by
    have hr := congrArg red h
    unfold P at hr
    simp only [map_add,map_sub,map_mul,map_pow,map_zero,map_ofNat] at hr
    have h' : ∀ a b : ZMod 3, a≠0 →
        a*(b^3+9*b^2-27)^3-729*b^6*(b+2)^2=0 → b=0 := by decide
    exact h' _ _ hm hr
  obtain ⟨u,rfl⟩ := (red_zero z).mp hz
  have hh : m*(u^3+3*u^2-1)^3-27*u^6*(3*u+2)^2=0 := by
    apply mul_left_cancel₀ (by norm_num : (19683:ℤ_[3])≠0)
    unfold P at h;linear_combination h
  have hu : red u=1 := by
    have hr := congrArg red hh
    simp only [map_add,map_sub,map_mul,map_pow,map_zero,map_ofNat,map_one] at hr
    have h' : ∀ a b : ZMod 3, a≠0 →
        a*(b^3+3*b^2-1)^3-27*b^6*(3*b+2)^2=0 → b=1 := by decide
    exact h' _ _ hm hr
  obtain ⟨w,hw⟩ := (red_zero (u-1)).mp (by rw [map_sub,hu,map_one,sub_self])
  have he : 3*u=mark w := by unfold mark;linear_combination 3*hw
  rw [he,identity] at h
  exact ⟨w,he,(mul_eq_zero.mp h).resolve_left (by norm_num)⟩

theorem necessary {m : ℤ_[3]} (hm : red m≠0) {x : ℚ_[3]} (h : P (m:ℚ_[3]) x=0) :
    27∣m-25 := by
  obtain ⟨_,_,hz⟩ := integral hm h
  obtain ⟨w,_,hw⟩ := reduced hm hz
  exact spec_class hw

theorem single (s : ℤ_[3]) :
    ∃! x : ℚ_[3], P ((25+27*s:ℤ_[3]):ℚ_[3]) x=0 := by
  obtain ⟨w,hw,hw'⟩ := lift_unique s
  refine ⟨(mark w:ℚ_[3]),?_,?_⟩
  · dsimp only
    rw [← coe_P,identity,hw,mul_zero,PadicInt.coe_zero]
  · intro z hz
    have hm : red (25+27*s)≠0 := by
      simp only [map_add,map_mul,map_ofNat,show (27:ZMod 3)=0 by decide,zero_mul,add_zero]
      decide
    obtain ⟨t,ht,hp⟩ := integral hm hz
    obtain ⟨v,hv,hs⟩ := reduced hm hp
    rw [← ht,hv,hw' v hs]

theorem unit_class (m : ℤ_[3]) (hm : red m≠0) :
    (∃ x : ℚ_[3], P (m:ℚ_[3]) x=0) ↔ 27∣m-25 := by
  constructor
  · rintro ⟨x,hx⟩
    exact necessary hm hx
  rintro ⟨s,hs⟩
  rw [show m=25+27*s by linear_combination hs]
  exact (single s).exists

theorem int_unit_class (m : ℤ) (hm : ¬3∣m) :
    (∃ x : ℚ_[3], P (m:ℚ_[3]) x=0) ↔ m%27=25 := by
  have he : red (m:ℤ_[3])≠0 := by
    rw [ne_eq,red_zero,← show (3:ℤ_[3])^1=3 by ring]
    simpa using (PadicInt.pow_p_dvd_int_iff (p:=3) 1 m).not.mpr (by simpa using hm)
  have h := unit_class m he
  rw [PadicInt.coe_intCast] at h
  rw [h]
  have hz := PadicInt.pow_p_dvd_int_iff (p:=3) 3 (m-25)
  norm_num at hz
  rw [hz]
  omega

end
end LocalNine
