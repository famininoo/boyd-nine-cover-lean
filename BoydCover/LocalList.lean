import BoydCover.Lift729

/-! The complete list of integral parameter classes with a rational 3-adic root. -/
namespace LocalNine
noncomputable section

def classes (m : ℤ_[3]) :=
  (27∣m-25) ∨ (243∣m-27) ∨ (2187∣m+729) ∨ 2187∣m

def residues (m : ℤ) :=
  m%27=25 ∨ m%243=27 ∨ m%2187=1458 ∨ m%2187=0

lemma bad_chart {m x : ℤ_[3]} (h : strip m x=0) : classes m := by
  rcases (show red x=0 ∨ red x=1 ∨ red x= -1 from
    (show ∀ z : ZMod 3, z=0 ∨ z=1 ∨ z= -1 by decide) _) with hx|hx|hx
  · right;right;right
    have hu : red (denom x^3)≠0 := by
      simp only [denom,map_pow,map_add,map_mul,map_sub,map_one,map_ofNat,hx]
      decide
    apply cancel_unit hu
    obtain ⟨w,hw⟩ := (red_zero _).mp hx
    unfold strip numr at h
    refine ⟨9*w^6*(3*x+2)^2,?_⟩
    rw [sub_eq_zero.mp h]
    rw [hw];ring
  · left
    obtain ⟨w,hw⟩ := (red_zero (x-1)).mp (by rw [map_sub,hx,map_one,sub_self])
    have hh : P m (mark w)=0 := by
      rw [show mark w=3*x by unfold mark;linear_combination -3*hw,scaled,h,mul_zero]
    rw [identity] at hh
    exact spec_class ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  · right;left
    obtain ⟨w,hw⟩ := (red_zero (x+1)).mp (by rw [map_add,hx,map_one,neg_add_cancel])
    have he : x=off w := by unfold off;linear_combination hw
    rw [he] at h
    exact lift27_necessary h

lemma integral_classes {m x : ℤ_[3]} (h : P m x=0) : classes m := by
  by_cases hx : red x=0
  · obtain ⟨u,rfl⟩ := (red_zero _).mp hx
    rw [scaled] at h
    exact bad_chart ((mul_eq_zero.mp h).resolve_left (by norm_num))
  let D := (x^3+9*x^2-27)^3
  let A := x^6*(x+2)^2
  have hh : m*D=729*A := by
    dsimp only [D,A];unfold P at h;linear_combination h
  have hd : red D≠0 := by
    simp only [D,map_pow,map_add,map_sub,map_mul,map_ofNat]
    generalize red x=a at hx ⊢
    revert a;decide
  right;right
  have hs : red (A+D)=0 ∨ red A=0 := by
    simp only [A,D,map_pow,map_add,map_sub,map_mul,map_ofNat]
    generalize red x=a at hx ⊢
    revert a;decide
  rcases hs with hs|hs
  · left
    apply cancel_unit hd
    obtain ⟨t,ht⟩ := (red_zero _).mp hs
    exact ⟨t,by linear_combination hh+729*ht⟩
  · right
    apply cancel_unit hd
    obtain ⟨t,ht⟩ := (red_zero _).mp hs
    exact ⟨t,by linear_combination hh+729*ht⟩

lemma reciprocal_class {m x : ℤ_[3]} (h : Pstar m x=0) (hx : red x=0) : 2187∣m := by
  have hu : red ((1+9*x-27*x^3)^3)≠0 := by
    simp only [map_pow,map_add,map_mul,map_sub,map_one,map_ofNat,hx]
    decide
  apply cancel_unit hu
  obtain ⟨t,ht⟩ := (red_zero _).mp hx
  refine ⟨t*(1+2*x)^2,?_⟩
  unfold Pstar at h
  linear_combination h+729*(1+2*x)^2*ht

theorem at_three (m : ℤ_[3]) :
    (∃ x : ℚ_[3], P (m:ℚ_[3]) x=0) ↔ classes m := by
  constructor
  · rintro ⟨x,hx⟩
    by_cases h : ‖x‖≤1
    · let y : ℤ_[3] := ⟨x,h⟩
      exact integral_classes (x:=y) (PadicInt.coe_eq_zero.mp ((coe_P m y).trans hx))
    right;right;right
    have hn : x≠0 := by intro he;apply h;rw [he,norm_zero];norm_num
    have ht : ‖x⁻¹‖<1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ (not_le.mp h)
    let t : ℤ_[3] := ⟨x⁻¹,ht.le⟩
    exact reciprocal_class (x:=t) (PadicInt.coe_eq_zero.mp ((coe_star m t).trans
      ((rec_iff hn).mp hx))) ((red_norm _).mpr ht)
  · rintro (⟨s,hs⟩|⟨s,hs⟩|⟨s,hs⟩|hs)
    · rw [show m=25+27*s by linear_combination hs]
      exact (single _).exists
    · obtain ⟨x,hx⟩ := lift27 s
      rw [show m=27+243*s by linear_combination hs]
      exact ⟨x,by rw [← coe_P,hx,PadicInt.coe_zero]⟩
    · obtain ⟨x,hx⟩ := lift_minus s
      rw [show m= -729+2187*s by linear_combination hs]
      exact ⟨x,by rw [← coe_P,hx,PadicInt.coe_zero]⟩
    exact rec_root hs

theorem at_three_integer (m : ℤ) :
    (∃ x : ℚ_[3], P (m:ℚ_[3]) x=0) ↔ residues m := by
  have h := at_three (m:ℤ_[3])
  rw [PadicInt.coe_intCast] at h
  rw [h,classes,residues]
  have h1 := PadicInt.pow_p_dvd_int_iff (p:=3) 3 (m-25)
  have h2 := PadicInt.pow_p_dvd_int_iff (p:=3) 5 (m-27)
  have h3 := PadicInt.pow_p_dvd_int_iff (p:=3) 7 (m+729)
  have h4 := PadicInt.pow_p_dvd_int_iff (p:=3) 7 m
  norm_num at h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  omega

end
end LocalNine
