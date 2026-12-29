import BoydCover.ResidueBound

/-! The 93 congruence classes are necessary for local points over a
domain where three remains prime, in either affine chart. -/
namespace CoverPlane.Rigid
open LocalNine
variable {R : Type} [CommRing R] [IsDomain R]
variable (hp : Prime (3:R))
include hp
variable {m : ℤ}

lemma first_chart {w : R} (h : strip (m:R) (1+3*w)=0) : m%27=25 := by
  have hh : (3:R)^3 ∣ ((m-25:ℤ):R) := by
    refine ⟨w+w^3+3*J 0 w-(m-25)*(T w+9*(T w)^2+27*(T w)^3),?_⟩
    have e : denom (1+3*w)=3*(1+9*T w) := by unfold denom T;ring
    have hn : numr (1+3*w)=(1+3*w)^6*(5+9*w)^2 := by unfold numr;ring
    unfold strip at h
    rw [e,hn] at h
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
    unfold J T at *
    linear_combination h
  have ha := descend hp 3 hh
  omega

lemma second_chart {w : R} (h : strip (m:R) (off w)=0) : m%243=27 := by
  have hm : ¬3∣off w-1 := by
    rw [show off w-1=1+3*(w-1) by unfold off;ring]
    exact not_offset hp _
  have hh : (3:R)^5 ∣ ((m-27:ℤ):R) := by
    apply cancel hp (b:=denom (off w)^3) (fun h' => denom_nz hp hm (hp.dvd_of_dvd_pow h'))
    refine ⟨-w+3*corr 0 w,?_⟩
    unfold strip off denom numr at h
    unfold corr off denom
    push_cast
    linear_combination h
  have ha := descend hp 5 hh
  omega

lemma multiple_chart {u : R} (h : strip (m:R) u=0) : safe m := by
  by_cases h1 : 3∣u-1
  · obtain ⟨w,hw⟩ := h1
    left;apply first_chart hp (w:=w)
    rw [show 1+3*w=u by linear_combination -hw]
    exact h
  have hu : ¬3∣denom u^3 := fun h' => denom_nz hp h1 (hp.dvd_of_dvd_pow h')
  unfold strip at h
  have he : (3:R)^3∣m := by
    apply cancel hp hu
    exact ⟨numr u,by linear_combination h⟩
  by_cases hz : 3∣u
  · obtain ⟨w,hw⟩ := hz
    have hh : (3:R)^6∣m := by
      apply cancel hp hu
      refine ⟨27*w^6*(3*u+2)^2,?_⟩
      rw [sub_eq_zero.mp h]
      unfold numr
      rw [hw];ring
    exact Or.inr (Or.inr (descend hp 6 hh))
  obtain ⟨j,hj⟩ := descend hp 3 he
  have hh : (j:R)*denom u^3=numr u := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
    rw [hj] at h
    push_cast at h
    linear_combination h
  obtain ⟨w,hw⟩ := unit_class hp hz h1 hh
  right;left
  apply second_chart hp (w:=w)
  rw [show off w=u by unfold off;linear_combination -hw]
  exact h

theorem integral_point {x : R} (h : P (m:R) x=0) : safe m := by
  by_cases hx : 3∣x
  · obtain ⟨u,rfl⟩ := hx
    apply multiple_chart hp (u:=u)
    apply mul_left_cancel₀ (pow_ne_zero 9 hp.ne_zero)
    unfold P at h
    unfold strip denom numr
    linear_combination h
  have h0 : ¬3∣x^3+9*x^2-27 := by
    rintro ⟨a,ha⟩
    exact hx (hp.dvd_of_dvd_pow (n:=3) ⟨a-3*x^2+9,by linear_combination ha⟩)
  have hh : (3:R)^6∣m := by
    apply cancel hp (b:=(x^3+9*x^2-27)^3) (fun he => h0 (hp.dvd_of_dvd_pow he))
    unfold P at h
    exact ⟨x^6*(x+2)^2,by linear_combination h⟩
  exact Or.inr (Or.inr (descend hp 6 hh))

theorem reciprocal_point {t : R} (h : Pstar (m:R) t=0) : 729∣m := by
  have hu : ¬3∣1+9*t-27*t^3 := by
    rw [show 1+9*t-27*t^3=1+3*(3*t-9*t^3) by ring]
    exact not_offset hp _
  have hh : (3:R)^6∣m := by
    apply cancel hp (b:=(1+9*t-27*t^3)^3) (fun he => hu (hp.dvd_of_dvd_pow he))
    unfold Pstar at h
    exact ⟨t*(1+2*t)^2,by linear_combination h⟩
  exact descend hp 6 hh

theorem unramified_chart (h : (∃ x : R, P (m:R) x=0) ∨ (∃ t : R, Pstar (m:R) t=0)) :
    m%27=25 ∨ m%243=27 ∨ 729∣m := by
  rcases h with ⟨x,hx⟩|⟨x,hx⟩
  · exact integral_point hp hx
  exact Or.inr (Or.inr (reciprocal_point hp hx))

end CoverPlane.Rigid
