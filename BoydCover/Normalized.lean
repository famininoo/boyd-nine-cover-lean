import BoydCover.WideClass
import BoydCover.BelyiCertificate

/-! Classification over arbitrary normalized ramification data. -/
namespace Wide

open BoydBelyi

variable {K : Type*} [Field K] [CharZero K]

def lift (D : Passport K) (m t : ℚ) :=
  m/16*(P D.a D.b D.c t)^3=D.C*t^6*(t-1)^2

theorem coordinates (D : Passport K) (m t : ℚ) :
    lift D m t ↔ fibre m (-2*t) := by
  obtain ⟨ha,hb,hc,h⟩ := coefficients D.crit
  obtain ⟨_,_,ha',hb',hc',hC⟩ := BoydBelyi.normalized D.x_ne D.y_ne D.x_one D.distinct
    D.s_ne ha hb hc h D.root_x D.root_y D.value_x D.value_y
  unfold lift
  rw [ha',hb',hc',hC]
  unfold fibre P
  constructor
  · intro he
    linear_combination -8192*he
  · intro he
    linear_combination -he/8192

theorem passport_small (D : Passport K) (m t : ℚ) (hm : m.den<4913) :
    lift D m t ↔ table m (-2*t) := (coordinates D m t).trans (small hm)

theorem passport_integral (D : Passport K) (m : ℤ) (t : ℚ) :
    lift D m t ↔ table m (-2*t) := (coordinates D m t).trans (integral _ _)

end Wide
