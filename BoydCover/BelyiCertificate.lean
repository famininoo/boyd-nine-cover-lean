import BoydCover.BelyiParameters

/-! Conditional end-to-end elimination, starting with the normalized pattern
of ramification and ending with the two exceptional integer parameters. -/
namespace BoydBelyi

def critical (a b c r s t : ℚ) : ℚ :=
  (8*t-6)*P a b c t-3*t*(t-1)*(3*t^2+2*a*t+b)+(t^2+r*t+s)^2

theorem coefficients {a b c r s : ℚ} (h : ∀ t : ℚ, critical a b c r s t = 0) :
    a= -r-3/2 ∧ b= -(r^2+2*s)/5 ∧ c=s^2/6 ∧
      9*r^2+30*r*s+20*s^2+18*s=0 := by
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have h2 := h 2
  unfold critical P at h0 h1 hm h2
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (h2-3*h1-hm+3*h0)/12
  · linear_combination (h1+hm-2*h0)/10
  · linear_combination -h0/6
  · linear_combination (39*h1-hm-5*h2+7*h0)/2

structure Passport (F : Type*) [Field F] [CharZero F] where
  a : ℚ
  b : ℚ
  c : ℚ
  C : ℚ
  r : ℚ
  s : ℚ
  x : F
  y : F
  s_ne : s ≠ 0
  x_ne : x ≠ 0
  y_ne : y ≠ 0
  x_one : x ≠ 1
  distinct : x ≠ y
  crit : ∀ t : ℚ, critical a b c r s t = 0
  root_x : x^2+r*x+s=0
  root_y : y^2+r*y+s=0
  value_x : (P (a:F) b c x)^3=C*x^6*(x-1)^2
  value_y : (P (a:F) b c y)^3=C*y^6*(y-1)^2

variable {F : Type*} [Field F] [CharZero F]

def liftAt (D : Passport F) (k : ℤ) : Prop :=
  ∃ t : ℚ, (k:ℚ)^2 / 16 * (P D.a D.b D.c t)^3 = D.C*t^6*(t-1)^2

theorem complete_elimination (D : Passport F) (H : HoshiTable) (k : ℤ) (hk : 5 ≤ k) :
    liftAt D k ↔ k=5 ∨ k=32 := by
  obtain ⟨ha,hb,hc,h⟩ := coefficients D.crit
  obtain ⟨_,_,ha',hb',hc',hC⟩ := normalized D.x_ne D.y_ne D.x_one D.distinct
    D.s_ne ha hb hc h D.root_x D.root_y D.value_x D.value_y
  unfold liftAt
  rw [ha',hb',hc',hC]
  constructor
  · rintro ⟨t,ht⟩
    norm_num at ht
    exact (fiber_iff H k hk).mp ⟨-2*t,special_value (by norm_num; exact ht)⟩
  · rintro (rfl|rfl)
    · exact ⟨-3/2,by norm_num [P]⟩
    · exact ⟨3,by norm_num [P]⟩

end BoydBelyi
