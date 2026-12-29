import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Symbolic elimination for the normalized degree-nine map. -/
namespace BoydBelyi

def quad {F : Type*} [Field F] (z : F) := 9*z^2+12*z+2
def quart {F : Type*} [Field F] (z : F) := 81*z^4+540*z^3+1404*z^2+1536*z+592

private theorem residue5 (x y : ZMod 5) :
    ((9*x^2+12*x*y+2*y^2)*
     (81*x^4+540*x^3*y+1404*x^2*y^2+1536*x*y^3+592*y^4) = 0) →
    x = 0 ∧ y = 0 := by
  revert x y
  decide

theorem no_rational_root (z : ℚ) : quad z * quart z ≠ 0 := by
  intro h
  have he : ((9*z.num^2+12*z.num*z.den+2*(z.den:ℤ)^2)*
      (81*z.num^4+540*z.num^3*z.den+1404*z.num^2*(z.den:ℤ)^2+
        1536*z.num*(z.den:ℤ)^3+592*(z.den:ℤ)^4)) = 0 := by
    have hd : (z.den:ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    unfold quad quart at h
    rw [← Rat.num_div_den z] at h
    field_simp at h
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination h
  have hm := congrArg (Int.castRingHom (ZMod 5)) he
  simp only [map_mul,map_pow,map_add,map_ofNat,map_zero,Int.coe_castRingHom,Int.cast_natCast] at hm
  obtain ⟨hx,hy⟩ := residue5 _ _ hm
  obtain ⟨a,b,hb⟩ := Rat.isCoprime_num_den z
  have hh := congrArg (Int.castRingHom (ZMod 5)) hb
  simp only [map_mul,map_add,map_one,Int.coe_castRingHom,Int.cast_natCast,hx,hy,
    mul_zero,add_zero] at hh
  exact (by decide : (0:ZMod 5) ≠ 1) hh

variable {F : Type*} [Field F]
def disc (z : F) := 9*z^2+30*z+20
def A (z d : F) := 42*d^2-108*z^2*d-90*z*d
def B (z d : F) := 324*z*d-45*d^2+1944*z^3+90*d+1620*z^2
def F₁ (z d a b : F) := a^3*(324*z^2+18*d)+54*a^2*b*z*d+3*a*b^2*d^2
def F₀ (z d a b : F) := 324*a^3*z+54*a^2*b*d+b^3*d^2
def G₁ (z d : F) := 18*z-2*d
def G₀ (d : F) := 18+d
def determinant (z d : F) :=
  F₁ z d (A z d) (B z d)*G₀ d-F₀ z d (A z d) (B z d)*G₁ z d

set_option maxHeartbeats 2000000 in
theorem factor (z : F) :
    determinant z (disc z)=121500*(disc z)^2*(3*z+2)*(quad z)^2*
       (27*z^2+60*z+40)^2*quart z := by
  unfold determinant F₁ F₀ G₀ G₁ A B disc quad quart
  ring

theorem unique_ratio {z : ℚ} (hd : disc z ≠ 0)
    (h : determinant z (disc z)=0) : z= -2/3 := by
  have hn := no_rational_root z
  have ht : 27*z^2+60*z+40 ≠ 0 := by nlinarith [sq_nonneg (9*z+10)]
  have hq := left_ne_zero_of_mul hn
  have hf := right_ne_zero_of_mul hn
  rw [factor] at h
  by_contra he
  have hl : 3*z+2 ≠ 0 := by intro e; apply he; linarith
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)) hl) (pow_ne_zero 2 hq))
    (pow_ne_zero 2 ht)) hf) h

theorem cubic_mod {z d t a b : F} (ht : d*t^2=18*(z*t+1)) :
    d^2*(a*t+b)^3 = F₁ z d a b*t+F₀ z d a b := by
  unfold F₁ F₀
  linear_combination (a^3*(d*t+18*z)+3*a^2*b*d)*ht

theorem quadratic_mod {z d t : F} (ht : d*t^2=18*(z*t+1)) :
    d*(t-1)^2 = G₁ z d*t+G₀ d := by
  unfold G₁ G₀
  linear_combination ht

def P (a b c t : F) := t^3+a*t^2+b*t+c

theorem p_mod {z d a b c t : F} (ht : d*t^2=18*(z*t+1))
    (ha : 30*d^2*a=540*z*d-45*d^2) (hb : 30*d^2*b=216*d-1944*z^2)
    (hc : 30*d^2*c=1620) :
    30*d^2*P a b c t = t^2*(A z d*t+B z d) := by
  unfold P A B
  linear_combination ((-12*d+108*z^2+90*z)*t-90)*ht+t^2*ha+t*hb+hc

theorem constraint {z d a b c t C : F} (ht0 : t ≠ 0) (ht : d*t^2=18*(z*t+1))
    (ha : 30*d^2*a=540*z*d-45*d^2) (hb : 30*d^2*b=216*d-1944*z^2)
    (hc : 30*d^2*c=1620) (hf : (P a b c t)^3=C*t^6*(t-1)^2) :
    F₁ z d (A z d) (B z d)*t+F₀ z d (A z d) (B z d) =
    C*(30*d^2)^3*d*(G₁ z d*t+G₀ d) := by
  rw [← cubic_mod ht, ← quadratic_mod ht]
  apply mul_left_cancel₀ (pow_ne_zero 6 ht0)
  calc
    _ = d^2*(t^2*(A z d*t+B z d))^3 := by ring
    _ = _ := by rw [← p_mod ht ha hb hc,mul_pow,hf]; ring

theorem two_values {z d a b c t s C : F}
    (ht0 : t ≠ 0) (hs0 : s ≠ 0) (hne : t ≠ s)
    (ht : d*t^2=18*(z*t+1)) (hs : d*s^2=18*(z*s+1))
    (ha : 30*d^2*a=540*z*d-45*d^2) (hb : 30*d^2*b=216*d-1944*z^2)
    (hc : 30*d^2*c=1620) (hf : (P a b c t)^3=C*t^6*(t-1)^2)
    (hg : (P a b c s)^3=C*s^6*(s-1)^2) : determinant z d = 0 := by
  have h := constraint ht0 ht ha hb hc hf
  have k := constraint hs0 hs ha hb hc hg
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero]
  unfold determinant
  linear_combination (G₁ z d*s+G₀ d)*h-(G₁ z d*t+G₀ d)*k


variable [CharZero F]

theorem critical_value (t : F) (ht : t^2+3*t-9/2=0) :
    (P (-(9/2)) 0 (27/8) t)^3 = -(729/32)*t^6*(t-1)^2 := by
  unfold P
  linear_combination ((32*t^3+9*t^2-27*t-27/2)/32)*(t^2+3*t-9/2)^2*ht

set_option maxHeartbeats 850000 in
theorem normalized {a b c r s C : ℚ} {t u : F}
    (ht0 : t ≠ 0) (hu0 : u ≠ 0) (ht1 : t ≠ 1) (hne : t ≠ u)
    (hs : s ≠ 0) (ha : a= -r-3/2) (hb : b= -(r^2+2*s)/5)
    (hc : c=s^2/6) (h : 9*r^2+30*r*s+20*s^2+18*s=0)
    (ht : t^2+r*t+s=0) (hu : u^2+r*u+s=0)
    (hf : (P (a:F) b c t)^3=C*t^6*(t-1)^2)
    (hg : (P (a:F) b c u)^3=C*u^6*(u-1)^2) :
    r=3 ∧ s= -9/2 ∧ a= -9/2 ∧ b=0 ∧ c=27/8 ∧ C= -729/32 := by
  let z := r/s
  let d := disc z
  have hr : r=z*s := (div_mul_cancel₀ r hs).symm
  have hd : d*s = -18 := by
    rw [hr] at h
    apply mul_left_cancel₀ hs
    dsimp [d,disc]
    linear_combination h
  have hd0 : disc z ≠ 0 := left_ne_zero_of_mul (by rw [hd]; norm_num : d*s ≠ 0)
  have h₁ : 30*d^2*a=540*z*d-45*d^2 := by
    rw [ha,hr]
    linear_combination -30*d*z*hd
  have h₂ : 30*d^2*b=216*d-1944*z^2 := by
    rw [hb,hr]
    linear_combination -6*(z^2*(d*s-18)+2*d)*hd
  have h₃ : 30*d^2*c=1620 := by
    rw [hc]
    linear_combination 5*(d*s-18)*hd
  have q (x : F) (hqx : x^2+r*x+s=0) : (d:F)*x^2=18*((z:F)*x+1) := by
    have hd' : (d:F)*s= -18 := by exact_mod_cast hd
    rw [hr,Rat.cast_mul] at hqx
    linear_combination (d:F)*hqx-((z:F)*x+1)*hd'
  have he : determinant (z:F) d=0 := by
    exact two_values ht0 hu0 hne (q t ht) (q u hu)
      (a:=a) (b:=b) (c:=c) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
      (by exact_mod_cast h₃) hf hg
  have hz := unique_ratio hd0 (by
    apply Rat.cast_injective (α:=F)
    unfold determinant F₁ F₀ G₁ G₀ A B
    push_cast
    exact he)
  have hd4 : d=4 := by dsimp [d,disc]; rw [hz]; norm_num
  rw [hd4] at hd
  have hs' : s= -9/2 := by linarith
  rw [hz,hs'] at hr
  norm_num at hr
  rw [hr] at ha
  rw [hr,hs'] at hb
  rw [hs'] at hc
  norm_num at ha hb hc
  refine ⟨hr,hs',by linarith,hb,hc,?_⟩
  rw [ha,hb,hc] at hf
  rw [hr,hs'] at ht
  push_cast at ht hf
  have hq : t^2+3*t-9/2=0 := by linear_combination ht
  apply Rat.cast_injective (α:=F)
  apply mul_right_cancel₀ (pow_ne_zero 6 ht0)
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ht1))
  rw [← hf,critical_value t hq]
  push_cast
  ring

end BoydBelyi
