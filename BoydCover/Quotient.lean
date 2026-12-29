import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Explicit coordinate calculation for the twist and the two-isogeny
leading to equation (1.1) of Alfarano, Bianucci, Lalín and Ringeling. -/
namespace MahlerTwist

variable {F : Type*} [Field F]

def aa (l : F) := l*(1-2*l)
def bb (l : F) := l^3*(l-1)

def twisted (l s Y : F) := Y^2=s*(s^2+aa l*s+bb l)
def model (l X Y : F) := Y^2=X*(X^2+2*l*(2*l-1)*X+l^2)
def X0 (l s : F) := s+aa l+bb l/s
def Y0 (l s Y : F) := Y*(1-bb l/s^2)
def TX (l X : F) := l^2/X
def TY (l X Y : F) := -l^2*Y/X^2

variable {u x y l s t Y Z : F}

/-- Scale x and y by u²,u³ and translate the third two-torsion point
to the origin of the affine coordinate chart. -/
theorem untwist (he : y^2=x*(x+1)*(x+u^2)) :
    twisted (u^2) (u^2*(x+u^2)) (u^3*y) := by
  unfold twisted aa bb
  rw [mul_pow,he];ring

theorem image (hs : s≠0) (he : twisted l s Y) : model l (X0 l s) (Y0 l s Y) := by
  unfold model X0 Y0
  unfold twisted at he
  rw [mul_pow,he]
  unfold aa bb
  field_simp;ring

theorem quotient_X (hs : s≠0) (ht : t≠0) :
    X0 l s=X0 l t ↔ s=t ∨ s*t=bb l := by
  have hh : (X0 l s-X0 l t)*s*t=(s-t)*(s*t-bb l) := by
    unfold X0;field_simp;ring
  constructor
  · intro he
    rw [he,sub_self,zero_mul,zero_mul] at hh
    simpa only [mul_eq_zero,sub_eq_zero] using hh.symm
  · intro he
    have hh' : (s-t)*(s*t-bb l)=0 := by simpa only [mul_eq_zero,sub_eq_zero] using he
    rw [hh'] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right ht)).resolve_right hs)

theorem involution (hs : s≠0) (hb : bb l≠0) (he : twisted l s Y) :
    twisted l (bb l/s) (-bb l*Y/s^2) ∧
    X0 l (bb l/s)=X0 l s ∧ Y0 l (bb l/s) (-bb l*Y/s^2)=Y0 l s Y := by
  refine ⟨?_,?_,?_⟩
  · unfold twisted at *
    rw [div_pow,mul_pow,he];field_simp;ring
  · unfold X0;field_simp;ring
  · unfold Y0;field_simp;ring

theorem translate {X : F} (hx : X≠0) (he : model l X Y) :
    model l (TX l X) (TY l X Y) := by
  unfold model TX TY
  unfold model at he
  rw [div_pow,mul_pow,he]
  field_simp;ring

theorem ablr_eq [CharZero F] {X : F} (he : model l X Y) :
    Y^2=X*(X^2+(16*l/8)*(16*l/8-1)*X+(16*l)^2/16^2) := by
  unfold model at he;rw [he];ring

def px (u x : F) := u^2*(x+u^2)/(x*(x+1))
def py (u x y : F) := -u^3*y*(x^2+2*u^2*x+u^2)/(x^2*(x+1)^2)

theorem param (hu : u≠0) (hx : x≠0) (hb : x+1≠0) (hl : x+u^2≠0) (y : F) :
    TX (u^2) (X0 (u^2) (u^2*(x+u^2))) = px u x ∧
    TY (u^2) (X0 (u^2) (u^2*(x+u^2))) (Y0 (u^2) (u^2*(x+u^2)) (u^3*y)) = py u x y ∧
    X0 (u^2) (u^2*(x+u^2))≠0 := by
  have he : X0 (u^2) (u^2*(x+u^2))=u^2*x*(x+1)/(x+u^2) := by
    unfold X0 aa bb;field_simp;ring
  rw [he]
  refine ⟨?_,?_,div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hx) hb) hl⟩
  · unfold TX px;field_simp
  · unfold TY Y0 bb py;field_simp;ring

theorem param_model (hu : u≠0) (hy : y≠0) (he : y^2=x*(x+1)*(x+u^2)) :
    model (u^2) (px u x) (py u x y) := by
  have h := (ne_of_eq_of_ne he.symm (pow_ne_zero 2 hy))
  have hl := right_ne_zero_of_mul h
  obtain ⟨h1,h2,h3⟩ := param hu (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    (right_ne_zero_of_mul (left_ne_zero_of_mul h)) hl y
  rw [← h1,← h2]
  exact translate h3 (image (mul_ne_zero (pow_ne_zero 2 hu) hl) (untwist he))

end MahlerTwist
