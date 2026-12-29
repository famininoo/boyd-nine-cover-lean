import BoydCover.Quotient

/-! Relating the two-isogeny to the original Laurent torus coordinates. -/
namespace MahlerTwist

variable {F : Type*} [Field F]

def v (u x y : F) := (x+u^2)/y
def w (u x y : F) := (u-y/(x+1))/(u+y/(x+1))
def R (u x y : F) := v u x y * w u x y
def S (u x y : F) := -(v u x y / w u x y)

structure Good (u x y : F) : Prop where
  nz : u≠0
  yn : y≠0
  he : y^2=x*(x+1)*(x+u^2)
  sep : x^2≠u^2

variable {u x y : F}

namespace Good

lemma factors (h : Good u x y) : x≠0 ∧ x+1≠0 ∧ x+u^2≠0 := by
  have hh := ne_of_eq_of_ne h.he.symm (pow_ne_zero 2 h.yn)
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hh),right_ne_zero_of_mul
    (left_ne_zero_of_mul hh),right_ne_zero_of_mul hh⟩

lemma nzpm (h : Good u x y) : u-y/(x+1)≠0 ∧ u+y/(x+1)≠0 := by
  have hb := h.factors.2.1
  have hh : (u-y/(x+1))*(u+y/(x+1))=(u^2-x^2)/(x+1) := by
    rw [show (u-y/(x+1))*(u+y/(x+1))=u^2-(y/(x+1))^2 by ring,div_pow,h.he]
    field_simp;ring
  have hf := ne_of_eq_of_ne hh (div_ne_zero (sub_ne_zero.mpr (Ne.symm h.sep)) hb)
  exact ⟨left_ne_zero_of_mul hf,right_ne_zero_of_mul hf⟩

lemma nzvw (h : Good u x y) : v u x y≠0 ∧ w u x y≠0 :=
  ⟨div_ne_zero h.factors.2.2 h.yn,div_ne_zero h.nzpm.1 h.nzpm.2⟩

lemma units (h : Good u x y) : R u x y≠0 ∧ S u x y≠0 :=
  ⟨mul_ne_zero h.nzvw.1 h.nzvw.2,neg_ne_zero.mpr (div_ne_zero h.nzvw.1 h.nzvw.2)⟩

lemma prod (h : Good u x y) :
    R u x y*S u x y= -((x+u^2)/(x*(x+1))) := by
  have hw := h.nzvw.2
  have hh : R u x y*S u x y= -(v u x y)^2 := by unfold R S;field_simp
  rw [hh,v,div_pow,h.he]
  obtain ⟨hx,hb,hl⟩ := h.factors
  field_simp

lemma sum (h : Good u x y) :
    R u x y+S u x y= -4*u*(x+u^2)/(u^2-x^2) := by
  have hb := h.factors.2.1
  have hz := h.yn
  have hq := sub_ne_zero.mpr (Ne.symm h.sep)
  obtain ⟨ha,hb'⟩ := h.nzpm
  let z := y/(x+1)
  have hh : (u-z)*(u+z)=(u^2-x^2)/(x+1) := by
    dsimp only [z];rw [show (u-y/(x+1))*(u+y/(x+1))=u^2-(y/(x+1))^2 by ring,div_pow,h.he]
    field_simp;ring
  have hf : R u x y+S u x y = v u x y * (-4*u*z)/((u-z)*(u+z)) := by
    unfold R S w
    dsimp only [z]
    have h1 : u*(x+1)-y≠0 := by intro he;apply ha;field_simp;simpa using he
    have h2 : u*(x+1)+y≠0 := by intro he;apply hb';field_simp;simpa using he
    field_simp;ring
  rw [hf,hh]
  unfold v z;field_simp

lemma diff (h : Good u x y) :
    R u x y-S u x y = 2*v u x y*(x^2+2*u^2*x+u^2)/(u^2-x^2) := by
  have hb := h.factors.2.1
  have hq := sub_ne_zero.mpr (Ne.symm h.sep)
  obtain ⟨ha,hb'⟩ := h.nzpm
  let z := y/(x+1)
  have hh : (u-z)*(u+z)=(u^2-x^2)/(x+1) := by
    dsimp only [z];rw [show (u-y/(x+1))*(u+y/(x+1))=u^2-(y/(x+1))^2 by ring,div_pow,h.he]
    field_simp;ring
  have hf : R u x y-S u x y = 2*v u x y * (u^2+z^2)/((u-z)*(u+z)) := by
    unfold R S w
    dsimp only [z]
    have h1 : u*(x+1)-y≠0 := by intro he;apply ha;field_simp;simpa using he
    have h2 : u*(x+1)+y≠0 := by intro he;apply hb';field_simp;simpa using he
    field_simp;ring
  rw [hf,hh,show z^2=x*(x+1)*(x+u^2)/(x+1)^2 by dsimp only [z];rw [div_pow,h.he]]
  field_simp;ring

theorem laurent (h : Good u x y) :
    R u x y + (R u x y)⁻¹ + S u x y + (S u x y)⁻¹ + 4*u = 0 := by
  obtain ⟨hr,hs⟩ := h.units
  have hh : R u x y + (R u x y)⁻¹ + S u x y + (S u x y)⁻¹ =
      (R u x y+S u x y)*(1+1/(R u x y*S u x y)) := by field_simp;ring
  rw [hh,h.sum,h.prod]
  obtain ⟨hx,hb,hl⟩ := h.factors
  have hq := sub_ne_zero.mpr (Ne.symm h.sep)
  field_simp;ring

theorem coordinates [CharZero F] (h : Good u x y) :
    -(4*u)^2*R u x y*S u x y/16 = px u x ∧
    (4*u)^3*(R u x y*S u x y+1)*(R u x y-S u x y)/128 = py u x y := by
  obtain ⟨hx,hb,hl⟩ := h.factors
  have hq := sub_ne_zero.mpr (Ne.symm h.sep)
  have hy := h.yn
  constructor
  · rw [mul_assoc,h.prod];unfold px;ring
  · rw [h.prod,h.diff]
    unfold py v
    field_simp
    rw [h.he];ring

theorem to_ablr [CharZero F] (h : Good u x y) :
    let X := -(4*u)^2*R u x y*S u x y/16
    let Y := (4*u)^3*(R u x y*S u x y+1)*(R u x y-S u x y)/128
    let m := (4*u)^2
    Y^2=X*(X^2+(m/8)*(m/8-1)*X+m^2/16^2) := by
  dsimp only
  rw [h.coordinates.1,h.coordinates.2,show (4*u)^2=16*u^2 by ring]
  exact ablr_eq (param_model h.nz h.yn h.he)

end Good
end MahlerTwist
