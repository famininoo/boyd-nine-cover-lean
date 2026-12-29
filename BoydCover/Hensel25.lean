import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Exact lifting on the neighbourhood of 25 modulo 27. -/
namespace LocalNine
open Polynomial
noncomputable section
abbrev red := (PadicInt.toZMod : ℤ_[3] →+* ZMod 3)

lemma red_zero (x : ℤ_[3]) : red x=0 ↔ (3:ℤ_[3])∣x := by
  unfold red
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num

lemma red_norm (x : ℤ_[3]) : red x=0 ↔ ‖x‖<1 := by
  rw [red_zero,PadicInt.norm_lt_one_iff_dvd];norm_num

lemma red_unit {x : ℤ_[3]} (h : red x≠0) : ‖x‖=1 := by
  exact le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt (mt (red_norm _).mpr h))

def T {R : Type} [CommRing R] (w : R) := w*(1+w)^2
def J {R : Type} [CommRing R] (s w : R) :=
  -2*w-29*w^2-199*w^3-690*w^4-1335*w^5-1515*w^6-1107*w^7-621*w^8-225*w^9 -
  9*s*(T w+9*(T w)^2+27*(T w)^3)
def poly (s : ℤ_[3]) := X+X^3-C s+3*J (C s) X
def spec {R : Type} [CommRing R] (m w : R) :=
  (1+3*w)^6*(5+9*w)^2 - m*(1+9*T w)^3

lemma eval_poly (s w : ℤ_[3]) :
    aeval w (poly s)=w+w^3-s+3*J s w := by
  simp [poly,J,T]

lemma spec_eq (s w : ℤ_[3]) :
    spec (25+27*s) w=27*aeval w (poly s) := by
  rw [eval_poly]
  unfold spec J T
  ring

lemma red_poly (s w : ℤ_[3]) : red (aeval w (poly s))= -red w-red s := by
  rw [eval_poly]
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,show (3:ZMod 3)=0 by decide,
    zero_mul,add_zero]
  exact (show ∀ a b : ZMod 3, a+a^3-b= -a-b by decide) _ _

lemma derivative_unit (s w : ℤ_[3]) : ‖aeval w (derivative (poly s))‖=1 := by
  apply red_unit
  have h : derivative (3:Polynomial ℤ_[3])=0 := by
    rw [show (3:Polynomial ℤ_[3])=C 3 by rw [map_ofNat],derivative_C]
  rw [poly,derivative_add,derivative_sub,derivative_add,derivative_X,derivative_pow,
    derivative_X,derivative_C,derivative_mul,h,zero_mul,zero_add]
  norm_num [map_ofNat]
  rw [show (3:ZMod 3)=0 by decide,zero_mul,zero_mul,add_zero,add_zero]
  exact one_ne_zero

theorem lift_unique (s : ℤ_[3]) : ∃! w : ℤ_[3], spec (25+27*s) w=0 := by
  have hd := derivative_unit s (-s)
  have h : ‖aeval (-s) (poly s)‖ < ‖aeval (-s) (derivative (poly s))‖^2 := by
    rw [hd,one_pow,← red_norm,red_poly,map_neg,neg_neg,sub_self]
  obtain ⟨w,hw,_,_,hu⟩ := hensels_lemma h
  refine ⟨w,by dsimp only;rw [spec_eq,hw,mul_zero],?_⟩
  intro v hv
  rw [spec_eq] at hv
  have hz := (mul_eq_zero.mp hv).resolve_left (by norm_num)
  apply hu _ hz
  rw [hd,← red_norm,map_sub,map_neg]
  have h1 := red_poly s v
  rw [hz,map_zero] at h1
  linear_combination h1

lemma spec_class {m w : ℤ_[3]} (h : spec m w=0) : 27∣m-25 := by
  let t := T w
  refine ⟨aeval w (poly 0)-(m-25)*(t+9*t^2+27*t^3),?_⟩
  have h0 := spec_eq 0 w
  unfold spec at h h0
  dsimp only [t]
  linear_combination h0-h

end
end LocalNine
