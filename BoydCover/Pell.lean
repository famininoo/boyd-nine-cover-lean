import BoydCover.Arch
import Mathlib.Analysis.Real.Sqrt

/-! Integral relative units of norm one in the extension by √(3θ²−3). -/
namespace CubicThue

def D : C := ⟨-3,0,3⟩

@[ext] structure PU where
  p : C
  q : C
  good : p^2-D*q^2=1

namespace PU
instance : One PU := ⟨⟨1,0,by simp⟩⟩
instance : Mul PU := ⟨fun x y =>
  ⟨x.p*y.p+D*x.q*y.q,x.p*y.q+x.q*y.p,by
    rw [show (x.p*y.p+D*x.q*y.q)^2-D*(x.p*y.q+x.q*y.p)^2=
      (x.p^2-D*x.q^2)*(y.p^2-D*y.q^2) by ring,x.good,y.good,one_mul]⟩⟩
instance : Inv PU := ⟨fun x => ⟨x.p,-x.q,by rw [neg_sq,x.good]⟩⟩
@[simp] lemma one_p : (1:PU).p=1 := rfl
@[simp] lemma one_q : (1:PU).q=0 := rfl
@[simp] lemma mul_p (x y : PU) : (x*y).p=x.p*y.p+D*x.q*y.q := rfl
@[simp] lemma mul_q (x y : PU) : (x*y).q=x.p*y.q+x.q*y.p := rfl
@[simp] lemma inv_p (x : PU) : (x⁻¹).p=x.p := rfl
@[simp] lemma inv_q (x : PU) : (x⁻¹).q= -x.q := rfl
instance : CommGroup PU where
  mul_assoc := by intros;apply PU.ext <;> simp <;> ring
  one_mul := by intros;apply PU.ext <;> simp
  mul_one := by intros;apply PU.ext <;> simp
  mul_comm := by intros;apply PU.ext <;> simp <;> ring
  inv_mul_cancel := by
    intro x;apply PU.ext
    · simp only [mul_p,inv_p,inv_q,one_p]
      linear_combination x.good
    · simp only [mul_q,inv_p,inv_q,one_q];ring

lemma dee (x : ℝ) : D.ev x = 3*x^2-3 := by
  simp [C.ev,D];ring

lemma ev_eq (g : PU) {x : ℝ} (hx : x^3=3*x+1) :
    g.p.ev x ^ 2 - (3*x^2-3)*(g.q.ev x)^2=1 := by
  have h := congrArg (fun t : C => t.ev x) g.good
  rw [C.ev_sub,sq,sq,C.ev_mul hx,C.ev_mul hx,C.ev_mul hx,dee,C.ev_one] at h
  simpa only [sq] using h

lemma p_ne (g : PU) : g.p≠0 := by
  intro he
  obtain ⟨r⟩ := roots_exist
  have h := g.ev_eq r.hx
  rw [he,show (0:C).ev r.x =0 by simp [C.ev]] at h
  nlinarith [mul_nonneg (show 0≤3*r.x^2-3 by nlinarith [r.x_gt]) (sq_nonneg (g.q.ev r.x))]

lemma sq_fiber (g : PU) (h : (g^2).q=0) : g.q=0 := by
  rw [sq,mul_q,show g.p*g.q+g.q*g.p=2*(g.p*g.q) by ring] at h
  exact (C.no_zero ((C.no_zero h).resolve_left (by decide))).resolve_left g.p_ne

noncomputable def realVal (x : ℝ) (g : PU) := g.p.ev x+Real.sqrt (3*x^2-3)*g.q.ev x
noncomputable def logVal (x : ℝ) (g : PU) := Real.log (realVal x g)

section
variable {x : ℝ} (hx : x^3=3*x+1) (hd : 0<3*x^2-3)
include hx hd

lemma real_inv (g : PU) : realVal x g*realVal x g⁻¹=1 := by
  simp only [realVal,inv_p,inv_q]
  rw [show (-g.q).ev x= -g.q.ev x by simp [C.ev]; ring]
  have h := Real.sq_sqrt hd.le
  linear_combination g.ev_eq hx - (g.q.ev x)^2*h

lemma real_ne (g : PU) : realVal x g≠0 :=
  left_ne_zero_of_mul_eq_one (real_inv hx hd g)

lemma log_mul (g h : PU) : logVal x (g*h)=logVal x g+logVal x h := by
  unfold logVal
  rw [← Real.log_mul (real_ne hx hd g) (real_ne hx hd h)]
  congr 1
  simp only [realVal,mul_p,mul_q,C.ev_add,C.ev_mul hx,dee]
  linear_combination -g.q.ev x*h.q.ev x*Real.sq_sqrt hd.le

lemma bounded_real {s : Set PU} (h : Bnd s (logVal x)) :
    Bnd s (fun g => g.p.ev x) ∧ Bnd s (fun g => g.q.ev x) := by
  have h1 : Bnd s (realVal x) := Bnd.log_finite h
  have h2 : Bnd s (fun g => realVal x g⁻¹) := by
    apply Bnd.log_finite
    apply (h.scale (-1)).trans
    intro g
    rw [show realVal x g⁻¹ = (realVal x g)⁻¹ from eq_inv_of_mul_eq_one_right (real_inv hx hd g)]
    rw [Real.log_inv,logVal];ring
  constructor
  · apply ((h1.plus h2).scale (1/2)).trans
    intro g
    simp only [realVal,inv_p,inv_q]
    rw [show (-g.q).ev x= -g.q.ev x by simp [C.ev]; ring];ring
  · apply ((h1.minus h2).scale (2*Real.sqrt (3*x^2-3))⁻¹).trans
    intro g
    simp only [realVal,inv_p,inv_q]
    rw [show (-g.q).ev x= -g.q.ev x by simp [C.ev]; ring]
    have hr := Real.sqrt_pos.mpr hd
    rw [← div_eq_mul_inv]
    apply (eq_div_iff (mul_ne_zero (by norm_num) hr.ne')).mpr
    ring
end

lemma bounded_complex (s : Set PU) (r : Roots) :
    Bnd s (fun g => g.p.ev r.z) ∧ Bnd s (fun g => g.q.ev r.z) := by
  have hd : 0<3-3*r.z^2 := by nlinarith [r.z_small.1,r.z_small.2]
  constructor
  · refine ⟨1,fun g _ => ?_⟩
    dsimp
    nlinarith [g.ev_eq r.hz,mul_nonneg hd.le (sq_nonneg (g.q.ev r.z)),sq_abs (g.p.ev r.z)]
  · refine ⟨Real.sqrt (1/(3-3*r.z^2)),fun g _ => ?_⟩
    dsimp
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    apply (le_div_iff₀ hd).mpr
    nlinarith [g.ev_eq r.hz,sq_nonneg (g.p.ev r.z)]

noncomputable def ap (r : Roots) : ArchPair PU where
  p := logVal r.x
  q := logVal r.y
  pm := log_mul r.hx (by nlinarith [r.x_gt])
  qm := log_mul r.hy (by nlinarith [r.y_lt])
  small B := by
    let s := {g : PU | |logVal r.x g| ≤ B ∧ |logVal r.y g| ≤ B}
    have hx : Bnd s (logVal r.x) := ⟨B,fun _ h => h.1⟩
    have hy : Bnd s (logVal r.y) := ⟨B,fun _ h => h.2⟩
    obtain ⟨h1,h2⟩ := bounded_real r.hx (by nlinarith [r.x_gt]) hx
    obtain ⟨h3,h4⟩ := bounded_real r.hy (by nlinarith [r.y_lt]) hy
    obtain ⟨h5,h6⟩ := bounded_complex s r
    have hp := interpolate (f:=PU.p) r h1 h3 h5
    have hq := interpolate (f:=PU.q) r h2 h4 h6
    apply Set.Finite.of_finite_image (f:=fun g => (g.p,g.q)) ?_
        (fun _ _ _ _ h => PU.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    apply (hp.prod hq).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨g,hg,rfl⟩,⟨g,hg,rfl⟩⟩

end PU
end CubicThue
