import BoydCover.Cubic
import Mathlib.Tactic.FunProp

/-! Archimedean estimates for cubic units, and common interpolation bounds. -/
namespace CubicThue

structure Roots where
  x : ℝ
  y : ℝ
  z : ℝ
  x_gt : 1 < x
  y_lt : y < -1
  z_small : -1 < z ∧ z < 0
  hx : x^3=3*x+1
  hy : y^3=3*y+1
  hz : z^3=3*z+1
  hxy : y=2-x^2
  hxz : z=x^2-x-2

lemma roots_exist : Nonempty Roots := by
  let f (x : ℝ) := x^3-3*x-1
  have hlt : (187:ℝ)/100 ≤ 188/100 := by norm_num
  have hmem : (0:ℝ) ∈ Set.Icc (f (187/100)) (f (188/100)) := by
    constructor <;> norm_num [f]
  obtain ⟨x,⟨h1,h2⟩,h3⟩ := intermediate_value_Icc hlt (show ContinuousOn f _ by unfold f;fun_prop) hmem
  have h : x^3=3*x+1 := by unfold f at h3;linarith
  have hsq1 : (187/100:ℝ)^2 ≤ x^2 := by nlinarith
  have hsq2 : x^2 ≤ (188/100:ℝ)^2 := by nlinarith
  refine ⟨x,2-x^2,x^2-x-2,by linarith,by linarith,⟨by linarith,by linarith⟩,h,?_,?_,rfl,rfl⟩
  · linear_combination (-x^3+3*x-1)*h
  · linear_combination (x^3-3*x^2+3)*h

def C.ev (v : C) (x : ℝ) : ℝ := v.a+v.b*x+v.c*x^2

namespace C
variable {x : ℝ}

lemma ev_mul (hx : x^3=3*x+1) (v w : C) : (v*w).ev x=v.ev x*w.ev x := by
  simp only [ev,mul_a,mul_b,mul_c]
  push_cast
  linear_combination -((v.b:ℝ)*w.c+v.c*w.b+v.c*w.c*x)*hx

@[simp] lemma ev_add (v w : C) : (v+w).ev x=v.ev x+w.ev x := by
  simp [ev];ring

@[simp] lemma ev_sub (v w : C) : (v-w).ev x=v.ev x-w.ev x := by
  simp [ev];ring

@[simp] lemma ev_one : (1:C).ev x = 1 := by simp [ev]

set_option maxHeartbeats 500000 in
lemma ev_norm (r : Roots) (v : C) :
    v.ev r.x*v.ev r.y*v.ev r.z=(v.norm:ℝ) := by
  rw [r.hxy,r.hxz]
  unfold ev norm
  push_cast
  generalize (v.a:ℝ) = a
  generalize (v.b:ℝ) = b
  generalize (v.c:ℝ) = c
  have h := r.hx
  generalize r.x=x at *
  have h4 : x^4=3*x^2+x := by linear_combination x*h
  rw [show (2-x^2)^2=4-4*x^2+x^4 by ring,
      show (x^2-x-2)^2=x^4-2*x^3-3*x^2+4*x+4 by ring,h4,h]
  ring_nf
  have h5 : x^5=9*x+3+x^2 := by linear_combination (x^2+3)*h
  have h6 : x^6=9*x^2+6*x+1 := by linear_combination (x^3+3*x+1)*h
  simp only [h,h4,h5,h6]
  ring

end C

variable {α : Type} {s : Set α}

def Bnd (s : Set α) (f : α → ℝ) := ∃ B : ℝ, ∀ g ∈ s, |f g| ≤ B

namespace Bnd

lemma trans {f g : α → ℝ} (h : Bnd s f) (he : ∀ a, g a=f a) : Bnd s g :=
  (funext he : g=f).symm ▸ h

lemma plus {f g : α → ℝ} (hf : Bnd s f) (hg : Bnd s g) : Bnd s (fun x => f x+g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  exact ⟨m+n,fun x hx => (abs_add_le _ _).trans (add_le_add (hm x hx) (hn x hx))⟩

lemma minus {f g : α → ℝ} (hf : Bnd s f) (hg : Bnd s g) : Bnd s (fun x => f x-g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n,fun x hx => ?_⟩
  dsimp only
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hm x hx) (by rw [abs_neg]; exact hn x hx))

lemma scale {f : α → ℝ} (hf : Bnd s f) (k : ℝ) : Bnd s (fun x => f x*k) := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m*|k|,fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm x hx) (abs_nonneg _)

lemma log_finite {f : α → ℝ} (hf : Bnd s (fun g => Real.log (f g))) : Bnd s f := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨Real.exp B,fun g hg => ?_⟩
  by_cases h : f g = 0
  · rw [h,abs_zero]; exact (Real.exp_pos B).le
  have hlog := (abs_le.mp (hB g hg)).2
  have h' := Real.exp_le_exp.mpr hlog
  dsimp only at h'
  rw [← Real.log_abs,Real.exp_log (abs_pos.mpr h)] at h'
  exact h'

lemma finite_int {f : α → ℤ} (hf : Bnd s (fun g => (f g:ℝ))) : (f '' s).Finite := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨N,hN⟩ := exists_nat_gt B
  apply (Set.finite_Icc (-(N:ℤ)) (N:ℤ)).subset
  rintro z ⟨g,hg,rfl⟩
  have h := abs_le.mp ((hB g hg).trans hN.le)
  dsimp only at h
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

end Bnd

lemma interpolate {f : α → C} (r : Roots)
    (hx : Bnd s (fun g => (f g).ev r.x))
    (hy : Bnd s (fun g => (f g).ev r.y))
    (hz : Bnd s (fun g => (f g).ev r.z)) :
    (f '' s).Finite := by
  have hxy : r.x-r.y ≠ 0 := by linarith [r.x_gt,r.y_lt]
  have hzy : r.z-r.y ≠ 0 := by linarith [r.z_small.1,r.y_lt]
  have hxz : r.x-r.z ≠ 0 := by linarith [r.x_gt,r.z_small.2]
  have h1 : Bnd s (fun g => ((f g).b:ℝ)+(f g).c*(r.x+r.y)) := by
    apply ((hx.minus hy).scale (r.x-r.y)⁻¹).trans
    intro g;unfold C.ev
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hxy).mpr;ring
  have h2 : Bnd s (fun g => ((f g).b:ℝ)+(f g).c*(r.z+r.y)) := by
    apply ((hz.minus hy).scale (r.z-r.y)⁻¹).trans
    intro g;unfold C.ev
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hzy).mpr;ring
  have hc : Bnd s (fun g => ((f g).c:ℝ)) := by
    apply ((h1.minus h2).scale (r.x-r.z)⁻¹).trans
    intro g;rw [← div_eq_mul_inv]
    apply (eq_div_iff hxz).mpr;ring
  have hb : Bnd s (fun g => ((f g).b:ℝ)) :=
    (h1.minus (hc.scale (r.x+r.y))).trans (by intro;ring)
  have ha : Bnd s (fun g => ((f g).a:ℝ)) :=
    ((hx.minus (hb.scale r.x)).minus (hc.scale (r.x^2))).trans (by intro;unfold C.ev;ring)
  have h := ha.finite_int.prod (hb.finite_int.prod hc.finite_int)
  apply (h.image (fun t => C.mk t.1 t.2.1 t.2.2)).subset
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨((f g).a,(f g).b,(f g).c),⟨⟨g,hg,rfl⟩,⟨g,hg,rfl⟩,⟨g,hg,rfl⟩⟩,rfl⟩

namespace CU

lemma ev_ne (g : CU) {x : ℝ} (hx : x^3=3*x+1) : g.val.ev x ≠ 0 := by
  intro he
  have h := C.ev_mul hx g.val g.val.adj
  rw [C.times_adj,g.hn,Int.cast_one,C.ev_one,he,zero_mul] at h
  exact one_ne_zero h

noncomputable def ap (r : Roots) : ArchPair CU where
  p g := Real.log (g.val.ev r.x)
  q g := Real.log (g.val.ev r.y)
  pm a b := by rw [mul_val,C.ev_mul r.hx,Real.log_mul (ev_ne a r.hx) (ev_ne b r.hx)]
  qm a b := by rw [mul_val,C.ev_mul r.hy,Real.log_mul (ev_ne a r.hy) (ev_ne b r.hy)]
  small B := by
    let s := {g : CU | |Real.log (g.val.ev r.x)| ≤ B ∧ |Real.log (g.val.ev r.y)| ≤ B}
    have hx : Bnd s (fun g => Real.log (g.val.ev r.x)) := ⟨B,fun _ h => h.1⟩
    have hy : Bnd s (fun g => Real.log (g.val.ev r.y)) := ⟨B,fun _ h => h.2⟩
    have hz : Bnd s (fun g => Real.log (g.val.ev r.z)) := by
      apply ((hx.plus hy).scale (-1)).trans
      intro g
      have h := congrArg Real.log (C.ev_norm r g.val)
      rw [g.hn,Int.cast_one,Real.log_one,Real.log_mul
        (mul_ne_zero (ev_ne g r.hx) (ev_ne g r.hy)) (ev_ne g r.hz),
        Real.log_mul (ev_ne g r.hx) (ev_ne g r.hy)] at h
      linarith
    exact (interpolate (f:=CU.val) r hx.log_finite hy.log_finite hz.log_finite).of_finite_image
      (fun _ _ _ _ h => CU.ext h)

end CU
end CubicThue
