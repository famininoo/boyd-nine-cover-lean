import BoydCover.Oriented
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FunProp

/-! A real place where the orientation discriminant is negative. -/
namespace CoverPlane
open Finset IntermediateField
open scoped Classical
noncomputable section

lemma real_direction (m : ℝ) (hm : m≠0) :
    ∃ a : ℝ, dir m a=0 ∧ 4-a^2<0 := by
  let f (y : ℝ) := y^4-6*y^2+(8-m)*y-3
  have h0 : f 0= -3 := by unfold f;ring
  have h1 : f 1= -m := by unfold f;ring
  have h2 : f (-3)=3*m := by unfold f;ring
  have hc : Continuous f := by unfold f;fun_prop
  have he : ∃ y : ℝ, -3≤y ∧ y≤1 ∧ f y=0 := by
    rcases lt_or_gt_of_ne hm with h|h
    · have ht : 0∈Set.Icc (f 0) (f 1) := ⟨by linarith,by linarith⟩
      obtain ⟨y,⟨hy,hy'⟩,hh⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hc.continuousOn ht
      exact ⟨y,by linarith,hy',hh⟩
    · have ht : 0∈Set.Icc (f 0) (f (-3)) := ⟨by linarith,by linarith⟩
      obtain ⟨y,⟨hy,hy'⟩,hh⟩ := intermediate_value_Icc' (by norm_num : (-3:ℝ)≤0)
        hc.continuousOn ht
      exact ⟨y,hy,by linarith,hh⟩
  obtain ⟨y,hy,hy',hh⟩ := he
  have ha : y≠0 := by intro h;rw [h] at hh;linarith
  have hb : y<1 := lt_of_le_of_ne hy' (by
    intro h;rw [h] at hh;apply hm;linarith)
  have hd : -3<y := lt_of_le_of_ne hy (by
    intro h;rw [← h] at hh;apply hm;linarith)
  refine ⟨3/y-1,?_,?_⟩
  · unfold dir A
    field_simp
    unfold f at hh
    linear_combination -27*hh
  · rw [show 4-(3/y-1)^2=3*(y-1)*(y+3)/y^2 by field_simp;ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      (sq_pos_of_ne_zero ha)

lemma real_on_adjoin (j : K →ₐ[ℚ] ℂ) (h : K) (a : ℝ) (hj : j h=(a:ℂ)) {x : K}
    (hx : x∈IntermediateField.adjoin ℚ ({h}:Set K)) :
    ∃ b : ℝ, j x=(b:ℂ) := by
  apply IntermediateField.adjoin_induction ℚ (p:=fun y _ => ∃ b : ℝ, j y=(b:ℂ)) _ _ _ _ _ hx
  · intro y hy
    exact ⟨a,by rw [show y=h from hy];exact hj⟩
  · intro b
    exact ⟨(b:ℝ),by simp⟩
  · rintro y z _ _ ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨b+c,by rw [map_add,hb,hc,Complex.ofReal_add]⟩
  · rintro y _ ⟨b,hb⟩
    exact ⟨b⁻¹,by rw [map_inv₀,hb,Complex.ofReal_inv]⟩
  · rintro y z _ _ ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨b*c,by rw [map_mul,hb,hc,Complex.ofReal_mul]⟩

variable {m : ℤ} {h z t r : K}

lemma lifted (hm : m≠0) (hm' : m≠16) (hh : h∈dirs (emb m)) :
    ∃ (j : K →ₐ[ℚ] ℂ) (a : ℝ), j h=(a:ℂ) ∧ 4-a^2<0 := by
  let : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let S := dirs (emb m)
  let U := dirs (m:ℂ)
  have hc : U.card=4 := dirs_card (by exact_mod_cast hm) (by exact_mod_cast hm')
  have hinj : Function.Injective j := j.injective
  have hs : (S.image j).card=4 := by rw [card_image_of_injective _ hinj];exact dir_degree hm hm'
  have he : S.image j = U := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    apply (dirs_mem _ _).mpr
    have h' := congrArg j ((dirs_mem _ _).mp ha)
    rw [map_intCast] at h'
    simpa only [dir,A,map_add,map_sub,map_pow,map_mul,map_intCast,map_ofNat,map_one,map_zero] using h'
  obtain ⟨a,ha,ha'⟩ := real_direction (m:ℝ) (by exact_mod_cast hm)
  have hu : (a:ℂ)∈U := by
    apply (dirs_mem _ _).mpr
    unfold dir A at *
    exact_mod_cast ha
  rw [← he] at hu
  obtain ⟨x,hx,hj⟩ := mem_image.mp hu
  obtain ⟨f,hf⟩ := dir_trans hm hm' h hh x hx
  exact ⟨j.comp f.toAlgHom,a,(congrArg j hf).trans hj,ha'⟩

lemma Triple.vand_out (T : Triple m h z t r) :
    Axis.vand z t r∉IntermediateField.adjoin ℚ ({h}:Set K) := by
  intro he
  obtain ⟨j,a,hj,ha⟩ := lifted T.hm T.hm' T.hd
  obtain ⟨b,hb⟩ := real_on_adjoin j h a hj he
  have h' := congrArg j T.orient_eq
  simp only [map_pow,map_mul,map_sub,map_ofNat,hb,hj] at h'
  have hb' : b^2=27*(4-a^2) := by exact_mod_cast h'
  nlinarith [sq_nonneg b]

end
end CoverPlane
