import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Fixed points of decomposition automorphisms from approximations
of arbitrarily high precision. -/
namespace CoverPlane
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (f : K ≃ₐ[ℚ] K)
    (hf : ∀ x, v (f x)=v x)

include hv hf in
lemma lower_moved {z : K} (hz : f z≠z) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a : ℤ, δ≤v (a-z) := by
  refine ⟨v (f z-z),v.pos (sub_ne_zero.mpr hz),?_⟩
  intro a
  have h1 := hv (f z-a) (a-z)
  have he : f z-(a:K)=f (z-a) := by rw [map_sub,map_intCast]
  rw [sub_add_sub_cancel,he,hf,v.map_sub z, sup_idem] at h1
  exact h1

include hv hf in
lemma lower_list {L : Multiset K} (h : ∀ z∈L, f z≠z) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a : ℤ, δ≤v ((L.map (fun z => (a:K)-z)).prod) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @cons z L ih =>
    obtain ⟨d,hd,h1⟩ := lower_moved v hv f hf (h z (by simp))
    obtain ⟨e,he,h2⟩ := ih (fun t ht => h t (by simp [ht]))
    refine ⟨d*e,mul_pos hd he,fun a => ?_⟩
    rw [Multiset.map_cons,Multiset.prod_cons,v.map_mul]
    exact mul_le_mul (h1 a) (h2 a) he.le (v.nonneg _)

include hv hf in
lemma fixed_of_approx [IsAlgClosed K] (p : K[X]) (hp : p≠0)
    (h3 : v 3<1) (h : ∀ n : ℕ, ∃ a b : ℤ, p.eval (a:K)=3^n*b) :
    ∃ z : K, p.eval z=0 ∧ f z=z := by
  by_contra! hn
  obtain ⟨d,hd,hL⟩ := lower_list v hv f hf (L:=p.roots)
    (fun z hz => hn z ((mem_roots hp).mp hz))
  have hl := v.pos (leadingCoeff_ne_zero.mpr hp)
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (mul_pos hl hd) h3
  obtain ⟨a,b,hb⟩ := h n
  have h1 := congrArg v hb
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots,v.map_mul,v.map_mul,v.map_pow] at h1
  have h2 : v 3^n*v b≤v 3^n := by
    apply mul_le_of_le_one_right (pow_nonneg (v.nonneg _) _)
    exact IsNonarchimedean.apply_intCast_le_one hv
  have h3' := mul_le_mul_of_nonneg_left (hL a) hl.le
  rw [h1] at h3'
  exact not_lt_of_ge (h3'.trans h2) hn'

end CoverPlane
