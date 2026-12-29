import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Two cubic polynomials have a common root exactly when
their 3-by-3 Bézout resultant is zero. -/
namespace CoverPlane
variable {K : Type*} [Field K]

def cub (a b c d x : K) := a*x^3+b*x^2+c*x+d

def bez (r s t u v w : K) := r*(w*(t+u)-v^2)-s*(s*w-v*t)+t*(s*v-t*(t+u))
def res (a b c d e f g h : K) :=
  bez (a*f-e*b) (a*g-e*c) (a*h-e*d) (b*g-f*c) (b*h-f*d) (c*h-g*d)

open Polynomial in
lemma quad_root [IsAlgClosed K] (b c : K) : ∃ x : K, x^2+b*x+c=0 := by
  have hle : (C b*X + C c).natDegree < 2 := by
    have hm := natDegree_mul_le (p:=C b) (q:=X)
    have ha := natDegree_add_le (C b*X) (C c)
    simp only [natDegree_C,natDegree_X] at hm ha
    omega
  have hn : (X^2+(C b*X+C c)).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact hle),natDegree_X_pow]
  have hd : (X^2+(C b*X+C c)).degree ≠ 0 := by
    intro hh
    rw [natDegree_eq_of_degree_eq_some hh] at hn;contradiction
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨x,by simpa [IsRoot,add_assoc] using hx⟩

open Polynomial in
lemma cubic_root [IsAlgClosed K] (b c d : K) : ∃ x : K, cub 1 b c d x=0 := by
  have hle : (C b*X^2 + C c*X+C d).natDegree < 3 := by
    have hm := natDegree_mul_le (p:=C b) (q:=X^2)
    have hm' := natDegree_mul_le (p:=C c) (q:=X)
    have ha := natDegree_add_le (C b*X^2) (C c*X)
    have ha' := natDegree_add_le (C b*X^2+C c*X) (C d)
    simp only [natDegree_C,natDegree_X_pow,natDegree_X] at hm hm' ha ha'
    omega
  have hn : (X^3+(C b*X^2+C c*X+C d)).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact hle),natDegree_X_pow]
  have hd : (X^3+(C b*X^2+C c*X+C d)).degree ≠ 0 := by
    intro hh
    rw [natDegree_eq_of_degree_eq_some hh] at hn;contradiction
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨x,by simpa [cub,IsRoot,add_assoc] using hx⟩

lemma split_cubic [IsAlgClosed K] {a : K} (ha : a≠0) (b c d : K) :
    ∃ x y z : K, b= -a*(x+y+z) ∧ c=a*(x*y+y*z+z*x) ∧ d= -a*x*y*z := by
  obtain ⟨x,hx⟩ := cubic_root (b/a) (c/a) (d/a)
  obtain ⟨y,hy⟩ := quad_root (b/a+x) (c/a+(b/a+x)*x)
  unfold cub at hx
  let z := -b/a-x-y
  refine ⟨x,y,z,?_,?_,?_⟩
  · dsimp only [z];field_simp;ring
  · dsimp only [z];field_simp at hy ⊢
    linear_combination hy
  · dsimp only [z];field_simp at hx hy ⊢
    linear_combination hx-x*hy

set_option maxHeartbeats 2000000 in
lemma res_formula (a x y z e f g h : K) :
    res a (-a*(x+y+z)) (a*(x*y+y*z+z*x)) (-a*x*y*z) e f g h =
      -(a^3)*cub e f g h x*cub e f g h y*cub e f g h z := by
  unfold res bez cub
  ring

theorem res_iff [IsAlgClosed K] {a : K} (ha : a≠0) (b c d e f g h : K) :
    res a b c d e f g h=0 ↔ ∃ x, cub a b c d x=0 ∧ cub e f g h x=0 := by
  obtain ⟨x,y,z,hb,hc,hd⟩ := split_cubic ha b c d
  rw [hb,hc,hd,res_formula]
  have hf (t : K) : cub a (-a*(x+y+z)) (a*(x*y+y*z+z*x)) (-a*x*y*z) t =
      a*(t-x)*(t-y)*(t-z) := by unfold cub;ring
  simp only [hf,mul_eq_zero,neg_eq_zero,pow_eq_zero_iff (by decide : (3:ℕ)≠0),ha,
    sub_eq_zero,false_or]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨x,Or.inl (Or.inl rfl),h⟩
    · exact ⟨y,Or.inl (Or.inr rfl),h⟩
    · exact ⟨z,Or.inr rfl,h⟩
  · rintro ⟨t,(rfl|rfl)|rfl,ht⟩
    · exact Or.inl (Or.inl ht)
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht
end CoverPlane
