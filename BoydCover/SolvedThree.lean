import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.IntervalCases
import BoydCover.ThueCertificate

/-! A direct use of FLT(3) on the companion equation. -/
namespace CubicThue

open BoydBelyi

def H (x y : ℤ) := x^2+x*y+y^2
def G (x y : ℤ) := x^3+6*x^2*y+3*x*y^2-y^3

lemma covariant (x y : ℤ) : G x y ^ 2 + 3*cubic x y ^ 2 = 4*H x y ^ 3 := by
  unfold G H cubic;ring

lemma hessian_three {x y : ℤ} (h : cubic x y=3) : H x y=3 := by
  have hs := covariant x y
  rw [h] at hs
  have hn : 6*H x y ≠ 0 := by
    intro he
    have hz : H x y=0 := by omega
    rw [hz] at hs
    nlinarith [sq_nonneg (G x y)]
  have he : (9+G x y)^3+(9-G x y)^3=(6*H x y)^3 := by linear_combination 54*hs
  have hg : G x y=9 ∨ G x y= -9 := by
    by_contra hh
    exact fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree _ _ _
      (by omega : 9+G x y≠0) (by omega : 9-G x y≠0) hn he
  have hh : H x y ^ 3=27 := by
    rcases hg with h'|h' <;> rw [h'] at hs <;> nlinarith
  have hf : (H x y-3)*(H x y ^ 2+3*H x y+9)=0 := by linear_combination hh
  have := (mul_eq_zero.mp hf).resolve_right (by nlinarith [sq_nonneg (2*H x y+3)])
  omega

theorem solve_three (x y : ℤ) :
    cubic x y=3 ↔ (x= -1 ∧ y= -1) ∨ (x= -1 ∧ y=2) ∨ (x=2 ∧ y= -1) := by
  constructor
  · intro h
    have he := hessian_three h
    unfold H at he
    have hx : -2≤x ∧ x≤2 := by constructor <;> nlinarith [sq_nonneg (x+2*y)]
    have hy : -2≤y ∧ y≤2 := by constructor <;> nlinarith [sq_nonneg (2*x+y)]
    obtain ⟨h1,h2⟩ := hx
    obtain ⟨h3,h4⟩ := hy
    interval_cases x <;> interval_cases y <;> first | decide | exact absurd h (by decide)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

end CubicThue
