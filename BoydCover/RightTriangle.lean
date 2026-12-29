import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Square factors of a coprime product. -/
namespace BoydSquare

theorem pos_square_factor {a b c : ℤ} (ha : 0 < a) (hc : IsCoprime a b)
    (h : a * b = c ^ 2) : ∃ t : ℤ, 0 < t ∧ a = t ^ 2 := by
  obtain ⟨z,hz | hz⟩ := Int.sq_of_isCoprime hc h
  · refine ⟨|z|, abs_pos.mpr ?_, by rw [sq_abs, hz]⟩
    rintro rfl
    norm_num at hz
    omega
  · nlinarith [sq_nonneg z]

end BoydSquare
