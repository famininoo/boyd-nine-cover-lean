import BoydCover.SolvedOne
import BoydCover.SolvedThree
import BoydCover.BelyiCertificate

/-! No external Thue tables are assumed. -/
namespace CubicThue

open BoydBelyi

theorem full_table : HoshiTable := by
  constructor
  · intro x y h h1
    rcases (solve_one x y).mp h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h|h|h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro x y _ h
    exact (solve_three x y).mp h

/-- The integer-parameter classification on the rational degree-nine map. -/
theorem degree_nine (k : ℤ) (hk : 5 ≤ k) :
    (∃ x : ℚ, (k:ℚ)^2*(x^3+9*x^2-27)^3 = 729*x^6*(x+2)^2) ↔ k=5 ∨ k=32 :=
  fiber_iff full_table k hk

/-- Uniformity in the normalized ramification data. -/
theorem passport {F : Type*} [Field F] [CharZero F] (D : Passport F) (k : ℤ) (hk : 5 ≤ k) :
    liftAt D k ↔ k=5 ∨ k=32 := complete_elimination D full_table k hk

end CubicThue
