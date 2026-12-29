import BoydCover.UnramifiedTest
import BoydCover.PositiveDensity
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Sharp unramified root criterion via valuation rings. -/
namespace CoverPlane.Rigid
open LocalNine IsLocalRing
noncomputable section

variable {F : Type} [Field F] [CharZero F] (A : ValuationSubring F)

omit [CharZero F] in
lemma invert {x : F} {m : ℤ} (hx : x≠0) :
    P (m:F) x=0 ↔ Pstar (m:F) x⁻¹=0 := by
  have he : P (m:F) x=x^9*Pstar (m:F) x⁻¹ := by
    unfold P Pstar;field_simp
  rw [he,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hx)

lemma charts (m : ℤ) :
    (∃ x : F, P (m:F) x=0) ↔
    ((∃ x : A, P (m:A) x=0) ∨ (∃ t : A, Pstar (m:A) t=0)) := by
  have he (x : A) : P (m:A) x=0 ↔ P (m:F) (x:F)=0 := by
    rw [← map_eq_zero_iff (algebraMap A F) (IsFractionRing.injective A F)]
    unfold P
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_intCast]
    rfl
  have hs (x : A) : Pstar (m:A) x=0 ↔ Pstar (m:F) (x:F)=0 := by
    rw [← map_eq_zero_iff (algebraMap A F) (IsFractionRing.injective A F)]
    unfold Pstar
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_intCast,map_one]
    rfl
  constructor
  · rintro ⟨x,hx⟩
    rcases A.mem_or_inv_mem x with h|h
    · exact Or.inl ⟨⟨x,h⟩,(he _).mpr hx⟩
    by_cases hz : x=0
    · exact Or.inl ⟨0,(he _).mpr (by rw [hz] at hx;exact hx)⟩
    exact Or.inr ⟨⟨x⁻¹,h⟩,(hs _).mpr ((invert hz).mp hx)⟩
  · rintro (⟨x,hx⟩|⟨t,ht⟩)
    · exact ⟨x,(he x).mp hx⟩
    have h := (hs t).mp ht
    by_cases hn : (t:F)=0
    · rw [hn] at h
      have h0 : (m:F)=0 := by simpa [Pstar] using h
      exact ⟨0,by rw [h0];simp [P]⟩
    exact ⟨(t:F)⁻¹,(invert (inv_ne_zero hn)).mpr (by rw [inv_inv];exact h)⟩

variable [HenselianLocalRing A] [Algebra ℤ_[3] A] [IsAlgClosed (ResidueField A)]

theorem exact_parameter (hmax : maximalIdeal A=Ideal.span ({3}:Set A)) (m : ℤ) :
    (∃ x : F, M (m:F) x=0) ↔ m%27=25 ∨ m%243=27 ∨ 729∣m :=
  (charts A m).trans (strict hmax m)

theorem exact_square (hmax : maximalIdeal A=Ideal.span ({3}:Set A)) (k : ℤ) :
    (∃ x : F, M ((k:F)^2) x=0) ↔ k%27=0 ∨ k%27=5 ∨ k%27=22 := by
  rw [← Int.cast_pow]
  exact (exact_parameter A hmax _).trans (safe_square k)

end
end CoverPlane.Rigid
