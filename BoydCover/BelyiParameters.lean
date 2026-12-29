import BoydCover.ThueCertificate
import BoydCover.RightTriangle
import BoydCover.BelyiElimination

/-! Passage from arbitrary rational coordinates to Hoshi's two Thue lists. -/
namespace BoydBelyi

def fiber (k : ℤ) (x : ℚ) : Prop :=
  (k:ℚ)^2*(x^3+9*x^2-27)^3 = 729*x^6*(x+2)^2

theorem homogeneous (k : ℤ) (x : ℚ) (h : fiber k x) :
    let a := x.num
    let b : ℤ := x.den
    k^2*(a^3+9*a^2*b-27*b^3)^3=729*a^6*(a+2*b)^2*b := by
  dsimp only
  have hb : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  unfold fiber at h
  rw [← Rat.num_div_den x] at h
  field_simp at h
  apply Int.cast_injective (α:=ℚ)
  push_cast
  linear_combination h

theorem reduce_homogeneous {a b k : ℤ} (hk : 5 ≤ k) (hb : 0 < b) (hc : IsCoprime a b)
    (h : k^2*(a^3+9*a^2*b-27*b^3)^3=729*a^6*(a+2*b)^2*b) :
    ∃ B C : ℤ, 0 < C ∧ IsCoprime B C ∧
      B^2=a^3+9*a^2*C^2-27*C^6 ∧ k*B^3=27*a^3*(a+2*C^2)*C := by
  let u := a^3+9*a^2*b-27*b^3
  have eq : k^2*u^3=729*a^6*(a+2*b)^2*b := h
  have h0 : u ≠ 0 := by
    intro hu
    rw [hu] at eq
    have hx : a=0 ∨ a+2*b=0 := by
      by_contra! hn
      have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num : (729:ℤ) ≠ 0) (pow_ne_zero 6 hn.1)) (pow_ne_zero 2 hn.2)) hb.ne'
      exact hne (by rw [← eq]; ring)
    dsimp [u] at hu
    rcases hx with hx|hx
    · rw [hx] at hu
      exact mul_ne_zero (by norm_num : (-27:ℤ)≠0) (pow_ne_zero 3 hb.ne')
        (by linear_combination hu)
    · rw [eq_neg_of_add_eq_zero_left hx] at hu
      exact pow_ne_zero 3 hb.ne' (by linear_combination hu)
  have hprim : IsCoprime u b := by
    rw [show u=a^3+(9*a^2-27*b^2)*b by dsimp [u]; ring]
    exact hc.pow_left.add_mul_right_left _
  have hmul : (k*u)^2*(u*b)=(27*a^3*(a+2*b)*b)^2 := by
    linear_combination b*eq
  have hsk : (↑(k*u) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (show k ≠ 0 by omega) h0
  have hsq : IsSquare (u*b) := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨(↑(27*a^3*(a+2*b)*b:ℤ) : ℚ)/(↑(k*u):ℚ),?_⟩
    rw [← sq,div_pow]
    apply (eq_div_iff (pow_ne_zero 2 hsk)).mpr
    rw [mul_comm]
    exact_mod_cast hmul
  obtain ⟨z,hz⟩ := hsq
  rw [← sq] at hz
  have hu : 0 < u := by
    have hp : 0 ≤ u*b := hz.symm ▸ sq_nonneg z
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hp hb) (Ne.symm h0)
  obtain ⟨B,_,hB⟩ := BoydSquare.pos_square_factor hu hprim hz
  obtain ⟨C,hC,hC'⟩ := BoydSquare.pos_square_factor hb hprim.symm
    (c:=z) (by rw [mul_comm,hz])
  have hBC : IsCoprime B C := by
    rw [hB,hC',sq,sq] at hprim
    exact hprim.of_mul_left_left.of_mul_right_left
  have hf : B^2=a^3+9*a^2*C^2-27*C^6 := by
    rw [← hB]
    dsimp [u]
    rw [hC']
    ring
  have he : (k*B^3)^2=(27*a^3*(a+2*C^2)*C)^2 := by
    rw [hB,hC'] at eq
    linear_combination eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · exact ⟨B,C,hC,hBC,hf,he⟩
  · exact ⟨-B,C,hC,hBC.neg_left,by rw [neg_sq,hf],by linear_combination -he⟩

theorem fiber_iff (H : HoshiTable) (k : ℤ) (hk : 5 ≤ k) :
    (∃ x : ℚ, fiber k x) ↔ k=5 ∨ k=32 := by
  constructor
  · rintro ⟨x,hx⟩
    have hb : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
    obtain ⟨B,C,hC,hBC,hf,hg⟩ := reduce_homogeneous hk hb
      (Rat.isCoprime_num_den x) (homogeneous k x hx)
    exact exceptional H hk hC hf hg hBC
  · rintro (rfl|rfl)
    · exact ⟨3,by norm_num [fiber]⟩
    · exact ⟨-6,by norm_num [fiber]⟩

theorem special_value {t : ℚ} {k : ℤ}
    (h : (k:ℚ)^2 / 16 * (P (-(9/2)) 0 (27/8) t)^3 =
      -(729/32)*t^6*(t-1)^2) : fiber k (-2*t) := by
  unfold fiber P at *
  linear_combination -8192*h

end BoydBelyi
