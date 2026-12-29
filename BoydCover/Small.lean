import BoydCover.Split
import BoydCover.Classification

/-! All small-denominator fibres, including signs and the two zeroes. -/
namespace Nine
open BoydBelyi (ordinate_cases thue_one thue_three cubic)

def exceptions (k x : ℚ) :=
  (k=0 ∧ (x=0 ∨ x= -2)) ∨
  ((k=5 ∨ k= -5) ∧ x=3) ∨ ((k=32 ∨ k= -32) ∧ x= -6)

lemma realizes {k x : ℚ} (h : exceptions k x) : fiber k x := by
  rcases h with ⟨rfl,rfl|rfl⟩ | ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;> norm_num [fiber]

lemma integer {k x : ℚ} (hk : k.den=1) (h : fiber k x) : exceptions k x := by
  by_cases hz : k=0
  · subst k
    have h0 : x=0 ∨ x= -2 := by
      by_contra! he
      have hm : 729*x^6*(x+2)^2≠0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ he.1))
          (pow_ne_zero 2 (fun e => he.2 (by linarith)))
      exact hm (h.symm.trans (by ring))
    exact .inl ⟨rfl,h0⟩
  have hnum : (k.num:ℚ)=k := by simpa [hk] using k.num_div_den
  obtain ⟨A,B,C,hc,hgcd,hx,he,hg⟩ := point hz h
  rw [hk,Nat.cast_one,mul_one] at hg
  rcases ordinate_cases he hg hgcd with hb|⟨hb,D,hD⟩
  · have hf : cubic (A+3*C^2) (-(3*C^2)) = 1 := by
      unfold cubic
      rcases hb with rfl|rfl <;> linear_combination -he
    obtain ⟨rfl,rfl⟩ := thue_one CubicThue.full_table hc hf
    have hn : k.num≠0 := by simpa using hz
    exfalso;apply hn
    rcases hb with rfl|rfl
    · linear_combination hg
    · linear_combination -hg
  · have hf : cubic (D+C^2) (-(C^2)) = 3 := by
      unfold cubic
      apply mul_left_cancel₀ (by norm_num : (27:ℤ)≠0)
      rw [hD] at he
      rcases hb with rfl|rfl <;> linear_combination -he
    obtain ⟨rfl,hD'⟩ := thue_three CubicThue.full_table hc hf
    rw [hD] at hg hx
    right
    rcases hD' with rfl|rfl
    · right
      have hl : k.num=32 ∨ k.num= -32 := by
        rcases hb with rfl|rfl <;> norm_num at hg <;> omega
      exact ⟨by rw [← hnum];exact_mod_cast hl,by norm_num at hx;exact hx⟩
    · left
      have hl : k.num=5 ∨ k.num= -5 := by
        rcases hb with rfl|rfl <;> norm_num at hg <;> omega
      exact ⟨by rw [← hnum];exact_mod_cast hl,by norm_num at hx;exact hx⟩

theorem small {k x : ℚ} (hk : k.den < 4913) :
    fiber k x ↔ exceptions k x := by
  refine ⟨fun h => integer ?_ h,realizes⟩
  exact Classical.byContradiction (fun hn => (not_le.mpr hk) (denominator_gap h hn))

theorem s_integer {k x : ℚ}
    (hs : ∀ p : ℕ, p.Prime → p∣k.den → p%9≠1 ∧ p%9≠8) :
    fiber k x ↔ exceptions k x := by
  refine ⟨fun h => integer ?_ h,realizes⟩
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨_,_,hs'⟩ := denominator_split h
  exact (hs p hp hd).2 ((hs' p hp hd).resolve_left (hs p hp hd).1)

end Nine
