import BoydCover.WideNorm

/-! Irreducibility of the mod-three representation: the rational-root calculation. -/
namespace Wide

/-- The 3-division polynomial of y²=x(x+1)(x+λ) divided by no factor. -/
def psi (l x : ℚ) : ℚ := 3*x^4 + 4*(1+l)*x^3 + 6*l*x^2 - l^2

lemma parametrise {l x : ℚ} (h : psi l x=0) : ∃ w : ℚ, 16*l*(w+1)=w^3*(w+4) := by
  by_cases h0 : x=0
  · subst x
    have : l=0 := by unfold psi at h;nlinarith
    exact ⟨0,by rw [this];ring⟩
  by_cases h1 : x= -1
  · subst x
    have : l=1 := by unfold psi at h;nlinarith
    exact ⟨2,by rw [this];ring⟩
  let w := (l-x^2)/(x*(x+1))
  have hd : x*(x+1)≠0 := mul_ne_zero h0 (fun e => h1 (by linarith))
  have he : w*x*(x+1)=l-x^2 := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ hd
  have hx : w^2 = 4*x*(w+1) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    rw [show (x*(x+1))^2*w^2=(w*x*(x+1))^2 by ring,he]
    unfold psi at h
    linear_combination -h-4*x^2*(x+1)*he
  have hl : 4*l=x*w*(w+4) := by
    linear_combination -4*he-x*hx
  exact ⟨w, by linear_combination 4*(w+1)*hl-w*(w+4)*hx⟩

lemma integral_param {m : ℤ} {w : ℚ} (h : (m:ℚ)*(w+1)=w^3*(w+4)) :
    ∃ n : ℤ, m*(n+1)=n^3*(n+4) := by
  have hd : (w.den:ℚ)≠0 := by exact_mod_cast w.den_ne_zero
  have he : m*(w.num+w.den)*(w.den:ℤ)^3 =
      w.num^3*(w.num+4*w.den) := by
    rw [← Rat.num_div_den w] at h
    field_simp at h
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination h
  have hp : (w.den:ℤ) ∣ w.num^4 := by
    refine ⟨m*(w.num+w.den)*(w.den:ℤ)^2-4*w.num^3,?_⟩
    linear_combination -he
  have hd1 : (w.den:ℤ) ∣ 1 :=
    w.isCoprime_num_den.symm.pow_right.dvd_of_dvd_mul_left (by rw [mul_one];exact hp)
  have hpos : 0<(w.den:ℤ) := by exact_mod_cast w.den_pos
  have h1 : (w.den:ℤ)=1 := by
    have h2 := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hd1)
    omega
  rw [h1] at he
  exact ⟨w.num,by linear_combination he⟩

lemma isogeny_integer {m n : ℤ} (h : m*(n+1)=n^3*(n+4)) : m=0 ∨ m=16 := by
  have hd : n+1∣3 := by
    refine ⟨n^3+3*n^2-3*n+3-m,?_⟩
    linear_combination h
  have hnat := Int.natAbs_dvd_natAbs.mpr hd
  have he := (Nat.dvd_prime Nat.prime_three).mp hnat
  have hn : n= -4 ∨ n= -2 ∨ n=0 ∨ n=2 := by omega
  rcases hn with rfl|rfl|rfl|rfl <;> norm_num at h <;> omega

theorem no_three_line (m : ℤ) (x : ℚ) (hm : m≠0) (h16 : m≠16) :
    3*x^4+4*(1+(m:ℚ)/16)*x^3+6*((m:ℚ)/16)*x^2-((m:ℚ)/16)^2 ≠ 0 := by
  intro h
  obtain ⟨w,hw⟩ := parametrise (l:=(m:ℚ)/16) (x:=x) h
  obtain ⟨n,hn⟩ := integral_param (m:=m) (w:=w) (by linear_combination hw)
  exact h16 ((isogeny_integer hn).resolve_left hm)

end Wide
