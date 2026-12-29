import BoydCover.Transfer

/-! Integral norm-one points on the quadratic cone. -/
namespace CubicThue
variable {u v w a b : ℤ}

def N {R : Type} [CommRing R] (x y z : R) :=
  x^3+y^3+z^3+6*x^2*z+9*x*z^2-3*x*y^2-3*x*y*z-3*y*z^2

lemma norm_eq (u v w : ℤ) : (beta u v w).norm=N u v w := by
  unfold N beta C.norm;dsimp only;ring

lemma castN {k : ℕ} (h : N u v w=1) : N (u:ZMod k) v w=1 := by
  have hh := congrArg (fun t : ℤ => (t:ZMod k)) h
  unfold N at *
  push_cast at hh
  exact hh

private lemma mr3 (x y z : ZMod 3) (hn : N x (2*y) (2*z)=1)
    (hc : z*(-x-3*z)=y^2) (hz : z≠ -1) (hx : -x-3*z≠ -1) : False := by
  revert x y z
  decide

private lemma mr4 (x y z : ZMod 4) (hn : N x (2*y) (2*z)=1)
    (hc : z*(-x-3*z)=y^2) (hz : z= -1) : False := by
  revert x y z
  decide

private lemma signed_square (hn : N u (2*b) (2*a)=1)
    (hc : a*(-u-3*a)=b^2) : 2∣a := by
  have hg : IsCoprime a (-u-3*a) := by
    refine ⟨8*a^2+9*u^2+36*u*a-20*u*b-48*a*b+36*b^2,-u^2+12*b^2,?_⟩
    unfold N at hn
    linear_combination hn + 8*b*hc
  by_contra ha
  obtain ⟨t,ht|ht⟩ := Int.sq_of_isCoprime hg hc
  · have hp : 0<a := lt_of_le_of_ne (by rw [ht];exact sq_nonneg _) (by omega)
    have hs : 0≤ -u-3*a :=
      nonneg_of_mul_nonneg_right (by rw [hc];exact sq_nonneg _) hp
    obtain ⟨r,hr⟩ := Int.sq_of_isCoprime hg.symm (c:=b) (by rw [mul_comm,hc])
    have hr' : -u-3*a=r^2 := by rcases hr with h|h <;> nlinarith [sq_nonneg r]
    have h3 := castN (k:=3) hn
    have hcc := congrArg (fun x : ℤ => (x:ZMod 3)) hc
    have hrr := congrArg (fun x : ℤ => (x:ZMod 3)) hr'
    push_cast at h3 hcc hrr
    apply mr3 _ _ _ h3 hcc
    · rw [ht];push_cast
      exact (show ∀ t : ZMod 3, t^2≠ -1 by decide) _
    · rw [hrr]
      exact (show ∀ t : ZMod 3, t^2≠ -1 by decide) _
  · have h4 := castN (k:=4) hn
    have hcc := congrArg (fun x : ℤ => (x:ZMod 4)) hc
    push_cast at h4 hcc
    apply mr4 _ _ _ h4 hcc
    have h2 : ¬ 2∣t := fun h => ha (ht.symm ▸ dvd_neg.mpr (dvd_pow h (by decide)))
    have he : t=2*(t/2)+1 := by omega
    have ht' : (t:ZMod 4)=(2:ZMod 4)*↑(t/2:ℤ)+1 := by
      simpa using congrArg (fun z : ℤ => (z:ZMod 4)) he
    rw [ht];push_cast;rw [ht']
    exact (show ∀ z : ZMod 4, -(2*z+1)^2= -1 by decide) _

private lemma parity (hn : N u v w=1) (hc : v^2+2*u*w+3*w^2=0) :
    (2∣u ∧ ¬2∣v ∧ ¬2∣w) ∨ (¬2∣u ∧ 2∣v ∧ 2∣w) := by
  have he := castN (k:=2) hn
  have hh := congrArg (fun z : ℤ => (z:ZMod 2)) hc
  push_cast at hh
  have h : ∀ x y z : ZMod 2, N x y z=1 → y^2+2*x*z+3*z^2=0 →
      (y≠0 ∧ z≠0) ∨ (x≠0 ∧ y=0 ∧ z=0) := by decide
  have he' := h _ _ _ he hh
  simp only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd] at he'
  rcases he' with ⟨hv,hw⟩|h
  · left;refine ⟨?_,hv,hw⟩
    obtain ⟨a,ha⟩ := (show ∃ a : ℤ, v=2*a+1 from ⟨v/2,by omega⟩)
    obtain ⟨b,hb⟩ := (show ∃ b : ℤ, w=2*b+1 from ⟨w/2,by omega⟩)
    rw [ha,hb] at hc
    refine ⟨-a^2-a-u*b-3*b^2-3*b-1,?_⟩
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination hc
  exact Or.inr h

lemma odd_branch (hn : (beta u v w).norm=1) (hc : v^2+2*u*w+3*w^2=0)
    (hu : 2∣u) (hv : ¬2∣v) (hw : ¬2∣w) :
    u= -2 ∧ v= -1 ∧ w=1 := by
  have hm : v=w*(-1) ∨ v=w*1 := by
    by_cases h : 4∣v+w
    · left
      exact near_center (a:=(v-w)/2) hn hc hu hv hw minusC (by omega) (by omega)
    · right
      exact near_center (a:=(v+w)/2) hn hc hu hv hw plusC (by omega) (by omega)
  have he : v^2=w^2 := by rcases hm with h|h <;> rw [h] <;> ring
  have hz : 2*w*(u+2*w)=0 := by linear_combination hc-he
  have hu' : u= -2*w := by
    have := (mul_eq_zero.mp hz).resolve_left (by omega)
    omega
  rw [norm_eq] at hn
  unfold N at hn
  rcases hm with h|h
  · rw [h,hu'] at hn
    have h1 : w^3=1 := by linear_combination hn
    have h2 : (w-1)*(w^2+w+1)=0 := by linear_combination h1
    have h3 := (mul_eq_zero.mp h2).resolve_right (by nlinarith [sq_nonneg (2*w+1)])
    omega
  · rw [h,hu'] at hn
    have h1 : 9*w^3=1 := by linear_combination hn
    omega

lemma even_branch (hn : (beta u v w).norm=1) (hc : v^2+2*u*w+3*w^2=0)
    (hu : ¬2∣u) (hv : 2∣v) (hw : 2∣w) :
    u=1 ∧ v=0 ∧ w=0 := by
  obtain ⟨a,rfl⟩ := hw
  obtain ⟨b,rfl⟩ := hv
  have hb : a*(-u-3*a)=b^2 := by
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination -hc
  obtain ⟨m,hm⟩ := signed_square ((norm_eq _ _ _).symm.trans hn) hb
  have hd : 2∣b := by
    apply @Int.Prime.dvd_pow' _ 2 _ Nat.prime_two
    rw [← hb,hm]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨l,hl⟩ := hd
  have ha : 2*a=4*m := by omega
  have hl' : 2*b=4*l := by omega
  rw [ha,hl'] at hn hc
  obtain ⟨rfl,rfl⟩ := even_directions hn hc hu
  have he : u^3=1 := by simpa [norm_eq,N] using hn
  have hf : (u-1)*(u^2+u+1)=0 := by linear_combination he
  have := (mul_eq_zero.mp hf).resolve_right (by nlinarith [sq_nonneg (2*u+1)])
  omega

theorem classify_cone (hn : (beta u v w).norm=1) (hc : v^2+2*u*w+3*w^2=0) :
    (u=1 ∧ v=0 ∧ w=0) ∨ (u= -2 ∧ v= -1 ∧ w=1) := by
  rcases parity ((norm_eq _ _ _).symm.trans hn) hc with ⟨hu,hv,hw⟩|⟨hu,hv,hw⟩
  · exact Or.inr (odd_branch hn hc hu hv hw)
  exact Or.inl (even_branch hn hc hu hv hw)

end CubicThue
