import BoydCover.Scale

/-! A version of the obstruction with odd denominator. -/
namespace CubicThue

def Par (x y : C) := ∃ z : C, x=y+2*z

namespace Par
variable {u v x y : C}

lemma refl (x : C) : Par x x := ⟨0,by ring⟩

lemma sym (h : Par x y) : Par y x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨-z,by linear_combination -hz⟩

lemma trans (h : Par x y) (k : Par y u) : Par x u := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨b+a,by linear_combination ha+hb⟩

lemma add (h : Par x y) (k : Par u v) : Par (x+u) (y+v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b,by linear_combination ha+hb⟩

lemma sub (h : Par x y) (k : Par u v) : Par (x-u) (y-v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a-b,by linear_combination ha-hb⟩

lemma mul (h : Par x y) (k : Par u v) : Par (x*u) (y*v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a*u+y*b,by linear_combination u*ha+y*hb⟩

lemma pow (h : Par x y) (n : ℕ) : Par (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact refl _
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma odd {i : ℤ} (h : ¬2 ∣ i) : Par (i:C) 1 := by
  exact ⟨((i/2:ℤ):C),by simpa using congrArg (fun z : ℤ => (z:C)) (show i=1+2*(i/2) by omega)⟩

lemma mk (ha : 2∣x.a-y.a) (hb : 2∣x.b-y.b) (hc : 2∣x.c-y.c) : Par x y := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  exact ⟨⟨a,b,c⟩,by ext <;> simp <;> omega⟩

lemma cancel2 (h : Par u 1) (he : x*u=2*y) : ∃ z : C, x=2*z ∧ z*u=y := by
  obtain ⟨a,ha⟩ := h
  have hx : x=2*(y-x*a) := by linear_combination he-x*ha
  refine ⟨_,hx,C.cancel (by decide : (2:C)≠0) ?_⟩
  rw [← mul_assoc,← hx,he]

lemma cancel_pow (h : Par u 1) (n : ℕ) (he : x*u=2^n*y) :
    ∃ z : C, x=2^n*z ∧ z*u=y := by
  induction n generalizing x with
  | zero => exact ⟨x,by simp,by simpa using he⟩
  | succ n ih =>
    rw [pow_succ',mul_assoc] at he
    obtain ⟨z,hz,hzu⟩ := h.cancel2 he
    obtain ⟨t,ht,htu⟩ := ih hzu
    exact ⟨t,by rw [hz,ht,pow_succ',mul_assoc],htu⟩

end Par

namespace PU

lemma p_odd {g : PU} (h : Par g.q 0) : Par g.p 1 := by
  obtain ⟨a,ha⟩ := h
  rw [zero_add] at ha
  have hp := g.good
  rw [ha] at hp
  have he : (g.p-1)*(g.p-1)=2*(1-g.p+2*D*a^2) := by linear_combination hp
  have hn := congrArg C.norm he
  rw [C.norm_mul,C.norm_mul,show C.norm 2=8 by decide] at hn
  have h2 : 2 ∣ C.norm (g.p-1) := by
    apply @Int.Prime.dvd_pow' _ 2 _ Nat.prime_two
    rw [sq,hn]
    omega
  obtain ⟨b,hb⟩ := C.even_of_norm h2
  exact ⟨b,by linear_combination hb⟩

theorem forbid {g : PU} {T X d : C} {k : ℤ} (ht : Par T 1) (hx : Par X d)
    (hd : ¬ 2 ∣ d.a-d.c) (hk : 2∣k) (he : g.q*T=k*X) : k=0 := by
  have hpow (m : ℕ) : 2^(m+1) ∣ k := by
    induction m with
    | zero => simpa using hk
    | succ m ih =>
      obtain ⟨b,hb⟩ := ih
      by_cases h : 2∣b
      · obtain ⟨c,hc⟩ := h
        exact ⟨c,by rw [hb,hc,pow_succ _ (m+1),mul_assoc]⟩
      exfalso
      rw [hb] at he
      push_cast at he
      rw [mul_assoc] at he
      obtain ⟨z,hz,hzt⟩ := ht.cancel_pow _ he
      have hpar : Par z d := by
        have hp := ((Par.refl z).mul ht).sym
        rw [mul_one,hzt] at hp
        have hw := (Par.odd h).mul hx
        rw [one_mul] at hw
        exact hp.trans hw
      have hq : Par g.q 0 := ⟨2^m*z,by rw [hz,pow_succ',zero_add,mul_assoc]⟩
      obtain ⟨a,ha⟩ := hpar
      exact hd (obstruction (n:=m) (g:=g) (x:=d) ⟨p_odd hq,a,by rw [hz,ha]⟩)
  by_contra h
  have hn := (Int.natAbs_dvd_natAbs.mpr (hpow k.natAbs))
  rw [Int.natAbs_pow] at hn
  have he := Nat.le_of_dvd (Int.natAbs_pos.mpr h) hn
  have hl := Nat.lt_two_pow_self (n:=k.natAbs+1)
  change 2^(k.natAbs+1) ≤ k.natAbs at he
  omega
end PU
end CubicThue
