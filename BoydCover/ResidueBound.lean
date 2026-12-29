import BoydCover.Inertia
import Mathlib.RingTheory.Int.Basic

/-! Necessary parameter congruences over any domain where three
remains a nonunit prime element. -/
namespace CoverPlane.Rigid
open LocalNine
variable {R : Type} [CommRing R] [IsDomain R]
variable (hp : Prime (3:R))
include hp

lemma cancel {a b : R} (hb : ¬3∣b) (n : ℕ) (h : (3:R)^n∣a*b) :
    (3:R)^n∣a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨t,ht⟩ := h
    rw [pow_succ',mul_assoc] at ht
    obtain ⟨u,hu⟩ := (hp.dvd_mul.mp (show (3:R)∣a*b from ⟨_,ht⟩)).resolve_right hb
    rw [hu,mul_assoc] at ht
    obtain ⟨v,hv⟩ := ih (a:=u) ⟨t,mul_left_cancel₀ hp.ne_zero ht⟩
    exact ⟨v,by rw [hu,hv,pow_succ',mul_assoc]⟩

omit [IsDomain R] in
lemma descend_one {m : ℤ} (h : (3:R)∣m) : 3∣m := by
  by_contra hn
  have hc := (Int.prime_iff_natAbs_prime.mpr Nat.prime_three :
    Prime (3:ℤ)).coprime_iff_not_dvd.mpr hn
  have he := hc.map (Int.castRingHom R)
  have hg : IsCoprime (3:R) (m:R) := by simpa using he
  apply hp.not_isUnit
  exact isUnit_iff_dvd_one.mpr (hg.dvd_of_dvd_mul_left (by rw [mul_one];exact h))

lemma descend {m : ℤ} (n : ℕ) (h : (3:R)^n∣m) : (3:ℤ)^n∣m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    obtain ⟨t,ht⟩ := h
    rw [pow_succ',mul_assoc] at ht
    obtain ⟨u,rfl⟩ := descend_one hp (m:=m) ⟨_,ht⟩
    rw [Int.cast_mul,Int.cast_ofNat] at ht
    obtain ⟨v,hv⟩ := ih (m:=u) ⟨t,mul_left_cancel₀ hp.ne_zero ht⟩
    exact ⟨v,by rw [hv,pow_succ',mul_assoc]⟩

omit [IsDomain R] in
lemma not_offset (a : R) : ¬(3:R)∣1+3*a := by
  intro he
  apply hp.not_isUnit
  obtain ⟨t,ht⟩ := he
  exact isUnit_iff_dvd_one.mpr ⟨t-a,by linear_combination ht⟩

omit [IsDomain R] in
lemma denom_nz {x : R} (hx : ¬3∣x-1) : ¬3∣denom x := by
  rintro ⟨t,ht⟩
  unfold denom at ht
  exact hx (hp.dvd_of_dvd_pow (n:=3) ⟨t-2*x^2+x,by linear_combination ht⟩)

omit hp in
lemma cube_int (m : ℤ) : 3∣m^3-m := by
  obtain ⟨a,ha⟩ := (show ∃ a : ℤ, m=3*a+m%3 from ⟨m/3,by omega⟩)
  rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with h|h|h <;> rw [h] at ha
  · exact ⟨9*a^3-a,by rw [ha];ring⟩
  · exact ⟨9*a^3+9*a^2+2*a,by rw [ha];ring⟩
  · exact ⟨9*a^3+18*a^2+11*a+2,by rw [ha];ring⟩

lemma unit_class {u : R} {j : ℤ} (hu : ¬3∣u) (hd : ¬3∣u-1)
    (h : (j:R)*denom u^3=numr u) : 3∣u+1 := by
  let D := denom u
  let s := (j:R)
  change s*D^3=u^6*(3*u+2)^2 at h
  have hj : ¬3∣s := by
    intro hs
    have he : 3∣u^6*(3*u+2)^2 := by rw [← h];exact dvd_mul_of_dvd_left hs _
    have ht := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp he).resolve_left
      (fun h1 => hu (hp.dvd_of_dvd_pow h1)))
    obtain ⟨a,ha⟩ := ht
    exact hp.not_isUnit (isUnit_iff_dvd_one.mpr ⟨1+u-a,by linear_combination -ha⟩)
  obtain ⟨a,ha⟩ := cube_int j
  have h1 : s^3-s=3*(a:R) := by
    unfold s;simpa using congrArg (fun x : ℤ => (x:R)) ha
  have h2 : 3∣s*D-u^2 := by
    apply hp.dvd_of_dvd_pow (n:=3)
    refine ⟨a*D^3+u^6*(3*u^2+4*u+1)-s^2*D^2*u^2+s*D*u^4,?_⟩
    linear_combination D^3*h1+h
  obtain ⟨b,hb⟩ := h2
  have h3 : (3:R)^2∣(s*D)^3-u^6 := by
    refine ⟨u^4*b+3*u^2*b^2+3*b^3,?_⟩
    rw [show s*D=u^2+3*b by linear_combination hb]
    ring
  have h4 : (3:R)^2 ∣ s^2*(3*u+2)^2-1 := by
    apply cancel hp (b:=u^6) (fun h => hu (hp.dvd_of_dvd_pow h)) 2
    rw [show (s^2*(3*u+2)^2-1)*u^6=(s*D)^3-u^6 by linear_combination -s^2*h]
    exact h3
  obtain ⟨c,hc⟩ : (3:ℤ) ∣ j^2-1 := by
    apply descend_one hp
    rw [← pow_one (3:R)]
    apply cancel hp hj 1
    rw [pow_one]
    have he : ((j^2-1:ℤ):R)*s=s^3-s := by push_cast;unfold s;ring
    exact ⟨_,he.trans h1⟩
  have h5 : s^2-1=3*(c:R) := by
    unfold s;simpa using congrArg (fun x : ℤ => (x:R)) hc
  obtain ⟨d,hd'⟩ := h4
  have h6 : 3∣u+1+c := by
    refine ⟨d-u^2-u-c*(3*u^2+4*u+1),?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination hd'-(3*u+2)^2*h5
  obtain ⟨r,hr⟩ := h6
  let l := -1-c
  have he : u=(l:R)+3*r := by unfold l;push_cast;linear_combination hr
  obtain ⟨a',ha'⟩ := cube_int l
  have h7 : 3∣u*(u-1)*(u+1) := by
    refine ⟨a'+3*(l:R)^2*r+9*l*r^2+9*r^3-r,?_⟩
    rw [he]
    have ht : (l:R)^3-l=3*a' := by simpa using congrArg (fun x : ℤ => (x:R)) ha'
    linear_combination ht
  exact (hp.dvd_mul.mp h7).resolve_left (fun h0 => hd ((hp.dvd_mul.mp h0).resolve_left hu))

end CoverPlane.Rigid
