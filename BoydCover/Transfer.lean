import BoydCover.Direction

/-! Sending the conic condition on a cubic square into a relative Pell group. -/
namespace CubicThue

def theta : C := ⟨0,1,0⟩
def base : C := ⟨0,1,1⟩

def beta (u v w : ℤ) : C := ⟨u,v,w⟩
def top (u v w : ℤ) : C := beta u v w - w*D
def bot (v w : ℤ) : C := v - w*theta

lemma beta_pol (u v w : ℤ) : beta u v w = u + v*theta + w*theta^2 := by
  ext <;> simp [beta,theta,sq]

variable {u v w : ℤ}
lemma rel_norm (hc : v^2 + 2*u*w + 3*w^2=0) :
    top u v w ^2 - D * bot v w ^2 = beta u v w ^2 := by
  have h := congrArg (fun x : ℤ => (x:C)) hc
  push_cast at h
  unfold top bot
  rw [beta_pol,show D=3*theta^2-3 by decide]
  linear_combination -(3*theta^2-3)*h

lemma to_PU (hn : (beta u v w).norm=1) (hc : v^2+2*u*w+3*w^2=0) :
    ∃ g : PU, g.p*beta u v w=top u v w ∧ g.q*beta u v w=bot v w := by
  let b := beta u v w
  have he : b*b.adj=1 := by rw [C.times_adj,show b.norm=1 from hn,Int.cast_one]
  let p := top u v w*b.adj
  let q := bot v w*b.adj
  have hp : p*b=top u v w := by dsimp only [p];rw [mul_assoc,mul_comm b.adj,he,mul_one]
  have hq : q*b=bot v w := by dsimp only [q];rw [mul_assoc,mul_comm b.adj,he,mul_one]
  have hm : p^2-D*q^2=1 := by
    dsimp only [p,q]
    rw [mul_pow,mul_pow,← mul_assoc,← sub_mul,rel_norm hc]
    exact (show b^2*b.adj^2=1 by rw [← mul_pow,he,one_pow])
  exact ⟨⟨p,q,hm⟩,hp,hq⟩

/-- The two comparison directions are indexed by c = ±1. The cubed
quotient is integral in both cases. -/
structure Center (c : ℤ) where
  H : PU
  sign : c^2=1
  hp : H.p * beta (-2) c 1 ^ 3 =
    top (-2) c 1 ^ 3 + 3*D*top (-2) c 1*bot c 1 ^ 2
  hq : H.q * beta (-2) c 1 ^ 3 =
    3*top (-2) c 1 ^ 2 *bot c 1 + D*bot c 1 ^ 3

def plusC : Center 1 where
  H := ⟨⟨-53,-126,81⟩,⟨27,62,-41⟩,by decide⟩
  sign := rfl
  hp := by decide
  hq := by decide

def minusC : Center (-1) where
  H := ⟨⟨3349,11826,6291⟩,⟨1215,4290,2283⟩,by decide⟩
  sign := by decide
  hp := by decide
  hq := by decide

def factor (p q r s : C) := 3*(p*r-D*q*s)^2+D*(q*r-p*s)^2

set_option maxHeartbeats 500000 in
lemma cube_identity (g h : PU) (b e p q r s : C)
    (hp : g.p*b=p) (hq : g.q*b=q)
    (hh : h.p*e^3=r^3+3*D*r*s^2) (hi : h.q*e^3=3*r^2*s+D*s^3) :
    (g^3*h⁻¹).q*b^3*e^3 = (q*r-p*s)*factor p q r s := by
  rw [pow_succ,sq,PU.mul_q,PU.inv_q,PU.inv_p,PU.mul_p,PU.mul_q,PU.mul_p,PU.mul_q,← hp,← hq]
  simp only [PU.mul_p,PU.mul_q]
  unfold factor
  linear_combination ((3*g.p^2*g.q+D*g.q^3)*b^3)*hh - ((g.p^3+3*D*g.p*g.q^2)*b^3)*hi

variable {c a : ℤ}
lemma close_identity (h : Center c) (hc : v^2+2*u*w+3*w^2=0) (ha : v+w*c=2*a) :
    (w:C)*(bot v w*top (-2) c 1-top u v w*bot c 1)=
    ((v-w*c:ℤ):C)*(w*top (-2) c 1+(a-w*theta)*bot c 1) := by
  have hf : (v-w*c)*a=(-2*w-u)*w := by
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination hc - w^2*h.sign - (v-w*c)*ha
  have h' := congrArg (fun x : ℤ => (x:C)) hf
  push_cast at h' ⊢
  unfold top bot
  rw [beta_pol,beta_pol]
  push_cast
  linear_combination -(c-theta)*h'

theorem near_center (hn : (beta u v w).norm=1) (hc : v^2+2*u*w+3*w^2=0)
    (hu : 2∣u) (hv : ¬2∣v) (hw : ¬2∣w)
    (h : Center c) (ha : v+w*c=2*a) (hao : ¬2∣a) :
    v=w*c := by
  obtain ⟨g,hp,hq⟩ := to_PU hn hc
  let b := beta u v w
  let e := beta (-2) c 1
  let p := top u v w
  let q := bot v w
  let r := top (-2) c 1
  let s := bot c 1
  let T := base * (w:C)*b^3*e^3
  let X := base*((w:C)*r+(a-w*theta)*s)*factor p q r s
  have hsign : c=1 ∨ c= -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa using h.sign
  have hco : ¬2∣c := by omega
  have hbw : Par b base := by apply Par.mk <;> dsimp [b,beta,base] <;> omega
  have he : Par e base := by apply Par.mk <;> dsimp [e,beta,base] <;> omega
  have hw' := Par.odd hw
  have ht : Par T 1 := by
    apply ((((Par.refl base).mul hw').mul (hbw.pow 3)).mul (he.pow 3)).trans
    apply Par.mk <;> decide
  have hpar : Par p (base-1*D) := hbw.sub (hw'.mul (Par.refl D))
  have hqr : Par q (1-1*theta) := (Par.odd hv).sub (hw'.mul (Par.refl theta))
  have hr : Par r (base-1*D) := by
    dsimp only [r,top];rw [Int.cast_one]
    exact he.sub (Par.refl _)
  have hs : Par s (1-1*theta) := by
    dsimp only [s,bot];rw [Int.cast_one]
    exact (Par.odd hco).sub (Par.refl _)
  have hf := ((Par.refl 3).mul (((hpar.mul hr).sub
    (((Par.refl D).mul hqr).mul hs)).pow 2)).add
    ((Par.refl D).mul (((hqr.mul hr).sub (hpar.mul hs)).pow 2))
  have hx : Par X ⟨1,1,0⟩ := by
    apply (((Par.refl base).mul ((hw'.mul hr).add
      (((Par.odd hao).sub (hw'.mul (Par.refl theta))).mul hs))).mul hf).trans
    apply Par.mk <;> decide
  have eq : (g^3*h.H⁻¹).q*T=((v-w*c:ℤ):C)*X := by
    have h1 := cube_identity g h.H b e p q r s hp hq h.hp h.hq
    have h2 := close_identity h hc ha
    change (w:C)*(q*r-p*s)=((v-w*c:ℤ):C)*((w:C)*r+(a-w*theta)*s) at h2
    dsimp only [T,X]
    linear_combination (base*w)*h1 + (base*factor p q r s)*h2
  have hk : 2∣v-w*c := by omega
  exact sub_eq_zero.mp (PU.forbid ht hx (by decide) hk eq)

theorem even_directions {l m : ℤ}
    (hn : (beta u (4*l) (4*m)).norm=1)
    (hc : (4*l)^2+2*u*(4*m)+3*(4*m)^2=0) (hu : ¬ 2∣u) :
    l=0 ∧ m=0 := by
  obtain ⟨g,_,hq⟩ := to_PU hn hc
  let b := beta u (4*l) (4*m)
  let L : C := ((u+6*m:ℤ):C)
  have hL : Par L 1 := Par.odd (by omega)
  have hB : Par b 1 := by apply Par.mk <;> simp [b,beta] <;> omega
  have hX : Par (L+(2*l:ℤ)*theta) 1 := by
    obtain ⟨a,ha⟩ := hL
    exact ⟨a+l*theta,by push_cast;linear_combination ha⟩
  have he : g.q*(b*L)=((4*l:ℤ):C)*(L+(2*l:ℤ)*theta) := by
    rw [← mul_assoc,show g.q*b=bot (4*l) (4*m) from hq]
    have hh : -(4*m)*(u+6*m)=4*l*(2*l) := by
      apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
      linear_combination -hc
    have he' := congrArg (fun x : ℤ => (x:C)) hh
    dsimp only [L,bot] at *
    push_cast at he' ⊢
    linear_combination theta*he'
  have h0 := PU.forbid (hB.mul hL) hX (by decide) (by omega : 2∣4*l)
    (g:=g) he
  have hl : l=0 := by omega
  rw [hl] at hc
  have h1 : m*(u+6*m)=0 := by
    apply mul_left_cancel₀ (show (8:ℤ)≠0 by decide)
    linear_combination hc
  exact ⟨hl,(mul_eq_zero.mp h1).resolve_right (by omega)⟩

end CubicThue
