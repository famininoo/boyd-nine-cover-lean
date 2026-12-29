import BoydCover.Incidence

/-! Each incidence cubic maps to the required nine-point fibre. -/
namespace CoverPlane
variable {K : Type*} [Field K]

def n0 (h a b c : K) := (a+3*c)^2-b*(3*b+h*c)
def n1 (h a b c : K) := c*(3*b+h*c)-b*(a+3*c)
def n2 (a b c : K) := b^2-c*(a+3*c)
def nrm (h a b c : K) := a*n0 h a b c + h*c*n1 h a b c + h*b*n2 a b c

lemma nrm_zero {z a b c : K} (he : a+b*z+c*z^2=0) :
    nrm (H z) a b c=0 := by
  have hh (h : K) :
      (a+b*z+c*z^2)*(n0 h a b c+n1 h a b c*z+n2 a b c*z^2)-nrm h a b c =
      (H z-h)*(b*n2 a b c+c*n1 h a b c+c*n2 a b c*z) := by
    unfold nrm n0 n1 n2 H;ring
  have h := hh (H z)
  rw [he,zero_mul,sub_self,zero_mul,zero_sub,neg_eq_zero] at h
  exact h

def qa (h x : K) := -(4*h+16)*x^3+9*x^2+27*(h+2)*x+27*(h-2)
def qb (h x : K) := (h+4)*x^3+9*(h+3)*x^2+54*x-27*(h-2)
def qc (x : K) := 3*x^3-18*x^2-54*x

lemma reduce_Q (z x : K) : Q z x = qa (H z) x+qb (H z) x*z+qc x*z^2 := by
  unfold Q cub A B C D qa qb qc H
  ring

set_option maxHeartbeats 2000000 in
lemma norm_Q (m h x : K) :
    nrm h (qa h x) (qb h x) (qc x) =
      dir m h*(x^3+9*x^2-27)^3-(h+1)^3*M m x := by
  unfold nrm n0 n1 n2 qa qb qc dir A M
  ring

theorem line_point [CharZero K] {m z x : K} (hm : m≠0) (hm' : m≠16)
    (hz : dir m (H z)=0) (hx : Q z x=0) : M m x=0 := by
  rw [reduce_Q] at hx
  have h := nrm_zero hx
  rw [norm_Q m,hz,zero_mul,zero_sub,neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3
    (fun he => (dir_constraints hm hm' hz).1 (eq_neg_of_add_eq_zero_left he)))

end CoverPlane
