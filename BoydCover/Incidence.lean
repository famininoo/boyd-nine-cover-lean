import BoydCover.CubRes

/-! Algebraic incidence of the nine roots and twelve triples. -/
namespace CoverPlane
variable {K : Type*} [Field K]

def M (m x : K) := m*(x^3+9*x^2-27)^3-729*x^6*(x+2)^2
def A (z : K) := (z-2)^3*(z+2)
def B (z : K) := 9*(z^4-5*z^2+3*z+1)
def C (z : K) := 27*(z-1)*(z+1)*(z-2)
def D (z : K) := -27*(z-1)*(z-2)*(z+1)^2
def Q (z x : K) := cub (A z) (B z) (C z) (D z) x
def H (z : K) := z^3-3*z
def dir (m h : K) := A h + m*(h+1)^3

def DD (h k : K) :=
  (h^3+h^2*k+h*k^2+k^3-4*(h^2+h*k+k^2)+16)*(k+1)^3
    - A k*((h+1)^2+(h+1)*(k+1)+(k+1)^2)

lemma DD_diag (h : K) : DD h h=(h+1)^2*(h-2)^2*(h+4)^2 := by
  unfold DD A;ring

lemma DD_sub (m h k : K) : (h-k)*DD h k=dir m h*(k+1)^3-dir m k*(h+1)^3 := by
  unfold DD dir A;ring

set_option maxHeartbeats 5000000 in
lemma incidence_identity (z t : K) :
    res (A z) (B z) (C z) (D z) (A t) (B t) (C t) (D t) =
      -531441*(z-t)^3*DD (H z) (H t) := by
  unfold res bez DD H A B C D
  ring

section
variable [CharZero K] {m h k z t : K}

lemma dir_constraints (hm : m≠0) (hm' : m≠16) (he : dir m h=0) :
    h≠ -1 ∧ h≠2 ∧ h≠ -2 ∧ h≠ -4 := by
  unfold dir A at he
  refine ⟨?_,?_,?_,?_⟩ <;> intro hu <;> rw [hu] at he
  · norm_num at he
  · apply hm;linear_combination he/27
  · apply hm;linear_combination -he
  · apply hm';linear_combination -he/27

lemma dir_ne (hm : m≠0) (hm' : m≠16) (he : dir m h=0) :
    DD h h≠0 := by
  obtain ⟨hn,h2,_,h4⟩ := dir_constraints hm hm' he
  rw [DD_diag]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (fun h => hn (eq_neg_of_add_eq_zero_left h)))
    (pow_ne_zero 2 (sub_ne_zero.mpr h2))) (pow_ne_zero 2 (fun h => h4 (eq_neg_of_add_eq_zero_left h)))

lemma leading (hm : m≠0) (hm' : m≠16) (he : dir m (H z)=0) : A z ≠ 0 := by
  obtain ⟨_,h1,h2,_⟩ := dir_constraints hm hm' he
  have hz : z≠2 := fun h => h1 (by rw [h];norm_num [H])
  have ht : z≠ -2 := fun h => h2 (by rw [h];norm_num [H])
  exact mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr hz))
    (fun h => ht (eq_neg_of_add_eq_zero_left h))

theorem cross [IsAlgClosed K] (hm : m≠0) (hm' : m≠16)
    (hz : dir m (H z)=0) (ht : dir m (H t)=0) (hne : H z≠H t) :
    ∃ x, Q z x=0 ∧ Q t x=0 := by
  have h := DD_sub m (H z) (H t)
  rw [hz,ht,zero_mul,zero_mul,sub_zero] at h
  have hv := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  apply (res_iff (leading hm hm' hz) _ _ _ _ _ _ _).mp
  rw [incidence_identity,hv,mul_zero]

theorem same [IsAlgClosed K] (hm : m≠0) (hm' : m≠16)
    (hz : dir m (H z)=0) (ht : H t=H z) {x : K} (hx : Q z x=0) (hy : Q t x=0) :
    t=z := by
  have he := (res_iff (leading hm hm' hz) (B z) (C z) (D z)
    (A t) (B t) (C t) (D t)).mpr ⟨x,hx,hy⟩
  rw [incidence_identity,ht] at he
  by_contra hne
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hne))))
    (dir_ne hm hm' hz) he

end
end CoverPlane
