import BoydCover.Pell
import Mathlib.RingTheory.Int.Basic

/-! A parity obstruction for relative units. -/
namespace CubicThue.PU

def High (n : ℕ) (x : C) (g : PU) :=
  (∃ t : C, g.p=1+2*t) ∧ ∃ t : C, g.q=2^(n+1)*(x+2*t)

namespace High
variable {g h : PU} {n : ℕ} {x y : C}

lemma ident (n : ℕ) : High n 0 1 := by
  exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

lemma mul (hg : High n x g) (hh : High n y h) : High n (x+y) (g*h) := by
  obtain ⟨⟨u,hu⟩,a,ha⟩ := hg
  obtain ⟨⟨v,hv⟩,b,hb⟩ := hh
  constructor
  · refine ⟨u+v+2*u*v+D*2^n*(x+2*a)*h.q,?_⟩
    rw [mul_p,hu,hv,ha,pow_succ];ring
  · refine ⟨a+b+u*(y+2*b)+(x+2*a)*v,?_⟩
    rw [mul_q,hu,hv,ha,hb];ring

lemma inv (hg : High n x g) : High n (-x) g⁻¹ := by
  obtain ⟨hp,a,ha⟩ := hg
  exact ⟨hp,-a,by rw [inv_q,ha];ring⟩

lemma sqr (hg : High n x g) : High (n+1) x (g^2) := by
  obtain ⟨⟨u,hu⟩,a,ha⟩ := hg
  have hp := (mul (x:=x) (y:=x) (g:=g) (h:=g) (n:=n)
     ⟨⟨u,hu⟩,a,ha⟩ ⟨⟨u,hu⟩,a,ha⟩).1
  rw [sq]
  refine ⟨hp,a+u*(x+2*a),?_⟩
  rw [mul_q,hu,ha,pow_succ _ (n+1)];ring

lemma up (hg : High n x g) (k : ℕ) : ∃ h, High (n+k) x h := by
  induction k with
  | zero => exact ⟨g,hg⟩
  | succ k ih =>
    obtain ⟨h,hh⟩ := ih
    exact ⟨_,hh.sqr⟩

lemma zpower (hg : High n x g) (i : ℤ) : High n (i*x) (g^i) := by
  induction i using Int.induction_on with
  | zero => rw [Int.cast_zero,zero_mul,zpow_zero];exact ident n
  | succ k ih =>
    rw [zpow_add,zpow_one,Int.cast_add,Int.cast_one,add_mul,one_mul]
    exact ih.mul hg
  | pred k ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,Int.cast_add,Int.cast_neg (1:ℤ),Int.cast_one,
        add_mul,neg_one_mul]
    exact ih.mul hg.inv

lemma zero (hg : High n x g) (hz : g.q=0) : ∃ a : C, x=2*a := by
  obtain ⟨a,ha⟩ := hg.2
  have hp : (2:C)^(n+1)≠0 := by
    rw [show (2:C)^(n+1)=((2^(n+1):ℕ):C) by push_cast;rfl,C.nat_coe]
    intro h
    have hm := congrArg C.a h
    exact Nat.cast_ne_zero.mpr (by positivity : 2^(n+1)≠0) hm
  rw [hz] at ha
  have hh := (C.no_zero ha.symm).resolve_left hp
  exact ⟨-a,by linear_combination hh⟩

end High

def A : PU := ⟨⟨31,72,-48⟩,⟨16,36,-24⟩,by decide⟩
def B : PU := ⟨⟨73,258,138⟩,⟨26,94,50⟩,by decide⟩
def e : C := ⟨0,1,0⟩
def f : C := ⟨1,1,1⟩
lemma highA : High 1 e A := ⟨⟨⟨15,36,-24⟩,by decide⟩,⟨2,4,-3⟩,by decide⟩
lemma highB : High 0 f B := ⟨⟨⟨36,129,69⟩,by decide⟩,⟨6,23,12⟩,by decide⟩

theorem obstruction {g : PU} {x : C} {n : ℕ} (hg : High n x g) : 2 ∣ x.a-x.c := by
  obtain ⟨r⟩ := roots_exist
  obtain ⟨a,ha⟩ := highA.up n
  rw [Nat.add_comm] at ha
  obtain ⟨b,hb⟩ := highB.up (n+1)
  rw [zero_add] at hb
  obtain ⟨i,j,k,hodd,hzero⟩ :=
    (ap r).primitive (fun t => t.q=0) rfl sq_fiber a b (g^2)
  obtain ⟨t,ht⟩ := (((ha.zpower i).mul (hb.zpower j)).mul
    (hg.sqr.zpower k)).zero hzero
  have h1 := congrArg C.a ht
  have h2 := congrArg C.b ht
  have h3 := congrArg C.c ht
  simp [e,f] at h1 h2 h3
  have hd : (2:ℤ) ∣ k*(x.a-x.c) := ⟨t.a-t.c,by linear_combination h1-h3⟩
  rcases (Int.Prime.dvd_mul' Nat.prime_two hd) with hk|hd
  · obtain ⟨l,rfl⟩ := hk
    rw [mul_assoc] at h1 h2 h3
    exact False.elim (hodd (by omega))
  · exact hd

end CubicThue.PU
