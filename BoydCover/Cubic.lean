import BoydCover.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! The cubic order at a root of T³−3T−1. -/
namespace CubicThue

@[ext] structure C where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

namespace C

instance : Zero C := ⟨⟨0,0,0⟩⟩
instance : One C := ⟨⟨1,0,0⟩⟩
instance : Neg C := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
instance : Add C := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Mul C := ⟨fun x y => ⟨x.a*y.a+x.b*y.c+x.c*y.b,
  x.a*y.b+x.b*(y.a+3*y.c)+x.c*(y.c+3*y.b),x.a*y.c+x.b*y.b+x.c*(y.a+3*y.c)⟩⟩

@[simp] lemma zero_a : (0:C).a=0 := rfl
@[simp] lemma zero_b : (0:C).b=0 := rfl
@[simp] lemma zero_c : (0:C).c=0 := rfl
@[simp] lemma one_a : (1:C).a=1 := rfl
@[simp] lemma one_b : (1:C).b=0 := rfl
@[simp] lemma one_c : (1:C).c=0 := rfl
@[simp] lemma neg_a (x : C) : (-x).a= -x.a := rfl
@[simp] lemma neg_b (x : C) : (-x).b= -x.b := rfl
@[simp] lemma neg_c (x : C) : (-x).c= -x.c := rfl
@[simp] lemma add_a (x y : C) : (x+y).a=x.a+y.a := rfl
@[simp] lemma add_b (x y : C) : (x+y).b=x.b+y.b := rfl
@[simp] lemma add_c (x y : C) : (x+y).c=x.c+y.c := rfl
@[simp] lemma mul_a (x y : C) : (x*y).a=x.a*y.a+x.b*y.c+x.c*y.b := rfl
@[simp] lemma mul_b (x y : C) : (x*y).b=x.a*y.b+x.b*(y.a+3*y.c)+x.c*(y.c+3*y.b) := rfl
@[simp] lemma mul_c (x y : C) : (x*y).c=x.a*y.c+x.b*y.b+x.c*(y.a+3*y.c) := rfl

instance : CommRing C := CommRing.ofMinimalAxioms
  (by intros;ext <;> simp <;> ring)
  (by intros;ext <;> simp)
  (by intros;ext <;> simp)
  (by intros;ext <;> simp <;> ring)
  (by intros;ext <;> simp <;> ring)
  (by intros;ext <;> simp)
  (by intros;ext <;> simp <;> ring)

@[simp] lemma sub_a (x y : C) : (x-y).a=x.a-y.a := rfl
@[simp] lemma sub_b (x y : C) : (x-y).b=x.b-y.b := rfl
@[simp] lemma sub_c (x y : C) : (x-y).c=x.c-y.c := rfl
lemma nat_coe (n : ℕ) : (n:C)=⟨n,0,0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ,ih];ext <;> simp
lemma int_coe (n : ℤ) : (n:C)=⟨n,0,0⟩ := by
  cases n with
  | ofNat n => simp [nat_coe]
  | negSucc n => rw [Int.cast_negSucc,nat_coe];ext <;> simp; omega
@[simp] lemma int_a (n : ℤ) : (n:C).a=n := by rw [int_coe]
@[simp] lemma int_b (n : ℤ) : (n:C).b=0 := by rw [int_coe]
@[simp] lemma int_c (n : ℤ) : (n:C).c=0 := by rw [int_coe]
@[simp] lemma two : (2:C)=⟨2,0,0⟩ := by exact (nat_coe 2)
@[simp] lemma four : (4:C)=⟨4,0,0⟩ := by exact (nat_coe 4)

def adj (u : C) : C := ⟨(u.a+3*u.c)^2-u.b*(u.c+3*u.b),
  u.c*(u.c+3*u.b)-u.b*(u.a+3*u.c),u.b^2-u.c*(u.a+3*u.c)⟩
def norm (u : C) : ℤ := u.a*((u.a+3*u.c)^2-u.b*(u.c+3*u.b))+
  u.c*(u.c*(u.c+3*u.b)-u.b*(u.a+3*u.c))+u.b*(u.b^2-u.c*(u.a+3*u.c))
lemma times_adj (x : C) : x*adj x=(norm x:C) := by
  rw [int_coe]
  ext <;> simp [adj,norm] <;> ring
set_option maxHeartbeats 900000 in
lemma norm_mul (x y : C) : norm (x*y)=norm x*norm y := by
  simp only [norm,mul_a,mul_b,mul_c]
  ring

private theorem parity_aux (u v w : ZMod 2)
    (h : u*((u+3*w)^2-v*(w+3*v))+w*(w*(w+3*v)-v*(u+3*w))+v*(v^2-w*(u+3*w))=0) :
    u=0 ∧ v=0 ∧ w=0 := by
  revert u v w
  decide

lemma even_of_norm {x : C} (h : 2 ∣ norm x) : ∃ y : C, x=2*y := by
  have hm : ((norm x:ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  unfold norm at hm
  push_cast at hm
  obtain ⟨ha,hb,hc⟩ := parity_aux _ _ _ hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb hc
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  exact ⟨⟨a,b,c⟩, by ext <;> simp <;> omega⟩

private lemma div_pow (x : C) (h : norm x=0) (n : ℕ) : (2:C)^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,rfl⟩ := even_of_norm (x:=x) (by rw [h];exact dvd_zero _)
    rw [norm_mul,show norm 2=8 by decide] at h
    obtain ⟨z,hz⟩ := ih y (by omega)
    exact ⟨z,by rw [hz,pow_succ'];ring⟩

lemma norm_zero {x : C} (h : norm x=0) : x=0 := by
  let m := x.a.natAbs+x.b.natAbs+x.c.natAbs+1
  have hl : m < 2^m := Nat.lt_two_pow_self
  obtain ⟨y,hy⟩ := div_pow x h m
  rw [show (2:C)^m=((2^m:ℕ):C) by push_cast;rfl,nat_coe] at hy
  have ha := congrArg a hy
  have hb := congrArg b hy
  have hc := congrArg c hy
  simp only [mul_a,mul_b,mul_c,zero_mul,add_zero] at ha hb hc
  have hz (u v : ℤ) (hu : u=↑(2^m:ℕ)*v) (hsmall : u.natAbs<m) : u=0 := by
    by_contra hh
    have eq := congrArg Int.natAbs hu
    rw [Int.natAbs_mul,Int.natAbs_natCast] at eq
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (show 2^m ∣ u.natAbs from ⟨_,eq⟩)
    omega
  exact C.ext (hz _ _ ha (by dsimp [m];omega)) (hz _ _ hb (by dsimp [m];omega))
    (hz _ _ hc (by dsimp [m];omega))

lemma no_zero {x y : C} (h : x*y=0) : x=0 ∨ y=0 := by
  have hs : norm x*norm y=0 := by rw [← norm_mul,h];rfl
  exact (mul_eq_zero.mp hs).imp norm_zero norm_zero

lemma cancel {x y z : C} (hx : x≠0) (h : x*y=x*z) : y=z := by
  have := no_zero (show x*(y-z)=0 by rw [mul_sub,h,sub_self])
  exact sub_eq_zero.mp (this.resolve_left hx)

end C

@[ext] structure CU where
  val : C
  hn : val.norm=1

namespace CU
instance : One CU := ⟨⟨1,rfl⟩⟩
instance : Mul CU := ⟨fun x y => ⟨x.val*y.val,by rw [C.norm_mul,x.hn,y.hn,mul_one]⟩⟩
instance : Inv CU := ⟨fun x => ⟨x.val.adj,by
  have hm := congrArg C.norm (C.times_adj x.val)
  rw [C.norm_mul,x.hn,one_mul,Int.cast_one] at hm
  exact hm⟩⟩
@[simp] lemma one_val : (1:CU).val=1 := rfl
@[simp] lemma mul_val (x y : CU) : (x*y).val=x.val*y.val := rfl
@[simp] lemma inv_val (x : CU) : (x⁻¹).val=x.val.adj := rfl
instance : CommGroup CU where
  mul_assoc := by intros;apply CU.ext;simp [mul_assoc]
  one_mul := by intros;apply CU.ext;simp
  mul_one := by intros;apply CU.ext;simp
  mul_comm := by intros;apply CU.ext;simp [mul_comm]
  inv_mul_cancel := by
    intro x;apply CU.ext;rw [mul_val,inv_val,mul_comm,C.times_adj,x.hn,Int.cast_one,one_val]

lemma square_one {x : CU} (h : x^2=1) : x=1 := by
  have hm : (x.val-1)*(x.val+1)=0 := by
    have hh := congrArg val h
    rw [sq,mul_val,one_val] at hh
    linear_combination hh
  rcases C.no_zero hm with h|h
  · exact CU.ext (sub_eq_zero.mp h)
  · have hh := x.hn
    rw [eq_neg_of_add_eq_zero_left h,show C.norm (-1)= -1 by decide] at hh
    omega
end CU

end CubicThue
