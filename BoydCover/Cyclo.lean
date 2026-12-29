import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A prime away from 3 with a root of T³−3T−1 splits up to sign modulo 9. -/
namespace CubicThue

open Polynomial in
private theorem quadratic {K : Type*} [Field K] [IsAlgClosed K] (t : K) :
    ∃ w : K, w^2+t*w+1=0 := by
  have hle : (C t*X + (1:Polynomial K)).natDegree < 2 := by
    have hm := natDegree_mul_le (p:=C t) (q:=X)
    have ha := natDegree_add_le (C t*X) 1
    simp only [natDegree_C,natDegree_X,natDegree_one] at hm ha
    omega
  have hn : (X^2+(C t*X+1)).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact hle),natDegree_X_pow]
  have hd : (X^2+(C t*X+1)).degree ≠ 0 := by
    intro hh
    rw [natDegree_eq_of_degree_eq_some hh] at hn
    contradiction
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨w,?_⟩
  simpa [IsRoot,add_assoc] using hw

private theorem lift_root {K : Type*} [Field K] {t w : K}
    (ht : t^3-3*t-1=0) (hw : w^2+t*w+1=0) :
    w^6+w^3+1=0 := by
  have he : w^2+1= -t*w := by linear_combination hw
  rw [show w^6+w^3+1=(w^2+1)^3-3*w^2*(w^2+1)+w^3 by ring,he]
  linear_combination -(w^3)*ht

private theorem nine_order {K : Type*} [Field K] {w : K}
    (h3 : (3:K) ≠ 0) (hw : w^6+w^3+1=0) : orderOf w = 9 := by
  have h9 : w^9=1 := by linear_combination (w^3-1)*hw
  have hn : w^3≠1 := by
    intro he
    apply h3
    linear_combination hw-(w^3+2)*he
  obtain ⟨k,hk,ho⟩ := (Nat.dvd_prime_pow Nat.prime_three (m:=2)).mp
    (show orderOf w ∣ 3^2 from orderOf_dvd_of_pow_eq_one h9)
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · have he := pow_orderOf_eq_one w
    rw [ho,pow_zero,pow_one] at he
    exact False.elim (hn (by rw [he,one_pow]))
  · exact False.elim (hn (by simpa [ho] using pow_orderOf_eq_one w))
  · exact ho

theorem root_mod_nine (p : ℕ) [hp : Fact (Nat.Prime p)] (h3 : (3:ZMod p)≠0)
    (a : ZMod p) (ha : a^3-3*a-1=0) : p%9=1 ∨ p%9=8 := by
  let K := AlgebraicClosure (ZMod p)
  let t := algebraMap (ZMod p) K a
  have ht : t^3-3*t-1=0 := by
    simpa only [t,map_sub,map_pow,map_mul,map_one,map_ofNat,map_zero] using congrArg (algebraMap (ZMod p) K) ha
  have hp3 : (3:K)≠0 := by
    simpa only [map_ofNat] using ((map_eq_zero_iff (algebraMap (ZMod p) K)
      (algebraMap (ZMod p) K).injective).not.mpr h3)
  have ht' : t^p=t := by rw [show t=algebraMap (ZMod p) K a from rfl,← map_pow,ZMod.pow_card]
  obtain ⟨w,hw⟩ := quadratic t
  have ho := nine_order hp3 (lift_root ht hw)
  have hw' : (w^p)^2+t*(w^p)+1=0 := by
    have hf := congrArg (fun z : K => z^p) hw
    change (w^2+t*w+1)^p=0^p at hf
    rw [add_pow_char,add_pow_char,mul_pow,ht',one_pow,zero_pow hp.out.ne_zero,
      ← pow_mul,Nat.mul_comm,pow_mul] at hf
    exact hf
  have hz : (w^p-w)*(w*w^p-1)=0 := by linear_combination w*hw' - (w^p)*hw
  rcases mul_eq_zero.mp hz with he|he
  · have hw0 : w≠0 := by intro h;rw [h] at hw;simp at hw
    have hs : w^(p-1)=1 := by
      apply mul_right_cancel₀ hw0
      rw [← pow_succ,Nat.sub_add_cancel hp.out.pos,one_mul]
      exact sub_eq_zero.mp he
    have hd := orderOf_dvd_of_pow_eq_one hs
    rw [ho] at hd
    have := hp.out.two_le
    omega
  · have hs : w^(p+1)=1 := by rw [pow_succ'];exact sub_eq_zero.mp he
    have hd := orderOf_dvd_of_pow_eq_one hs
    rw [ho] at hd
    omega

end CubicThue
