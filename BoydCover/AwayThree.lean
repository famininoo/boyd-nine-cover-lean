import BoydCover.AtThree
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Away from three no inertia automorphism fixing a direction and its
orientation can act nontrivially on the corresponding three lines. -/
namespace CoverPlane
open Finset Polynomial
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r : K}

lemma integral_label (hm : dir (emb m) (H z)=0) : IsIntegral ℤ z := by
  let p : ℤ[X] := X^3-3*X
  let q : ℤ[X] := X^4-4*X^3+16*X-16+Polynomial.C m*(X+1)^3
  have hp : p.Monic := by unfold p;monicity!
  have hq : q.Monic := by unfold q;monicity!
  have hh : p.natDegree=3 := by unfold p;compute_degree!
  refine ⟨q.comp p,hq.comp hp (by omega),?_⟩
  change aeval z (q.comp p)=0
  rw [aeval_comp]
  dsimp only [q,p]
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_C,aeval_X]
  rw [show algebraMap ℤ K m=(m:K) by simp]
  unfold dir H A at hm
  rw [map_intCast] at hm
  linear_combination hm

variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (h3 : v 3=1)
include hv h3 in
private lemma no_collision (hs : z+t+r=0) (hp : z*t+t*r+r*z= -3)
    (hzt : v (z-t)<1) (hzr : v (z-r)<1) (htr : v (t-r)<1) : False := by
  have add {x y : K} (hx : v x<1) (hy : v y<1) : v (x+y)<1 :=
    lt_of_le_of_lt (hv x y) (max_lt hx hy)
  have mul {x y : K} (hx : v x<1) (hy : v y<1) : v (x*y)<1 := by
    rw [v.map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) hy.le).trans_lt hx
  have hz := add hzt hzr
  rw [show (z-t)+(z-r)=3*z by linear_combination -hs,v.map_mul,h3,one_mul] at hz
  have ht := add (show v (t-z)<1 by rw [v.map_sub]; exact hzt) htr
  rw [show (t-z)+(t-r)=3*t by linear_combination -hs,v.map_mul,h3,one_mul] at ht
  have hr := add (show v (r-z)<1 by rw [v.map_sub]; exact hzr)
    (show v (r-t)<1 by rw [v.map_sub];exact htr)
  rw [show (r-z)+(r-t)=3*r by linear_combination -hs,v.map_mul,h3,one_mul] at hr
  have h := add (add (mul hz ht) (mul ht hr)) (mul hr hz)
  rw [hp,v.map_neg,h3] at h
  exact lt_irrefl _ h

namespace Triple
variable (T : Triple m h z t r)
include T hv h3

theorem inertia (f : Aut) (hf : ∀ y : K, IsIntegral ℤ y → v (f y-y)<1)
    (fh : f h=h) (fo : f (Axis.vand z t r)=Axis.vand z t r) :
    f z=z ∧ f t=t ∧ f r=r := by
  have hh := (dirs_mem _ _).mp T.hd
  obtain ⟨h1,h2,h3'⟩ := T.labels
  have hz := hf z (integral_label (m:=m) (by rw [h1];exact hh))
  have ht := hf t (integral_label (m:=m) (by rw [h2];exact hh))
  have hr := hf r (integral_label (m:=m) (by rw [h3'];exact hh))
  obtain ⟨hs,hp,_⟩ := T.sum_prod
  rcases T.cyclic f fh fo with h|⟨a,b,c⟩|⟨a,b,c⟩
  · exact h
  · rw [a,v.map_sub] at hz
    rw [b,v.map_sub] at ht
    rw [c] at hr
    exact False.elim (no_collision v hv h3 hs hp hz hr ht)
  · rw [a,v.map_sub] at hz
    rw [b] at ht
    rw [c] at hr
    exact False.elim (no_collision v hv h3 hs hp ht hz hr)

end Triple
end
end CoverPlane
