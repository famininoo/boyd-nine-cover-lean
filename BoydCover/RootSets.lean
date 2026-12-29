import BoydCover.LinePoint
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The three sets that coordinatize the plane. -/
namespace CoverPlane
open Polynomial
noncomputable section
variable {K : Type} [Field K]

def mainPoly (m : K) : K[X] :=
  Polynomial.C m*(X^3+9*X^2-27)^3-729*X^6*(X+2)^2
def dPoly (m : K) : K[X] :=
  X^4-4*X^3+16*X-16+Polynomial.C m*(X+1)^3
def zPoly (h : K) : K[X] := X^3-3*X-Polynomial.C h
def linePoly (z : K) : K[X] :=
  Polynomial.C (A z)*X^3 + Polynomial.C (B z)*X^2 + Polynomial.C (C z)*X + Polynomial.C (D z)

open scoped Classical in
def zeros (p : K[X]) : Finset K := p.roots.toFinset

lemma zeros_iff {p : K[X]} (hp : p≠0) (x : K) : x∈zeros p ↔ eval x p=0 := by
  classical
  rw [zeros,Multiset.mem_toFinset,mem_roots hp,IsRoot.def]

open scoped Classical in
lemma zeros_bound (p : K[X]) : (zeros p).card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' _)

lemma zeros_card [IsAlgClosed K] {p : K[X]} (hp : p.Separable) :
    (zeros p).card=p.natDegree := by
  classical
  rw [zeros,Multiset.toFinset_card_of_nodup (nodup_roots hp)]
  exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm

variable [CharZero K] {m h z : K}

lemma main_degree (hm : m≠0) : (mainPoly m).natDegree=9 := by
  unfold mainPoly
  compute_degree!

lemma d_degree (m : K) : (dPoly m).natDegree=4 := by
  unfold dPoly
  compute_degree!

lemma z_degree (h : K) : (zPoly h).natDegree=3 := by
  unfold zPoly
  compute_degree!

omit [CharZero K] in
lemma line_degree (hz : A z≠0) : (linePoly z).natDegree=3 := by
  unfold linePoly
  compute_degree!

def pts (m : K) := zeros (mainPoly m)
def dirs (m : K) := zeros (dPoly m)
def lines (h : K) := zeros (zPoly h)
def block (z : K) := zeros (linePoly z)

lemma pts_mem (hm : m≠0) (x : K) : x∈pts m ↔ M m x=0 := by
  have hp : mainPoly m≠0 := by intro hh;have := main_degree hm;rw [hh,natDegree_zero] at this;omega
  rw [pts,zeros_iff hp]
  simp [mainPoly,M]

lemma dirs_mem (m h : K) : h∈dirs m ↔ dir m h=0 := by
  have hp : dPoly m≠0 := by intro hh;have := d_degree m;rw [hh,natDegree_zero] at this;omega
  rw [dirs,zeros_iff hp]
  simp [dPoly,dir,A]
  ring_nf

lemma lines_mem (h z : K) : z∈lines h ↔ H z=h := by
  have hp : zPoly h≠0 := by intro hh;have := z_degree h;rw [hh,natDegree_zero] at this;omega
  rw [lines,zeros_iff hp]
  simp [zPoly,H,sub_eq_zero]

omit [CharZero K] in
lemma block_mem (hz : A z≠0) (x : K) : x∈block z ↔ Q z x=0 := by
  have hp : linePoly z≠0 := by intro hh;have := line_degree hz;rw [hh,natDegree_zero] at this;omega
  rw [block,zeros_iff hp]
  simp [linePoly,Q,cub]

lemma pts_bound (hm : m≠0) : (pts m).card≤9 := (zeros_bound _).trans (main_degree hm).le

omit [CharZero K] in
lemma block_bound (hz : A z≠0) : (block z).card≤3 := (zeros_bound _).trans (line_degree hz).le

variable [IsAlgClosed K]
lemma dirs_card (hm : m≠0) (hm' : m≠16) : (dirs m).card=4 := by
  suffices he : (dPoly m).Separable by rw [dirs,zeros_card he,d_degree]
  rw [Separable,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro a
  by_contra! h
  obtain ⟨hf,hg⟩ := h
  norm_num [dPoly,derivative_pow] at hf hg
  have hh : dir m a=0 := by unfold dir A;linear_combination hf
  apply dir_ne hm hm' hh
  rw [DD_diag]
  unfold dir A at hh
  linear_combination (a+1)^3*hg-3*(a+1)^2*hh

lemma lines_card (hm : m≠0) (hm' : m≠16) (hh : h∈dirs m) :
    (lines h).card=3 := by
  suffices he : (zPoly h).Separable by rw [lines,zeros_card he,z_degree]
  rw [Separable,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro a
  by_contra! hx
  obtain ⟨hf,hg⟩ := hx
  norm_num [zPoly,derivative_pow] at hf hg
  obtain ⟨_,h2,h3,_⟩ := dir_constraints hm hm' ((dirs_mem _ _).mp hh)
  have h0 : (a-1)*(a+1)=0 := by linear_combination hg/3
  rcases mul_eq_zero.mp h0 with he|he
  · rw [sub_eq_zero.mp he] at hf
    apply h3;linear_combination -hf
  · rw [eq_neg_of_add_eq_zero_left he] at hf
    apply h2;linear_combination -hf

end
end CoverPlane
