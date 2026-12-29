import BoydCover.Necessary
import Mathlib.RingTheory.Henselian

/-! Exact projective root criterion in the unramified Henselian chart. -/
namespace CoverPlane.Rigid
open Polynomial IsLocalRing LocalNine
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
variable (hmax : maximalIdeal R=Ideal.span ({3}:Set R))

def normalized (u : R) : R[X] :=
  (X^3+9*Polynomial.C u*X^2-27*Polynomial.C u^3)^3-X^6*(X+2*Polynomial.C u)^2

omit [IsDomain R] [HenselianLocalRing R] in
lemma normalized_monic (u : R) [Nontrivial R] : (normalized u).Monic := by
  unfold normalized
  monicity!

include hmax

omit [IsDomain R] in
lemma res3 : (3:ResidueField R)=0 := by
  have he : (3:R)∈maximalIdeal R := by rw [hmax,Ideal.mem_span_singleton]
  have h : residue R 3=0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
  rwa [map_ofNat] at h

lemma extra_lift (a : R) (hroot : ∃ x : ResidueField R, x^3=(x+2)^2) :
    ∃ t : R, P (729*(1+3*a)) t=0 := by
  obtain ⟨z,hz⟩ := hroot
  let u := 1+3*a
  have h3 := res3 hmax
  have hr : algebraMap R (ResidueField R) u=1 := by
    unfold u
    rw [map_add,map_mul,map_one,map_ofNat,h3,zero_mul,add_zero]
  have h2 : (2:ResidueField R)≠0 := by
    have he : (2:ResidueField R)= -1 := by
      apply eq_neg_of_add_eq_zero_left
      linear_combination h3
    rw [he];exact neg_ne_zero.mpr one_ne_zero
  have hz0 : z≠0 := by
    intro h
    rw [h,zero_add,zero_pow (by decide : (3:ℕ)≠0)] at hz
    exact pow_ne_zero 2 h2 hz.symm
  have hz2 : z+2≠0 := fun he => pow_ne_zero 3 hz0 (by rw [hz,he,zero_pow (by decide : (2:ℕ)≠0)])
  have h6 : (6:ResidueField R)=0 := by linear_combination 2*h3
  have h9 : (9:ResidueField R)=0 := by linear_combination 3*h3
  have h27 : (27:ResidueField R)=0 := by linear_combination 9*h3
  have h1 : aeval z (normalized u)=0 := by
    simp only [normalized,map_add,map_sub,map_pow,map_mul,map_ofNat,aeval_C,aeval_X,hr,h9,h27,
      zero_mul,add_zero,sub_zero,mul_one]
    rw [←hz];ring
  have hd : aeval z (derivative (normalized u))≠0 := by
    have he : aeval z (derivative (normalized u))= -(z^6*(2*(z+2))) := by
      norm_num [normalized,derivative_pow,map_ofNat]
      have hru : residue R u=1 := hr
      simp only [hru,h3,h6,h9,h27]
      ring
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hz0) (mul_ne_zero h2 hz2))
  have hu : IsUnit u := by
    have hu' : residue R u≠0 := by change algebraMap R (ResidueField R) u ≠ 0;rw [hr];exact one_ne_zero
    exact (IsLocalRing.notMem_maximalIdeal).mp (fun h => hu' (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have lift : ∀ f : R[X], f.Monic → ∀ y : ResidueField R, aeval y f=0 →
      aeval y (derivative f)≠0 → ∃ w : R, f.IsRoot w ∧ residue R w=y :=
    ((HenselianLocalRing.TFAE R).out 0 1).mp (inferInstance : HenselianLocalRing R)
  obtain ⟨w,hw,_⟩ := lift _ (normalized_monic u) _ h1 hd
  obtain ⟨v,hv⟩ := isUnit_iff_dvd_one.mp hu
  have hh : w=u*(v*w) := by rw [← mul_assoc,← hv,one_mul]
  let t := v*w
  change w=u*t at hh
  rw [hh] at hw
  refine ⟨t,?_⟩
  change P (729*u) t=0
  apply mul_left_cancel₀ (pow_ne_zero 8 hu.ne_zero)
  unfold P
  simp only [IsRoot,normalized,eval_sub,eval_add,eval_pow,eval_mul,eval_C,eval_X,eval_ofNat] at hw
  linear_combination 729*hw

variable [Algebra ℤ_[3] R]

theorem iff_safe (hp : Prime (3:R)) (hroot : ∃ x : ResidueField R, x^3=(x+2)^2)
    (m : ℤ) :
    ((∃ x : R, P (m:R) x=0) ∨ (∃ t : R, Pstar (m:R) t=0)) ↔
      m%27=25 ∨ m%243=27 ∨ 729∣m := by
  refine ⟨unramified_chart hp,?_⟩
  intro hs
  by_cases hh : m%2187=729
  · have he : m=729*(1+3*(m/2187)) := by omega
    have he' := congrArg (fun z : ℤ => (z:R)) he
    push_cast at he'
    left
    obtain ⟨t,ht⟩ := extra_lift hmax ((m/2187:ℤ):R) hroot
    exact ⟨t,by rw [he'];exact ht⟩
  have hr : LocalNine.residues m := by unfold LocalNine.residues;omega
  obtain ⟨x,hx⟩ := padic_product hr
  let f := algebraMap ℤ_[3] R
  have he := congrArg f hx
  unfold P Pstar at he
  simp only [map_mul,map_add,map_sub,map_pow,map_zero,map_one,map_ofNat,map_intCast] at he
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl ⟨f x,h⟩
  exact Or.inr ⟨f x,h⟩

/-- In particular the residue-root assumption disappears over a
strictly Henselian 3-adic integer ring with uniformizer three. -/
theorem strict [CharZero R] [IsAlgClosed (ResidueField R)] (m : ℤ) :
    ((∃ x : R, P (m:R) x=0) ∨ (∃ t : R, Pstar (m:R) t=0)) ↔
      m%27=25 ∨ m%243=27 ∨ 729∣m := by
  have hp : Prime (3:R) := by
    rw [← Ideal.span_singleton_prime (by norm_num : (3:R)≠0),← hmax]
    infer_instance
  apply iff_safe hmax hp
  let q : Polynomial (ResidueField R) := X^3-(X+2)^2
  have hq : q.natDegree=3 := by unfold q;compute_degree!
  have hd : q.degree≠0 := by
    exact degree_ne_of_natDegree_ne (n:=0) (by rw [hq];decide)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨a,sub_eq_zero.mp (by simpa [q,IsRoot] using ha)⟩

end
end CoverPlane.Rigid
