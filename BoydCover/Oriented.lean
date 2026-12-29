import BoydCover.AwayThree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Normal.Closure

/-! The cubic extension of the oriented direction field. -/
namespace CoverPlane
open Finset Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

def oriented (h z t r : K) := IntermediateField.adjoin ℚ ({h, Axis.vand z t r}:Set K)
def h0 (h z t r : K) : oriented h z t r :=
  ⟨h,subset_adjoin ℚ _ (by simp)⟩
def lineExtension (h z t r : K) := IntermediateField.adjoin (oriented h z t r) ({z}:Set K)

variable {m : ℤ} {h z t r : K}

lemma oriented_fixed (f : Aut) (fh : f h=h) (fv : f (Axis.vand z t r)=Axis.vand z t r)
    (x : K) (hx : x∈oriented h z t r) : f x=x := by
  have he : ∀ y∈({h,Axis.vand z t r}:Set K), f • y=y := by
    intro y hy
    rcases (show y=h ∨ y=Axis.vand z t r from hy) with rfl|rfl
    · exact fh
    exact fv
  exact (forall_mem_adjoin_smul_eq_self_iff ℚ f).mpr he x hx

lemma extension_fixed (f : Aut) (fh : f h=h) (fv : f (Axis.vand z t r)=Axis.vand z t r)
    (fz : f z=z) (x : K) (hx : x∈lineExtension h z t r) : f x=x := by
  apply IntermediateField.adjoin_induction (oriented h z t r) (p:=fun y _ => f y=y)
    _ _ _ _ _ hx
  · intro y hy;rw [show y=z from hy];exact fz
  · intro y; exact oriented_fixed f fh fv y y.property
  · intro a b _ _ ha hb;rw [map_add,ha,hb]
  · intro a _ ha;rw [map_inv₀,ha]
  · intro a b _ _ ha hb;rw [map_mul,ha,hb]

namespace Triple
variable (T : Triple m h z t r)
include T

theorem line_irreducible (hi : Irreducible (mainPoly (m:ℚ))) :
    Irreducible (zPoly (h0 h z t r)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [z_degree,mem_Icc];decide
  intro y hy
  have he : H (y:K)=h := by
    have h' : y^3-3*y-h0 h z t r=0 := by simpa [IsRoot,zPoly] using hy
    have hh := congrArg (algebraMap (oriented h z t r) K) h'
    rw [map_sub,map_sub,map_pow,map_mul,map_ofNat,map_zero] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨f,fh,hz,ht,hr⟩ := T.cycle hi
  have hf : f (Axis.vand z t r)=Axis.vand z t r := by
    unfold Axis.vand
    simp only [map_mul,map_sub,hz,ht,hr]
    ring
  have hfy := oriented_fixed f fh hf _ y.property
  have hm' := (lines_mem _ _).mpr he
  simp only [T.all,mem_insert,mem_singleton] at hm'
  have hzt := T.hzt
  have hzr := T.hzr
  have htr := T.htr
  grind

lemma z_eval : aeval z (zPoly (h0 h z t r))=0 := by
  simp only [zPoly,map_sub,map_mul,map_pow,map_ofNat,aeval_X,aeval_C]
  exact sub_eq_zero.mpr T.labels.1

theorem extension_degree (hi : Irreducible (mainPoly (m:ℚ))) :
    Module.finrank (oriented h z t r) (lineExtension h z t r) = 3 := by
  have hm : (zPoly (h0 h z t r)).Monic := by unfold zPoly;monicity!
  have hmi := minpoly.eq_of_irreducible_of_monic (T.line_irreducible hi) T.z_eval hm
  have hi' : IsIntegral (oriented h z t r) z := ⟨_,hm,T.z_eval⟩
  unfold lineExtension
  rw [adjoin.finrank hi',←hmi,z_degree]

lemma contains : t∈lineExtension h z t r ∧ r∈lineExtension h z t r := by
  let E := lineExtension h z t r
  have hz : z∈E := subset_adjoin _ _ (by simp)
  let v : oriented h z t r := ⟨Axis.vand z t r,subset_adjoin _ _ (by simp)⟩
  have hv : Axis.vand z t r∈E := E.algebraMap_mem v
  obtain ⟨hs,hp,_⟩ := T.sum_prod
  have hb : Axis.vand z t r=(3-3*z^2)*(t-r) := by
    unfold Axis.vand
    linear_combination (t-r)*(2*z*hs-hp)
  have hne : 3-3*z^2≠0 := by
    intro hh;apply T.orientation;rw [hb,hh,zero_mul]
  have hd : t-r∈E := by
    rw [show t-r=Axis.vand z t r/(3-3*z^2) by
      apply (eq_div_iff hne).mpr;rw [hb,mul_comm]]
    exact E.div_mem hv (E.sub_mem (by norm_num) (E.mul_mem (by norm_num) (show z^2∈E by rw [sq];exact E.mul_mem hz hz)))
  have change_mem (p q : K) (he : q=p) (hp : p∈E) : q∈E := by rw [he];exact hp
  have ht : t∈E := by
    apply change_mem (((t-r)-z)/2) t (by linear_combination hs/2)
    exact E.div_mem (E.sub_mem hd hz) (by norm_num)
  have hr : r∈E := by
    apply change_mem (-(z+t)) r (by linear_combination hs)
    exact E.neg_mem (E.add_mem hz ht)
  exact ⟨ht,hr⟩

end Triple
end
end CoverPlane
