import BoydCover.RealPlace
import BoydCover.Cyclic

/-! The oriented direction field has degree eight over the rationals. -/
namespace CoverPlane
open Polynomial IntermediateField
noncomputable section

def dirField (h : K) := IntermediateField.adjoin ℚ ({h}:Set K)
def dirElem (h : K) : dirField h := ⟨h,mem_adjoin_simple_self ℚ h⟩

variable {m : ℤ} {h z t r : K}

theorem quartic_degree (hm : m≠0) (hm' : m≠16) (hh : h∈dirs (emb m)) :
    Module.finrank ℚ (dirField h)=4 := by
  have h0 := (dirs_mem _ _).mp hh
  have hz : aeval h (dPoly (m:ℚ))=0 := by
    simp only [dPoly,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_C,aeval_X]
    unfold dir A emb at h0
    rw [map_intCast] at h0 ⊢
    linear_combination h0
  have hn : dPoly (m:ℚ) ≠ 0 := by
    intro he;have hi := d_degree (m:ℚ);rw [he,natDegree_zero] at hi;omega
  have hi : IsIntegral ℚ h := ⟨_,show (dPoly (m:ℚ)).Monic by unfold dPoly;monicity!,hz⟩
  unfold dirField
  rw [adjoin.finrank hi]
  exact le_antisymm ((natDegree_le_of_dvd (minpoly.dvd ℚ h hz) hn).trans (d_degree _).le)
    (dir_lower hm hm' h0 (minpoly.ne_zero hi) (minpoly.aeval _ _))

namespace Triple
variable (T : Triple m h z t r)
include T

theorem orientation_degree :
    Module.finrank (dirField h)
      (IntermediateField.adjoin (dirField h) ({Axis.vand z t r}:Set K))=2 := by
  let B := dirField h
  let v := Axis.vand z t r
  let P : Polynomial B := X^2-Polynomial.C (27*(4-dirElem h^2))
  have hm : P.Monic := by unfold P;monicity!
  have hn : P.natDegree=2 := by unfold P;compute_degree!
  have hp : aeval v P=0 := by
    simp only [P,map_sub,map_pow,aeval_X,aeval_C]
    rw [map_mul,map_sub,map_pow,map_ofNat,map_ofNat]
    exact sub_eq_zero.mpr T.orient_eq
  have hi : IsIntegral B v := ⟨_,hm,hp⟩
  have hne : P≠0 := hm.ne_zero
  have hu := natDegree_le_of_dvd (minpoly.dvd B v hp) hne
  have hl := minpoly.natDegree_pos hi
  have h1 : Module.finrank B (IntermediateField.adjoin B ({v}:Set K))≠1 := by
    intro he
    obtain ⟨w,hw⟩ := IntermediateField.mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp he)
    apply T.vand_out
    exact (show v∈B from (show (w:K)=v from hw) ▸ w.property)
  change Module.finrank B (IntermediateField.adjoin B ({v}:Set K))=2
  rw [adjoin.finrank hi] at h1 ⊢
  omega

theorem oriented_degree : Module.finrank ℚ (oriented h z t r)=8 := by
  have h1 := quartic_degree T.hm T.hm' T.hd
  let B := dirField h
  let M := IntermediateField.adjoin B ({Axis.vand z t r}:Set K)
  have h2 : Module.finrank B M=2 := T.orientation_degree
  have hh : M.restrictScalars ℚ=oriented h z t r := by
    exact (adjoin_adjoin_left ℚ ({h}:Set K) ({Axis.vand z t r}:Set K)).trans
      (by simp [oriented];rw [Set.pair_comm])
  rw [← hh]
  change Module.finrank ℚ M=8
  rw [← Module.finrank_mul_finrank ℚ B M,h2,show Module.finrank ℚ B=4 from h1]

end Triple
end
end CoverPlane
