import BoydCover.Local25
import BoydCover.IntegralOrbit

/-! Sharp local-global discrepancy in the congruence class 25 modulo 27. -/
namespace CoverPlane

theorem local_unique (m : ℤ) (h : m%27=25) :
    ∃! x : ℚ_[3], M (m:ℚ_[3]) x=0 := by
  have hs : m=25+27*(m/27) := by omega
  have he : (m:ℚ_[3])=((25+27*((m/27:ℤ):ℤ_[3]):ℤ_[3]):ℚ_[3]) := by
    rw [PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_intCast]
    have hu := congrArg (fun a : ℤ => (a:ℚ_[3])) hs
    push_cast at hu
    exact hu
  rw [he]
  exact LocalNine.single _

theorem local_iff (m : ℤ) (h : ¬3∣m) :
    (∃ x : ℚ_[3], M (m:ℚ_[3]) x=0) ↔ m%27=25 :=
  LocalNine.int_unit_class m h

theorem gap25 (m : ℤ) (h : m%27=25) :
    (∃! x : ℚ_[3], M (m:ℚ_[3]) x=0) ∧
      (Irreducible (mainPoly (m:ℚ)) ↔ m≠ -2 ∧ m≠25 ∧ m≠1024) := by
  refine ⟨local_unique m h,?_⟩
  have he := exceptional_iff m
  constructor
  · intro hir
    have hne := mt he.mpr (not_not.mpr hir)
    omega
  · intro hn
    by_contra hir
    have := he.mp hir
    omega

end CoverPlane
