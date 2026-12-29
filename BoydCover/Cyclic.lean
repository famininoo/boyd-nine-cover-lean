import BoydCover.Oriented
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! Cyclicity of the degree-three extension and the two local criteria. -/
namespace CoverPlane
open Finset Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r : K}

lemma congruence_irred (hm : m%27=25)
    (he : m≠ -2 ∧ m≠25 ∧ m≠1024) : Irreducible (mainPoly (m:ℚ)) :=
  (gap25 m hm).2.mpr he

def fixes (f : Aut) (L : IntermediateField ℚ K) := ∀ x∈L, f x=x

def tower (h z t r : K) := (lineExtension h z t r).restrictScalars ℚ

lemma fixes_data (f : Aut) (hf : fixes f (oriented h z t r)) :
    f h=h ∧ f (Axis.vand z t r)=Axis.vand z t r :=
  ⟨hf h (h0 h z t r).property,hf _ (subset_adjoin ℚ _ (by simp))⟩

namespace Triple
variable (T : Triple m h z t r)
include T

theorem galois : IsGalois (oriented h z t r) (lineExtension h z t r) := by
  let : Normal ℚ K := { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ,
                        splits' := fun _ => IsAlgClosed.splits _ }
  let : Normal (oriented h z t r) K := Normal.tower_top_of_normal ℚ (oriented h z t r) K
  have hn : Normal (oriented h z t r) (lineExtension h z t r) := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    intro f
    unfold lineExtension
    rw [IntermediateField.adjoin_map,Set.image_singleton,adjoin_simple_le_iff]
    have he : H (f z)=h := by
      have hh : f h=h := f.commutes (h0 h z t r)
      have hz := congrArg f T.labels.1
      unfold H at hz ⊢
      rw [hh,map_sub,map_pow,map_mul,map_ofNat] at hz
      exact hz
    have hm' := (lines_mem _ _).mpr he
    simp only [T.all,mem_insert,mem_singleton] at hm'
    change f z ∈ lineExtension h z t r
    rcases hm' with h1|h1|h1 <;> rw [h1]
    · exact subset_adjoin _ _ (by simp)
    · exact T.contains.1
    · exact T.contains.2
  exact {to_normal := hn}

theorem cyclic_group (hi : Irreducible (mainPoly (m:ℚ))) :
    IsCyclic ((lineExtension h z t r) ≃ₐ[(oriented h z t r)] (lineExtension h z t r)) := by
  let : IsGalois (oriented h z t r) (lineExtension h z t r) := T.galois
  let : FiniteDimensional (oriented h z t r) (lineExtension h z t r) :=
    Module.finite_of_finrank_pos (by rw [T.extension_degree hi];decide)
  apply isCyclic_of_prime_card (p:=3)
  rw [IsGalois.card_aut_eq_finrank,T.extension_degree hi]

theorem inertia_fixes (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (h3 : v 3=1)
    (f : Aut) (hf : ∀ y : K, IsIntegral ℤ y → v (f y-y)<1) (hL : fixes f (oriented h z t r)) :
    fixes f (tower h z t r) := by
  obtain ⟨fh,fv⟩ := fixes_data f hL
  exact extension_fixed f fh fv (T.inertia v hv h3 f hf fh fv).1

theorem decomp_fixes (hm : m%27=25) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (h3 : v 3<1) (f : Aut) (hf : ∀ x, v (f x)=v x)
    (hL : fixes f (oriented h z t r)) : fixes f (tower h z t r) := by
  obtain ⟨fh,fv⟩ := fixes_data f hL
  exact extension_fixed f fh fv (T.decomp3 hm v hv h3 f hf fh fv).1

end Triple
end
end CoverPlane
