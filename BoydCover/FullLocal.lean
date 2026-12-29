import BoydCover.FullDegree

/-! Local inertia and decomposition for all oriented directions simultaneously. -/
namespace CoverPlane
open Finset Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)
variable {m : ℤ} {x : K} {f : Aut}

lemma labels_of_triples (hm : m≠0) (hm' : m≠16)
    (hf : ∀ h z t r, Triple m h z t r → f z=z ∧ f t=t ∧ f r=r) :
    labelsFixed m f := by
  intro h hh a ha
  obtain ⟨z,t,r,T⟩ := triple_exists hm hm' hh
  have hf' := hf _ _ _ _ T
  simp only [T.all,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact hf'.1
  · exact hf'.2.1
  exact hf'.2.2

theorem all_inertia (hm : m≠0) (hm' : m≠16) (hx : x∈pts (emb m))
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (h3 : v 3=1)
    (hf : ∀ y : K, IsIntegral ℤ y → v (f y-y)<1) (hL : fixes f (allField m)) :
    fixes f (allTower m x) := by
  apply allTower_fixed f hL
  apply all_points_if_labels hm hm' _ hx
  apply labels_of_triples hm hm'
  intro h z t r T
  obtain ⟨fh,fv⟩ := T.oriented_fixed hL
  exact T.inertia v hv h3 f hf fh fv

theorem all_decomp (hm : m%27=25) (hx : x∈pts (emb m)) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (h3 : v 3<1) (hf : ∀ y, v (f y)=v y)
    (hL : fixes f (allField m)) : fixes f (allTower m x) := by
  apply allTower_fixed f hL
  apply all_points_if_labels (by omega : m≠0) (by omega) _ hx
  apply labels_of_triples (by omega : m≠0) (by omega)
  intro h z t r T
  obtain ⟨fh,fv⟩ := T.oriented_fixed hL
  exact T.decomp3 hm v hv h3 f hf fh fv

lemma finite_data (m : ℤ) : (allData m).Finite := by
  let T := (dirs (emb m)).biUnion fun h => (lines h) ×ˢ (lines h) ×ˢ (lines h)
  let v := fun p : K × K × K => Axis.vand p.1 p.2.1 p.2.2
  apply ((dirs (emb m)).finite_toSet.union (T.finite_toSet.image v)).subset
  intro a ha
  rcases ha with ha|⟨h,z,t,r,H,rfl⟩
  · exact Or.inl ha
  right
  refine ⟨(z,t,r),?_,rfl⟩
  apply mem_biUnion.mpr
  exact ⟨h,H.hd,by simp [H.all]⟩

theorem all_finite (m : ℤ) : FiniteDimensional ℚ (allField m) := by
  let : Finite (allData m) := (finite_data m).to_subtype
  let : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  exact finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)

end
end CoverPlane
