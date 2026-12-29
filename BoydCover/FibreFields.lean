import BoydCover.MarkedField

/-! Uniform cyclic cubic extensions of octic fields. The absence of
ramification and the splitting at three are given as restriction
statements on absolute inertia and decomposition automorphisms. -/
namespace CoverPlane
open Finset Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r y b : K}

def fields (y b : K) := IntermediateField.adjoin ℚ ({y,b}:Set K)

lemma field_sign (y b : K) : fields y (-b)=fields y b := by
  have hs (u t : K) (he : u= -t) : fields y u ≤ fields y t := by
    apply adjoin_le_iff.mpr
    intro x hx
    rcases (show x=y ∨ x=u from hx) with h|h
    · exact h.symm ▸ (show y∈fields y t from subset_adjoin _ _ (by simp))
    · rw [h,he]
      exact (fields y t).neg_mem (subset_adjoin _ _ (by simp))
  exact le_antisymm (hs _ _ rfl) (hs _ _ (neg_neg _).symm)

lemma dir_of_y (hy : Axis.quartic (emb m) y=0) :
    y≠0 ∧ 3/y-1∈dirs (emb m) ∧ orientY (3/y-1)=y := by
  have h0 : y≠0 := by intro he;rw [he] at hy;norm_num [Axis.quartic] at hy
  refine ⟨h0,?_,?_⟩
  · rw [dirs_mem]
    unfold dir A
    unfold Axis.quartic at hy
    field_simp
    linear_combination -27*hy
  · have he : 1+(3/y-1)=3/y := by ring
    unfold orientY Axis.mob
    rw [he]
    field_simp
    ring

def admissible (m : ℤ) := m%27=25 ∧ m≠ -2 ∧ m≠25 ∧ m≠1024

structure Witness (m : ℤ) (h z t r : K) : Prop where
  labels : Triple m h z t r
  base_degree : Module.finrank ℚ (oriented h z t r)=8
  relative_degree : Module.finrank (oriented h z t r) (lineExtension h z t r)=3
  galois : IsGalois (oriented h z t r) (lineExtension h z t r)
  cyclic : IsCyclic ((lineExtension h z t r) ≃ₐ[(oriented h z t r)] (lineExtension h z t r))
  unramified : ∀ (v : AbsoluteValue K ℝ), IsNonarchimedean v → v 3=1 →
    ∀ f : Aut, (∀ x : K, IsIntegral ℤ x → v (f x-x)<1) →
    fixes f (oriented h z t r) → fixes f (tower h z t r)
  split_three : ∀ (v : AbsoluteValue K ℝ), IsNonarchimedean v → v 3<1 →
    ∀ f : Aut, (∀ x : K, v (f x)=v x) →
    fixes f (oriented h z t r) → fixes f (tower h z t r)

theorem witness_of_direction (hm : admissible m) (hh : h∈dirs (emb m)) :
    ∃ z t r, Witness m h z t r := by
  obtain ⟨hc,he⟩ := hm
  have hi := congruence_irred hc he
  obtain ⟨z,t,r,T⟩ := triple_exists (by omega : m≠0) (by omega) hh
  exact ⟨z,t,r,T,T.oriented_degree,T.extension_degree hi,T.galois,
    T.cyclic_group hi,T.inertia_fixes,T.decomp_fixes hc⟩

theorem octic_family (hm : admissible m)
    (hy : y^4-6*y^2+(8-emb m)*y-3=0) (hb : b^2=(y-1)*(y+3)) :
    let h := 3/y-1
    ∃ z t r, Witness m h z t r ∧ oriented h z t r=fields y b ∧
      oriented h z t r=torsionField (emb m) h z t r ∧
      z^3-3*z=h ∧ t^3-3*t=h ∧ r^3-3*r=h := by
  obtain ⟨_,hh,he⟩ := dir_of_y (m:=m) (y:=y) hy
  obtain ⟨z,t,r,W⟩ := witness_of_direction hm hh
  let h := 3/y-1
  have T := W.labels
  obtain ⟨hz,ht,hr⟩ := T.labels
  refine ⟨z,t,r,W,?_,T.torsion_field,hz,ht,hr⟩
  have hsq : orientB h z t r ^2=b^2 := T.equations.2.1.trans (by rw [he,hb])
  rw [T.quartic_field]
  unfold quarticField
  rw [he]
  change fields y (orientB h z t r)=fields y b
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1|h1
  · rw [h1]
  · rw [h1,field_sign]

theorem exists_family (hm : admissible m) : ∃ h z t r : K, Witness m h z t r := by
  have hc := hm.1
  have hd := dir_degree (m:=m) (by omega) (by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0<(dirs (emb m)).card by omega)
  exact ⟨h,witness_of_direction hm hh⟩

end
end CoverPlane
