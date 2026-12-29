import BoydCover.Separate
import BoydCover.PositiveDensity

/-! An independent adjunction over all the other splitting fields. -/
namespace CoverPlane
open Finset Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {ι : Type} (M : ι → ℤ)

def ambient (i : ι) := IntermediateField.adjoin ℚ
  {a : K | a∈allField (M i) ∨ ∃ j, j≠i ∧ a∈pts (emb (M j))}

lemma fix_ambient (i : ι) {f : Aut} (h : supported M i f) (h' : fixes f (allField (M i))) :
    fixes f (ambient M i) := by
  apply (forall_mem_adjoin_smul_eq_self_iff ℚ f).mpr
  intro a ha
  rcases ha with ha|⟨j,hj,ha⟩
  · exact h' a ha
  exact h j hj a ha

theorem factor_degree (hr : Regular M) (i : ι) (hs : separates M i)
    {x : K} (hx : x∈pts (emb (M i))) :
    Module.finrank (ambient M i) (IntermediateField.adjoin (ambient M i) ({x}:Set K))=9 := by
  let B := ambient M i
  let p := minpoly B x
  let q := mainPoly ((M i):B)
  have hq : q.natDegree=9 := main_degree (by exact_mod_cast hr.nonzero i)
  have hne : q≠0 := by intro he;rw [he,natDegree_zero] at hq;omega
  have hh : aeval x q=0 := by
    have he := (pts_mem (embedded_ne (hr.nonzero i)) x).mp hx
    simp only [q,mainPoly,map_mul,map_pow,map_sub,map_add,map_ofNat,aeval_X,map_intCast]
    unfold CoverPlane.M at he
    rw [map_intCast] at he
    exact he
  have hxI : IsIntegral B x := IsAlgebraic.isIntegral ⟨q,hne,hh⟩
  have hp : p≠0 := minpoly.ne_zero hxI
  have hb : p.natDegree≤9 := (natDegree_le_of_dvd (minpoly.dvd B x hh) hne).trans hq.le
  have hsub : pts (emb (M i)) ⊆ zeros (p.map (algebraMap B K)) := by
    intro y hy
    obtain ⟨f,h1,h2,hfx⟩ := single_move M hr i hs hx hy
    have hf := fix_ambient M i h1 (h2 i)
    let g : K ≃ₐ[B] K :=
      { f.toRingEquiv with commutes' := fun a => hf _ a.property }
    rw [zeros_iff (map_ne_zero hp),eval_map_algebraMap]
    have hg : g x=y := hfx
    rw [← hg,aeval_algHom_apply,show aeval x p=0 from minpoly.aeval _ _,map_zero]
  have hd := (card_le_card hsub).trans ((zeros_bound _).trans natDegree_map_le)
  rw [nine (embedded_ne (hr.nonzero i)) (embedded_16 (hr.regular i))] at hd
  rw [adjoin.finrank hxI]
  exact le_antisymm hb hd

lemma regular_of_integers (h0 : ∀ i, M i≠0) (h16 : ∀ i, M i≠16)
    (h1 : ∀ i, M i≠ -964467) (h2 : ∀ i, M i≠ -2646) (h3 : ∀ i, M i≠ -2)
    (h4 : ∀ i, M i≠25) (h5 : ∀ i, M i≠27) (h6 : ∀ i, M i≠1024) :
    Regular M :=
  ⟨h0,h16,fun i => integral_irreducible (h0 i) (h16 i) (h1 i) (h2 i) (h3 i) (h4 i) (h5 i) (h6 i)⟩

theorem regular_squares (k : ι → ℤ) (hk : ∀ i, 5<k i) (hn : ∀ i, k i≠32) :
    Regular (fun i => k i^2) := by
  refine ⟨fun i => by dsimp;nlinarith [hk i],fun i => by dsimp;nlinarith [hk i],?_⟩
  intro i
  rw [Int.cast_pow]
  by_contra h
  have := (integer_squares _).mp h
  have := hk i
  have := hn i
  omega

theorem joint_squares (k : ι → ℤ)
    (hk : ∀ i, 5<k i) (hn : ∀ i, k i≠32)
    (hr : ∀ i, k i%27=0 ∨ k i%27=5 ∨ k i%27=22)
    (hs : ∀ i, separates (fun j => k j^2) i) :
    ∃ x : ι → K, (∀ i, UnramifiedNine (k i^2) (x i)) ∧
      ∀ i, Module.finrank (ambient (fun j => k j^2) i)
        (IntermediateField.adjoin (ambient (fun j => k j^2) i) ({x i}:Set K))=9 := by
  choose x hx using fun i => positive_k (k i) (hk i) (hn i) (hr i)
  exact ⟨x,hx,fun i => factor_degree _ (regular_squares k hk hn) i (hs i) (hx i).root⟩

end
end CoverPlane
