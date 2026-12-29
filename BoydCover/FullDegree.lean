import BoydCover.CauchyPlane

/-! The extension over the compositum of all the orientation fields. -/
namespace CoverPlane
open Finset Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {x y : K}

lemma allBase_le (m : ℤ) (x : K) : allField m ≤ allTower m x := by
  intro t ht
  exact (allExtension m x).algebraMap_mem (⟨t,ht⟩:allField m)

lemma mem_allTower (m : ℤ) (x : K) : x∈allTower m x :=
  subset_adjoin (allField m) _ (by simp)

lemma allTower_fixed (f : Aut) (hf : fixes f (allField m)) (hx : f x=x) :
    fixes f (allTower m x) := by
  intro y hy
  apply IntermediateField.adjoin_induction (allField m) (p:=fun z _ => f z=z)
    _ _ _ _ _ (show y∈allExtension m x from hy)
  · intro a ha;rw [show a=x from ha];exact hx
  · intro a;exact hf _ a.property
  · intro a b _ _ ha hb;rw [map_add,ha,hb]
  · intro a _ ha;rw [map_inv₀,ha]
  · intro a b _ _ ha hb;rw [map_mul,ha,hb]

lemma absolute_normal (B : IntermediateField ℚ K) : Normal B K := by
  let : Normal ℚ K := { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ,
                        splits' := fun _ => IsAlgClosed.splits _ }
  exact Normal.tower_top_of_normal ℚ B K

lemma mem_from_fixed {B : IntermediateField ℚ K} (h : ∀ f : Aut, fixes f B → f y=y) : y∈B := by
  let : Normal B K := absolute_normal B
  let : IsGalois B K := { }
  have he : y ∈ (⊥ : IntermediateField B K) := by
    apply (InfiniteGalois.mem_bot_iff_fixed y).mpr
    intro f
    exact h (f.restrictScalars ℚ) (fun z hz => f.commutes (⟨z,hz⟩:B))
  obtain ⟨t,ht⟩ := IntermediateField.mem_bot.mp he
  rw [← ht]
  exact t.property

lemma all_roots (hm : m≠0) (hm' : m≠16) (hx : x∈pts (emb m)) (hy : y∈pts (emb m)) :
    y∈allTower m x := by
  apply mem_from_fixed
  intro f hf
  have hL : fixes f (allField m) := fun z hz => hf _ (allBase_le m x hz)
  exact all_points_if_labels hm hm' (point_stabilizer hm hm' hL hx (hf x (mem_allTower m x))) hy

lemma all_galois (hm : m≠0) (hm' : m≠16) (hx : x∈pts (emb m)) :
    IsGalois (allField m) (allExtension m x) := by
  let : Normal (allField m) K := absolute_normal _
  have hn : Normal (allField m) (allExtension m x) := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    intro f
    unfold allExtension
    rw [IntermediateField.adjoin_map,Set.image_singleton,adjoin_simple_le_iff]
    have h' := (move_pts (f.restrictScalars ℚ) (embedded_ne hm) x).mpr hx
    exact all_roots hm hm' hx h'
  exact {to_normal := hn}

lemma all_eval (hx : x∈pts (emb m)) (hm : m≠0) :
    aeval x (mainPoly (m:allField m))=0 := by
  have he := (pts_mem (embedded_ne hm) x).mp hx
  simp only [mainPoly,map_mul,map_pow,map_sub,map_add,map_ofNat,aeval_X,map_intCast]
  unfold M at he
  rw [map_intCast] at he
  exact he

theorem all_degree (hm : m≠0) (hm' : m≠16) (hi : Irreducible (mainPoly (m:ℚ)))
    (hx : x∈pts (emb m)) : Module.finrank (allField m) (allExtension m x)=9 := by
  let B := allField m
  let p := minpoly B x
  let q := mainPoly (m:B)
  have hn : q.natDegree=9 := main_degree (by exact_mod_cast hm)
  have hne : q≠0 := by intro he;rw [he,natDegree_zero] at hn;omega
  have hh := all_eval hx hm
  have hxI : IsIntegral B x := IsAlgebraic.isIntegral ⟨q,hne,hh⟩
  have hp : p≠0 := minpoly.ne_zero hxI
  have hb : p.natDegree≤9 := (natDegree_le_of_dvd (minpoly.dvd B x hh) hne).trans hn.le
  have hs : pts (emb m) ⊆ zeros (p.map (algebraMap B K)) := by
    intro y hy
    obtain ⟨f,hf,hfx⟩ := over_all_transitive hm hm' hi hx hy
    let g : K ≃ₐ[B] K :=
      { f.toRingEquiv with commutes' := fun a => hf _ a.property }
    rw [zeros_iff (map_ne_zero hp),eval_map_algebraMap]
    have hg : g x=y := hfx
    rw [← hg,aeval_algHom_apply,show aeval x p=0 from minpoly.aeval _ _,map_zero]
  have hd := (card_le_card hs).trans ((zeros_bound _).trans natDegree_map_le)
  rw [nine (embedded_ne hm) (embedded_16 hm')] at hd
  unfold allExtension
  rw [adjoin.finrank hxI]
  exact le_antisymm hb hd

end
end CoverPlane
