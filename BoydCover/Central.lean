import BoydCover.EveryChart

/-! Persistence under a change of base with an appropriate central element. -/
namespace CoverPlane
open Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {x y : K} {s : Aut}

/-- The commutator argument uses only double transitivity, a fixed point,
and nontriviality on the direction field. -/
theorem central_trans (hm : m≠0) (hm' : m≠16) (hi : Irreducible (mainPoly (m:ℚ)))
    (B : IntermediateField ℚ K) (hc : ∀ f : Aut, ∀ b∈B, s (f b)=f (s b))
    (hn : ¬ fixes s (allField m)) (hx : x∈pts (emb m)) (hs : s x=x)
    (hy : y∈pts (emb m)) : ∃ f : Aut, fixes f B ∧ f x=y := by
  by_cases he : x=y
  · exact ⟨AlgEquiv.refl,fun _ _ => rfl,he⟩
  have hmove : ∃ a∈pts (emb m), s a≠a := by
    by_contra! ha
    have hall : ∀ a∈(↑(pts (emb m)):Set K), s • a=a := ha
    have hfix := (forall_mem_adjoin_smul_eq_self_iff ℚ s).mpr hall
    exact hn (fun a h => hfix a (base_in_points hm hm' h))
  obtain ⟨a,ha,hne⟩ := hmove
  have h1 := (move_pts s (embedded_ne hm) _).mpr hy
  have h2 := (move_pts s (embedded_ne hm) _).mpr ha
  have h3 : x≠s y := fun h => he (s.injective (hs.trans h))
  obtain ⟨f,hfx,hfy⟩ := double_trans hm hm' hi hx h1 ha h2 h3 (Ne.symm hne)
  let w : Aut := (f.trans s).trans (s.trans f).symm
  refine ⟨w,?_,?_⟩
  · intro b hb
    apply (s.trans f).injective
    change (s.trans f) ((s.trans f).symm (s (f b)))=(s.trans f) b
    rw [AlgEquiv.apply_symm_apply]
    exact hc f b hb
  apply (s.trans f).injective
  change (s.trans f) ((s.trans f).symm (s (f x)))=f (s y)
  rw [AlgEquiv.apply_symm_apply,hfx,hfy]

/-- Any such base field still sees a degree-nine extension. -/
theorem central_degree (hm : m≠0) (hm' : m≠16) (hi : Irreducible (mainPoly (m:ℚ)))
    (B : IntermediateField ℚ K) (hc : ∀ f : Aut, ∀ b∈B, s (f b)=f (s b))
    (hn : ¬ fixes s (allField m)) (hx : x∈pts (emb m)) (hs : s x=x) :
    Module.finrank B (IntermediateField.adjoin B ({x}:Set K))=9 := by
  let p := minpoly B x
  let q := mainPoly (m:B)
  have hq : q.natDegree=9 := main_degree (by exact_mod_cast hm)
  have hne : q≠0 := by intro he;rw [he,natDegree_zero] at hq;omega
  have hh : aeval x q=0 := by
    have he := (pts_mem (embedded_ne hm) x).mp hx
    simp only [q,mainPoly,map_mul,map_pow,map_sub,map_add,map_ofNat,aeval_X,map_intCast]
    unfold M at he
    rw [map_intCast] at he
    exact he
  have hxI : IsIntegral B x := IsAlgebraic.isIntegral ⟨q,hne,hh⟩
  have hp : p≠0 := minpoly.ne_zero hxI
  have hb : p.natDegree≤9 := (natDegree_le_of_dvd (minpoly.dvd B x hh) hne).trans hq.le
  have hsub : pts (emb m) ⊆ zeros (p.map (algebraMap B K)) := by
    intro y hy
    obtain ⟨f,hf,hfx⟩ := central_trans hm hm' hi B hc hn hx hs hy
    let g : K ≃ₐ[B] K :=
      { f.toRingEquiv with commutes' := fun a => hf _ a.property }
    rw [zeros_iff (map_ne_zero hp),eval_map_algebraMap]
    have hg : g x=y := hfx
    rw [← hg,aeval_algHom_apply,show aeval x p=0 from minpoly.aeval _ _,map_zero]
  have hd := (Finset.card_le_card hsub).trans ((zeros_bound _).trans natDegree_map_le)
  rw [nine (embedded_ne hm) (embedded_16 hm')] at hd
  rw [adjoin.finrank hxI]
  exact le_antisymm hb hd

end
end CoverPlane
