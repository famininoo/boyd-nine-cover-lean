import BoydCover.Stabilizer

/-! Sharp transitivity statements for all regular integral parameters. -/
namespace CoverPlane
noncomputable section
open scoped Classical
open Finset Polynomial
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {a b c d : K}

theorem double_trans (h0 : m≠0) (h16 : m≠16) (hi : Irreducible (mainPoly (m:ℚ)))
    (ha : a∈pts (emb m)) (hb : b∈pts (emb m)) (hc : c∈pts (emb m)) (hd : d∈pts (emb m))
    (hab : a≠b) (hcd : c≠d) :
    ∃ f : Aut, f a=c ∧ f b=d := by
  have hm : emb m≠0 := by simpa using h0
  have hm' : emb m≠16 := by rw [map_intCast];exact_mod_cast h16
  have tx := point_trans hm hi
  have ht : fixed_trans m c := by
    intro i hi' j hj
    apply flags (X:=pts (emb m)) (D:=dirs (emb m)) _ _ (nine hm hm') (dir_degree h0 h16)
      tx (dir_trans h0 h16) hc hi' hj
    · exact fun f y => move_pts f hm y
    exact fun f y => move f _ y
  obtain ⟨f,hf⟩ := tx a ha c hc
  have hfc : f b≠c := fun h => hab (f.injective (hf.trans h.symm))
  obtain ⟨s,hs,hb'⟩ := others hm hm' hc ht ((move_pts f hm _).mpr hb) hd hfc (Ne.symm hcd)
  exact ⟨f.trans s,(congrArg s hf).trans hs,hb'⟩

theorem other_eight (h0 : m≠0) (h16 : m≠16) {x : ℚ} (hx : Wide.fibre (m:ℚ) x) :
    Transit ((pts (emb m)).erase (emb x)) := by
  have hm : emb m≠0 := by simpa using h0
  have hm' : emb m≠16 := by rw [map_intCast];exact_mod_cast h16
  have ht : fixed_trans m (emb x) := by
    intro i hi j hj
    obtain ⟨f,hf⟩ := dir_trans h0 h16 _ hi _ hj
    exact ⟨f,f.commutes _,hf⟩
  have hpt : emb x∈pts (emb m) := by
    apply (pts_mem hm _).mpr
    have he : M (m:ℚ) x=0 := sub_eq_zero.mpr hx
    simpa only [M,map_mul,map_pow,map_add,map_sub,map_ofNat,map_zero] using congrArg emb he
  intro y hy z hz
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  obtain ⟨hz',hz⟩ := mem_erase.mp hz
  obtain ⟨f,_,hf⟩ := others hm hm' hpt ht hy hz hy' hz'
  exact ⟨f,hf⟩

end
end CoverPlane
