import BoydCover.RankTwo

/-! Identifying the full base and the splitting field by explicit generators. -/
namespace CoverPlane
open Finset Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r x : K}

def coords (m : ℤ) : Set K :=
  {a | ∃ h z t r, Triple m h z t r ∧
    (a=Xt (emb m) h ∨ a=Yt (emb m) h z t r)}
def coordsField (m : ℤ) := IntermediateField.adjoin ℚ (coords m)
def pointsField (m : ℤ) := IntermediateField.adjoin ℚ (↑(pts (emb m)) : Set K)

lemma Triple.le_coords (T : Triple m h z t r) : oriented h z t r≤coordsField m := by
  rw [T.torsion_field]
  apply adjoin_le_iff.mpr
  intro a ha
  exact subset_adjoin ℚ (coords m) ⟨h,z,t,r,T,ha⟩

theorem compositum (hm : m≠0) (hm' : m≠16) : allField m=coordsField m := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    intro a ha
    rcases ha with ha|⟨h,z,t,r,T,rfl⟩
    · obtain ⟨z,t,r,T⟩ := triple_exists hm hm' ha
      exact T.le_coords (h0 a z t r).property
    · exact T.le_coords (subset_adjoin ℚ _ (by simp))
  · apply adjoin_le_iff.mpr
    intro a ha
    obtain ⟨h,z,t,r,T,he⟩ := ha
    have hs := T.sub
    rw [T.torsion_field] at hs
    exact hs (subset_adjoin ℚ _ he)

lemma line_fixed (hm : m≠0) (hm' : m≠16) (hh : h∈dirs (emb m)) (hz : z∈lines h)
    (f : Aut) (hf : ∀ y∈pts (emb m), f y=y) : f z=z := by
  have h0 := embedded_ne hm
  have h16 := embedded_16 hm'
  let g := plane h0 h16
  obtain ⟨a,b,c,hab,_,_,he⟩ := card_eq_three.mp (g.card_block hh hz)
  have ha : a∈g.L z := by simp [he]
  have hb : b∈g.L z := by simp [he]
  have hq (u : K) (hu : u∈g.L z) : Q z u=0 ∧ Q (f z) u=0 := by
    have h1 : Q z u=0 := (mem_filter.mp hu).2
    have h2 := (perm_Q f z u).symm.trans ((congrArg f h1).trans (map_zero f))
    have hmm : f u=u := hf u (mem_filter.mp hu).1
    exact ⟨h1,(congrArg (Q (f z)) hmm.symm).trans h2⟩
  have hl := (lines_mem _ _).mp hz
  have hfl := (perm_H f z).symm.trans (congrArg f hl)
  have hfh := (move f _ h).mpr hh
  have hdz := dir_line hh hz
  have hdf := dir_line hfh ((lines_mem _ _).mpr hfl)
  have ha' := (pts_mem h0 a).mp (mem_filter.mp ha).1
  have hb' := (pts_mem h0 b).mp (mem_filter.mp hb).1
  have he' := collinearity h0 h16 ha' hb' hab
  exact he'.unique ⟨hdf,(hq _ ha).2,(hq _ hb).2⟩ ⟨hdz,(hq _ ha).1,(hq _ hb).1⟩

lemma base_in_points (hm : m≠0) (hm' : m≠16) : allField m ≤ pointsField m := by
  intro y hy
  apply mem_from_fixed
  intro f hf
  have hp (u) (hu : u∈pts (emb m)) : f u=u :=
    hf u (subset_adjoin ℚ (↑(pts (emb m)) : Set K) hu)
  have hd : dirFixed m f := by
    intro a ha
    obtain ⟨z,t,r,T⟩ := triple_exists hm hm' ha
    have hz := line_fixed hm hm' ha ((lines_mem _ _).mpr T.labels.1) f hp
    exact (congrArg f T.labels.1.symm).trans
      ((perm_H f z).trans ((congrArg H hz).trans T.labels.1))
  have hc : cubeFixed m f := by intro x hx;rw [hp x hx,hp x hx,hp x hx]
  exact fix_from_cube hm hm' hd hc y hy

theorem full_splitting (hm : m≠0) (hm' : m≠16) (hx : x∈pts (emb m)) :
    allTower m x=pointsField m := by
  apply le_antisymm
  · intro a ha
    apply mem_from_fixed
    intro f hf
    exact allTower_fixed f (fun b hb => hf b (base_in_points hm hm' hb))
      (x:=x) (hf _ (subset_adjoin ℚ _ hx)) _ ha
  · exact adjoin_le_iff.mpr (fun _ hy => all_roots hm hm' hx hy)

theorem two_fields (m : ℤ) (hc : m%27=25) (h1 : m≠ -2) (h2 : m≠25) (h3 : m≠1024) :
    allField m=coordsField m ∧
    ∃ x : K, RankTwo m x ∧ allTower m x=pointsField m := by
  obtain ⟨x,hx⟩ := rank_two m hc h1 h2 h3
  exact ⟨compositum (by omega) (by omega),x,hx,full_splitting (by omega) (by omega) hx.point⟩

end
end CoverPlane
