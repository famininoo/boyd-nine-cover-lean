import BoydCover.Flags

/-! The action on the eight other roots when one point is fixed. -/
namespace CoverPlane
open Finset
noncomputable section
open scoped Classical
local notation "Aut" => (K ≃ₐ[ℚ] K)
variable {m : ℚ} {x : K}

def fixed_trans (m : ℚ) (x : K) : Prop :=
  ∀ a∈dirs (emb m), ∀ b∈dirs (emb m), ∃ f : Aut, f x=x ∧ f a=b

def point_stable (S : Finset K) (x : K) : Prop :=
  ∀ f : Aut, f x=x → ∀ y, f y∈S ↔ y∈S

def moveS (hm : emb m≠0) (hm' : emb m≠16) {S : Finset K}
    (f : Aut) (hf : ∀ y, f y∈S ↔ y∈S) : (plane hm hm').Motion S where
  e := f.toEquiv
  d := (induced (p:=1) (by simp) hm hm' f).d
  z := (induced (p:=1) (by simp) hm hm' f).z
  l := (induced (p:=1) (by simp) hm hm' f).l
  s := hf

lemma no_mid (hm : emb m≠0) (hm' : emb m≠16) (ht : fixed_trans m x)
    {S : Finset K} (hs : S⊆pts (emb m)) (hs' : point_stable S x)
    (hl : 2≤S.card) (hu : S.card≤4) : False := by
  let g := plane hm hm'
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<g.D.card by rw [g.dirs];decide)
  have eq (b) (hb : b∈g.D) : g.score S b = g.score S a := by
    obtain ⟨f,hf,hb'⟩ := ht a ha b hb
    subst b
    exact (moveS hm hm' f (hs' f hf)).score_eq a
  have h1 := g.total_score (S:=S) hs
  rw [sum_congr (s₂:=g.D) rfl eq,sum_const,g.dirs] at h1
  change 4 * g.score S a = S.card * (S.card+3) at h1
  have h2 := (g.score_cases ha (S:=S) hs).1
  rcases (show S.card=2 ∨ S.card=3 ∨ S.card=4 by omega) with he|he|he <;>
    rw [he] at h1 h2 <;> omega

lemma no_small (hm : emb m≠0) (hm' : emb m≠16) (hx : x∈pts (emb m))
    (ht : fixed_trans m x) {S : Finset K} (hs : S⊆(pts (emb m)).erase x)
    (hs' : point_stable S x) (hl : 0<S.card) : 4<S.card := by
  by_contra! hu
  have hh : S⊆pts (emb m) := fun _ hy => (mem_erase.mp (hs hy)).2
  by_cases hs1 : 2≤S.card
  · exact no_mid hm hm' ht hh hs' hs1 hu
  have hn : x∉S := fun hx' => (mem_erase.mp (hs hx')).1 rfl
  have hi : insert x S ⊆ pts (emb m) := insert_subset_iff.mpr ⟨hx,hh⟩
  have hi' : point_stable (insert x S) x := by
    intro f hf y
    have he : f y=x ↔ y=x := (Iff.trans (by rw [hf] : f y=x ↔ f y=f x) f.injective.eq_iff)
    rw [mem_insert,mem_insert,he,hs' f hf]
  have hc := card_insert_of_notMem hn
  exact no_mid hm hm' ht hi hi' (by omega) (by omega)

theorem others (hm : emb m≠0) (hm' : emb m≠16) (hx : x∈pts (emb m))
    (ht : fixed_trans m x) {y z : K} (hy : y∈pts (emb m)) (hz : z∈pts (emb m))
    (hy' : y≠x) (hz' : z≠x) : ∃ f : Aut, f x=x ∧ f y=z := by
  let T := (pts (emb m)).erase x
  let S := T.filter (fun t => ∃ f : Aut, f x=x ∧ f y=t)
  have hs : S ⊆ T := filter_subset _ _
  have h1 : y∈S := mem_filter.mpr ⟨mem_erase.mpr ⟨hy',hy⟩,AlgEquiv.refl,rfl,rfl⟩
  have h2 : z∈T := mem_erase.mpr ⟨hz',hz⟩
  have st : point_stable T x := by
    intro f hf u
    have he : f u=x ↔ u=x := (Iff.trans (by rw [hf] : f u=x ↔ f u=f x) f.injective.eq_iff)
    unfold T
    rw [mem_erase,mem_erase,move_pts f hm]
    exact and_congr he.not Iff.rfl
  have ss : point_stable S x := by
    intro f hf u
    simp only [S,mem_filter,st f hf]
    constructor
    · rintro ⟨hu,g,hg,hgu⟩
      exact ⟨hu,g.trans f.symm,by simp [hg,f.symm_apply_eq.mpr hf.symm],by simp [hgu]⟩
    · rintro ⟨hu,g,hg,hgu⟩
      exact ⟨hu,g.trans f,by simp [hg,hf],by simp [hgu]⟩
  by_cases hmem : z∈S
  · exact (mem_filter.mp hmem).2
  have h3 : point_stable (T \ S) x := by
    intro f hf t
    rw [mem_sdiff,mem_sdiff,st f hf,ss f hf]
  have h4 := no_small hm hm' hx ht hs ss (card_pos.mpr ⟨_,h1⟩)
  have h5 := no_small hm hm' hx ht (show T \ S ⊆ T from sdiff_subset) h3
    (card_pos.mpr ⟨z,mem_sdiff.mpr ⟨h2,hmem⟩⟩)
  have h6 := card_sdiff_of_subset hs
  have h7 : T.card=8 := by unfold T;rw [card_erase_of_mem hx,nine hm hm']
  omega

end
end CoverPlane
