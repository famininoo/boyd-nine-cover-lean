import BoydCover.Axis
import BoydCover.IntegralOrbit
import BoydCover.Quartic

/-! For every nonsingular integral specialization the four directions
are permuted transitively by the absolute Galois group. -/
namespace CoverPlane
open Finset
noncomputable section
open scoped Classical
local notation "Aut" => (K ≃ₐ[ℚ] K)

lemma move (f : Aut) (m : ℚ) (a : K) : f a∈dirs (emb m) ↔ a∈dirs (emb m) := by
  rw [dirs_mem,dirs_mem]
  exact (congrArg (fun t : K => t=0) (perm_dir f m a).symm).to_iff.trans
    (map_eq_zero_iff f f.injective)

lemma move_pts (f : Aut) {m : ℚ} (hm : emb m≠0) (x : K) :
    f x∈pts (emb m) ↔ x∈pts (emb m) := by
  rw [pts_mem hm,pts_mem hm]
  exact (congrArg (fun t : K => t=0) (perm_main f m x).symm).to_iff.trans
    (map_eq_zero_iff f f.injective)

namespace Axis
variable {m : ℤ} {a b : K}

lemma quartic_root (ha : a∈dirs (emb m)) : quartic (emb m) (mob a+1)=0 := by
  have h := quarter ((dirs_mem _ _).mp ha)
  unfold quartic
  linear_combination h

lemma mob_perm (f : Aut) (a : K) : f (mob a+1)=mob (f a)+1 := by
  simp only [mob,map_add,map_ofNat,map_one,map_sub,map_div₀]

theorem no_pair (hm : m≠0) (hm' : m≠16) (ha : a∈dirs (emb m)) (hb : b∈dirs (emb m))
    (hab : a≠b) (h : ∀ f : Aut, (f a=a ∨ f a=b) ∧ (f b=a ∨ f b=b)) : False := by
  have h0 : emb m≠0 := by simpa using hm
  have h16 : emb m≠16 := by rw [map_intCast];exact_mod_cast hm'
  let x := mob a+1
  let y := mob b+1
  have hxy : x≠y := by
    intro he
    apply hab
    have he' := congrArg mob (add_right_cancel (show mob a+1=mob b+1 from he))
    rw [invol (dir_constraints h0 h16 ((dirs_mem _ _).mp ha)).1,
        invol (dir_constraints h0 h16 ((dirs_mem _ _).mp hb)).1] at he'
    exact he'
  have hs (f : Aut) : (f x=x ∧ f y=y) ∨ (f x=y ∧ f y=x) := by
    have hh := h f
    have hne := f.injective.ne hab
    dsimp only [x,y]
    rw [mob_perm,mob_perm]
    grind
  obtain ⟨s,hs'⟩ := fixed_rat (x+y) (by
    intro f;rw [map_add];rcases hs f with hh|hh
    · exact congrArg₂ (· + ·) hh.1 hh.2
    · exact (congrArg₂ (· + ·) hh.1 hh.2).trans (add_comm _ _))
  obtain ⟨b,hb'⟩ := fixed_rat (x*y) (by
    intro f;rw [map_mul];rcases hs f with hh|hh
    · exact congrArg₂ (· * ·) hh.1 hh.2
    · exact (congrArg₂ (· * ·) hh.1 hh.2).trans (mul_comm _ _))
  obtain ⟨h1,h2⟩ := pair_eq (quartic_root ha) (quartic_root hb) hxy
  change x*y*((x+y)^2-x*y-6)= -3 at h1
  change (x+y)*(x*y-((x+y)^2-x*y-6))=8-emb m at h2
  have hb'': b*(s^2-b-6)= -3 := by
    apply emb.injective
    rw [map_mul,map_sub,map_sub,map_pow,map_neg,map_ofNat,map_ofNat,hs',hb']
    exact h1
  have hs'' : s*(b-(s^2-b-6))=8-m := by
    apply emb.injective
    simp only [map_mul,map_sub,map_pow,map_ofNat,hs',hb']
    exact h2
  exact hm' ((rational_pair (by ring) hb'' hs'').resolve_left hm)

end Axis

variable {m : ℤ}

lemma dir_degree (hm : m≠0) (hm' : m≠16) : (dirs (emb m)).card=4 :=
  dirs_card (by simpa using hm) (by rw [map_intCast];exact_mod_cast hm')

theorem dir_trans (hm : m≠0) (hm' : m≠16)
    (a : K) (ha : a∈dirs (emb m)) (b : K) (hb : b∈dirs (emb m)) :
    ∃ f : Aut, f a=b := by
  let S := (dirs (emb m)).filter (fun t => ∃ f : Aut, f a=t)
  have hs : S⊆dirs (emb m) := filter_subset _ _
  have hmem : a∈S := mem_filter.mpr ⟨ha,AlgEquiv.refl,rfl⟩
  have stable (f : Aut) (x) : f x∈S ↔ x∈S := by
    simp only [S,mem_filter,move]
    constructor
    · rintro ⟨h,g,hg⟩
      exact ⟨h,g.trans f.symm,by simp [hg]⟩
    · rintro ⟨h,g,hg⟩
      exact ⟨h,g.trans f,by simp [hg]⟩
  by_cases hin : b∈S
  · exact (mem_filter.mp hin).2
  exfalso
  have hc := dir_degree hm hm'
  have h1 : S.card≠1 := by
    intro hone
    obtain ⟨t,ht⟩ := card_eq_one.mp hone
    have ht' : t∈S := by rw [ht];simp
    obtain ⟨f,hf⟩ := moved_dir (no_direction hm hm') t (hs ht')
    have hh := (stable f t).mpr ht'
    rw [ht,mem_singleton] at hh
    contradiction
  have h2 : S.card≠2 := by
    intro htwo
    obtain ⟨t,u,htu,ht⟩ := card_eq_two.mp htwo
    have ht' : t∈S := by rw [ht];simp
    have hu' : u∈S := by rw [ht];simp
    apply Axis.no_pair hm hm' (hs ht') (hs hu') htu
    intro f
    have h := And.intro ((stable f _).mpr ht') ((stable f _).mpr hu')
    simpa only [ht,mem_insert,mem_singleton] using h
  have hle := card_le_card hs
  have hpos := card_pos.mpr (show S.Nonempty from ⟨a,hmem⟩)
  let T := dirs (emb m) \ S
  have ht : b∈T := mem_sdiff.mpr ⟨hb,hin⟩
  have ht' : 0<T.card := card_pos.mpr ⟨_,ht⟩
  have ht'' : T.card=1 := by
    have h := card_sdiff_of_subset hs
    change T.card=_ at h
    omega
  obtain ⟨u,hu⟩ := card_eq_one.mp ht''
  have hu' : u∈T := by rw [hu];simp
  obtain ⟨f,hf⟩ := moved_dir (no_direction hm hm') u (mem_sdiff.mp hu').1
  have hfu : f u∈T := mem_sdiff.mpr ⟨(move f _ _).mpr (mem_sdiff.mp hu').1,
    (stable f u).not.mpr (mem_sdiff.mp hu').2⟩
  rw [hu,mem_singleton] at hfu
  contradiction

end
end CoverPlane
