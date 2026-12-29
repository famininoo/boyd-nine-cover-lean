import BoydCover.Double

/-! Degrees forced by the Galois orbits. -/
namespace CoverPlane
open Finset Polynomial
noncomputable section
open scoped Classical

lemma degree_from_transit {S : Finset K} (h : Transit S) {x : K} (hx : x∈S)
    {p : ℚ[X]} (hp : p≠0) (he : aeval x p=0) : S.card≤p.natDegree := by
  have hs : S⊆zeros (p.map emb) := by
    intro y hy
    obtain ⟨f,hf⟩ := h _ hx y hy
    rw [roots_mem hp,← hf,aeval_algHom_apply,he,map_zero]
  exact (card_le_card hs).trans ((zeros_bound _).trans (natDegree_map_le))

variable {m : ℤ}
lemma dir_lower (h0 : m≠0) (h16 : m≠16) {h : K} (hh : dir (emb m) h=0)
    {p : ℚ[X]} (hp : p≠0) (he : aeval h p=0) : 4≤p.natDegree := by
  rw [← dir_degree h0 h16]
  exact degree_from_transit (dir_trans h0 h16) ((dirs_mem _ _).mpr hh) hp he

lemma nine_lower (h0 : m≠0) (h16 : m≠16) (hi : Irreducible (mainPoly (m:ℚ)))
    {x : K} (hx : M (emb m) x=0)
    {p : ℚ[X]} (hp : p≠0) (he : aeval x p=0) : 9≤p.natDegree := by
  have hm : emb m≠0 := by simpa using h0
  have hm' : emb m≠16 := by rw [map_intCast];exact_mod_cast h16
  rw [← nine hm hm']
  exact degree_from_transit (point_trans hm hi) ((pts_mem hm _).mpr hx) hp he

lemma orbit_prime {q : ℚ[X]} (hq : q.natDegree=8)
    (hs : Transit (zeros (q.map emb))) (hc : (zeros (q.map emb)).card=8) :
    Irreducible q := by
  have hq0 : q≠0 := by intro h;rw [h,natDegree_zero] at hq;omega
  have big {p : ℚ[X]} (hd : p∣q) (hp : ¬IsUnit p) : 8≤p.natDegree := by
    have hn : p≠0 := by intro h;rw [h,zero_dvd_iff] at hd;contradiction
    have hh : (p.map emb).degree≠0 := by
      rw [degree_map];exact fun h => hp (isUnit_iff_degree_eq_zero.mpr h)
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hh
    have he := (roots_mem hn x).mp ((zeros_iff (map_ne_zero hn) x).mpr hx)
    have hm : x∈zeros (q.map emb) := by
      rw [roots_mem hq0]
      obtain ⟨r,hr⟩ := hd
      rw [hr,map_mul,he,zero_mul]
    exact hc ▸ degree_from_transit hs hm hn he
  constructor
  · exact not_unit_of_natDegree hq (by decide)
  intro a b he
  by_contra! hn
  have ha := big ⟨b,he⟩ hn.1
  have hb := big ⟨a,he.trans (mul_comm _ _)⟩ hn.2
  have h1 : a≠0 := by intro hh;rw [hh,zero_mul] at he;contradiction
  have h2 : b≠0 := by intro hh;rw [hh,mul_zero] at he;contradiction
  rw [he,natDegree_mul h1 h2] at hq
  omega

theorem octic (h0 : m≠0) (h16 : m≠16) {x : ℚ} (hx : Wide.fibre (m:ℚ) x) :
    ∃ q : ℚ[X], mainPoly (m:ℚ)=(X-Polynomial.C x)*q ∧ q.natDegree=8 ∧ Irreducible q := by
  have hr : (mainPoly (m:ℚ)).IsRoot x := by
    rw [IsRoot.def]
    simpa [mainPoly,map_ofNat] using sub_eq_zero.mpr hx
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hr
  have hm : emb m≠0 := by simpa using h0
  have hm' : emb m≠16 := by rw [map_intCast];exact_mod_cast h16
  have hd := main_degree (by exact_mod_cast h0 : (m:ℚ)≠0)
  have hq0 : q≠0 := by intro hh;rw [hq,hh,mul_zero,natDegree_zero] at hd;omega
  rw [hq,natDegree_mul (X_sub_C_ne_zero _) hq0,natDegree_X_sub_C] at hd
  have hd8 : q.natDegree=8 := by omega
  have hx' : emb x∈pts (emb m) := by
    apply (pts_mem hm _).mpr
    have he : M (m:ℚ) x=0 := sub_eq_zero.mpr hx
    simpa only [M,map_mul,map_pow,map_add,map_sub,map_ofNat,map_zero] using congrArg emb he
  let S := (pts (emb m)).erase (emb x)
  have hc : S.card=8 := by unfold S;rw [card_erase_of_mem hx',nine hm hm']
  have hs : S⊆zeros (q.map emb) := by
    intro y hy
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    have h := root_aeval hm _ hy
    rw [hq,map_mul,map_sub,aeval_X,aeval_C] at h
    exact (roots_mem hq0 y).mpr ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hyx))
  have he : S=zeros (q.map emb) := eq_of_subset_of_card_le hs (by
    rw [hc,← hd8];exact (zeros_bound _).trans natDegree_map_le)
  refine ⟨q,hq,hd8,orbit_prime hd8 ?_ ?_⟩
  · rw [← he];exact other_eight h0 h16 hx
  · rw [← he,hc]

end
end CoverPlane
