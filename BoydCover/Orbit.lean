import BoydCover.Plane
import BoydCover.Motion
import Mathlib.FieldTheory.Galois.Infinite

/-! A rational factor of degree at most four forces either a rational
point of the nine-point fibre or a rational direction. -/
namespace CoverPlane

open Polynomial Finset
open scoped Classical
noncomputable section

abbrev K := AlgebraicClosure ℚ
abbrev emb := algebraMap ℚ K

variable {m : ℚ} {p : ℚ[X]}

lemma ext_ne {a b : ℚ} (h : a≠b) : emb a≠emb b := emb.injective.ne h

lemma fixed_rat (x : K) (h : ∀ f : K ≃ₐ[ℚ] K, f x=x) : ∃ y : ℚ, emb y=x := by
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (k:=ℚ) x).mpr h)

lemma moved_dir (hn : ∀ a : ℚ, dir m a ≠ 0)
    (t : K) (ht : t∈dirs (emb m)) : ∃ f : K ≃ₐ[ℚ] K, f t≠t := by
  by_contra! h
  obtain ⟨a,rfl⟩ := fixed_rat t h
  apply hn a
  apply emb.injective
  rw [map_zero]
  simpa only [dir,A,map_mul,map_pow,map_add,map_sub,map_one,map_ofNat] using
    (dirs_mem _ _).mp ht

lemma roots_mem (hp : p≠0) (x : K) : x∈zeros (p.map emb) ↔ aeval x p=0 := by
  rw [zeros_iff (map_ne_zero hp),eval_map_algebraMap]

lemma perm_main (f : K ≃ₐ[ℚ] K) (m : ℚ) (x : K) : f (M (emb m) x)=M (emb m) (f x) := by
  simp only [M,map_mul,map_sub,map_add,map_pow,map_ofNat]
  rw [show f (emb m)=emb m from f.commutes _]

lemma perm_dir (f : K ≃ₐ[ℚ] K) (m : ℚ) (x : K) : f (dir (emb m) x)=dir (emb m) (f x) := by
  simp only [dir,A,map_mul,map_sub,map_add,map_pow,map_ofNat,map_one]
  rw [show f (emb m)=emb m from f.commutes _]

lemma perm_Q (f : K ≃ₐ[ℚ] K) (z x : K) : f (Q z x)=Q (f z) (f x) := by
  simp only [Q,cub,A,B,C,D,map_mul,map_sub,map_add,map_pow,map_ofNat,map_one,map_neg]

def induced (hp : p≠0) (hm : emb m≠0) (hm' : emb m≠16) (f : K ≃ₐ[ℚ] K) :
    (plane hm hm').Motion (zeros (p.map emb)) where
  e := f.toEquiv
  d h := by
    change f h∈dirs (emb m) ↔ h∈dirs (emb m)
    rw [dirs_mem,dirs_mem,← perm_dir,map_eq_zero_iff _ f.injective]
  z h z := by
    change f z∈lines (f h) ↔ z∈lines h
    rw [lines_mem,lines_mem,← show f (H z)=H (f z) by simp only [H,map_sub,map_pow,map_mul,map_ofNat]]
    exact f.injective.eq_iff
  l z x := by
    change f x∈(pts (emb m)).filter (fun y => Q (f z) y=0) ↔
      x∈(pts (emb m)).filter (fun y => Q z y=0)
    rw [mem_filter,mem_filter,pts_mem hm,pts_mem hm,← perm_main,← perm_Q,
      map_eq_zero_iff _ f.injective,map_eq_zero_iff _ f.injective]
  s x := by
    change f x∈zeros (p.map emb) ↔ x∈zeros (p.map emb)
    rw [roots_mem hp,roots_mem hp,aeval_algHom_apply,map_eq_zero_iff _ f.injective]

lemma fixed_from_small (hm : m≠0) (hm' : m≠16) (hn : ∀ a : ℚ, dir m a ≠ 0)
    (hp : p≠0) (hnu : ¬IsUnit p) (hd : p∣mainPoly m) (hs : p.natDegree≤4) :
    ∃ a : ℚ, M m a=0 := by
  have hm0 : emb m≠0 := by simpa only [map_zero] using ext_ne hm
  have hm16 : emb m≠16 := by simpa only [map_ofNat] using ext_ne hm'
  let g := plane hm0 hm16
  let S := zeros (p.map emb)
  have hb : S.card≤4 := by
    apply (zeros_bound (p.map emb)).trans
    rw [natDegree_map]
    exact hs
  have hp' := map_ne_zero (f:=emb) hp
  have hpos : 0<S.card := by
    apply card_pos.mpr
    have hh : (p.map emb).degree≠0 := by
      rw [degree_map]
      exact fun h => hnu (isUnit_iff_degree_eq_zero.mpr h)
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hh
    exact ⟨x,(zeros_iff hp' _).mpr hx⟩
  have hsub : S⊆g.X := by
    intro x hx
    have h1 := (roots_mem hp x).mp hx
    obtain ⟨q,hq⟩ := hd
    have he : aeval x (mainPoly m)=0 := by rw [hq,map_mul,h1,zero_mul]
    apply (pts_mem hm0 _).mpr
    simpa [mainPoly,M,emb,map_ofNat] using he
  have hd' (t) (ht : t∈g.D) : g.movable S t := by
    obtain ⟨f,hf⟩ := moved_dir hn t ht
    exact ⟨induced hp hm0 hm16 f,hf⟩
  obtain ⟨x,hx,hf⟩ := Grid.fixed_of_small hsub hd' hpos hb
  obtain ⟨a,rfl⟩ := fixed_rat x (fun f => hf (induced hp hm0 hm16 f))
  refine ⟨a,emb.injective ?_⟩
  rw [map_zero]
  simpa only [M,map_mul,map_pow,map_add,map_sub,map_ofNat] using (pts_mem hm0 _).mp hx

theorem irreducible (hm : m≠0) (hm' : m≠16)
    (hn : ∀ a : ℚ, dir m a ≠ 0) (hx : ∀ a : ℚ, M m a ≠ 0) :
    Irreducible (mainPoly m) := by
  have hd := main_degree hm
  have hne : mainPoly m ≠ 0 := by
    intro h;rw [h,natDegree_zero] at hd;omega
  constructor
  · rw [isUnit_iff_degree_eq_zero]
    exact degree_ne_of_natDegree_ne (n:=0) (by omega)
  · intro a b he
    have ha : a≠0 := by intro h;apply hne;rw [he,h,zero_mul]
    have hb : b≠0 := by intro h;apply hne;rw [he,h,mul_zero]
    by_contra! h
    have hh : a.natDegree≤4 ∨ b.natDegree≤4 := by
      rw [he,natDegree_mul ha hb] at hd;omega
    rcases hh with hh|hh
    · obtain ⟨x,hx'⟩ := fixed_from_small hm hm' hn ha h.1 ⟨b,he⟩ hh
      exact hx x hx'
    · obtain ⟨x,hx'⟩ := fixed_from_small hm hm' hn hb h.2 ⟨a,he.trans (mul_comm _ _)⟩ hh
      exact hx x hx'

end
end CoverPlane
