import BoydCover.AxisDegree

/-! The degree-three quotient over a labelled direction. -/
namespace CoverPlane
open Finset Polynomial
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r : K}

lemma perm_H (f : Aut) (z : K) : f (H z)=H (f z) := by
  simp only [H,map_mul,map_pow,map_sub,map_ofNat]

structure Triple (m : ℤ) (h z t r : K) : Prop where
  hm : m≠0
  hm' : m≠16
  hd : h∈dirs (emb m)
  hzt : z≠t
  hzr : z≠r
  htr : t≠r
  all : lines h={z,t,r}

lemma triple_exists (hm : m≠0) (hm' : m≠16) (hh : h∈dirs (emb m)) :
    ∃ z t r, Triple m h z t r := by
  have h0 : emb m≠0 := by simpa using hm
  have h16 : emb m≠16 := by rw [map_intCast];exact_mod_cast hm'
  obtain ⟨x,y,u,h1,h2,h3,he⟩ := card_eq_three.mp (lines_card h0 h16 hh)
  exact ⟨x,y,u,hm,hm',hh,h1,h2,h3,he⟩

namespace Triple
variable (T : Triple m h z t r)
include T

lemma labels : H z=h ∧ H t=h ∧ H r=h := by
  rw [← lines_mem,← lines_mem,← lines_mem,T.all]
  simp

lemma permute (f : Aut) (hf : f h=h) (x : K) (hx : H x=h) :
    f x=z ∨ f x=t ∨ f x=r := by
  have he : f x∈lines h := (lines_mem _ _).mpr
    ((perm_H f x).symm.trans ((congrArg f hx).trans hf))
  simpa only [T.all,mem_insert,mem_singleton] using he

lemma sum_prod : z+t+r=0 ∧ z*t+t*r+r*z= -3 ∧ z*t*r=h :=
  Axis.triple T.labels.1 T.labels.2.1 T.labels.2.2 T.hzt T.hzr T.htr

lemma orientation : Axis.vand z t r ≠ 0 := by
  unfold Axis.vand
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr T.hzt) (sub_ne_zero.mpr T.htr))
    (sub_ne_zero.mpr (Ne.symm T.hzr))

lemma orient_eq : Axis.vand z t r ^2=27*(4-h^2) :=
  Axis.discriminant T.labels.1 T.labels.2.1 T.labels.2.2 T.hzt T.hzr T.htr

lemma perms (f : Aut) (hf : f h=h) :
    (f z=z ∧ f t=t ∧ f r=r) ∨ (f z=t ∧ f t=r ∧ f r=z) ∨ (f z=r ∧ f t=z ∧ f r=t) ∨
    (f z=t ∧ f t=z ∧ f r=r) ∨ (f z=z ∧ f t=r ∧ f r=t) ∨ (f z=r ∧ f t=t ∧ f r=z) := by
  have h1 := T.permute f hf z T.labels.1
  have h2 := T.permute f hf t T.labels.2.1
  have h3 := T.permute f hf r T.labels.2.2
  have h4 := f.injective.ne T.hzt
  have h5 := f.injective.ne T.hzr
  have h6 := f.injective.ne T.htr
  grind

lemma cyclic (f : Aut) (hf : f h=h) (hv : f (Axis.vand z t r)=Axis.vand z t r) :
    (f z=z ∧ f t=t ∧ f r=r) ∨ (f z=t ∧ f t=r ∧ f r=z) ∨ (f z=r ∧ f t=z ∧ f r=t) := by
  rcases T.perms f hf with he|he|he|he|he|he
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr he)
  all_goals
    exfalso
    apply T.orientation
    unfold Axis.vand at hv ⊢
    simp only [map_mul,map_sub,he.1,he.2.1,he.2.2] at hv
    linear_combination -hv/2

lemma on_line {y : K} (hy : H y=h) : ∃ x∈pts (emb m), Q y x=0 := by
  have h0 : emb m≠0 := by simpa using T.hm
  have h16 : emb m≠16 := by rw [map_intCast];exact_mod_cast T.hm'
  let g := plane h0 h16
  have hh : y ∈ g.Z h := (lines_mem _ _).mpr hy
  have hc := g.card_block T.hd hh
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(g.L y).card by rw [hc];decide)
  exact ⟨x,mem_filter.mp hx⟩

lemma transport_line (hi : Irreducible (mainPoly (m:ℚ))) {a b : K} (ha : H a=h) (hb : H b=h) :
    ∃ f : Aut, f h=h ∧ f a=b := by
  have h0 : emb m≠0 := by simpa using T.hm
  have h16 : emb m≠16 := by rw [map_intCast];exact_mod_cast T.hm'
  obtain ⟨x,hx,hax⟩ := T.on_line ha
  obtain ⟨y,hy,hby⟩ := T.on_line hb
  obtain ⟨f,hf⟩ := point_trans h0 hi x hx y hy
  obtain ⟨g,hg,hg'⟩ := flags (X:=pts (emb m)) (D:=dirs (emb m))
    (fun f x => move_pts f h0 x) (fun f x => move f _ x)
    (nine h0 h16) (dir_degree T.hm T.hm') (point_trans h0 hi) (dir_trans T.hm T.hm')
    hy ((move f _ _).mpr T.hd) T.hd
  let u := f.trans g
  have hu : u h=h := hg'
  have he : u x=y := (congrArg g hf).trans hg
  have hlu : H (u a)=h := (perm_H u a).symm.trans ((congrArg u ha).trans hu)
  have hqu : Q (u a) y=0 := by
    rw [← he]
    exact (perm_Q u a x).symm.trans ((congrArg u hax).trans (map_zero u))
  have hj : dir (emb m) (H b)=0 := by rw [hb];exact (dirs_mem _ _).mp T.hd
  exact ⟨u,hu,same h0 h16 hj (hlu.trans hb.symm) hby hqu⟩

lemma cycle (hi : Irreducible (mainPoly (m:ℚ))) :
    ∃ f : Aut, f h=h ∧ f z=t ∧ f t=r ∧ f r=z := by
  obtain ⟨f,hf,hft⟩ := T.transport_line hi T.labels.1 T.labels.2.1
  obtain ⟨g,hg,hgr⟩ := T.transport_line hi T.labels.1 T.labels.2.2
  have hp := T.perms f hf
  have hq := T.perms g hg
  have hz := T.hzt
  have hz' := T.hzr
  have ht := T.htr
  by_cases he : f t=r ∧ f r=z
  · exact ⟨f,hf,hft,he⟩
  by_cases he' : g t=z ∧ g r=t
  · refine ⟨g.symm,?_,?_,?_,?_⟩ <;> rw [AlgEquiv.symm_apply_eq] <;> grind
  have hf' : f t=z ∧ f r=r := by grind
  have hg' : g t=t ∧ g r=z := by grind
  exact ⟨f.trans g,(congrArg g hf).trans hg,(congrArg g hft).trans hg'.1,
    (congrArg g hf'.1).trans hgr,(congrArg g hf'.2).trans hg'.2⟩

end Triple
end
end CoverPlane
