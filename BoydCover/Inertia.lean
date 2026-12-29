import BoydCover.Wild
import BoydCover.ScalarTower

/-! The union of ninety-three residue classes modulo 2187. -/
namespace CoverPlane
open Finset Polynomial
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r x : K}
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

def safe (m : ℤ) := m%27=25 ∨ m%243=27 ∨ 729∣m

include hv in
lemma label_bound (hh : dir (emb m) (H z)=0) : v z≤1 := by
  have two : v 2≤1 := by simpa using (IsNonarchimedean.apply_intCast_le_one hv (n:=2))
  have three : v 3≤1 := by simpa using (IsNonarchimedean.apply_intCast_le_one hv (n:=3))
  have em : v (emb m)≤1 := by rw [map_intCast];exact IsNonarchimedean.apply_intCast_le_one hv
  have hb : v (H z)≤1 := by
    by_contra! h
    have ht : v (H z-2)=v (H z) := by
      rw [sub_eq_add_neg,hv.add_eq_left_of_lt (by rw [v.map_neg];exact two.trans_lt h)]
    have hu : v (H z+2)=v (H z) := hv.add_eq_left_of_lt (two.trans_lt h)
    have ho : v (H z+1)=v (H z) := hv.add_eq_left_of_lt (by rw [v.map_one];exact h)
    have he : (H z-2)^3*(H z+2)= -(emb m*(H z+1)^3) := eq_neg_of_add_eq_zero_left hh
    have ha := congrArg v he
    rw [v.map_mul,v.map_neg,v.map_mul,v.map_pow,v.map_pow,ht,hu,ho,mul_comm] at ha
    have heq := mul_right_cancel₀ (pow_ne_zero 3 (show v (H z) ≠ 0 by linarith)) ha
    exact not_lt_of_ge em (heq ▸ h)
  by_contra! he
  have hlt : v (-(3*z)) < v (z^3) := by
    rw [v.map_neg,v.map_mul,v.map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) three)
      (lt_self_pow₀ he (by decide : 1<(3:ℕ)))
  rw [H,sub_eq_add_neg,hv.add_eq_left_of_lt hlt,v.map_pow] at hb
  exact not_lt_of_ge hb (one_lt_pow₀ he (by decide))

include hv in
private lemma tri_impossible (h3 : v 3=1) (hs : z+t+r=0) (hp : z*t+t*r+r*z= -3)
    (hzt : v (z-t)<1) (hzr : v (z-r)<1) (htr : v (t-r)<1) : False := by
  have add {x y : K} (hx : v x<1) (hy : v y<1) : v (x+y)<1 :=
    lt_of_le_of_lt (hv x y) (max_lt hx hy)
  have mul {x y : K} (hx : v x<1) (hy : v y<1) : v (x*y)<1 := by
    rw [v.map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) hy.le).trans_lt hx
  have hz := add hzt hzr
  rw [show (z-t)+(z-r)=3*z by linear_combination -hs,v.map_mul,h3,one_mul] at hz
  have ht := add (show v (t-z)<1 by rw [v.map_sub];exact hzt) htr
  rw [show (t-z)+(t-r)=3*t by linear_combination -hs,v.map_mul,h3,one_mul] at ht
  have hr := add (show v (r-z)<1 by rw [v.map_sub];exact hzr)
    (show v (r-t)<1 by rw [v.map_sub];exact htr)
  rw [show (r-z)+(r-t)=3*r by linear_combination -hs,v.map_mul,h3,one_mul] at hr
  have h := add (add (mul hz ht) (mul ht hr)) (mul hr hz)
  rw [hp,v.map_neg,h3] at h
  exact lt_irrefl _ h

include hv in
theorem Triple.everywhere (T : Triple m h z t r) (hm : safe m)
    (f : Aut) (hf : ∀ y, v y≤1 → v (f y-y)<1)
    (hf' : ∀ y, v (f y)=v y)
    (fh : f h=h) (fo : f (Axis.vand z t r)=Axis.vand z t r) :
    f z=z ∧ f t=t ∧ f r=r := by
  have h3 : v 3≤1 := by simpa using (IsNonarchimedean.apply_intCast_le_one hv (n:=3))
  rcases lt_or_eq_of_le h3 with h3|h3
  · by_cases h : 729∣m
    · exact T.wild v hv h3 h f hf fh fo
    have hr : LocalNine.residues m := by unfold safe at hm; unfold LocalNine.residues;tauto
    obtain ⟨x,hx,hfx⟩ := decomp_root T.hm hr v hv h3 f hf'
    have h1 := T.fixed_direction f fh hx hfx
    have h2 := T.cyclic f fh fo
    have hzt := T.hzt
    have hzr := T.hzr
    have htr := T.htr
    grind
  have hh := (dirs_mem _ _).mp T.hd
  obtain ⟨h1,h2,h3'⟩ := T.labels
  have hz := hf z (label_bound v hv (m:=m) (by rw [h1];exact hh))
  have ht := hf t (label_bound v hv (m:=m) (by rw [h2];exact hh))
  have hr := hf r (label_bound v hv (m:=m) (by rw [h3'];exact hh))
  obtain ⟨hs,hp,_⟩ := T.sum_prod
  rcases T.cyclic f fh fo with h|⟨a,b,d⟩|⟨a,b,d⟩
  · exact h
  · rw [a,v.map_sub] at hz
    rw [b,v.map_sub] at ht
    rw [d] at hr
    exact False.elim (tri_impossible v hv h3 hs hp hz hr ht)
  · rw [a,v.map_sub] at hz
    rw [b] at ht
    rw [d] at hr
    exact False.elim (tri_impossible v hv h3 hs hp ht hz hr)

def unram (L N : IntermediateField ℚ K) :=
  ∀ (v : AbsoluteValue K ℝ), IsNonarchimedean v →
  ∀ f : Aut, (∀ y, v (f y)=v y) → (∀ y, v y≤1 → v (f y-y)<1) →
    fixes f L → fixes f N

theorem Triple.unramified (T : Triple m h z t r) (hm : safe m) :
    unram (oriented h z t r) (tower h z t r) := by
  intro v hv f hf' hf hL
  obtain ⟨fh,fv⟩ := fixes_data f hL
  exact extension_fixed f fh fv (T.everywhere v hv hm f hf hf' fh fv).1

theorem full_unram (hm : m≠0) (hm' : m≠16) (hs : safe m) (hx : x∈pts (emb m)) :
    unram (allField m) (allTower m x) := by
  intro v hv f hf' hf hL
  apply allTower_fixed _ hL
  apply all_points_if_labels hm hm' _ hx
  apply labels_of_triples hm hm'
  intro h z t r T
  obtain ⟨fh,fv⟩ := T.oriented_fixed hL
  exact T.everywhere v hv hs f hf hf' fh fv

end
end CoverPlane
