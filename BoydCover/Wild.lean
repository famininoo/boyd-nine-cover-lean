import BoydCover.AwayThree

/-! The extra residue class at 3. It supplies an inertia statement
even in the absence of a rational 3-adic point. -/
namespace CoverPlane
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)
variable {m : ℤ} {h z t r : K}
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (h3 : v 3<1)
include hv h3

lemma val_two : v 2=1 := by
  have h : v 3 < v (-1) := by rw [v.map_neg,v.map_one];exact h3
  rw [show (2:K)=3+ -1 by norm_num,hv.add_eq_right_of_lt h,v.map_neg,v.map_one]

lemma val_four : v 4=1 := by
  rw [show (4:K)=2*2 by norm_num,v.map_mul,val_two v hv h3,one_mul]

lemma deep_dir (hm : 729∣m) (hd : dir (emb m) h=0) :
    v (h-2) ≤ (v 3)^3 ∨ v (h+2) ≤ (v 3)^3 := by
  have hn : 0<v (3:K) := v.pos (by norm_num)
  have hl : v (emb m)≤v 3^6 := by
    obtain ⟨a,rfl⟩ := hm
    rw [map_intCast,Int.cast_mul,show ((729:ℤ):K)=3^6 by norm_num,v.map_mul,v.map_pow]
    exact mul_le_of_le_one_right (pow_nonneg hn.le _) (IsNonarchimedean.apply_intCast_le_one hv)
  have he : v (h-2)^3*v (h+2)=v (emb m)*v (h+1)^3 := by
    have ht : (h-2)^3*(h+2)= -(emb m*(h+1)^3) := eq_neg_of_add_eq_zero_left hd
    have hs := congrArg v ht
    rw [v.map_mul,v.map_pow,v.map_neg,v.map_mul,v.map_pow] at hs
    exact hs
  by_cases hp : v (h+2)<1
  · right
    have h1 : v (h-2)=1 := by
      rw [show h-2=h+2+ -4 by ring,hv.add_eq_right_of_lt
        (by rw [v.map_neg,val_four v hv h3];exact hp),v.map_neg,val_four v hv h3]
    have h2 : v (h+1)≤1 := by
      rw [show h+1=h+2+ -1 by ring]
      exact (hv _ _).trans (max_le hp.le (by rw [v.map_neg,v.map_one]))
    rw [h1,one_pow,one_mul] at he
    rw [he]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) h2)).trans
      (hl.trans (pow_le_pow_of_le_one hn.le h3.le (by decide : 3≤6)))
  left
  have h1 : v (h-2)^3 ≤ (v 3^2*v (h+1))^3 := by
    rw [mul_pow,← pow_mul]
    apply le_trans (le_mul_of_one_le_right (pow_nonneg (v.nonneg _) 3) (le_of_not_gt hp))
    rw [he]
    exact mul_le_mul_of_nonneg_right hl (pow_nonneg (v.nonneg _) _)
  have h2 := (pow_le_pow_iff_left₀ (v.nonneg _) (mul_nonneg (sq_nonneg _) (v.nonneg _))
    (by decide : (3:ℕ)≠0)).mp h1
  have h4 : v (h+1)≤max (v (h-2)) (v 3) := by rw [show h+1=h-2+3 by ring];exact hv _ _
  have h5 := h2.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
  rcases le_total (v (h-2)) (v 3) with h|h
  · rw [max_eq_right h] at h5
    rw [pow_succ];exact h5
  · rw [max_eq_left h] at h5
    have hh : v 3^2<1 := by nlinarith
    exact False.elim (not_lt_of_ge h5 (mul_lt_of_lt_one_left (hn.trans_le h) hh))

omit h3 in
lemma scale_unit {a b : K} (hb : v b=v 3) (ha : v (a*(a+b)^2) ≤ (v 3)^3) :
    v (a/3)≤1 := by
  have hn : 0<v (3:K) := v.pos (by norm_num)
  rw [map_div₀,div_le_iff₀ hn,one_mul]
  by_contra! h
  rw [v.map_mul,v.map_pow,hv.add_eq_left_of_lt (by rw [hb];exact h),← pow_succ'] at ha
  exact not_lt_of_ge ha (pow_lt_pow_left₀ h hn.le (by decide))

lemma centre (hm : 729∣m) (hd : dir (emb m) h=0) :
    ∃ c : K, v c=1 ∧ (∀ f : Aut, f c=c) ∧ ∀ x, H x=h → v ((x-c)/3)≤1 := by
  rcases deep_dir v hv h3 hm hd with ha|ha
  · refine ⟨2,val_two v hv h3,fun f => map_ofNat f 2,?_⟩
    intro x hx
    apply scale_unit v hv (b:=3) rfl
    rw [show (x-2)*(x-2+3)^2=h-2 by rw [←hx];unfold H;ring]
    exact ha
  · refine ⟨-2,by rw [v.map_neg,val_two v hv h3],fun f => by rw [map_neg,map_ofNat],?_⟩
    intro x hx
    apply scale_unit v hv (b:=-3) (by rw [v.map_neg])
    rw [show (x- -2)*(x- -2+ -3)^2=h+2 by rw [←hx];unfold H;ring]
    exact ha

private lemma collapse {a b c : K} (ha : v a≤1) (hb : v (b-a)<1) (hc : v (c-a)<1) :
    v (a+b+c)<1 := by
  have h1 : v (3*a)<1 := by
    rw [v.map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) ha).trans_lt h3
  have h2 := lt_of_le_of_lt (hv _ _) (max_lt hb hc)
  rw [show a+b+c=3*a+((b-a)+(c-a)) by ring]
  exact lt_of_le_of_lt (hv _ _) (max_lt h1 h2)

theorem Triple.wild (T : Triple m h z t r) (hm : 729∣m)
    (f : Aut) (hf : ∀ y, v y≤1 → v (f y-y)<1)
    (fh : f h=h) (fo : f (Axis.vand z t r)=Axis.vand z t r) :
    f z=z ∧ f t=t ∧ f r=r := by
  obtain ⟨c,hc,hfc,hb⟩ := centre v hv h3 hm ((dirs_mem _ _).mp T.hd)
  let X (a : K) := (a-c)/3
  have haux (a) (ha : H a=h) : v (X (f a)-X a)<1 := by
    have ht := hf _ (hb a ha)
    rw [map_div₀ f,map_sub f,hfc,map_ofNat f] at ht
    exact ht
  have hz := haux z T.labels.1
  have ht := haux t T.labels.2.1
  have hr := haux r T.labels.2.2
  have he : X z+X t+X r= -c := by
    unfold X;linear_combination T.sum_prod.1/3
  have hv' : v (X z+X t+X r)=1 := by rw [he,v.map_neg,hc]
  rcases T.cyclic f fh fo with hh|⟨a,b,d⟩|⟨a,b,d⟩
  · exact hh
  all_goals
    rw [a] at hz
    rw [b] at ht
    rw [d] at hr
    exfalso
    apply not_lt_of_ge hv'.ge
    apply collapse v hv h3 (hb _ T.labels.1)
  · exact hz
  · rwa [v.map_sub] at hr
  · rwa [v.map_sub] at ht
  · exact hz

end
end CoverPlane
