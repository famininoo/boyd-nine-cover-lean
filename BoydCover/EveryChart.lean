import BoydCover.Compositum
import BoydCover.LocalList

/-! Extensions over the maximal collection of integral parameters
for which this nine-point torsor is trivial over ℚ₃. -/
namespace CoverPlane
open Polynomial Finset
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r x : K}

def reciprocal (l : K) : K[X] :=
  Polynomial.C l*(1+9*X-27*X^3)^3-729*X*(1+2*X)^2

def both (m : ℤ) := mainPoly (emb m)*reciprocal (emb m)

lemma both_eval (m : ℤ) (x : K) : (both m).eval x =
    LocalNine.P (emb m) x*LocalNine.Pstar (emb m) x := by
  simp [both,mainPoly,reciprocal,LocalNine.P,LocalNine.Pstar]

lemma both_ne (hm : m≠0) : both m≠0 := by
  intro hh
  have hi := both_eval m 0
  rw [hh] at hi
  norm_num [LocalNine.P,LocalNine.Pstar] at hi
  exact hm hi

lemma padic_product (hm : LocalNine.residues m) :
    ∃ u : ℤ_[3], LocalNine.P (m:ℤ_[3]) u * LocalNine.Pstar (m:ℤ_[3]) u=0 := by
  obtain ⟨a,ha⟩ := (LocalNine.at_three_integer m).mpr hm
  rw [← PadicInt.coe_intCast] at ha
  by_cases h : ‖a‖≤1
  · let u : ℤ_[3] := ⟨a,h⟩
    exact ⟨u,mul_eq_zero.mpr (Or.inl (PadicInt.coe_eq_zero.mp
      ((LocalNine.coe_P _ u).trans ha)))⟩
  have hn : a≠0 := by intro h0;apply h;rw [h0,norm_zero];norm_num
  have hh : ‖a⁻¹‖<1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ (not_le.mp h)
  let u : ℤ_[3] := ⟨a⁻¹,hh.le⟩
  exact ⟨u,mul_eq_zero.mpr (Or.inr (PadicInt.coe_eq_zero.mp
    ((LocalNine.coe_star _ u).trans ((LocalNine.rec_iff hn).mp ha))))⟩

lemma both_approx (hm : LocalNine.residues m) (n : ℕ) :
    ∃ a b : ℤ, (both m).eval (a:K)=3^n*b := by
  obtain ⟨u,hu⟩ := padic_product hm
  let f : ℤ_[3] →+* ZMod (3^n) := PadicInt.toZModPow n
  let a : ℤ := (f u).val
  have he : (a:ZMod (3^n))=f u := by dsimp only [a];rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hd : (3:ℤ)^n∣LocalNine.P m a*LocalNine.Pstar m a := by
    have hl := congrArg f hu
    rw [show (3:ℤ)^n=((3^n:ℕ):ℤ) by push_cast;rfl]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3^n)).mp
    unfold LocalNine.P LocalNine.Pstar at *
    push_cast
    rw [he]
    simpa only [map_intCast,map_add,map_sub,map_mul,map_ofNat,map_pow,map_one,map_zero] using hl
  obtain ⟨b,hb⟩ := hd
  refine ⟨a,b,?_⟩
  have h' := congrArg (fun w : ℤ => (w:K)) hb
  unfold LocalNine.P LocalNine.Pstar at h'
  push_cast at h'
  rw [both_eval,map_intCast]
  exact h'

theorem decomp_root (hm : m≠0) (hs : LocalNine.residues m)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (h3 : v 3<1)
    (f : Aut) (hf : ∀ y, v (f y)=v y) : ∃ x∈pts (emb m), f x=x := by
  obtain ⟨x,hx,hf'⟩ := fixed_of_approx v hv f hf _ (both_ne hm) h3 (both_approx hs)
  rw [both_eval] at hx
  have h0 := embedded_ne hm
  rcases mul_eq_zero.mp hx with h|h
  · exact ⟨x,(pts_mem h0 _).mpr h,hf'⟩
  · have hx0 : x≠0 := by intro e;rw [e] at h;exact h0 (by simpa [LocalNine.Pstar] using h)
    refine ⟨x⁻¹,(pts_mem h0 _).mpr ?_,by rw [map_inv₀,hf']⟩
    have he : M (emb m) x⁻¹ = (x⁻¹)^9*LocalNine.Pstar (emb m) x := by
      unfold M LocalNine.Pstar
      field_simp
    rw [he,h,mul_zero]

theorem all_decomp_general (hm : m≠0) (hm' : m≠16) (hs : LocalNine.residues m)
    (hx : x∈pts (emb m)) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (h3 : v 3<1) (f : Aut) (hf : ∀ y, v (f y)=v y)
    (hb : fixes f (allField m)) : fixes f (allTower m x) := by
  obtain ⟨y,hy,hfy⟩ := decomp_root hm hs v hv h3 f hf
  exact allTower_fixed _ hb (all_points_if_labels hm hm' (point_stabilizer hm hm' hb hy hfy) hx)

lemma generic_rank (hm : m≠0) (hm' : m≠16) (hs : LocalNine.residues m)
    (hi : Irreducible (mainPoly (m:ℚ))) (hx : x∈pts (emb m)) : RankTwo m x := by
  have h9 := deck_order hm hm' hi hx
  refine ⟨hx,all_finite m,all_degree hm hm' hi hx,all_galois hm hm' hx,h9,
    ?_,exponent_three hm hm' hx,not_cyclic hm hm' hi hx,?_,?_⟩
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=3) h9
  · exact fun v hv h3 _ hf hL => all_inertia hm hm' hx v hv h3 hf hL
  exact all_decomp_general hm hm' hs hx

lemma generic_cubic (hm : m≠0) (hs : LocalNine.residues m)
    (hi : Irreducible (mainPoly (m:ℚ))) (T : Triple m h z t r) : Witness m h z t r := by
  refine ⟨T,T.oriented_degree,T.extension_degree hi,T.galois,
    T.cyclic_group hi,T.inertia_fixes,?_⟩
  intro v hv h3 f hf hL
  obtain ⟨fh,fv⟩ := fixes_data f hL
  obtain ⟨x,hx,hfx⟩ := decomp_root hm hs v hv h3 f hf
  have h1 := T.fixed_direction f fh hx hfx
  have h2 := T.cyclic f fh fv
  have hzt := T.hzt
  have hzr := T.hzr
  have htr := T.htr
  apply extension_fixed f fh fv
  grind

theorem all_classes (m : ℤ) (hm : m≠0) (h1 : m≠ -964467) (h2 : m≠ -2646)
    (h3 : m≠ -2) (h4 : m≠25) (h5 : m≠27) (h6 : m≠1024)
    (hs : LocalNine.residues m) :
    allField m=coordsField m ∧
    (∀ h∈dirs (emb m), ∃ z t r, Witness m h z t r) ∧
    (∃ x : K, RankTwo m x ∧ allTower m x=pointsField m) := by
  have hm' : m≠16 := by unfold LocalNine.residues at hs;omega
  have hi := integral_irreducible hm hm' h1 h2 h3 h4 h5 h6
  refine ⟨compositum hm hm',?_,?_⟩
  · intro h hh
    obtain ⟨z,t,r,T⟩ := triple_exists hm hm' hh
    exact ⟨z,t,r,generic_cubic hm hs hi T⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0<(pts (emb m)).card by
      rw [nine (embedded_ne hm) (embedded_16 hm')];decide)
    exact ⟨x,generic_rank hm hm' hs hi hx,full_splitting hm hm' hx⟩

end
end CoverPlane
