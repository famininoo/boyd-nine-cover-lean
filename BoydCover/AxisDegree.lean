import BoydCover.Octic

namespace CoverPlane.Axis
open Polynomial Finset
noncomputable section
open scoped Classical

lemma perm (f : K ≃ₐ[ℚ] K) (t : K) : f (xLabel t)=xLabel (f t) := by
  simp only [xLabel,wx,mob,map_div₀,map_mul,map_ofNat,map_pow,map_sub,map_add,map_one]

theorem axis_lower {m : ℤ} (h0 : m≠0) (h16 : m≠16) {x : K}
    (hx : psi (emb m/16) x=0)
    {p : ℚ[X]} (hp : p≠0) (he : aeval x p=0) : 4≤p.natDegree := by
  have hm : emb m≠0 := by simpa using h0
  have hm' : emb m≠16 := by rw [map_intCast];exact_mod_cast h16
  let S := (dirs (emb m)).image xLabel
  have hi : Set.InjOn xLabel (dirs (emb m) : Set K) := by
    intro a ha b hb hh
    have h := congrArg (hLabel (emb m)) hh
    rw [(map_direction hm hm' ((dirs_mem _ _).mp ha)).2,
      (map_direction hm hm' ((dirs_mem _ _).mp hb)).2] at h
    exact h
  have hc : S.card=4 := by rw [show S=(dirs (emb m)).image xLabel from rfl,
    card_image_of_injOn hi,dir_degree h0 h16]
  have ht : Transit S := by
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨f,hf⟩ := dir_trans h0 h16 u hu v hv
    exact ⟨f,(perm f u).trans (congrArg xLabel hf)⟩
  obtain ⟨hh1,hh2⟩ := map_axes hm hm' hx
  have hmem : x∈S := mem_image.mpr ⟨_,(dirs_mem _ _).mpr hh1,hh2⟩
  rw [← hc]
  exact degree_from_transit ht hmem hp he

section
variable {F : Type*} [Field F] {h z t r : F}

lemma triple (hz : H z=h) (ht : H t=h) (hr : H r=h)
    (hzt : z≠t) (hzr : z≠r) (htr : t≠r) :
    z+t+r=0 ∧ z*t+t*r+r*z= -3 ∧ z*t*r=h := by
  unfold H at *
  have e1 : z^2+z*t+t^2=3 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hzt)
    linear_combination hz-ht
  have e2 : z^2+z*r+r^2=3 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hzr)
    linear_combination hz-hr
  have e3 : z+t+r=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr htr)
    linear_combination e1-e2
  exact ⟨e3,by linear_combination (z+t)*e3-e1,
    by linear_combination z*t*e3-z*e1+hz⟩

def vand (z t r : F) := (z-t)*(t-r)*(r-z)

theorem discriminant (hz : H z=h) (ht : H t=h) (hr : H r=h)
    (hzt : z≠t) (hzr : z≠r) (htr : t≠r) :
    vand z t r ^2=27*(4-h^2) := by
  obtain ⟨h1,h2,h3⟩ := triple hz ht hr hzt hzr htr
  have hd : vand z t r ^2 =
      (z+t+r)^2*(z*t+t*r+r*z)^2-4*(z*t+t*r+r*z)^3-
      4*(z+t+r)^3*(z*t*r)-27*(z*t*r)^2+18*(z+t+r)*(z*t+t*r+r*z)*(z*t*r) := by
    unfold vand;ring
  rw [hd,h1,h2,h3];ring

theorem quotient_sqrt [CharZero F] {m : F} (hm : m≠0) (hm' : m≠16)
    (hh : dir m h=0) (hz : H z=h) (ht : H t=h) (hr : H r=h)
    (hzt : z≠t) (hzr : z≠r) (htr : t≠r) :
    let l := m/16
    let x := xLabel h
    (vand z t r*orient (mob h))^2=l*x*(x+1)*(x+l) := by
  dsimp only
  rw [mul_pow,discriminant hz ht hr hzt hzr htr]
  exact (character hm hm' hh).2.symm

end
end
end CoverPlane.Axis
