import BoydCover.Triples
import BoydCover.Valuation
import BoydCover.LocalGlobal

/-! Complete splitting at three via automorphisms preserving an
extension of the 3-adic absolute value. -/
namespace CoverPlane
open Finset Polynomial
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r : K}

theorem approximants (hm : m%27=25) (n : ℕ) :
    ∃ a b : ℤ, (mainPoly (emb m)).eval (a:K)=3^n*b := by
  have hr : LocalNine.red (m:ℤ_[3])≠0 := by
    rw [ne_eq,LocalNine.red_zero,← show (3:ℤ_[3])^1=3 by ring]
    simpa using (PadicInt.pow_p_dvd_int_iff (p:=3) 1 m).not.mpr (by norm_num;omega)
  obtain ⟨y,hy,_⟩ := local_unique m hm
  obtain ⟨u,_,hu⟩ := LocalNine.integral hr (x:=y) (by rw [PadicInt.coe_intCast];exact hy)
  let f : ℤ_[3] →+* ZMod (3^n) := PadicInt.toZModPow n
  let a : ℤ := (f u).val
  have he : (a:ZMod (3^n))=f u := by dsimp only [a];rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hd : (3:ℤ)^n∣LocalNine.P m a := by
    have hl := congrArg f hu
    rw [show (3:ℤ)^n=((3^n:ℕ):ℤ) by push_cast;rfl]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3^n)).mp
    unfold LocalNine.P at *
    push_cast
    rw [he]
    simpa only [map_intCast,map_add,map_sub,map_mul,map_ofNat,map_pow,map_zero] using hl
  obtain ⟨b,hb⟩ := hd
  refine ⟨a,b,?_⟩
  have h' := congrArg (fun w : ℤ => (w:K)) hb
  unfold LocalNine.P at h'
  push_cast at h'
  simpa [mainPoly,map_ofNat,emb] using h'

lemma in_decomp (hm : m%27=25)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (h3 : v 3<1)
    (f : Aut) (hf : ∀ y, v (f y)=v y) : ∃ x∈pts (emb m), f x=x := by
  have hx : m≠0 := by omega
  have he : emb m≠0 := by simpa using hx
  have hp : mainPoly (emb m) ≠ 0 := by
    intro h0;have := main_degree he;rw [h0,natDegree_zero] at this;omega
  obtain ⟨x,hx,hfx⟩ := fixed_of_approx v hv f hf _ hp h3 (approximants hm)
  exact ⟨x,(zeros_iff hp _).mpr hx,hfx⟩

namespace Triple
variable (T : Triple m h z t r)
include T

lemma fixed_direction (f : Aut) (fh : f h=h)
    {x : K} (hx : x∈pts (emb m)) (fx : f x=x) :
    f z=z ∨ f t=t ∨ f r=r := by
  have h0 : emb m≠0 := by simpa using T.hm
  have h16 : emb m≠16 := by rw [map_intCast];exact_mod_cast T.hm'
  let g := plane h0 h16
  let a := g.atPoint h x
  obtain ⟨ha,ha'⟩ := g.incident T.hd hx
  have hz : H a=h := (lines_mem _ _).mp ha
  have hq : Q a x=0 := (mem_filter.mp ha').2
  have hf : H (f a)=h := (perm_H f a).symm.trans ((congrArg f hz).trans fh)
  have hq' : Q (f a) x=0 := by
    have hq'' : Q (f a) (f x)=0 :=
      (perm_Q f a x).symm.trans ((congrArg f hq).trans (map_zero f))
    rw [fx] at hq''
    exact hq''
  have he : f a=a := g.unique T.hd hx ((lines_mem _ _).mpr hf) (mem_filter.mpr ⟨hx,hq'⟩)
  have hs : a∈lines h := (lines_mem _ _).mpr hz
  simp only [T.all,mem_insert,mem_singleton] at hs
  rcases hs with e|e|e
  · left;rw [← e];exact he
  · right;left;rw [← e];exact he
  · right;right;rw [← e];exact he

theorem decomp3 (hm : m%27=25) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (h3 : v 3<1)
    (f : Aut) (hf : ∀ y, v (f y)=v y) (fh : f h=h)
    (fo : f (Axis.vand z t r)=Axis.vand z t r) : f z=z ∧ f t=t ∧ f r=r := by
  obtain ⟨x,hx,hfx⟩ := in_decomp hm v hv h3 f hf
  have h1 := T.fixed_direction f fh hx hfx
  have h2 := T.cyclic f fh fo
  have hzt := T.hzt
  have hzr := T.hzr
  have htr := T.htr
  grind

end Triple
end
end CoverPlane
