import BoydCover.FullLocal
import Mathlib.GroupTheory.PGroup

/-! An elementary abelian extension of order nine over the full direction field. -/
namespace CoverPlane
open Finset Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)
variable {m : ℤ} {x : K}

abbrev Deck (m : ℤ) (x : K) := (allExtension m x) ≃ₐ[(allField m)] (allExtension m x)

theorem exponent_three (hm : m≠0) (hm' : m≠16) (hx : x∈pts (emb m))
    (g : Deck m x) : g^3=1 := by
  let : Normal (allField m) K := absolute_normal _
  let u := g.liftNormal K
  let f : Aut := u.restrictScalars ℚ
  have hf : fixes f (allField m) :=
    fun z hz => u.commutes (⟨z,hz⟩:allField m)
  have he : ∀ z : allExtension m x, f z=(g z:K) := fun z => g.liftNormal_commutes K z
  have hf3 : fixes ((f.trans f).trans f) (allField m) := by
    intro t ht;change f (f (f t))=t;rw [hf _ ht,hf _ ht,hf _ ht]
  have hw := allTower_fixed _ hf3 (x:=x) (cube_from_fix hm hm' hf _ hx)
  apply AlgEquiv.ext
  intro z
  have hz : f (f (f z))=(z:K) := hw _ z.property
  rw [he z,he (g z),he (g (g z))] at hz
  rw [pow_succ,sq]
  exact Subtype.ext hz

theorem deck_order (hm : m≠0) (hm' : m≠16)
    (hi : Irreducible (mainPoly (m:ℚ))) (hx : x∈pts (emb m)) :
    Nat.card (Deck m x)=9 := by
  let : IsGalois (allField m) (allExtension m x) := all_galois hm hm' hx
  let : FiniteDimensional (allField m) (allExtension m x) :=
    Module.finite_of_finrank_pos (by rw [all_degree hm hm' hi hx];decide)
  exact (IsGalois.card_aut_eq_finrank _ _).trans (all_degree hm hm' hi hx)

theorem not_cyclic (hm : m≠0) (hm' : m≠16)
    (hi : Irreducible (mainPoly (m:ℚ))) (hx : x∈pts (emb m)) :
    ¬IsCyclic (Deck m x) := by
  have h9 := deck_order hm hm' hi hx
  let : Finite (Deck m x) := Nat.finite_of_card_ne_zero (by omega)
  intro hc
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  have hd := orderOf_dvd_of_pow_eq_one (exponent_three hm hm' hx g)
  rw [hg,h9] at hd
  exact (by decide : ¬9∣3) hd

structure RankTwo (m : ℤ) (x : K) : Prop where
  point : x∈pts (emb m)
  finite_base : FiniteDimensional ℚ (allField m)
  degree : Module.finrank (allField m) (allExtension m x)=9
  galois : IsGalois (allField m) (allExtension m x)
  order : Nat.card (Deck m x)=9
  comm : IsMulCommutative (Deck m x)
  exponent : ∀ g : Deck m x, g^3=1
  noncyclic : ¬IsCyclic (Deck m x)
  unramified : ∀ (v : AbsoluteValue K ℝ), IsNonarchimedean v → v 3=1 →
    ∀ f : Aut, (∀ y : K, IsIntegral ℤ y → v (f y-y)<1) →
    fixes f (allField m) → fixes f (allTower m x)
  split_three : ∀ (v : AbsoluteValue K ℝ), IsNonarchimedean v → v 3<1 →
    ∀ f : Aut, (∀ y : K, v (f y)=v y) →
    fixes f (allField m) → fixes f (allTower m x)

theorem rank_two_at (h : admissible m) (hx : x∈pts (emb m)) : RankTwo m x := by
  obtain ⟨hc,he⟩ := h
  have hi := congruence_irred hc he
  have hm : m≠0 := by omega
  have hm' : m≠16 := by omega
  have h9 := deck_order hm hm' hi hx
  refine ⟨hx,all_finite m,all_degree hm hm' hi hx,all_galois hm hm' hx,h9,
    ?_,exponent_three hm hm' hx,not_cyclic hm hm' hi hx,?_,?_⟩
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=3) h9
  · exact fun v hv h3 _ hf hL => all_inertia hm hm' hx v hv h3 hf hL
  · exact fun v hv h3 _ hf hL => all_decomp hc hx v hv h3 hf hL

theorem rank_two (m : ℤ) (hc : m%27=25) (h1 : m≠ -2) (h2 : m≠25) (h3 : m≠1024) :
    ∃ x : K, RankTwo m x := by
  have h9 := nine (embedded_ne (m:=m) (by omega)) (embedded_16 (by omega))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(pts (emb m)).card by omega)
  exact ⟨x,rank_two_at ⟨hc,h1,h2,h3⟩ hx⟩

end
end CoverPlane
