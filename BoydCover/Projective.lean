import BoydCover.CycleBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! Removing a possible scalar-sign ambiguity after matching the four
projective directions. -/
namespace AffineComparison
variable {G V : Type*} [Group G] [AddCommGroup V]

lemma agree (ρ τ : AddMonoid.End V)
    (hl : ∀ v, ρ v=τ v ∨ ρ v= -τ v) (h : ∃ v, ρ v≠ -τ v) :
    ρ=τ := by
  obtain ⟨x,hx⟩ := h
  have he := (hl x).resolve_right hx
  ext y
  rcases hl y with hy|hy
  · exact hy
  have h1 := hl (x+y)
  rw [map_add,map_add,he,hy] at h1
  rcases h1 with h1|h1
  · exact hy.trans (add_left_cancel h1)
  · rw [neg_add] at h1
    have h2 := add_right_cancel h1
    exact False.elim (hx (he.trans h2))

/-- The calculation only uses agreement
up to signs on vectors; this permits a slightly more general formulation. -/
theorem sign_comparison (ρ τ : G →* AddMonoid.End V)
   
    (hl : ∀ g v, ρ g v=τ g v ∨ ρ g v= -τ g v)
    (hs : Subgroup.closure {g | ∃ v, ρ g v ≠ -τ g v}=⊤) : ρ=τ := by
  let H : Subgroup G :=
    { carrier := {g | ρ g=τ g}
      one_mem' := by change ρ 1=τ 1;rw [map_one,map_one]
      mul_mem' := by
        intro a b ha hb
        change ρ (a*b)=τ (a*b)
        rw [map_mul,map_mul,show ρ a=τ a from ha,show ρ b=τ b from hb]
      inv_mem' := by
        intro g hg
        change ρ g⁻¹=τ g⁻¹
        calc
          _ = (ρ g⁻¹*ρ g)*τ g⁻¹ := by rw [show ρ g=τ g from hg,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
          _ = _ := by rw [← map_mul,inv_mul_cancel,map_one,one_mul] }
  have hall : ⊤≤H := by
    rw [← hs]
    apply (Subgroup.closure_le H).mpr
    exact fun g h => agree _ _ (hl:=hl g) (h:=h)
  exact MonoidHom.ext (fun g => hall (Subgroup.mem_top g))

abbrev W := ZMod 3 × ZMod 3

theorem signed_equiv (ρ τ : G →* AddMonoid.End W)
    (hl : ∀ g v, ρ g v=τ g v ∨ ρ g v= -τ g v)
    (hs : Subgroup.closure {g | ∃ v, ρ g v ≠ -τ g v}=⊤) : ρ=τ :=
  sign_comparison ρ τ hl hs

theorem same_fixed_sets (ρ τ : G →* AddMonoid.End W)
    (hl : ∀ g v, ρ g v=τ g v ∨ ρ g v= -τ g v)
    (hs : Subgroup.closure {g | ∃ v, ρ g v ≠ -τ g v}=⊤)
    {r s : G} (H : TwoLoops ρ r s) {a b : G → W}
    (ha : Ramification ρ a r s) (hb : Ramification τ b r s)
    (S : Set G) : Fixed ρ a S ↔ Fixed τ b S := by
  obtain rfl := signed_equiv ρ τ hl hs
  exact same_specializations H ha hb S

end AffineComparison
