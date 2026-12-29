import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Linarith

/-! A transitive action on nine points contains a nonidentity element
of order three fixing the four directions. -/
namespace CoverPlane
open MulAction

variable {G X D : Type*} [Group G] [Finite X] [Finite D]

omit [Finite X] in
lemma orbit_nine (r : G →* Equiv.Perm X) (hx : Nat.card X=9)
    (ht : ∀ a b, ∃ f : G, r f a=b) :
    9 ∣ Nat.card r.range := by
  have hn : Nonempty X := Nat.card_pos_iff.mp (by omega) |>.1
  let x : X := Classical.choice hn
  have he : orbit r.range x=Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨f,hf⟩ := ht x y
    exact ⟨r.rangeRestrict f,hf⟩
  have hs := Nat.card_congr (orbitProdStabilizerEquivGroup r.range x)
  rw [Nat.card_prod,he,Nat.card_univ,hx] at hs
  exact ⟨_,hs.symm⟩

lemma small_translation (r : G →* Equiv.Perm X) (u : G →* Equiv.Perm D)
    (hx : Nat.card X=9) (hd : Nat.card D=4)
    (ht : ∀ a b, ∃ f : G, r f a=b) :
    ∃ f : G, u f=1 ∧ r f≠1 ∧ r f^3=1 := by
  let N := u.ker.map r.rangeRestrict
  have hn : N.index∣24 := by
    have h1 : N.index∣u.ker.index := u.ker.index_map_dvd r.rangeRestrict_surjective
    rw [Subgroup.index_ker] at h1
    have h2 := u.range.card_subgroup_dvd_card
    rw [Nat.card_perm,hd] at h2
    exact dvd_trans h1 h2
  have h9 := orbit_nine r hx ht
  rw [← N.index_mul_card] at h9
  have h3 : 3∣Nat.card N := by
    by_contra h
    have hc := Nat.prime_three.coprime_iff_not_dvd.mpr h
    have h1 : 9 ∣ N.index := (hc.pow_left 2).dvd_of_dvd_mul_right h9
    exact (by decide : ¬9∣24) (dvd_trans h1 hn)
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G:=N) 3 h3
  have hp := pow_orderOf_eq_one g
  rw [hg] at hp
  have hne : g≠1 := by intro h;rw [h,orderOf_one] at hg;omega
  obtain ⟨f,hf,hfg⟩ := g.property
  have h0 : r f=g.val.val := congrArg Subtype.val hfg
  refine ⟨f,hf,?_,?_⟩
  · rw [h0];intro he
    exact hne (Subtype.ext (Subtype.ext he))
  · rw [h0]
    have ht := congrArg (fun x : N => x.val.val) hp
    simpa using ht

end CoverPlane
