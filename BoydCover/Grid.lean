import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith

/-! A nine-point affine plane from four partitions into three blocks. -/
namespace CoverPlane
open Finset
variable {α : Type} [DecidableEq α]

lemma packing {X I : Finset α} {L : α → Finset α} {s : ℕ}
    (hb : X.card≤I.card*s) (hs : ∀ i ∈ I, L i ⊆ X)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i≠j → Disjoint (L i) (L j))
    (hl : ∀ i ∈ I, s≤(L i).card) :
    (∀ i ∈ I, (L i).card=s) ∧ I.biUnion L=X ∧ X.card=I.card*s := by
  have hp : (I:Set α).PairwiseDisjoint L := fun _ hi _ hj h => hd _ hi _ hj h
  have he := card_biUnion hp
  have hsub : I.biUnion L ⊆ X := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact hs _ hi hx
  have htot : I.card*s≤(I.biUnion L).card := by
    rw [he]
    simpa using sum_le_sum hl
  have hfull := eq_of_subset_of_card_le hsub (hb.trans htot)
  rw [hfull] at he
  rw [hfull] at htot
  refine ⟨?_,hfull,le_antisymm hb htot⟩
  intro i hi
  apply le_antisymm _ (hl i hi)
  by_contra! ht
  have hx := sum_lt_sum hl ⟨i,hi,ht⟩
  rw [sum_const,← he] at hx
  exact not_lt_of_ge hb (by simpa using hx)

structure Grid (α : Type) [DecidableEq α] where
  X : Finset α
  D : Finset α
  Z : α → Finset α
  L : α → Finset α
  points : X.card≤9
  dirs : D.card=4
  lines : ∀ h ∈ D, (Z h).card=3
  bound : ∀ h ∈ D, ∀ z ∈ Z h, (L z).card≤3
  sub : ∀ h ∈ D, ∀ z ∈ Z h, L z ⊆ X
  par : ∀ h ∈ D, ∀ z ∈ Z h, ∀ t ∈ Z h, z≠t → Disjoint (L z) (L t)
  cross : ∀ h ∈ D, ∀ k ∈ D, h≠k →
    ∀ z ∈ Z h, ∀ t ∈ Z k, (L z ∩ L t).Nonempty

namespace Grid
variable (g : Grid α) {h k z t x y : α}

lemma sums (hh : h∈g.D) (hk : k∈g.D) (hd : h≠k) (hz : z∈g.Z h) :
    (∀ t ∈ g.Z k, (g.L z ∩ g.L t).card=1) ∧ (g.L z).card=3 := by
  have hp : (g.L z).card≤(g.Z k).card*1 := by
    rw [g.lines k hk,mul_one];exact g.bound h hh z hz
  have hsub (t : α) (_ : t ∈ g.Z k) : g.L z ∩ g.L t ⊆ g.L z := inter_subset_left
  have hdj (u) (hu : u∈g.Z k) (v) (hv : v∈g.Z k) (hne : u≠v) :
      Disjoint (g.L z ∩ g.L u) (g.L z ∩ g.L v) :=
    (g.par k hk u hu v hv hne).mono inter_subset_right inter_subset_right
  obtain ⟨he,_,he'⟩ := packing hp hsub hdj (fun t ht =>
    card_pos.mpr (g.cross h hh k hk hd z hz t ht))
  rw [g.lines k hk,mul_one] at he'
  exact ⟨he,he'⟩

lemma card_block (hh : h∈g.D) (hz : z∈g.Z h) : (g.L z).card=3 := by
  have hp : 0<(g.D.erase h).card := by rw [card_erase_of_mem hh,g.dirs];decide
  obtain ⟨k,hk⟩ := card_pos.mp hp
  obtain ⟨hd,hk⟩ := mem_erase.mp hk
  exact (g.sums hh hk (Ne.symm hd) hz).2

lemma partitions (hh : h∈g.D) : (g.Z h).biUnion g.L=g.X ∧ g.X.card=9 := by
  have hp : g.X.card≤(g.Z h).card*3 := by rw [g.lines h hh];exact g.points
  obtain ⟨_,he,he'⟩ := packing hp (g.sub h hh) (g.par h hh)
    (fun _ hz => (g.card_block hh hz).ge)
  rw [g.lines h hh] at he'
  exact ⟨he,he'⟩

lemma nine : g.X.card=9 := by
  obtain ⟨h,hh⟩ := card_pos.mp (show 0<g.D.card by rw [g.dirs];decide)
  exact (g.partitions hh).2

noncomputable def atPoint (h x : α) : α := by
  classical
  exact if he : ∃ z ∈ g.Z h, x ∈ g.L z then Classical.choose he else x

lemma incident (hh : h∈g.D) (hx : x∈g.X) :
    g.atPoint h x∈g.Z h ∧ x∈g.L (g.atPoint h x) := by
  classical
  have he : ∃ z ∈ g.Z h, x∈g.L z :=
    mem_biUnion.mp (show x∈(g.Z h).biUnion g.L by rw [(g.partitions hh).1];exact hx)
  unfold atPoint
  rw [dif_pos he]
  exact Classical.choose_spec he

lemma unique (hh : h∈g.D) (hx : x∈g.X) (hz : z∈g.Z h) (h1 : x∈g.L z) :
    z=g.atPoint h x := by
  obtain ⟨ha,hb⟩ := g.incident hh hx
  by_contra hne
  exact disjoint_left.mp (g.par h hh z hz _ ha hne) h1 hb

lemma cross_unique (hh : h∈g.D) (hk : k∈g.D) (he : h≠k)
    (hz : z∈g.Z h) (ht : t∈g.Z k)
    (hx : x∈g.L z) (hx' : x∈g.L t) (hy : y∈g.L z) (hy' : y∈g.L t) : x=y := by
  obtain ⟨a,ha⟩ := card_eq_one.mp ((g.sums hh hk he hz).1 t ht)
  have h1 : x∈g.L z ∩ g.L t := mem_inter.mpr ⟨hx,hx'⟩
  have h2 : y∈g.L z ∩ g.L t := mem_inter.mpr ⟨hy,hy'⟩
  rw [ha,mem_singleton] at h1 h2
  exact h1.trans h2.symm

lemma different (hx : x∈g.X) (hy : y∈g.X) (hne : x≠y) :
    ∃! h, h∈g.D ∧ y∈g.L (g.atPoint h x) := by
  let L (h : α) := (g.L (g.atPoint h x)).erase x
  have hc : (g.X.erase x).card≤g.D.card*2 := by
    rw [card_erase_of_mem hx,g.nine,g.dirs]
  have hs (h) (hh : h∈g.D) : L h⊆g.X.erase x := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨h1,g.sub h hh _ (g.incident hh hx).1 h2⟩
  have hd (h) (hh : h∈g.D) (k) (hk : k∈g.D) (he : h≠k) : Disjoint (L h) (L k) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨hne',h1⟩ := mem_erase.mp ha
    obtain ⟨_,h2⟩ := mem_erase.mp hb
    obtain ⟨h3,h4⟩ := g.incident hh hx
    obtain ⟨h5,h6⟩ := g.incident hk hx
    exact hne' (g.cross_unique hh hk he h3 h5 h1 h2 h4 h6)
  have hl (h) (hh : h∈g.D) : 2≤(L h).card := by
    unfold L
    rw [card_erase_of_mem (g.incident hh hx).2,g.card_block hh (g.incident hh hx).1]
  have he := (packing hc hs hd hl).2.1
  have hY : y∈g.D.biUnion L := by rw [he];exact mem_erase.mpr ⟨Ne.symm hne,hy⟩
  obtain ⟨h,hh,hyh⟩ := mem_biUnion.mp hY
  refine ⟨h,⟨hh,(mem_erase.mp hyh).2⟩,?_⟩
  rintro k ⟨hk,hy'⟩
  by_contra hne'
  exact disjoint_left.mp (hd k hk h hh hne') (mem_erase.mpr ⟨Ne.symm hne,hy'⟩) hyh

end Grid
end CoverPlane
