import BoydCover.Grid

/-! Pair counts on the affine plane. -/
namespace CoverPlane.Grid
open Finset
variable {α : Type} [DecidableEq α] (g : Grid α) {h x y : α} {S : Finset α}

def load (S : Finset α) (z : α) := (S ∩ g.L z).card
def score (S : Finset α) (h : α) := ∑ z ∈ g.Z h, g.load S z ^ 2

lemma load_sum (S : Finset α) (z : α) :
    g.load S z = ∑ x ∈ S, if x ∈ g.L z then 1 else 0 := by
  rw [load,sum_boole,Nat.cast_id,show S∩g.L z=S.filter (fun x => x∈g.L z) by ext; simp]

lemma total_load (hh : h∈g.D) (hs : S⊆g.X) :
    ∑ z ∈ g.Z h, g.load S z = S.card := by
  simp_rw [g.load_sum]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ S, 1 := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨h1,h2⟩ := g.incident hh (hs hx)
      rw [sum_eq_single_of_mem _ h1,if_pos h2]
      intro z hz hne
      exact if_neg (fun he => hne (g.unique hh (hs hx) hz he))
    _ = _ := by simp

lemma score_pairs (hh : h∈g.D) (hs : S⊆g.X) :
    g.score S h = ∑ x ∈ S, ∑ y ∈ S, if y ∈ g.L (g.atPoint h x) then 1 else 0 := by
  unfold score
  simp_rw [sq,g.load_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  obtain ⟨h1,h2⟩ := g.incident hh (hs hx)
  rw [sum_eq_single_of_mem _ h1,if_pos h2,one_mul]
  intro z hz hne
  rw [if_neg (fun he => hne (g.unique hh (hs hx) hz he)),zero_mul]

lemma pair_total (hx : x∈g.X) (hy : y∈g.X) :
    (∑ h ∈ g.D, if y ∈ g.L (g.atPoint h x) then 1 else 0) =
      (1:ℕ) + (if x=y then 3 else 0) := by
  by_cases he : x=y
  · subst y
    rw [if_pos rfl]
    calc
      _ = ∑ _h ∈ g.D, 1 := sum_congr rfl (fun _ hh => if_pos (g.incident hh hx).2)
      _ = _ := by simp [g.dirs]
  obtain ⟨k,⟨hk,h1⟩,hu⟩ := g.different hx hy he
  rw [if_neg he,sum_eq_single_of_mem _ hk,if_pos h1,add_zero]
  intro l hl hn
  exact if_neg (fun he' => hn (hu _ ⟨hl,he'⟩))

lemma total_score (hs : S⊆g.X) : ∑ h ∈ g.D, g.score S h = S.card*(S.card+3) := by
  rw [sum_congr (s₂:=g.D) rfl (fun _ hh => g.score_pairs hh hs),sum_comm]
  calc
    _ = ∑ _x ∈ S, (S.card+3) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_comm]
      rw [sum_congr (s₂:=S) rfl (fun _ hy => g.pair_total (hs hx) (hs hy))]
      rw [sum_add_distrib,sum_const]
      simp [hx]
    _ = _ := by simp

lemma score_cases (hh : h∈g.D) (hs : S⊆g.X) :
    g.score S h%2=S.card%2 ∧
    (S.card=4 → 6≤g.score S h) ∧
    (S.card=4 → g.score S h=8 → ∃! z, z∈g.Z h ∧ g.load S z=0) := by
  have he := g.total_load hh hs
  obtain ⟨a,b,c,hab,hac,hbc,hz⟩ := card_eq_three.mp (g.lines _ hh)
  have hbnd (z) (h : z∈g.Z h) : g.load S z < 4 := by
    have hle := card_le_card (show S ∩ g.L z ⊆ g.L z from inter_subset_right)
    rw [g.card_block hh h] at hle
    unfold load
    omega
  have hi := hbnd a (by simp [hz])
  have hj := hbnd b (by simp [hz])
  have hk := hbnd c (by simp [hz])
  unfold score
  rw [hz] at he ⊢
  have ha' : a∉({b,c}:Finset α) := by simp [hab,hac]
  have hb' : b∉({c}:Finset α) := by simp [hbc]
  simp only [sum_insert ha',sum_insert hb',sum_singleton] at he ⊢
  have tab : ∀ i j k : Fin 4,
      (i.val^2+j.val^2+k.val^2)%2=(i.val+j.val+k.val)%2 ∧
      (i.val+j.val+k.val=4 → 6≤i.val^2+j.val^2+k.val^2) ∧
      (i.val+j.val+k.val=4 → i.val^2+j.val^2+k.val^2=8 →
        (i.val=0 ∧ j.val=2 ∧ k.val=2) ∨ (j.val=0 ∧ i.val=2 ∧ k.val=2) ∨
          (k.val=0 ∧ i.val=2 ∧ j.val=2)) := by decide
  have ht := tab ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,hk⟩
  dsimp only at ht
  obtain ⟨h1,h2,h3⟩ := ht
  refine ⟨by omega,by omega,?_⟩
  intro h4 h8
  rcases h3 (by omega) (by omega) with ha|hb|hc
  · exact ⟨a,⟨by simp,ha.1⟩,by intro z h; simp only [mem_insert,mem_singleton] at h;grind⟩
  · exact ⟨b,⟨by simp,hb.1⟩,by intro z h; simp only [mem_insert,mem_singleton] at h;grind⟩
  · exact ⟨c,⟨by simp,hc.1⟩,by intro z h; simp only [mem_insert,mem_singleton] at h;grind⟩

end CoverPlane.Grid
