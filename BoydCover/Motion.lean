import BoydCover.Score

/-! Small invariant subsets force a fixed direction or a fixed point. -/
namespace CoverPlane.Grid
open Finset
variable {α : Type} [DecidableEq α]

structure Motion (g : Grid α) (S : Finset α) where
  e : α ≃ α
  d : ∀ h, e h∈g.D ↔ h∈g.D
  z : ∀ h t, e t∈g.Z (e h) ↔ t∈g.Z h
  l : ∀ t x, e x∈g.L (e t) ↔ x∈g.L t
  s : ∀ x, e x∈S ↔ x∈S

variable {g : Grid α} {S : Finset α}

lemma Motion.load_eq (f : Motion g S) (t : α) : g.load S (f.e t)=g.load S t := by
  unfold load
  symm
  apply card_bij (fun x _ => f.e x)
  · intro x hx
    simp only [mem_inter,f.s,f.l]
    exact mem_inter.mp hx
  · exact fun _ _ _ _ h => f.e.injective h
  · intro y hy
    refine ⟨f.e.symm y,?_,f.e.apply_symm_apply y⟩
    rw [mem_inter,← f.s,← f.l,f.e.apply_symm_apply]
    exact mem_inter.mp hy

lemma Motion.score_eq (f : Motion g S) (h : α) : g.score S (f.e h)=g.score S h := by
  unfold score
  symm
  apply sum_bij (fun t _ => f.e t)
  · exact fun _ ht => (f.z _ _).mpr ht
  · exact fun _ _ _ _ he => f.e.injective he
  · intro y hy
    refine ⟨f.e.symm y,?_,f.e.apply_symm_apply y⟩
    rw [← f.z,f.e.apply_symm_apply]
    exact hy
  · intro t _;rw [f.load_eq]

def movable (g : Grid α) (S : Finset α) (x : α) := ∃ f : Motion g S, f.e x≠x

set_option maxHeartbeats 500000 in
private lemma paired (hd : ∀ x ∈ g.D, movable g S x) :
    ∃ a b c d, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ g.D={a,b,c,d} ∧
      g.score S a=g.score S b ∧ g.score S c=g.score S d := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := card_eq_four.mp g.dirs
  have rep (x : α) (hx : x∈g.D) :
      ∃ y, (y=a ∨ y=b ∨ y=c ∨ y=d) ∧ y≠x ∧ g.score S x=g.score S y := by
    obtain ⟨f,hf⟩ := hd x hx
    have hy := (f.d x).mpr hx
    rw [he] at hy
    exact ⟨f.e x,by simpa only [mem_insert,mem_singleton] using hy,hf,(f.score_eq x).symm⟩
  obtain ⟨p,hp⟩ := rep a (by simp [he])
  obtain ⟨q,hq⟩ := rep b (by simp [he])
  obtain ⟨r,hr⟩ := rep c (by simp [he])
  obtain ⟨s,hs⟩ := rep d (by simp [he])
  have hor :
      (g.score S a=g.score S b ∧ g.score S c=g.score S d) ∨
      (g.score S a=g.score S c ∧ g.score S b=g.score S d) ∨
      (g.score S a=g.score S d ∧ g.score S b=g.score S c) := by grind
  rcases hor with h|h|h
  · exact ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he,h⟩
  · exact ⟨a,c,b,d,hac,hab,had,Ne.symm hbc,hcd,hbd,by rw [he,insert_comm b c],h⟩
  · exact ⟨a,d,b,c,had,hab,hac,Ne.symm hbd,Ne.symm hcd,hbc,
      by rw [he,insert_comm d b,pair_comm d c],h⟩

private lemma eight_pair (hs : S⊆g.X) (hd : ∀ x ∈ g.D, movable g S x)
    (ht : 2≤S.card) (hu : S.card≤4) :
    S.card=4 ∧ ∃ a b, a≠b ∧ a∈g.D ∧ b∈g.D ∧
      ∀ h ∈ g.D, (g.score S h=8 ↔ h=a ∨ h=b) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he,h1,h2⟩ := paired hd
  have ha : a∈g.D := by simp [he]
  have hb : b∈g.D := by simp [he]
  have hc : c∈g.D := by simp [he]
  have hd' : d∈g.D := by simp [he]
  have fa := g.score_cases ha hs
  have fc := g.score_cases hc hs
  have hs' := g.total_score hs
  rw [he,sum_insert (by simp [hab,hac,had]),sum_insert (by simp [hbc,hbd]),
    sum_insert (by simp [hcd]),sum_singleton] at hs'
  have h4 : S.card=4 := by
    rcases (show S.card=2 ∨ S.card=3 ∨ S.card=4 by omega) with he'|he'|he'
    · rw [he'] at hs';omega
    · rw [he'] at hs';omega
    exact he'
  rw [h4] at hs'
  have hlo := fa.2.1 h4
  have hhi := fc.2.1 h4
  have hor : (g.score S a=8 ∧ g.score S c=6) ∨ (g.score S a=6 ∧ g.score S c=8) := by omega
  refine ⟨h4,?_⟩
  rcases hor with h|h
  · refine ⟨a,b,hab,ha,hb,?_⟩
    intro l hl
    simp only [he,mem_insert,mem_singleton] at hl
    grind
  · refine ⟨c,d,hcd,hc,hd',?_⟩
    intro l hl
    simp only [he,mem_insert,mem_singleton] at hl
    grind

theorem fixed_of_small (hs : S⊆g.X) (hd : ∀ x ∈ g.D, movable g S x)
    (ht : 0<S.card) (hu : S.card≤4) :
    ∃ x∈g.X, ∀ f : Motion g S, f.e x=x := by
  by_cases h1 : S.card=1
  · obtain ⟨x,hx⟩ := card_eq_one.mp h1
    have hm : x∈S := by simp [hx]
    refine ⟨x,hs hm,?_⟩
    intro f
    have := (f.s _).mpr hm
    have he : ∀ y∈S, y=x := by rw [hx];simp
    exact he _ this
  obtain ⟨h4,a,b,hab,ha,hb,hh⟩ := eight_pair hs hd (by omega) hu
  obtain ⟨z,⟨hz,hz0⟩,hzu⟩ :=
    (g.score_cases ha hs).2.2 h4 ((hh a ha).mpr (Or.inl rfl))
  obtain ⟨t,⟨ht',ht0⟩,htu⟩ :=
    (g.score_cases hb hs).2.2 h4 ((hh b hb).mpr (Or.inr rfl))
  obtain ⟨x,hx⟩ := g.cross a ha b hb hab z hz t ht'
  obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
  refine ⟨x,g.sub a ha z hz hx1,?_⟩
  intro f
  have alt (h) (h' : h∈g.D) (h8 : g.score S h=8) :
      f.e h=a ∨ f.e h=b := (hh _ ((f.d h).mpr h')).mp ((f.score_eq h).trans h8)
  have ha' := alt _ ha ((hh a ha).mpr (Or.inl rfl))
  have hb' := alt _ hb ((hh b hb).mpr (Or.inr rfl))
  have hze := (f.z a z).mpr hz
  have hte := (f.z b t).mpr ht'
  have hzn := (f.load_eq z).trans hz0
  have htn := (f.load_eq t).trans ht0
  have hf1 := (f.l _ _).mpr hx1
  have hf2 := (f.l _ _).mpr hx2
  have hne := f.e.injective.ne hab
  rcases ha' with ha'|ha' <;> rcases hb' with hb'|hb'
  · exact False.elim (hne (ha'.trans hb'.symm))
  · rw [ha'] at hze;rw [hb'] at hte
    rw [hzu _ ⟨hze,hzn⟩] at hf1
    rw [htu _ ⟨hte,htn⟩] at hf2
    exact g.cross_unique ha hb hab hz ht' hf1 hf2 hx1 hx2
  · rw [ha'] at hze;rw [hb'] at hte
    rw [htu _ ⟨hze,hzn⟩] at hf1
    rw [hzu _ ⟨hte,htn⟩] at hf2
    exact g.cross_unique ha hb hab hz ht' hf2 hf1 hx1 hx2
  · exact False.elim (hne (ha'.trans hb'.symm))

end CoverPlane.Grid
