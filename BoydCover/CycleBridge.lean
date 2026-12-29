import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Abel

/-! Finite-image comparison for affine classes over a three-punctured base.
This isolates the group-theoretic implication. Geometric inputs are explicit. -/
namespace AffineComparison

variable {G V : Type*} [Group G] [AddCommGroup V]
variable (ρ : G →* AddMonoid.End V)

def Cocycle (a : G → V) : Prop := ∀ g h, a (g*h)=a g+ρ g (a h)
def shift (a : G → V) (u : V) (g : G) := a g+ρ g u-u
def Fixed (a : G → V) (S : Set G) := ∃ u, ∀ g∈S, shift ρ a u g=0

variable {ρ} {a b : G → V} {r s : G}

lemma shifted (ha : Cocycle ρ a) (u : V) : Cocycle ρ (shift ρ a u) := by
  intro g h
  unfold shift
  rw [ha,map_mul,show (ρ g*ρ h) u=ρ g (ρ h u) from rfl,map_sub,map_add]
  abel

lemma fixed_shift (a : G → V) (u : V) (S : Set G) :
    Fixed ρ (shift ρ a u) S ↔ Fixed ρ a S := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨u+v,fun g hg => ?_⟩
    rw [← hv g hg]
    unfold shift
    rw [map_add]
    abel
  · rintro ⟨v,hv⟩
    refine ⟨v-u,fun g hg => ?_⟩
    rw [← hv g hg]
    unfold shift
    rw [map_sub]
    abel

lemma fixed_minus (a : G → V) (S : Set G) :
    Fixed ρ (-a) S ↔ Fixed ρ a S := by
  constructor <;> rintro ⟨u,hu⟩ <;> refine ⟨-u,fun g hg => ?_⟩
  · have he : shift ρ a (-u) g= -shift ρ (-a) u g := by
      unfold shift;rw [Pi.neg_apply,map_neg];abel
    rw [he,hu _ hg,neg_zero]
  · have he : shift ρ (-a) (-u) g= -shift ρ a u g := by
      unfold shift;rw [Pi.neg_apply,map_neg];abel
    rw [he,hu _ hg,neg_zero]

lemma subtract (ha : Cocycle ρ a) (hb : Cocycle ρ b) : Cocycle ρ (a-b) := by
  intro g h
  simp only [Pi.sub_apply,ha g h,hb g h,map_sub];abel

lemma negate (ha : Cocycle ρ a) : Cocycle ρ (-a) := by
  intro g h
  simp only [Pi.neg_apply,ha g h,map_neg];abel

lemma trivial (ha : Cocycle ρ a)
    (hgen : ∀ g : G, g⁻¹*r*g∈Subgroup.closure ({r,s}:Set G))
    (h0 : ∀ x, ρ r x=x → x=0) (hr : a r=0) (hs : a s=0) (g : G) : a g=0 := by
  have h1 : a 1=0 := by simpa using (ha 1 1).symm
  let H : Subgroup G :=
    { carrier := {t | a t=0}
      one_mem' := h1
      mul_mem' := by
        intro x y hx hy
        change a (x*y)=0
        rw [ha,show a x=0 from hx,show a y=0 from hy,map_zero,add_zero]
      inv_mem' := by
        intro x hx
        have he := ha x⁻¹ x
        rw [inv_mul_cancel,h1,show a x=0 from hx,map_zero,add_zero] at he
        exact he.symm }
  have hsub : Subgroup.closure ({r,s}:Set G) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro x hx
    rcases (show x=r ∨ x=s from hx) with rfl|rfl
    · exact hr
    exact hs
  have he : a (g⁻¹*r*g)=0 := hsub (hgen g)
  have hf := ha g (g⁻¹*r*g)
  rw [he,map_zero,add_zero,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,ha,hr,zero_add] at hf
  exact h0 (a g) hf

structure TwoLoops (ρ : G →* AddMonoid.End V) (r s : G) : Prop where
  generated : ∀ g : G, g⁻¹*r*g ∈ Subgroup.closure ({r,s}:Set G)
  no_fixed : ∀ x, ρ r x=x → x=0
  onto : ∀ y, ∃ v, v-ρ r v=y
  rank_one : ∀ x y, x-ρ s x≠0 → y-ρ s y≠0 →
    x-ρ s x=y-ρ s y ∨ x-ρ s x= -(y-ρ s y)

structure Ramification (ρ : G →* AddMonoid.End V) (a : G → V) (r s : G) : Prop where
  law : Cocycle ρ a
  second : ∃ x, shift ρ a x s=0
  nontrivial : ¬∃ x, shift ρ a x r=0 ∧ shift ρ a x s=0

lemma standard (H : TwoLoops ρ r s) (ha : Ramification ρ a r s) :
    ∃ u x, shift ρ a u r=0 ∧ shift ρ a u s=x-ρ s x ∧ x-ρ s x≠0 := by
  obtain ⟨u,hu⟩ := H.onto (a r)
  obtain ⟨z,hz⟩ := ha.second
  have h1 : shift ρ a u r=0 := by unfold shift;rw [← hu];abel
  have h2 : shift ρ a u s=(z-u)-ρ s (z-u) := by
    have hs := sub_eq_zero.mp hz
    unfold shift
    rw [map_sub,show a s=z-ρ s z from eq_sub_of_add_eq hs]
    abel
  refine ⟨u,z-u,h1,h2,?_⟩
  intro he
  exact ha.nontrivial ⟨u,h1,h2.trans he⟩

lemma equal_normalized (H : TwoLoops ρ r s) (ha : Cocycle ρ a) (hb : Cocycle ρ b)
    (hr : a r=b r) (hs : a s=b s) : a=b := by
  funext g
  exact sub_eq_zero.mp (trivial (subtract ha hb) H.generated H.no_fixed
    (sub_eq_zero.mpr hr) (sub_eq_zero.mpr hs) g)

theorem unique_up_to_sign (H : TwoLoops ρ r s) (ha : Ramification ρ a r s)
    (hb : Ramification ρ b r s) :
    ∃ u v, shift ρ a u=shift ρ b v ∨ shift ρ a u= -shift ρ b v := by
  obtain ⟨u,x,h1,h2,h3⟩ := standard H ha
  obtain ⟨v,y,k1,k2,k3⟩ := standard H hb
  refine ⟨u,v,?_⟩
  rcases H.rank_one x y h3 k3 with h|h
  · exact Or.inl (equal_normalized H (shifted ha.law u) (shifted hb.law v)
      (h1.trans k1.symm) (h2.trans (h.trans k2.symm)))
  · exact Or.inr (equal_normalized H (shifted ha.law u) (negate (shifted hb.law v))
      (by rw [Pi.neg_apply,h1,k1,neg_zero]) (by rw [Pi.neg_apply,h2,k2,h]))

theorem same_specializations (H : TwoLoops ρ r s) (ha : Ramification ρ a r s)
    (hb : Ramification ρ b r s) (S : Set G) : Fixed ρ a S ↔ Fixed ρ b S := by
  obtain ⟨u,v,he⟩ := unique_up_to_sign H ha hb
  rw [← fixed_shift _ u,← fixed_shift b v]
  rcases he with h|h
  · rw [h]
  · rw [h,fixed_minus]

end AffineComparison
