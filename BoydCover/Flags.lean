import BoydCover.Directions
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! A nine-element point orbit and a four-element direction orbit
give a single orbit on all thirty-six flags. -/
namespace CoverPlane
open Finset Polynomial
noncomputable section
open scoped Classical
local notation "Aut" => (K ≃ₐ[ℚ] K)

def Transit (S : Finset K) : Prop := ∀ a∈S, ∀ b∈S, ∃ f : Aut, f a=b
def Stable (S : Finset K) : Prop := ∀ f : Aut, ∀ x, f x∈S ↔ x∈S

lemma transport {S : Finset K} (hs : Stable S) (f : Aut) {p q : K → Prop}
    (h : ∀ x, p x ↔ q (f x)) : (S.filter p).card=(S.filter q).card := by
  apply card_bij (fun x _ => f x)
  · intro x hx
    exact mem_filter.mpr ⟨(hs f x).mpr (mem_filter.mp hx).1,(h x).mp (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => f.injective h
  · intro y hy
    refine ⟨f.symm y,?_,f.apply_symm_apply y⟩
    apply mem_filter.mpr
    rw [← hs f, h, f.apply_symm_apply]
    exact mem_filter.mp hy

theorem flags {X D : Finset K} (hx : Stable X) (hd : Stable D) (nx : X.card=9) (nd : D.card=4)
    (tx : Transit X) (td : Transit D) {x h k : K} (ax : x∈X) (ah : h∈D) (ak : k∈D) :
    ∃ f : Aut, f x=x ∧ f h=k := by
  let R (y t : K) := ∃ f : Aut, f x=y ∧ f h=t
  have hr (f : Aut) (y t : K) : R y t ↔ R (f y) (f t) := by
    constructor
    · rintro ⟨g,rfl,rfl⟩
      exact ⟨g.trans f,rfl,rfl⟩
    · rintro ⟨g,h1,h2⟩
      exact ⟨g.trans f.symm,by simp [h1],by simp [h2]⟩
  let Cx := (D.filter (R x)).card
  let Ch := (X.filter (fun y => R y h)).card
  have h1 : (∑ y ∈ X, ∑ t ∈ D, if R y t then 1 else 0) = (X.card:ℕ)*Cx := by
    rw [show X.card*Cx=∑ _y ∈ X,Cx by simp]
    apply sum_congr rfl
    intro y hy
    rw [sum_boole,Nat.cast_id]
    obtain ⟨f,hf⟩ := tx y hy x ax
    exact transport hd f (p:=R y) (q:=R x) (fun t => by rw [← hf];exact hr f y t)
  have h2 : (∑ t ∈ D, ∑ y ∈ X, if R y t then 1 else 0) = (D.card:ℕ)*Ch := by
    rw [show D.card*Ch=∑ _t ∈ D,Ch by simp]
    apply sum_congr rfl
    intro t ht
    rw [sum_boole,Nat.cast_id]
    obtain ⟨f,hf⟩ := td t ht h ah
    exact transport hx f (p:=fun y => R y t) (q:=fun y => R y h)
      (fun y => by rw [← hf];exact hr f y t)
  have hl : 0<Cx := card_pos.mpr ⟨h,mem_filter.mpr ⟨ah,AlgEquiv.refl,rfl,rfl⟩⟩
  rw [sum_comm,h2,nx,nd] at h1
  have he : D.filter (R x)=D := eq_of_subset_of_card_le (filter_subset _ _) (by
    change D.card≤Cx;omega)
  exact (mem_filter.mp (show k∈D.filter (R x) by rw [he];exact ak)).2

lemma root_aeval {m : ℚ} (hm : emb m≠0) (x : K) (hx : x∈pts (emb m)) :
    aeval x (mainPoly m)=0 := by
  have h := (pts_mem hm _).mp hx
  simpa [mainPoly,M,emb,map_ofNat] using h

lemma point_trans {m : ℚ} (hm : emb m≠0) (hi : Irreducible (mainPoly m)) :
    Transit (pts (emb m)) := by
  intro a ha b hb
  have he : IsConjRoot ℚ b a := isConjRoot_def.mpr <| (minpoly.eq_of_irreducible hi (root_aeval hm b hb)).symm.trans
       (minpoly.eq_of_irreducible hi (root_aeval hm a ha))
  let : Normal ℚ K := { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ,
                        splits' := fun _ => IsAlgClosed.splits _ }
  exact he.exists_algEquiv

end
end CoverPlane
