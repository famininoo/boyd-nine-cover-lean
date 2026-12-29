import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
An elementary upper bound for the number of independent units.
Two real logarithms suffice if boxes pull back to finite sets.
-/
namespace CubicThue

private theorem dependence (a b c d e f : ℝ) :
    ∃ u v w : ℝ, a*u+b*v+c*w=0 ∧ d*u+e*v+f*w=0 ∧ (u=1 ∨ v=1 ∨ w=1) := by
  by_cases h : b*f-c*e ≠ 0
  · exact ⟨1,(c*d-a*f)/(b*f-c*e),(a*e-b*d)/(b*f-c*e),
      by field_simp; ring,by apply mul_left_cancel₀ h; simp only [mul_add,← mul_assoc]; field_simp [h];ring, Or.inl rfl⟩
  by_cases h' : c*d-a*f ≠ 0
  · exact ⟨(b*f-c*e)/(c*d-a*f),1,(a*e-b*d)/(c*d-a*f),
      by field_simp; ring,by apply mul_left_cancel₀ h'; simp only [mul_add,← mul_assoc]; field_simp [h'];ring, Or.inr (Or.inl rfl)⟩
  by_cases h'' : a*e-b*d ≠ 0
  · exact ⟨(b*f-c*e)/(a*e-b*d),(c*d-a*f)/(a*e-b*d),1,
      by field_simp; ring,by apply mul_left_cancel₀ h''; simp only [mul_add,← mul_assoc]; field_simp [h''];ring, Or.inr (Or.inr rfl)⟩
  replace h'' := not_not.mp h''
  by_cases ha : a ≠ 0
  · exact ⟨-b/a,1,0, by field_simp;ring,by field_simp;linear_combination h'',by simp⟩
  by_cases hd : d ≠ 0
  · exact ⟨-e/d,1,0, by field_simp;linear_combination -h'',by field_simp;ring,by simp⟩
  exact ⟨1,0,0, by simp [not_not.mp ha],by simp [not_not.mp hd],by simp⟩

private theorem floor_err (a u : ℝ) : |(↑⌊u⌋-u)*a| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sub_le_iff.mpr
    ⟨by linarith [Int.floor_le u],by linarith [Int.lt_floor_add_one u]⟩)

private theorem floor_bound {a b c u v w : ℝ} (h : a*u+b*v+c*w=0) (n : ℕ) :
    |↑⌊n*u⌋*a+↑⌊n*v⌋*b+↑⌊n*w⌋*c| ≤ |a|+|b|+|c| := by
  rw [show ↑⌊n*u⌋*a+↑⌊n*v⌋*b+↑⌊n*w⌋*c =
    (↑⌊n*u⌋-n*u)*a+(↑⌊n*v⌋-n*v)*b+(↑⌊n*w⌋-n*w)*c by linear_combination (n:ℝ)*h]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (floor_err _ _) (floor_err _ _))) (floor_err _ _))

variable {G : Type} [CommGroup G]

structure ArchPair (G : Type) [CommGroup G] where
  p : G → ℝ
  q : G → ℝ
  pm : ∀ a b, p (a*b) = p a+p b
  qm : ∀ a b, q (a*b) = q a+q b
  small : ∀ B : ℝ, {g | |p g| ≤ B ∧ |q g| ≤ B}.Finite

lemma archPow {p : G → ℝ} (h : ∀ a b, p (a*b) = p a+p b) (a : G) (n : ℤ) :
    p (a^n) = (n:ℝ)*p a := by
  have h1 : p 1=0 := by simpa using (h 1 1).symm
  have hI : p a⁻¹ = -p a := by
    have hz := h a⁻¹ a
    rw [inv_mul_cancel,h1] at hz
    linarith
  induction n using Int.induction_on with
  | zero => simp [h1]
  | succ n ih => rw [zpow_add,zpow_one,h,ih];push_cast;ring
  | pred n ih => rw [sub_eq_add_neg,zpow_add,zpow_neg_one,h,ih,hI];push_cast;ring

def word (x y z : G) (a b c : ℤ) := x^a*y^b*z^c

lemma ArchPair.relation (A : ArchPair G) (x y z : G) :
    ∃ i j k : ℤ, (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) ∧ word x y z i j k = 1 := by
  obtain ⟨u,v,w,hp,hq,h1⟩ := dependence (A.p x) (A.p y) (A.p z) (A.q x) (A.q y) (A.q z)
  let B := max (|A.p x|+|A.p y|+|A.p z|) (|A.q x|+|A.q y|+|A.q z|)
  let f (n : ℕ) := word x y z ⌊n*u⌋ ⌊n*v⌋ ⌊n*w⌋
  have hf : Set.MapsTo f Set.univ {g | |A.p g| ≤ B ∧ |A.q g| ≤ B} := by
    intro n _
    constructor
    · dsimp [f,word]
      rw [A.pm,A.pm, archPow A.pm,archPow A.pm,archPow A.pm]
      exact (floor_bound hp n).trans (le_max_left _ _)
    · dsimp [f,word]
      rw [A.qm,A.qm, archPow A.qm,archPow A.qm,archPow A.qm]
      exact (floor_bound hq n).trans (le_max_right _ _)
  obtain ⟨n,_,m,_,hne,he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo hf (A.small B)
  refine ⟨⌊n*u⌋-⌊m*u⌋,⌊n*v⌋-⌊m*v⌋,⌊n*w⌋-⌊m*w⌋,?_,?_⟩
  · rcases h1 with rfl|rfl|rfl
    · left; simp;omega
    · right; left; simp;omega
    · right; right; simp;omega
  · have h0 : f n / f m = 1 := div_eq_one.mpr he
    rw [← h0]
    dsimp [f,word]
    rw [zpow_sub,zpow_sub,zpow_sub]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ac_rfl

private lemma primitive_helper {x y z : G} (P : G → Prop)
    (hs : ∀ g, P (g^2) → P g) (n : ℕ) (i j k : ℤ)
    (hn : i.natAbs + j.natAbs + k.natAbs = n)
    (hne : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) (he : P (word x y z i j k)) :
    ∃ a b c : ℤ, (¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c)) ∧ P (word x y z a b c) := by
  induction n using Nat.strong_induction_on generalizing i j k with
  | h n ih =>
    by_cases h : 2 ∣ i ∧ 2 ∣ j ∧ 2 ∣ k
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := h
      refine ih (a.natAbs+b.natAbs+c.natAbs) ?_ a b c rfl (by omega) (hs _ ?_)
      · omega
      · unfold word at *
        rw [mul_pow,mul_pow,← zpow_natCast,← zpow_natCast (a:=y^b),
          ← zpow_natCast (a:=z^c),← zpow_mul,← zpow_mul,← zpow_mul]
        norm_num
        simpa only [mul_comm (2:ℤ)] using he
    exact ⟨i,j,k,h,he⟩

lemma ArchPair.primitive (A : ArchPair G) (P : G → Prop) (h1 : P 1)
    (hs : ∀ g, P (g^2) → P g) (x y z : G) :
    ∃ a b c : ℤ, (¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c)) ∧ P (word x y z a b c) := by
  obtain ⟨i,j,k,hne,he⟩ := A.relation x y z
  exact primitive_helper P hs _ i j k rfl hne (by rw [he];exact h1)

end CubicThue
