import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Arithmetic progressions for the auxiliary primes in the compositum argument. -/
namespace CoverPlane
open Finset
variable {ι : Type} [Fintype ι] {p : ι → ℕ}

theorem progressions (hp : ∀ i, (p i).Prime) (hl : ∀ i, 7≤p i)
    (hin : Function.Injective p) (N : ℕ) :
    ∃ k : ι → ℕ, ∀ i, N<k i ∧ 32<k i ∧ k i%27=5 ∧ k i%(p i)^2=p i ∧
      ∀ j, j≠i → k i%p j=5 := by
  classical
  refine Classical.axiomOfChoice (β:=fun _ : ι => ℕ) (r:=fun i a => N<a ∧ 32<a ∧
    a%27=5 ∧ a%(p i)^2=p i ∧ ∀ j, j≠i → a%p j=5) ?_
  intro i
  let A := 27 * ∏ j ∈ univ.erase i, p j
  have ha : 0<A := Nat.mul_pos (by decide) (Finset.prod_pos (fun j _ => (hp j).pos))
  have hb : 0<(p i)^2 := pow_pos (hp i).pos _
  have hcop : Nat.Coprime A ((p i)^2) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · have he := (Nat.coprime_primes Nat.prime_three (hp i)).mpr (by have := hl i;omega)
      exact he.pow_left 3
    exact Nat.coprime_prod_left_iff.mpr (fun j hj =>
      (Nat.coprime_primes (hp j) (hp i)).mpr (fun h => (mem_erase.mp hj).1 (hin h)))
  obtain ⟨b,h1,h2⟩ := Nat.chineseRemainder hcop 5 (p i)
  let k := b+(N+33)*A*((p i)^2)
  have hs : k ≡ 5 [MOD A] := by
    dsimp only [k]
    rw [mul_right_comm, Nat.add_mul_modulus_modEq_iff]
    exact h1
  have ht : k ≡ p i [MOD (p i)^2] := by
    dsimp only [k]
    rw [Nat.add_mul_modulus_modEq_iff]
    exact h2
  have hh : N+33≤k := by
    dsimp only [k]
    have h3 := Nat.le_mul_of_pos_right (N+33) ha
    have h4 := Nat.le_mul_of_pos_right ((N+33)*A) hb
    omega
  refine ⟨k,by omega,by omega,hs.of_dvd (dvd_mul_right _ _),?_,?_⟩
  · have he : p i<(p i)^2 := by nlinarith [hl i]
    exact (show k%(p i)^2=p i%(p i)^2 from ht).trans (Nat.mod_eq_of_lt he)
  · intro j hj
    have hd : p j∣A := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem p (mem_erase.mpr ⟨hj,mem_univ j⟩)) _
    exact (show k%p j=5%p j from hs.of_dvd hd).trans (Nat.mod_eq_of_lt (by have := hl j;omega))

end CoverPlane
