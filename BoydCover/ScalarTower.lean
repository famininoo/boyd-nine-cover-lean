import BoydCover.Central
import Mathlib.Tactic.NoncommRing

/-! A scalar criterion for connected base change, at all powers of three. -/
namespace CoverPlane
open Polynomial IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {R : Type*} [Ring R]

lemma cube_step (r b : R) (h : Commute r b) :
    (-1+3*r*b)^3= -1+9*r*(b-3*r*b^2+3*r^2*b^3) := by
  rw [show (-1+3*r*b)^3= -1+9*(r*b)-27*(r*b)^2+27*(r*b)^3 by noncomm_ring,
    h.mul_pow,h.mul_pow]
  noncomm_ring

theorem scalar_power (a : R) (ha : ∃ b, a= -1+3*b) (n : ℕ) :
    ∃ b, a^(3^n)= -1+3^(n+1)*b := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    have hc : Commute ((3:R)^n) b := by
      apply Commute.pow_left
      exact (show Commute (↑(3:ℕ):R) b from Nat.cast_commute _ _)
    refine ⟨b-3*(3:R)^n*b^2+3*((3:R)^n)^2*b^3,?_⟩
    rw [pow_succ (3:ℕ),pow_mul,hb,pow_succ' (3:R) n,cube_step _ _ hc,
      pow_succ' (3:R) (n+1),pow_succ' (3:R) n]
    noncomm_ring

lemma odd_moves (s : Aut) {a : K} (hs : s a= -a) (n : ℕ) : (s^(3^n)) a= -a := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_succ,sq]
    change (s^(3^n)) ((s^(3^n)) ((s^(3^n)) a)) = -a
    rw [ih,map_neg,ih,neg_neg,ih]

lemma keeps (s : Aut) {a : K} (hs : s a=a) (n : ℕ) : (s^n) a=a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change (s^n) (s a)=a
    rw [hs,ih]

/-- No Galois representation on a Tate module is assumed to be supplied by
Mathlib here. The representation and its fixed-field and scalar conditions
are explicit inputs. The polynomial degree is an unconditional output
whenever these conditions hold. -/
theorem tower_degree {m : ℤ} (hm : m≠0) (hm' : m≠16)
    (hi : Irreducible (mainPoly (m:ℚ))) (B : IntermediateField ℚ K)
    (n : ℕ) (hR : (3:R)^(n+1)=0) (ρ : Aut →* R)
    (hb : ∀ σ τ, ρ σ=ρ τ → ∀ b∈B, σ b=τ b)
    (s : Aut) (ha : ∃ a∈allField m, a≠0 ∧ s a= -a)
    (hρ : ∀ t, fixes t (allField m) → ∃ b : R, ρ (t*s)= -1+3*b)
    {x : K} (hx : x∈pts (emb m)) :
    Module.finrank B (IntermediateField.adjoin B ({x}:Set K))=9 := by
  obtain ⟨t,ht,htx⟩ := over_all_transitive hm hm' hi ((move_pts s (embedded_ne hm) _).mpr hx) hx
  obtain ⟨a,ha,hn,hsa⟩ := ha
  let u := (t*s)^(3^n)
  have hs : (t*s) a= -a := by
    change t (s a)= -a
    rw [hsa,map_neg,ht a ha]
  have hmov : ¬fixes u (allField m) := by
    intro hu
    have h1 : -a=a := (odd_moves _ hs n).symm.trans (hu a ha)
    apply hn;linear_combination -h1/2
  have hsc : ρ u= -1 := by
    obtain ⟨b,h⟩ := scalar_power _ (hρ t ht) n
    unfold u
    rw [map_pow,h,hR,zero_mul,add_zero]
  refine central_degree hm hm' hi B (s:=u) ?_ hmov hx (keeps (t*s) (a:=x) htx _)
  intro f b hb'
  apply hb (u*f) (f*u) _ b hb'
  rw [map_mul,map_mul,hsc,neg_one_mul,mul_neg_one]

end
end CoverPlane
