import BoydCover.Orbit
import BoydCover.WideClass
import BoydCover.Isogeny

/-! All reducible integral specializations of the degree-nine cover. -/
namespace CoverPlane
open Polynomial

theorem no_direction {m : ℤ} (h0 : m≠0) (h16 : m≠16) (h : ℚ) : dir (m:ℚ) h ≠ 0 := by
  intro he
  have hm : (m:ℚ)≠0 := by exact_mod_cast h0
  have hm' : (m:ℚ)≠16 := by exact_mod_cast h16
  have hh : h+1≠0 := fun hn => (dir_constraints hm hm' he).1 (eq_neg_of_add_eq_zero_left hn)
  let w := (2-h)/(h+1)
  have hw : (m:ℚ)*(w+1)=w^3*(w+4) := by
    dsimp only [w]
    unfold dir A at he
    field_simp
    linear_combination 3*he
  obtain ⟨n,hn⟩ := Wide.integral_param hw
  exact h16 ((Wide.isogeny_integer hn).resolve_left h0)

theorem no_large_root {m : ℤ} (h0 : m≠0) (h1 : m≠ -964467) (h2 : m≠ -2646)
    (h3 : m≠ -2) (h4 : m≠25) (h5 : m≠27) (h6 : m≠1024)
    (x : ℚ) : M (m:ℚ) x≠0 := by
  intro h
  have he := (Wide.integral m x).mp (sub_eq_zero.mp h)
  unfold Wide.table at he
  rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩ <;>
    norm_cast at he

theorem integral_irreducible {m : ℤ} (h0 : m≠0) (h16 : m≠16)
    (h1 : m≠ -964467) (h2 : m≠ -2646) (h3 : m≠ -2)
    (h4 : m≠25) (h5 : m≠27) (h6 : m≠1024) :
    Irreducible (mainPoly (m:ℚ)) :=
  irreducible (by exact_mod_cast h0) (by exact_mod_cast h16)
    (no_direction h0 h16) (no_large_root h0 h1 h2 h3 h4 h5 h6)

lemma not_unit_of_natDegree {f : ℚ[X]} {d : ℕ} (hf : f.natDegree=d) (hd : d≠0) :
    ¬IsUnit f := by
  rw [isUnit_iff_degree_eq_zero]
  exact degree_ne_of_natDegree_ne (n:=0) (by omega)

lemma proper {p a : ℚ[X]} (h : a∣p) (ha : 0<a.natDegree) (hd : a.natDegree<p.natDegree) :
    ¬Irreducible p := by
  intro hp
  obtain ⟨b,hb⟩ := h
  have hu := (hp.isUnit_or_isUnit hb).resolve_left (not_unit_of_natDegree rfl ha.ne')
  have he : b.natDegree=0 := natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hu)
  have he' := natDegree_mul_le (p:=a) (q:=b)
  rw [← hb,he] at he';omega

lemma has_root {m x : ℚ} (hm : m≠0) (h : Wide.fibre m x) : ¬Irreducible (mainPoly m) := by
  have hf : (mainPoly m).IsRoot x := by
    rw [IsRoot.def]
    simpa [mainPoly,map_ofNat] using sub_eq_zero.mpr h
  apply proper (dvd_iff_isRoot.mpr hf)
  · rw [natDegree_X_sub_C];decide
  · rw [natDegree_X_sub_C,main_degree hm];decide

lemma singular_zero : ¬Irreducible (mainPoly (0:ℚ)) := by
  have hf : mainPoly (0:ℚ)=X^6*(-729*(X+2)^2) := by unfold mainPoly;rw [map_zero];ring
  have hg : (mainPoly (0:ℚ)).natDegree=8 := by rw [hf];compute_degree!
  apply proper (show X^6∣mainPoly (0:ℚ) from ⟨_,hf⟩)
  · rw [natDegree_X_pow];decide
  · rw [natDegree_X_pow,hg];decide

lemma singular_sixteen : ¬Irreducible (mainPoly (16:ℚ)) := by
  let q : ℚ[X] := X^2-6*X-18
  have hf : mainPoly (16:ℚ)=q^3*(16*X^3-9*X^2-54*X+54) := by
    unfold mainPoly q;rw [map_ofNat];ring
  have hq : q.natDegree=2 := by unfold q;compute_degree!
  have hg := main_degree (show (16:ℚ)≠0 by decide)
  apply proper (show q^3∣mainPoly (16:ℚ) from ⟨_,hf⟩)
  · rw [natDegree_pow,hq];decide
  · rw [natDegree_pow,hq,hg];decide

theorem exceptional_iff (m : ℤ) :
    ¬Irreducible (mainPoly (m:ℚ)) ↔
      m= -964467 ∨ m= -2646 ∨ m= -2 ∨ m=0 ∨ m=16 ∨ m=25 ∨ m=27 ∨ m=1024 := by
  constructor
  · intro h;by_contra! hne
    exact h (integral_irreducible (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
    · exact has_root (x:=-9) (by norm_num) (by norm_num [Wide.fibre])
    · exact has_root (x:=3/2) (by norm_num) (by norm_num [Wide.fibre])
    · exact has_root (x:=-3/2) (by norm_num) (by norm_num [Wide.fibre])
    · exact singular_zero
    · exact singular_sixteen
    · exact has_root (x:=3) (by norm_num) (by norm_num [Wide.fibre])
    · exact has_root (x:=-3) (by norm_num) (by norm_num [Wide.fibre])
    · exact has_root (x:=-6) (by norm_num) (by norm_num [Wide.fibre])

theorem integer_squares (k : ℤ) :
    ¬Irreducible (mainPoly ((k:ℚ)^2)) ↔ k=0 ∨ k=4 ∨ k= -4 ∨ k=5 ∨ k= -5 ∨ k=32 ∨ k= -32 := by
  rw [← Int.cast_pow,exceptional_iff]
  have hs := sq_nonneg k
  have h27 : k^2≠27 := by
    intro h
    have h1 : k≤5 := by nlinarith
    have h2 : -5≤k := by nlinarith
    nlinarith
  rw [show (16:ℤ)=4^2 by decide,show (25:ℤ)=5^2 by decide,show (1024:ℤ)=32^2 by decide,
    sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_zero_iff]
  omega

end CoverPlane
