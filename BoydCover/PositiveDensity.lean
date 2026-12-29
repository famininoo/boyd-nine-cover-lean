import BoydCover.Inertia

/-! The elementary abelian extension over all 93 classes and the 1/9
subfamily of integral k. -/
namespace CoverPlane
open Finset Polynomial
open scoped Classical
noncomputable section

variable {m : ℤ} {x : K}

structure UnramifiedNine (m : ℤ) (x : K) : Prop where
  root : x∈pts (emb m)
  generators : allField m=coordsField m
  splitting : allTower m x=pointsField m
  finite_base : FiniteDimensional ℚ (allField m)
  degree : Module.finrank (allField m) (allExtension m x)=9
  galois : IsGalois (allField m) (allExtension m x)
  order : Nat.card (Deck m x)=9
  comm : IsMulCommutative (Deck m x)
  exponent : ∀ g : Deck m x, g^3=1
  noncyclic : ¬IsCyclic (Deck m x)
  unramified : unram (allField m) (allTower m x)

theorem unramified_at_root (hm : m≠0) (hm' : m≠16) (hs : safe m)
    (hi : Irreducible (mainPoly (m:ℚ))) (hx : x∈pts (emb m)) :
    UnramifiedNine m x := by
  have h9 := deck_order hm hm' hi hx
  exact ⟨hx,compositum hm hm',full_splitting hm hm' hx,all_finite m,
    all_degree hm hm' hi hx,all_galois hm hm' hx,h9,
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=3) h9,
    exponent_three hm hm' hx,not_cyclic hm hm' hi hx,full_unram hm hm' hs hx⟩

theorem ninety_three (m : ℤ) (hm : m≠0) (h1 : m≠ -964467) (h2 : m≠ -2646)
    (h3 : m≠ -2) (h4 : m≠25) (h5 : m≠27) (h6 : m≠1024)
    (hs : m%27=25 ∨ m%243=27 ∨ 729∣m) :
    (∃ x, UnramifiedNine m x) ∧
    ∀ h∈dirs (emb m), ∃ z t r, Triple m h z t r ∧
      Module.finrank ℚ (oriented h z t r)=8 ∧
      Module.finrank (oriented h z t r) (lineExtension h z t r)=3 ∧
      IsGalois (oriented h z t r) (lineExtension h z t r) ∧
      IsCyclic ((lineExtension h z t r) ≃ₐ[(oriented h z t r)] (lineExtension h z t r)) ∧
      unram (oriented h z t r) (tower h z t r) := by
  have hm' : m≠16 := by omega
  have hi := integral_irreducible hm hm' h1 h2 h3 h4 h5 h6
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0<(pts (emb m)).card by
      rw [nine (embedded_ne hm) (embedded_16 hm')];decide)
    exact ⟨x,unramified_at_root hm hm' hs hi hx⟩
  · intro h hh
    obtain ⟨z,t,r,T⟩ := triple_exists hm hm' hh
    exact ⟨z,t,r,T,T.oriented_degree,T.extension_degree hi,T.galois,
      T.cyclic_group hi,T.unramified hs⟩

lemma sq_mod27 (k : ℤ) : k^2%27=25 ↔ k%27=5 ∨ k%27=22 := by
  have h : ∀ i : Fin 27, (i.val:ℤ)^2%27=25 ↔ (i.val:ℤ)=5 ∨ (i.val:ℤ)=22 := by decide
  have hi : (k%27).toNat<27 := by omega
  have hh := h ⟨_,hi⟩
  rw [show ((⟨_,hi⟩:Fin 27).val:ℤ)=k%27 by simp;omega] at hh
  rw [sq,Int.mul_emod]
  rw [sq] at hh
  exact hh

lemma sq_not_27 (k : ℤ) : k^2%243≠27 := by
  intro h
  have ha : 3∣k := @Int.Prime.dvd_pow' k 2 _ Nat.prime_three (by change 3∣k^2;omega)
  obtain ⟨b,hb⟩ := ha
  have hh : k^2=9*b^2 := by rw [hb];ring
  have he : 3∣b := @Int.Prime.dvd_pow' b 2 _ Nat.prime_three (by change 3∣b^2;omega)
  have hd : 9∣k := by omega
  obtain ⟨a,ha⟩ := hd
  have h1 : k^2=81*a^2 := by rw [ha];ring
  omega

lemma safe_square (k : ℤ) :
    safe (k^2) ↔ k%27=0 ∨ k%27=5 ∨ k%27=22 := by
  have hd : 729∣k^2 ↔ 27∣k := by
    rw [show (729:ℤ)=27^2 by decide]
    exact Int.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)
  rw [safe,sq_mod27,hd]
  have := sq_not_27 k
  omega

lemma sq_high (k : ℤ) :
    k^2%2187=1458 ∨ k^2%2187=0 ↔ 81∣k := by
  constructor
  · intro h
    have h1 : 27∣k := (Int.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp
      (by change 729∣k^2;omega)
    obtain ⟨a,rfl⟩ := h1
    have he : (27*a)^2=729*a^2 := by ring
    have hh : a^2%3=0 ∨ a^2%3=1 := by
      rw [sq,Int.mul_emod]
      rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h|h|h <;> rw [h] <;> decide
    have hd := @Int.Prime.dvd_pow' a 2 _ Nat.prime_three (by change 3∣a^2;omega)
    omega
  · rintro ⟨a,rfl⟩
    have he : (81*a)^2=6561*a^2 := by ring
    omega

theorem square_local (k : ℤ) :
    (∃ x : ℚ_[3], M ((k:ℚ_[3])^2) x=0) ↔ 81∣k ∨ k%27=5 ∨ k%27=22 := by
  rw [← Int.cast_pow]
  change (∃ x : ℚ_[3], LocalNine.P ((k^2:ℤ):ℚ_[3]) x=0) ↔ _
  rw [LocalNine.at_three_integer,LocalNine.residues,sq_mod27,sq_high]
  have := sq_not_27 k
  tauto

theorem positive_k (k : ℤ) (hk : 5<k) (hne : k≠32)
    (hs : k%27=0 ∨ k%27=5 ∨ k%27=22) :
    ∃ x, UnramifiedNine (k^2) x := by
  have h0 : k^2≠0 := by nlinarith
  have h16 : k^2≠16 := by nlinarith
  have hi : Irreducible (mainPoly ((k^2:ℤ):ℚ)) := by
    rw [Int.cast_pow]
    by_contra hi
    have := (integer_squares _).mp hi;omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(pts (emb ((k^2:ℤ):ℚ))).card by
    rw [nine (embedded_ne h0) (embedded_16 h16)];decide)
  exact ⟨x,unramified_at_root h0 h16 ((safe_square _).mpr hs) hi hx⟩

end
end CoverPlane
