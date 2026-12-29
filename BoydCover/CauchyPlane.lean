import BoydCover.AllDirections
import BoydCover.SmallTranslation

/-! The subgroup fixing all orientations is transitive on all nine roots. -/
namespace CoverPlane
open Finset
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

def actionOf {S : Finset K} (h : Stable S) : Aut →* Equiv.Perm (↥S) where
  toFun f := Equiv.Perm.subtypePerm (p:=fun x => x∈S) f.toEquiv (h f)
  map_one' := by ext; rfl
  map_mul' := by intros;ext;rfl

variable {m : ℤ} {x y : K}

lemma seed (hm : m≠0) (hm' : m≠16) (hi : Irreducible (mainPoly (m:ℚ))) :
    ∃ f : Aut, dirFixed m f ∧ cubeFixed m f ∧ ∃ a∈pts (emb m), f a≠a := by
  let X := pts (emb m)
  let D := dirs (emb m)
  have h0 := embedded_ne hm
  have h16 := embedded_16 hm'
  have hX : Stable X := fun f x => move_pts f h0 x
  have hD : Stable D := fun f x => move f _ x
  have hx : Nat.card (↥X)=9 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe];exact nine h0 h16
  have hd : Nat.card (↥D)=4 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe];exact dir_degree hm hm'
  have tr (a b : ↥X) : ∃ f : Aut, (actionOf hX) f a=b := by
    obtain ⟨f,hf⟩ := point_trans h0 hi _ a.2 _ b.2
    exact ⟨f,Subtype.ext hf⟩
  obtain ⟨f,hf,hne,h3⟩ := small_translation (actionOf hX) (actionOf hD) hx hd tr
  refine ⟨f,?_,?_,?_⟩
  · intro a ha
    exact congrArg (fun s : Equiv.Perm (↥D) => (s ⟨a,ha⟩).val) hf
  · intro a ha
    rw [pow_succ,sq] at h3
    exact congrArg (fun s : Equiv.Perm (↥X) => (s ⟨a,ha⟩).val) h3
  · by_contra! hh
    apply hne
    apply Equiv.ext
    intro a
    exact Subtype.ext (hh a a.2)

theorem over_all_transitive (hm : m≠0) (hm' : m≠16)
    (hi : Irreducible (mainPoly (m:ℚ))) (hx : x∈pts (emb m)) (hy : y∈pts (emb m)) :
    ∃ f : Aut, fixes f (allField m) ∧ f x=y := by
  by_cases he : x=y
  · exact ⟨AlgEquiv.refl,fun _ _ => rfl,he⟩
  have h0 := embedded_ne hm
  obtain ⟨u,h1,h2,a,ha,hua⟩ := seed hm hm' hi
  obtain ⟨g,h3,h4⟩ := double_trans hm hm' hi ha ((move_pts u h0 a).mpr ha)
    hx hy (Ne.symm hua) he
  let f := (g.symm.trans u).trans g
  have hf (w) : f w=g (u (g.symm w)) := rfl
  have hd : dirFixed m f := by
    intro h hh
    rw [hf,h1 _ ((move g.symm _ _).mpr hh),g.apply_symm_apply]
  have hc : cubeFixed m f := by
    intro w hw
    rw [hf,hf,hf,g.symm_apply_apply,g.symm_apply_apply,h2 _ ((move_pts g.symm h0 _).mpr hw),
      g.apply_symm_apply]
  exact ⟨f,fix_from_cube hm hm' hd hc,by rw [hf,←h3,g.symm_apply_apply,h4]⟩

end
end CoverPlane
