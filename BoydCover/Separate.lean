import BoydCover.Compositum

/-! Separating finitely many actions by local witnesses. -/
namespace CoverPlane
open Finset IntermediateField
open scoped Classical
noncomputable section
local notation "Aut" => (K ≃ₐ[ℚ] K)

variable {m : ℤ} {h z t r : K}

lemma Triple.map (T : Triple m h z t r) (f : Aut) :
    Triple m (f h) (f z) (f t) (f r) := by
  refine ⟨T.hm,T.hm',(move f _ _).mpr T.hd,f.injective.ne T.hzt,
    f.injective.ne T.hzr,f.injective.ne T.htr,?_⟩
  ext y
  obtain ⟨a,rfl⟩ := f.surjective y
  rw [lines_mem,← perm_H f a, f.injective.eq_iff,←lines_mem,T.all]
  simp only [mem_insert,mem_singleton,f.injective.eq_iff]

lemma stable_field (m : ℤ) (f : Aut) {x : K} (hx : x∈allField m) : f x∈allField m := by
  let B := allField m
  apply IntermediateField.adjoin_induction ℚ (p:=fun t _ => f t∈B) _ _ _ _ _ hx
  · intro a ha
    apply subset_adjoin ℚ (allData m)
    rcases ha with ha|⟨h,z,t,r,T,rfl⟩
    · exact Or.inl ((move f _ _).mpr ha)
    · right
      exact ⟨_,_,_,_,T.map f,by simp only [Axis.vand,map_mul,map_sub]⟩
  · intro a;rw [f.commutes];exact B.algebraMap_mem _
  · intro a b _ _ ha hb;rw [map_add];exact B.add_mem ha hb
  · intro a _ ha;rw [map_inv₀];exact B.inv_mem ha
  · intro a b _ _ ha hb;rw [map_mul];exact B.mul_mem ha hb

variable {ι : Type} (M : ι → ℤ)

structure Regular : Prop where
  nonzero : ∀ i, M i≠0
  regular : ∀ i, M i≠16
  irreducible : ∀ i, Irreducible (mainPoly ((M i):ℚ))

def supported (i : ι) (f : Aut) :=
  ∀ j, j≠i → ∀ x∈pts (emb (M j)), f x=x

def separates (i : ι) :=
  ∃ (s : Aut) (x a : K), supported M i s ∧ x∈pts (emb (M i)) ∧ a∈pts (emb (M i)) ∧
    s x=x ∧ s a≠a

lemma commutator (hr : Regular M) (i : ι) (hs : separates M i) :
    ∃ (u : Aut) (x : K), supported M i u ∧ fixes u (allField (M i)) ∧
      x∈pts (emb (M i)) ∧ u x≠x := by
  obtain ⟨s,x,a,hs,hx,ha,hfx,hfa⟩ := hs
  obtain ⟨g,hg,hgx⟩ := over_all_transitive (hr.nonzero i) (hr.regular i) (hr.irreducible i) hx ha
  let u := (g.trans s).trans (s.trans g).symm
  have hu (x) : g (s (u x))=s (g x) := (s.trans g).apply_symm_apply _
  refine ⟨u,x,?_,?_,hx,?_⟩
  · intro j hj y hy
    apply s.injective
    apply g.injective
    rw [hu y,hs j hj _ ((move_pts g (embedded_ne (hr.nonzero j)) _).mpr hy),hs j hj y hy]
  · intro y hy
    apply s.injective
    apply g.injective
    rw [hu y,hg y hy,hg _ (stable_field _ s hy)]
  intro he
  have hf := hu x
  rw [he,hfx,hgx] at hf
  exact hfa hf.symm

lemma single_move (hr : Regular M) (i : ι) (hs : separates M i)
    {x y : K} (hx : x∈pts (emb (M i))) (hy : y∈pts (emb (M i))) :
    ∃ f : Aut, supported M i f ∧ (∀ j, fixes f (allField (M j))) ∧ f x=y := by
  by_cases h : x=y
  · exact ⟨AlgEquiv.refl,fun _ _ _ _ => rfl,fun _ _ _ => rfl,h⟩
  obtain ⟨u,a,h1,h2,ha,hua⟩ := commutator M hr i hs
  obtain ⟨g,h3,h4⟩ := double_trans (hr.nonzero i) (hr.regular i) (hr.irreducible i)
    ha ((move_pts u (embedded_ne (hr.nonzero i)) _).mpr ha) hx hy (Ne.symm hua) h
  let f := (g.symm.trans u).trans g
  have hf (a) : f a=g (u (g.symm a)) := rfl
  have hp : supported M i f := by
    intro j hj b hb
    rw [hf,h1 j hj _ ((move_pts g.symm (embedded_ne (hr.nonzero j)) _).mpr hb),g.apply_symm_apply]
  refine ⟨f,hp,?_,by rw [hf,←h3,g.symm_apply_apply,h4]⟩
  intro j b hb
  by_cases he : j=i
  · subst j
    rw [hf,h2 _ (stable_field _ g.symm hb),g.apply_symm_apply]
  have hx' : ∀ t∈(↑(pts (emb (M j))):Set K), f • t=t := hp j he
  exact (forall_mem_adjoin_smul_eq_self_iff ℚ f).mpr hx' _ (base_in_points
    (hr.nonzero j) (hr.regular j) hb)

theorem independent_moves [Fintype ι] (hr : Regular M) (hs : ∀ i, separates M i)
    (x y : ι → K) (hx : ∀ i, x i∈pts (emb (M i))) (hy : ∀ i, y i∈pts (emb (M i))) :
    ∃ f : Aut, (∀ j, fixes f (allField (M j))) ∧ ∀ i, f (x i)=y i := by
  have step (s : Finset ι) :
      ∃ f : Aut, (∀ j, fixes f (allField (M j))) ∧ ∀ i, f (x i)=if i∈s then y i else x i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨AlgEquiv.refl,fun _ _ _ => rfl,by intro i;simp⟩
    | @insert i s hi ih =>
      obtain ⟨u,hu,hux⟩ := ih
      obtain ⟨v,hv,hv',he⟩ := single_move M hr i (hs i) (hx i) (hy i)
      refine ⟨u.trans v,fun j t ht => (congrArg v (hu j t ht)).trans (hv' j t ht),?_⟩
      intro j
      change v (u (x j))=_
      by_cases h : j=i
      · subst j;rw [hux,if_neg hi,if_pos (mem_insert_self _ _),he]
      rw [hv j h _ ((move_pts u (embedded_ne (hr.nonzero j)) _).mpr (hx j)),hux]
      simp [h]
  obtain ⟨f,hf,he⟩ := step univ
  exact ⟨f,hf,fun i => by simpa using he i⟩

end
end CoverPlane
