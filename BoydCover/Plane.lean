import BoydCover.RootSets
import BoydCover.Grid

/-! Constructing the affine plane on the roots. -/
namespace CoverPlane
open Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {m h z : K}

omit [IsAlgClosed K] in
lemma dir_line (hh : h∈dirs m) (hz : z∈lines h) : dir m (H z)=0 := by
  rw [(lines_mem _ _).mp hz];exact (dirs_mem _ _).mp hh

def plane (hm : m≠0) (hm' : m≠16) : Grid K where
  X := pts m
  D := dirs m
  Z := lines
  L z := (pts m).filter fun x => Q z x=0
  points := pts_bound hm
  dirs := dirs_card hm hm'
  lines _ hh := lines_card hm hm' hh
  bound _ hh _ hz := by
    have ha := leading hm hm' (dir_line hh hz)
    apply le_trans _ (block_bound ha)
    exact card_le_card (fun x hx => (block_mem ha x).mpr (mem_filter.mp hx).2)
  sub _ _ _ _ := filter_subset _ _
  par h hh z hz t ht hne := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have he := ((lines_mem _ _).mp ht).trans ((lines_mem _ _).mp hz).symm
    exact hne (same hm hm' (dir_line hh hz) he (mem_filter.mp hx).2 (mem_filter.mp hy).2).symm
  cross h hh k hk hne z hz t ht := by
    have h1 := (lines_mem _ _).mp hz
    have h2 := (lines_mem _ _).mp ht
    have hd : H z≠H t := by rw [h1,h2];exact hne
    have hh' := dir_line hh hz
    obtain ⟨x,hx,hy⟩ := cross hm hm' hh' (dir_line hk ht) hd
    have hp := (pts_mem hm x).mpr (line_point hm hm' hh' hx)
    exact ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨hp,hx⟩,mem_filter.mpr ⟨hp,hy⟩⟩⟩

theorem nine (hm : m≠0) (hm' : m≠16) : (pts m).card=9 := (plane hm hm').nine

theorem collinearity (hm : m≠0) (hm' : m≠16) {x y : K}
    (hx : M m x=0) (hy : M m y=0) (hne : x≠y) :
    ∃! z : K, dir m (H z)=0 ∧ Q z x=0 ∧ Q z y=0 := by
  let g := plane hm hm'
  have h1 : x∈g.X := (pts_mem hm x).mpr hx
  have h2 : y∈g.X := (pts_mem hm y).mpr hy
  obtain ⟨i,⟨hi,hi'⟩,hu⟩ := g.different h1 h2 hne
  obtain ⟨hz,hz'⟩ := g.incident hi h1
  refine ⟨g.atPoint i x,⟨dir_line hi hz,(mem_filter.mp hz').2,(mem_filter.mp hi').2⟩,?_⟩
  rintro z ⟨hd,hx',hy'⟩
  have hh : H z∈g.D := (dirs_mem _ _).mpr hd
  have hl : z∈g.Z (H z) := (lines_mem _ _).mpr rfl
  have he := g.unique hh h1 hl (mem_filter.mpr ⟨h1,hx'⟩)
  have he' : H z=i := hu _ ⟨hh,by rw [← he];exact mem_filter.mpr ⟨h2,hy'⟩⟩
  exact he.trans (congrArg (fun h => g.atPoint h x) he')

end
end CoverPlane
