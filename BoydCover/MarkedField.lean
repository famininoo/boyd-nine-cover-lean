import BoydCover.OcticField

/-! Two generating pairs for the oriented degree-eight field. -/
namespace CoverPlane
open IntermediateField
open scoped Classical
noncomputable section

def orientY (h : K) := Axis.mob h+1
def orientB (h z t r : K) := Axis.vand z t r * orientY h / 9
def quarticField (h z t r : K) := IntermediateField.adjoin ℚ ({orientY h,orientB h z t r}:Set K)
def Xt (m h : K) := m/16*Axis.xLabel h
def Yt (m h z t r : K) := m/16*(Axis.vand z t r*Axis.orient (Axis.mob h))
def torsionField (m h z t r : K) :=
  IntermediateField.adjoin ℚ ({Xt m h,Yt m h z t r}:Set K)

private lemma pow_closed {B : IntermediateField ℚ K} {x : K} (hx : x∈B) (n : ℕ) :
    x^n∈B := pow_mem hx n

private lemma replace_mem {B : IntermediateField ℚ K} {x y : K} (he : x=y) (hy : y∈B) :
    x∈B := by rw [he];exact hy

local macro "gen_mem" : tactic =>
  `(tactic| repeat' first
    | assumption
    | apply IntermediateField.div_mem
    | apply IntermediateField.mul_mem
    | apply IntermediateField.add_mem
    | apply IntermediateField.sub_mem
    | apply pow_closed
    | solve | norm_num)

namespace Triple
variable {m : ℤ} {h z t r : K} (T : Triple m h z t r)
include T

lemma label_nonpole : h≠ -1 := (dir_constraints (m:=emb m) (by simpa using T.hm)
  (by rw [map_intCast];exact_mod_cast T.hm') ((dirs_mem _ _).mp T.hd)).1

theorem equations :
    Axis.quartic (emb m) (orientY h)=0 ∧
    orientB h z t r^2=(orientY h-1)*(orientY h+3) ∧
    h=3/orientY h-1 := by
  have hp := Axis.nonpole T.label_nonpole
  have he : orientY h=3/(1+h) := by unfold orientY Axis.mob;field_simp;ring
  refine ⟨Axis.quartic_root T.hd,?_,?_⟩
  · rw [orientB,div_pow,mul_pow,T.orient_eq,he];field_simp;ring
  · rw [he];field_simp;ring

theorem quartic_field : oriented h z t r=quarticField h z t r := by
  let A := oriented h z t r
  let B := quarticField h z t r
  have ha : h∈A := (h0 h z t r).property
  have hv : Axis.vand z t r∈A := subset_adjoin ℚ _ (by simp)
  have hy : orientY h∈B := subset_adjoin ℚ _ (by simp)
  have hb : orientB h z t r∈B := subset_adjoin ℚ _ (by simp)
  have hy0 : orientY h≠0 := fun he => Axis.no_mob_pole T.label_nonpole (eq_neg_of_add_eq_zero_left he)
  have hB : h∈B := replace_mem T.equations.2.2 (by gen_mem)
  have hv' : Axis.vand z t r∈B := by
    apply replace_mem (y:=orientB h z t r*9/orientY h)
    · unfold orientB;field_simp
    gen_mem
  have hy' : orientY h∈A := by unfold orientY Axis.mob;gen_mem
  have hb' : orientB h z t r∈A := by unfold orientB;gen_mem
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    intro x hx
    rcases (show x=h ∨ x=Axis.vand z t r from hx) with rfl|rfl <;> assumption
  · apply adjoin_le_iff.mpr
    intro x hx
    rcases (show x=orientY h ∨ x=orientB h z t r from hx) with rfl|rfl <;> assumption

theorem twist_point :
    let l := emb m/16
    let x := Xt (emb m) h
    let y := Yt (emb m) h z t r
    y^2=x*(x+l)*(x+l^2) ∧ Axis.psi l (x/l)=0 := by
  have hm : emb m≠0 := by simpa using T.hm
  have hm' : emb m≠16 := by rw [map_intCast];exact_mod_cast T.hm'
  have hh := (dirs_mem _ _).mp T.hd
  have he := Axis.quotient_sqrt hm hm' hh T.labels.1 T.labels.2.1 T.labels.2.2 T.hzt T.hzr T.htr
  have hp := (Axis.map_direction hm hm' hh).1
  dsimp only [Xt,Yt] at *
  constructor
  · rw [mul_pow,he];ring
  · rw [mul_div_cancel_left₀ _ (Axis.l_nonzero hm)]
    exact hp

theorem torsion_field : oriented h z t r=torsionField (emb m) h z t r := by
  let A := oriented h z t r
  let B := torsionField (emb m) h z t r
  have hm : emb m≠0 := by simpa using T.hm
  have hm' : emb m≠16 := by rw [map_intCast];exact_mod_cast T.hm'
  have hh := (dirs_mem _ _).mp T.hd
  have ho := (Axis.character hm hm' hh).1
  have ha : h∈A := (h0 h z t r).property
  have hv : Axis.vand z t r∈A := subset_adjoin ℚ _ (by simp)
  have hmA : emb m∈A := A.algebraMap_mem _
  have hmB : emb m∈B := B.algebraMap_mem _
  have hx : Xt (emb m) h∈B := subset_adjoin ℚ _ (by simp)
  have hy : Yt (emb m) h z t r∈B := subset_adjoin ℚ _ (by simp)
  have h1 : Axis.xLabel h∈B := by
    apply replace_mem (y:=Xt (emb m) h/(emb m/16))
    · unfold Xt;rw [mul_div_cancel_left₀ _ (Axis.l_nonzero hm)]
    gen_mem
  have hB : h∈B := by
    apply replace_mem (Axis.map_direction hm hm' hh).2.symm
    unfold Axis.hLabel Axis.mob Axis.xw
    gen_mem
  have hv' : Axis.vand z t r∈B := by
    apply replace_mem (y:=Yt (emb m) h z t r/(emb m/16)/Axis.orient (Axis.mob h))
    · unfold Yt;rw [mul_div_cancel_left₀ _ (Axis.l_nonzero hm),mul_div_cancel_right₀ _ ho]
    unfold Axis.orient Axis.mob
    gen_mem
  have hx' : Xt (emb m) h∈A := by unfold Xt Axis.xLabel Axis.wx Axis.mob;gen_mem
  have hy' : Yt (emb m) h z t r∈A := by unfold Yt Axis.orient Axis.mob;gen_mem
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    intro x hx
    rcases (show x=h ∨ x=Axis.vand z t r from hx) with rfl|rfl <;> assumption
  · apply adjoin_le_iff.mpr
    intro x hx
    rcases (show x=Xt (emb m) h ∨ x=Yt (emb m) h z t r from hx) with rfl|rfl <;> assumption

end Triple
end
end CoverPlane
