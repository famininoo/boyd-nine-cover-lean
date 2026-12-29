import BoydCover.Conic
import BoydCover.Squares
import BoydCover.ThueCertificate

/-! Solving the discriminant-81 Thue equation of right-hand side one. -/
namespace CubicThue

open BoydBelyi

def Reduced (x y : ℤ) :=
  ((x:ZMod 4)=1 ∧ (y:ZMod 4)=0) ∨ ((x:ZMod 4)=2 ∧ (y:ZMod 4)=1)

lemma rotated {x y : ℤ} (h : cubic x y=1) :
    Reduced x y ∨ Reduced y (-x-y) ∨ Reduced (-x-y) x := by
  have he := congrArg (fun t : ℤ => (t:ZMod 4)) h
  unfold cubic at he
  unfold Reduced
  push_cast at he ⊢
  have hh : ∀ u v : ZMod 4, u^3-3*u*v^2-v^3=1 →
      ((u=1 ∧ v=0) ∨ (u=2 ∧ v=1)) ∨
      ((v=1 ∧ -u-v=0) ∨ (v=2 ∧ -u-v=1)) ∨
      ((-u-v=1 ∧ u=0) ∨ (-u-v=2 ∧ u=1)) := by decide
  exact hh _ _ he

lemma pair {x y : ℤ} (h : cubic x y=1) (hr : Reduced x y) :
    (x=1 ∧ y=0) ∨ (x=2 ∧ y=1) := by
  have hn : (beta x (-y) 0).norm=1 := by
    rw [norm_eq];unfold N;unfold cubic at h;linear_combination h
  let t : CU := ⟨beta x (-y) 0,hn⟩
  have hg : t.good := by
    refine ⟨rfl,?_⟩
    dsimp only [t,beta]
    rw [Int.cast_neg]
    rcases hr with ⟨hx,hy⟩|⟨hx,hy⟩
    · left;rw [hx,hy];decide
    · right;rw [hx,hy];decide
  obtain ⟨⟨⟨u,v,w⟩,hn'⟩,hs⟩ := CU.square_of_good hg
  have he := congrArg CU.val hs
  rw [sq,CU.mul_val] at he
  have ha := congrArg C.a he
  have hb := congrArg C.b he
  have hc := congrArg C.c he
  simp only [t,beta,C.mul_a,C.mul_b,C.mul_c] at ha hb hc
  have hc' : v^2+2*u*w+3*w^2=0 := by linear_combination hc
  rcases classify_cone (u:=u) (v:=v) (w:=w) hn' hc' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num at ha hb <;> omega

theorem solve_one (x y : ℤ) :
    cubic x y=1 ↔ (x=1 ∧ y=0) ∨ (x=0 ∧ y= -1) ∨ (x= -1 ∧ y=1) ∨
      (x=2 ∧ y=1) ∨ (x=1 ∧ y= -3) ∨ (x= -3 ∧ y=2) := by
  constructor
  · intro h
    rcases rotated h with h1|h2|h3
    · have hh := pair h h1;omega
    · have h' : cubic y (-x-y)=1 := by unfold cubic at *;linear_combination h
      have hh := pair h' h2;omega
    · have h' : cubic (-x-y) x=1 := by unfold cubic at *;linear_combination h
      have hh := pair h' h3;omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

end CubicThue
