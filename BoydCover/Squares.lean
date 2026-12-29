import BoydCover.Arch

/-! Extracting the cubic square by signed rotation and reduction modulo 4. -/
namespace CubicThue
namespace CU
def U : CU := ⟨⟨0,1,0⟩,rfl⟩
def V : CU := ⟨⟨-1,-1,0⟩,rfl⟩

def good (t : CU) := t.val.c=0 ∧
  ((t.val.a:ZMod 4)=1 ∧ (t.val.b:ZMod 4)=0 ∨ (t.val.a:ZMod 4)=2 ∧ (t.val.b:ZMod 4)= -1)

private lemma bad_square (u v w : ZMod 4) :
    let a := u*u+v*w+w*v
    let b := u*v+v*(u+3*w)+w*(w+3*v)
    let c := u*w+v*v+w*(u+3*w)
    ¬ ((a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c= -1) ∨
       (a= -1 ∧ b= -1 ∧ c=0) ∨ (a= -2 ∧ b= -1 ∧ c=1) ∨
       (a=0 ∧ b= -1 ∧ c= -1) ∨ (a=1 ∧ b=1 ∧ c= -1)) := by
  revert u v w
  decide

def squareBad (t : C) :=
  let a := (t.a:ZMod 4)
  let b := (t.b:ZMod 4)
  let c := (t.c:ZMod 4)
  (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c= -1) ∨
  (a= -1 ∧ b= -1 ∧ c=0) ∨ (a= -2 ∧ b= -1 ∧ c=1) ∨
  (a=0 ∧ b= -1 ∧ c= -1) ∨ (a=1 ∧ b=1 ∧ c= -1)

lemma no_bad (t : CU) : ¬squareBad (t^2).val := by
  rw [sq,mul_val]
  unfold squareBad
  simp only [C.mul_a,C.mul_b,C.mul_c]
  push_cast
  exact bad_square _ _ _

lemma no_product (t : CU) (hg : good t) :
    squareBad (t*U).val ∧ squareBad (t*V).val ∧ squareBad (t*U*V).val := by
  obtain ⟨hc,hg⟩ := hg
  rcases hg with ⟨ha,hb⟩|⟨ha,hb⟩
  all_goals
    unfold squareBad
    simp only [U,V,mul_val,C.mul_a,C.mul_b,C.mul_c,hc]
    push_cast
    rw [ha,hb]
    decide

lemma modtwo (x : CU) (a : ℤ) :
    ∃ y t : CU, x^a=t*y^2 ∧ ((2 ∣ a ∧ t=1) ∨ (¬2 ∣ a ∧ t=x)) := by
  refine ⟨x^(a/2),x^(a%2),?_,?_⟩
  · rw [← zpow_natCast,← zpow_mul,← zpow_add]
    congr 1
    omega
  · rcases Int.emod_two_eq_zero_or_one a with h|h
    · exact .inl ⟨by omega,by rw [h,zpow_zero]⟩
    · exact .inr ⟨by omega,by rw [h,zpow_one]⟩

theorem square_of_good {x : CU} (hx : good x) : ∃ y : CU, y^2=x := by
  obtain ⟨r⟩ := roots_exist
  obtain ⟨a,b,c,hodd,hrel⟩ :=
    (ap r).primitive (fun t => t=1) rfl (fun _ h => square_one h) x U V
  obtain ⟨y,s,ha,hs⟩ := modtwo x a
  obtain ⟨z,t,hb,ht⟩ := modtwo U b
  obtain ⟨w,u,hc,hu⟩ := modtwo V c
  have hgood : good s := by
    rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    · exact hx
  let v := (y*z*w)⁻¹
  have hv : v^2=s*t*u := by
    unfold word at hrel
    rw [ha,hb,hc] at hrel
    dsimp only [v]
    rw [inv_pow]
    apply inv_eq_iff_eq_inv.mpr
    rw [mul_pow,mul_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← hrel]
    ac_rfl
  have hbad := no_bad v
  rw [hv] at hbad
  obtain ⟨h1,h2,h3⟩ := no_product s hgood
  rcases ht with ⟨ht,rfl⟩|⟨ht,rfl⟩ <;> rcases hu with ⟨hu,rfl⟩|⟨hu,rfl⟩
  · rcases hs with ⟨hs,_⟩|⟨_,rfl⟩
    · exact False.elim (hodd ⟨hs,ht,hu⟩)
    · exact ⟨v,by simpa using hv⟩
  · exact False.elim (hbad (by simpa using h2))
  · exact False.elim (hbad (by simpa using h1))
  · exact False.elim (hbad h3)

end CU
end CubicThue
