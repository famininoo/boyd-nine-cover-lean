import BoydCover.BoydK2
import Mathlib.Tactic.LinearCombination

/-!
The formula works over any field. The explicit arguments exclude the
finitely many points where one of the functions has a zero or a pole.
-/

noncomputable section
namespace BoydK2
variable {F : Type*} [Field F]

def alpha (u x y : F) : K₂ F :=
  symb ((x+u^2)/y) ((u-y/(x+1))/(u+y/(x+1))) +
  symb (-1) ((u*(x+1)+y)/(x+u))

def beta (u x y : F) : K₂ F := symb (u/x) (u/(u+y/(x+1)))

theorem basic_ratio {z u : F} (hu : u ≠ 0) (hz : z ≠ 0)
    (hm : u-z ≠ 0) (hp : u+z ≠ 0) :
    symb (z/u) ((u-z)/(u+z)) = -symb (-1) (1+z/u) := by
  have hneg : 1-z/u = (u-z)/u := by field_simp
  have hpos : 1+z/u = (u+z)/u := by field_simp
  have h₁ : 1-z/u ≠ 0 := by rw [hneg]; exact div_ne_zero hm hu
  have h₂ : 1+z/u ≠ 0 := by rw [hpos]; exact div_ne_zero hp hu
  have h : (u-z)/(u+z) = (1-z/u)/(1+z/u) := by
    rw [hneg, hpos]
    field_simp
  rw [h, div_right _ h₁ h₂, steinberg, zero_sub, signed_steinberg _ (div_ne_zero hz hu)]

theorem ratio_product {x u : F} (hu : u ≠ 0) (hx : x ≠ 0)
    (hm : u-x ≠ 0) (hp : u+x ≠ 0) :
    symb (u/x) (u^2-x^2) =
      symb (u/x) u + symb (u/x) u - symb (-1) (1+x/u) := by
  have h₁ : 1-x/u ≠ 0 := by
    rw [show 1-x/u = (u-x)/u by field_simp]
    exact div_ne_zero hm hu
  have h₂ : 1+x/u ≠ 0 := by
    rw [show 1+x/u = (u+x)/u by field_simp]
    exact div_ne_zero hp hu
  have inv (a : F) : symb (u/x) a = -symb (x/u) a := by
    rw [div_left _ hu hx, div_left _ hx hu, neg_sub]
  have h : u^2-x^2 = u^2 * ((1-x/u)*(1+x/u)) := by field_simp; ring
  rw [h, mul_right _ (pow_ne_zero _ hu) (mul_ne_zero h₁ h₂), sq_right _ _ hu,
      mul_right _ h₁ h₂, inv (1-x/u), inv (1+x/u), steinberg,
      signed_steinberg _ (div_ne_zero hx hu)]
  abel

theorem legendre_identity {u x y : F} (hu : u ≠ 0) (hy : y ≠ 0)
    (hxy : y^2 = x*(x+1)*(x+u^2)) (hsep : x^2 ≠ u^2) :
    alpha u x y = 2 • beta u x y - symb u (x+1) := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hxy
    exact pow_ne_zero 2 hy hxy
  have hX : x+1 ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at hxy
    exact pow_ne_zero 2 hy hxy
  have hm : u-x ≠ 0 := by
    intro h
    exact hsep (congrArg (fun a : F => a^2) (sub_eq_zero.mp h).symm)
  have hp : u+x ≠ 0 := by
    intro h
    apply hsep
    rw [eq_neg_of_add_eq_zero_right h, neg_sq]
  have hpu : x+u ≠ 0 := by rw [add_comm]; exact hp
  let z := y/(x+1)
  have hz : z ≠ 0 := div_ne_zero hy hX
  have eqv : (x+u^2)/y = z/x := by
    dsimp [z]
    field_simp
    linear_combination -hxy
  have eqw : (u-z)*(u+z) = (u^2-x^2)/(x+1) := by
    dsimp [z]
    field_simp
    linear_combination -hxy
  have hdiff : u^2-x^2 ≠ 0 := sub_ne_zero.mpr hsep.symm
  have hzz : (u-z)*(u+z) ≠ 0 := by rw [eqw]; exact div_ne_zero hdiff hX
  have hzm : u-z ≠ 0 := left_ne_zero_of_mul hzz
  have hzp : u+z ≠ 0 := right_ne_zero_of_mul hzz
  let w := (u-z)/(u+z)
  have hw : w = (u^2-x^2)/((x+1)*(u+z)^2) := by
    rw [← div_div, ← eqw]
    dsimp [w]
    field_simp
  have hfirst : symb (z/x) w =
      symb (u/x) w - symb (-1) (1+z/u) := by
    rw [show z/x = (u/x)*(z/u) by field_simp,
        mul_left _ (div_ne_zero hu hx) (div_ne_zero hz hu), basic_ratio hu hz hzm hzp]
    abel
  have h₁ : 1+z/u ≠ 0 := by
    rw [show 1+z/u = (u+z)/u by field_simp]
    exact div_ne_zero hzp hu
  have h₂ : 1+x/u ≠ 0 := by
    rw [show 1+x/u = (u+x)/u by field_simp]
    exact div_ne_zero hp hu
  have hh : (u*(x+1)+y)/(x+u) = ((x+1)*(1+z/u))/(1+x/u) := by
    rw [show 1+x/u = (x+u)/u by field_simp; ring]
    dsimp [z]
    field_simp
  have hx' : symb x (x+1) = symb (-1) (x+1) := by
    rw [add_comm x, signed_steinberg _ hx]
  unfold alpha beta
  rw [eqv, hh, div_right _ (mul_ne_zero hX h₁) h₂, mul_right _ hX h₁]
  change symb (z/x) w + _ = 2 • symb (u/x) (u/(u+z)) - _
  rw [hfirst, hw, div_right _ hdiff (mul_ne_zero hX (pow_ne_zero 2 hzp)),
      mul_right _ hX (pow_ne_zero 2 hzp), sq_right _ _ hzp,
      ratio_product hu hx hm hp, div_left (x+1) hu hx, hx', div_right _ hu hzp,
      two_smul]
  apply sub_eq_zero.mp
  calc
    _ = (symb (-1) (x+1) + symb (-1) (x+1)) -
        (symb (-1) (1+x/u) + symb (-1) (1+x/u)) := by abel
    _ = 0 := by rw [negative_one_2torsion, negative_one_2torsion, sub_zero]


end BoydK2
