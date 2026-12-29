import BoydCover.Incidence
import BoydCover.Isogeny

/-! Direction labels, the Legendre 3-division polynomial and the sign
character on a three-element quotient. -/
namespace CoverPlane.Axis
variable {F : Type*} [Field F] [CharZero F]

def mob (h : F) := (2-h)/(1+h)
def wx (w : F) := w^2/(4*(w+1))
def xw (l x : F) := (l-x^2)/(x*(x+1))
def wl (w : F) := w^3*(w+4)/(16*(w+1))
def psi (l x : F) := 3*x^4+4*(1+l)*x^3+6*l*x^2-l^2
def orient (w : F) := w^3*(w+2)^2/(576*(w+1))

variable {h w l x m : F}

omit [CharZero F] in
lemma nonpole (hh : h≠ -1) : 1+h≠0 := fun he => hh (eq_neg_of_add_eq_zero_right he)
lemma no_mob_pole (hh : h≠ -1) : mob h≠ -1 := by
  unfold mob
  intro he
  have hh' := (div_eq_iff (nonpole hh)).mp he
  apply (show (3:F)≠0 by norm_num)
  linear_combination hh'

lemma invol (hh : h≠ -1) : mob (mob h)=h := by
  unfold mob
  apply (div_eq_iff (nonpole (no_mob_pole hh))).mpr
  have := nonpole hh
  unfold mob
  field_simp
  ring

lemma quarter (he : dir m h=0) : mob h^3*(mob h+4)=m*(mob h+1) := by
  have hh : h≠ -1 := by intro h0;rw [h0] at he;norm_num [dir,A] at he
  have := nonpole hh
  unfold mob
  unfold dir A at he
  field_simp
  linear_combination -3*he

lemma ret (hw : w^3*(w+4)=m*(w+1)) : dir m (mob w)=0 := by
  have hh : w≠ -1 := by intro h0;rw [h0] at hw;norm_num at hw
  have := nonpole hh
  unfold mob dir A
  field_simp
  linear_combination -27*hw

lemma inverse_psi (h0 : l≠0) (h1 : l≠1) (he : psi l x=0) :
    xw l x ^3*(xw l x+4)=16*l*(xw l x+1) ∧ wx (xw l x)=x := by
  have hx : x≠0 := by intro h;rw [h] at he;apply h0;simpa [psi] using he
  have hx' : x+1≠0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h] at he
    apply h1
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp
    unfold psi at he;linear_combination -he
  let t := xw l x
  have htx : t*x*(x+1)=l-x^2 := by
    rw [mul_assoc];exact div_mul_cancel₀ _ (mul_ne_zero hx hx')
  have ht : t^2=4*x*(t+1) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hx hx'))
    rw [show (x*(x+1))^2*t^2=(t*x*(x+1))^2 by ring,htx]
    unfold psi at he
    linear_combination -he-4*x^2*(x+1)*htx
  have ht' : t+1≠0 := by
    intro hh
    rw [eq_neg_of_add_eq_zero_left hh] at ht
    norm_num at ht
  have hu : 4*l=x*t*(t+4) := by linear_combination -4*htx-x*ht
  refine ⟨?_,(div_eq_iff (mul_ne_zero (by norm_num : (4:F)≠0) ht')).mpr ?_⟩
  · change t^3*(t+4)=16*l*(t+1)
    linear_combination -4*(t+1)*hu+t*(t+4)*ht
  · change t^2=x*(4*(t+1))
    linear_combination ht

lemma direct (hw : w^3*(w+4)=16*l*(w+1)) (h0 : l≠0) (h1 : l≠1) :
    psi l (wx w)=0 ∧ xw l (wx w)=w := by
  have hw1 : w+1≠0 := by intro hh;rw [eq_neg_of_add_eq_zero_left hh] at hw;norm_num at hw
  have hw0 : w≠0 := by intro hh;rw [hh] at hw;apply h0;linear_combination -hw/16
  have hw2 : w+2≠0 := by
    intro hh;rw [eq_neg_of_add_eq_zero_left hh] at hw;apply h1;linear_combination hw/16
  have hl : l=wl w := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (16:F)≠0) hw1)).mpr
    linear_combination -hw
  have hx : wx w+1=(w+2)^2/(4*(w+1)) := by unfold wx;field_simp;ring
  have hxn : wx w+1≠0 := by
    rw [hx];exact div_ne_zero (pow_ne_zero _ hw2) (mul_ne_zero (by norm_num) hw1)
  have hxn' : wx w≠0 := div_ne_zero (pow_ne_zero _ hw0) (mul_ne_zero (by norm_num) hw1)
  rw [hl]
  constructor
  · unfold psi wl wx
    field_simp;ring
  · apply (div_eq_iff (mul_ne_zero hxn' hxn)).mpr
    unfold wl wx;field_simp;ring

def xLabel (h : F) := wx (mob h)
def hLabel (m x : F) := mob (xw (m/16) x)

lemma l_nonzero (hm : m≠0) : m/16≠0 := div_ne_zero hm (by norm_num)
lemma l_ne_one (hm' : m≠16) : m/16≠1 := by
  intro h;apply hm';linear_combination 16*h

theorem map_direction (hm : m≠0) (hm' : m≠16) (hh : dir m h=0) :
    psi (m/16) (xLabel h)=0 ∧ hLabel m (xLabel h)=h := by
  have he : mob h^3*(mob h+4)=16*(m/16)*(mob h+1) := by linear_combination quarter hh
  obtain ⟨h1,h2⟩ := direct he (l_nonzero hm) (l_ne_one hm')
  unfold xLabel hLabel
  rw [h2,invol (dir_constraints hm hm' hh).1]
  exact ⟨h1,rfl⟩

theorem map_axes (hm : m≠0) (hm' : m≠16) (hx : psi (m/16) x=0) :
    dir m (hLabel m x)=0 ∧ xLabel (hLabel m x)=x := by
  obtain ⟨h1,h2⟩ := inverse_psi (l_nonzero hm) (l_ne_one hm') hx
  have hh : xw (m/16) x≠ -1 := by intro he;rw [he] at h1;norm_num at h1
  unfold xLabel hLabel
  rw [invol hh,h2]
  exact ⟨ret (by linear_combination h1),rfl⟩

theorem character (hm : m≠0) (hm' : m≠16) (hh : dir m h=0) :
    let l := m/16
    let x := xLabel h
    orient (mob h)≠0 ∧
    l*x*(x+1)*(x+l)=27*(4-h^2)*orient (mob h)^2 := by
  let t := mob h
  have ht := quarter hh
  have h0 : t≠0 := by intro he;change t^3*(t+4)=m*(t+1) at ht;rw [he] at ht;exact hm (by linear_combination -ht)
  have h1 : t+1≠0 := fun he => no_mob_pole (dir_constraints hm hm' hh).1 (eq_neg_of_add_eq_zero_left he)
  have h2 : t+2≠0 := by
    intro he;change t^3*(t+4)=m*(t+1) at ht
    rw [eq_neg_of_add_eq_zero_left he] at ht
    exact hm' (by linear_combination ht)
  have he : m/16=wl t := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (16:F)≠0) h1)).mpr
    change t^3*(t+4)=m*(t+1) at ht
    linear_combination -ht
  change orient t≠0 ∧ m/16*wx t*(wx t+1)*(wx t+m/16)=27*(4-h^2)*orient t^2
  refine ⟨div_ne_zero (mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 2 h2))
    (mul_ne_zero (by norm_num : (576:F)≠0) h1),?_⟩
  have hin : mob t=h := invol (dir_constraints hm hm' hh).1
  rw [he,← hin]
  unfold wl wx orient mob
  rw [add_comm (1:F) t]
  field_simp;ring

end CoverPlane.Axis
