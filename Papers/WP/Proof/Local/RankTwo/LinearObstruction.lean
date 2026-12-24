import Mathlib

/-! The paper's rank-two peripheral H1 obstruction. The geometric dictionary
must later identify these coordinates with the SAME actual subgroup's
rational homology and its three actual end classes. No such dictionary or
final common-carrier assertion is a field here. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.RankTwo

def det (u v : ℚ × ℚ) : ℚ := u.1*v.2-u.2*v.1

/-- The three unoriented boundary lines of a pair of pants, in an actual
boundary-normalized H1 basis. Arbitrary powers are retained. -/
def PantsPeripheral (x : ℚ × ℚ) : Prop := x.1=0 ∨ x.2=0 ∨ x.1=x.2

theorem det_sum_sub (u v : ℚ × ℚ) : det (u+v) (u-v) = -2*det u v := by
  rcases u with ⟨u₁,u₂⟩
  rcases v with ⟨v₁,v₂⟩
  dsimp [det]
  ring

/-- Both products cannot be peripheral when their original H1 vectors are
independent. Zero vectors and all integer peripheral powers are included in
the predicate; no primitive-product premise is smuggled in. -/
theorem pants_four_peripheral_impossible (u v : ℚ × ℚ) (hdet : det u v ≠ 0)
    (hu : PantsPeripheral u) (hv : PantsPeripheral v)
    (hplus : PantsPeripheral (u+v)) (hminus : PantsPeripheral (u-v)) : False := by
  rcases u with ⟨u₁,u₂⟩
  rcases v with ⟨v₁,v₂⟩
  dsimp [det, PantsPeripheral] at *
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
    rcases hplus with hp | hp | hp <;> rcases hminus with hm | hm | hm
  all_goals subst_vars
  all_goals grind

/-- The group products in the geometric argument really are nonidentity. -/
theorem noncommuting_products_ne_one {G : Type*} [Group G] (u v : G) (h : ¬Commute u v) :
    u*v ≠ 1 ∧ u*v⁻¹ ≠ 1 := by
  constructor
  · intro he
    apply h
    rw [mul_eq_one_iff_eq_inv.mp he]
    exact (Commute.refl v).inv_left
  · intro he
    have huv : u = v := mul_inv_eq_one.mp he
    apply h
    rw [huv]

end WP.V5.Local.RankTwo
