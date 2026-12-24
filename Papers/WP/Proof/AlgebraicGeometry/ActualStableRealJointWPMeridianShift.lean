import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianRadius

/-! Continuous homeomorphisms for simultaneous changes of the meridian radius and argument. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open WP.Topology.PlanarJordanBridge
local notation "Strip" => Ioo (0 : ℝ) (3 / 4)
local notation "S" => (ℝ × ℝ)
variable {r t : ℝ}

def dilation (a b : ℝ) (z : ℂ) := gain a b ‖z‖ • z

theorem dilation_inverse {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (z : ℂ) :
    dilation b a (dilation a b z) = z := by
  unfold dilation
  rw [norm_smul,Real.norm_of_nonneg (gain_pos ha hb _).le,smul_smul,gain_inverse ha hb,one_smul]

theorem dilation_continuous {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {v : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hv : Continuous v)
    (h : ∀ x, a x ∈ Ioo 0 1) : Continuous fun x => dilation (a x) (b x) (v x) :=
  (gain_continuous ha hb hv.norm h).smul hv

theorem pivot : (2 / 3 : ℝ) ∈ Ioo 0 1 := by norm_num
theorem target (h : r ∈ Strip) : 4 / 3 * r ∈ Ioo 0 1 :=
  ⟨by linarith [h.1],by linarith [h.2]⟩

def radial (r : ℝ) := dilation (2/3) (4/3 * r)
def reverseRadial (r : ℝ) := dilation (4/3 * r) (2/3)

def scale (hr : r ∈ Strip) : ℂ ≃ₜ ℂ where
  toFun := radial r
  invFun := reverseRadial r
  left_inv := dilation_inverse pivot (target hr)
  right_inv := dilation_inverse (target hr) pivot
  continuous_toFun := dilation_continuous continuous_const continuous_const continuous_id
    (fun _ => pivot)
  continuous_invFun := dilation_continuous continuous_const continuous_const continuous_id
    (fun _ => target hr)

theorem radial_outer (r : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) : radial r z = z := by
  rw [radial,dilation,gain_large pivot _ hz,one_smul]

theorem radial_inner (r : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 2 / 3) :
    radial r z = (2*r : ℝ) • z := by
  rw [radial,dilation,gain_small pivot _ hz]
  congr 1
  ring

def position (s : S) := (s.1 : ℂ) * (circleParam s.2 : ℂ)

def shift (s : S) (z : ℂ) := spin s.2 (radial s.1 z)
def unshift (s : S) (z : ℂ) := reverseRadial s.1 (spin (-s.2) z)

def move (s : S) (h : s.1 ∈ Strip) : ℂ ≃ₜ ℂ := (scale h).trans (rotate s.2)

theorem shift_outer (s : S) {z : ℂ} (hz : 1 ≤ ‖z‖) : shift s z = z := by
  rw [shift, radial_outer _ hz, spin_outer _ hz]

theorem shift_continuous : Continuous fun p : S × ℂ => shift p.1 p.2 :=
  spin_continuous.comp ((continuous_snd.comp continuous_fst).prodMk
    (dilation_continuous continuous_const
      (continuous_const.mul (continuous_fst.comp continuous_fst))
      continuous_snd (fun _ => pivot)))

theorem unshift_continuous {X : Type*} [TopologicalSpace X] {s : X → S} {v : X → ℂ}
    (hs : Continuous s) (hv : Continuous v) (h : ∀ x, (s x).1 ∈ Strip) :
    Continuous fun x => unshift (s x) (v x) :=
  dilation_continuous (continuous_const.mul hs.fst) continuous_const
    (spin_continuous.comp (hs.snd.neg.prodMk hv)) (fun x => target (h x))

theorem shift_unshift {s : S} (h : s.1 ∈ Strip) (z : ℂ) :
    shift s (unshift s z) = z := (move s h).apply_symm_apply z

theorem unshift_shift {s : S} (h : s.1 ∈ Strip) (z : ℂ) :
    unshift s (shift s z) = z := (move s h).symm_apply_apply z

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
