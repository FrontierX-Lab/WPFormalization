import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

noncomputable section
namespace WP.Analysis.PainleveCutoff

/-- Actual real coordinate truncation to [-R,R]. -/
def realClamp (R x : ℝ) : ℝ := max (-R) (min R x)

theorem realClamp_lipschitz (R : ℝ) : LipschitzWith 1 (realClamp R) :=
  (LipschitzWith.id.const_min R).const_max (-R)

theorem realClamp_abs_le {R : ℝ} (hR : 0≤R) (x : ℝ) : |realClamp R x|≤R := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem realClamp_eq {R x : ℝ} (hx : |x|≤R) : realClamp R x=x := by
  rw [abs_le] at hx
  simp only [realClamp,min_eq_right hx.2,max_eq_right hx.1]

/-- Complex coordinate truncation; it equals the original value on the closed
norm ball and is globally Lipschitz. -/
def complexClamp (R : ℝ) (z : ℂ) : ℂ := ⟨realClamp R z.re,realClamp R z.im⟩

theorem complexClamp_norm_le {R : ℝ} (hR : 0≤R) (z : ℂ) : ‖complexClamp R z‖≤2*R := by
  have h := Complex.norm_le_abs_re_add_abs_im (complexClamp R z)
  exact h.trans (by dsimp [complexClamp]; linarith [realClamp_abs_le hR z.re,realClamp_abs_le hR z.im])

theorem complexClamp_eq {R : ℝ} {z : ℂ} (hz : ‖z‖≤R) : complexClamp R z=z := by
  apply Complex.ext
  · exact realClamp_eq ((Complex.abs_re_le_norm z).trans hz)
  · exact realClamp_eq ((Complex.abs_im_le_norm z).trans hz)

theorem complexClamp_lipschitz (R : ℝ) : LipschitzWith 2 (complexClamp R) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hRe := (realClamp_lipschitz R).dist_le_mul z.re w.re
  have hIm := (realClamp_lipschitz R).dist_le_mul z.im w.im
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hRe hIm
  have hR := Complex.abs_re_le_norm (z-w)
  have hI := Complex.abs_im_le_norm (z-w)
  have hN := Complex.norm_le_abs_re_add_abs_im (complexClamp R z-complexClamp R w)
  simp only [complexClamp,Complex.sub_re,Complex.sub_im] at hN hR hI
  simp only [dist_eq_norm,NNReal.coe_ofNat,complexClamp]
  linarith

/-- Actual coordinatewise truncation of the two complex PI state coordinates. -/
def stateClamp (R : ℝ) (w : ℂ × ℂ) : ℂ × ℂ := (complexClamp R w.1,complexClamp R w.2)

theorem stateClamp_norm_le {R : ℝ} (hR : 0≤R) (w : ℂ × ℂ) : ‖stateClamp R w‖≤2*R := by
  rw [stateClamp,Prod.norm_def,max_le_iff]
  exact ⟨complexClamp_norm_le hR w.1,complexClamp_norm_le hR w.2⟩

theorem stateClamp_eq {R : ℝ} {w : ℂ × ℂ} (hw : ‖w‖≤R) : stateClamp R w=w := by
  rw [Prod.norm_def,max_le_iff] at hw
  simp only [stateClamp,complexClamp_eq hw.1,complexClamp_eq hw.2,Prod.mk.eta]

theorem stateClamp_lipschitz (R : ℝ) : LipschitzWith 2 (stateClamp R) := by
  have h₁ := (complexClamp_lipschitz R).comp (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : ℂ × ℂ → ℂ))
  have h₂ := (complexClamp_lipschitz R).comp (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : ℂ × ℂ → ℂ))
  convert h₁.prodMk h₂ using 1
  · norm_num
  · funext w
    rfl

end WP.Analysis.PainleveCutoff
