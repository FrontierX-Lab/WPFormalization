import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceTrim

/-! Uniform approximation of orbifold mass by normalized compact weights. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading

variable {J : Type} [Fintype J] (S : Fixed) (D : J → S.Decomposition)

local notation "Z" => PositiveFNDomain S.g S.n
local notation "m" => positiveCoordinateMeasure S.g S.n

def Covered (B : ℝ) : Prop :=
  ∀ x : S.X, ∃ (j : J) (a : S.G), read S D j (a • x) ∈ box S.g S.n B

theorem count_bounds (t : Trim S.g S.n) (x : S.X) :
    count S D t.w x * factor S D t.w x = min 1 (count S D t.w x) := by
  let c := count S D t.w x
  change c * (max 1 c)⁻¹ = min 1 c
  rcases le_total c 1 with h|h
  · rw [max_eq_left h,min_eq_right h,inv_one,mul_one]
  rw [max_eq_right h,min_eq_left h]
  exact ENNReal.mul_inv_cancel (zero_lt_one.trans_le h).ne'
    (count_finite S D t.bound t.compact t.inside x)

theorem approx_bounds {B : ℝ} (hc : Covered S D B) (t : Trim S.g S.n) (e : Z → ℝ≥0∞)
    (he : Measurable e) (hbox : ∀ z ∈ box S.g S.n B, 1 ≤ t.w z + e z) :
    approx S D t.w ≤ S.ν univ ∧ S.ν univ ≤ approx S D t.w + Fintype.card J * ∫⁻ z, e z ∂m := by
  obtain ⟨σ,hσ,hid⟩ := S.section_exists
  have hcount : Measurable (fun q => count S D e (σ q)) := (measurable_count S D he).comp hσ
  rw [← integral_approx S D t.continuous.measurable hσ hid,
    ← integral_count S D he hσ hid,← lintegral_add_right _ hcount,
    ← setLIntegral_one (μ := S.ν) univ,Measure.restrict_univ]
  refine ⟨lintegral_mono (fun q => ?_),lintegral_mono (fun q => ?_)⟩
  · rw [count_bounds S D t]
    exact min_le_left _ _
  rw [count_bounds S D t]
  rcases le_total 1 (count S D t.w (σ q)) with h|h
  · rw [min_eq_left h]
    exact le_add_right le_rfl
  rw [min_eq_right h]
  obtain ⟨j,a,ha⟩ := hc (σ q)
  have hn (w : Z → ℝ≥0∞) : w (read S D j (a • σ q)) ≤ count S D w (σ q) := by
    exact (ENNReal.le_tsum (f := fun b : S.G => w (read S D j (b • σ q))) a).trans
      (Finset.single_le_sum (f := fun k => ∑' b : S.G, w (read S D k (b • σ q)))
        (fun _ _ => bot_le) (Finset.mem_univ j))
  exact (hbox _ ha).trans (add_le_add (hn t.w) (hn e))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
