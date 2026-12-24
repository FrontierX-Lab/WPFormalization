import Papers.WP.Proof.Local.MarkedSignedIntegral
import Papers.WP.Proof.Local.MarkedHeightJoint
import Papers.WP.Proof.Local.MarkedSignedCoupling

/-! Fourier error for the joint height and actual contour labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open WP.V5.Brownian.TangentCoding
local instance jointProductSpace : MeasurableSpace C(I, ℝ) := borel _
local instance jointProductBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

variable {k : ℕ} (s x : Fin k → I) (d b : Fin k → ℝ)

def physicalTest (N : ℕ) (t : FiniteTree) : ℂ :=
  linearTest s d (finiteNormalizedContourHeight t) * signedPhase b x (signedValue N t)

def arityTest (N : ℕ) (t : FiniteTree) : ℂ :=
  linearTest s d (originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t) *
    rankPhase b x N t

theorem physicalTest_norm (N : ℕ) (t : FiniteTree) : ‖physicalTest s x d b N t‖ ≤ 1 := by
  rw [physicalTest,norm_mul,linearTest_norm,signedPhase_norm,one_mul]

theorem arityTest_norm (N : ℕ) (t : FiniteTree) : ‖arityTest s x d b N t‖ ≤ 1 := by
  rw [arityTest,norm_mul,linearTest_norm,rankPhase_norm,one_mul]

theorem physicalTest_measurable (N : ℕ) : Measurable (physicalTest s x d b N) :=
  ((continuous_linearTest s d).measurable.comp measurable_finiteNormalizedContourHeight).mul
    (measurable_signedPhase_value b x N)

theorem arityTest_measurable (N : ℕ) : Measurable (arityTest s x d b N) :=
  ((continuous_linearTest s d).measurable.comp
    ((continuous_const_smul _).measurable.comp measurable_originalOrdinaryTreeArityPath)).mul
      (measurable_rankPhase b x N)

def heightError (a : ℝ) := {t | a ≤ dist (finiteNormalizedContourHeight t)
  (originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t)}

theorem physicalTest_error {N : ℕ} {r a : ℝ} {t : FiniteTree}
    (ht : t ∉ heightError a ∪ (signedGood N r a)ᶜ) :
    ‖physicalTest s x d b N t - arityTest s x d b N t‖ ≤
      ((∑ j, |d j|) + ∑ j, |b j|) * a := by
  let H := finiteNormalizedContourHeight t
  let A := originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t
  have hH : dist H A < a := lt_of_not_ge fun h => ht (Or.inl h)
  have hh : ‖linearTest s d H - linearTest s d A‖ ≤ (∑ j, |d j|) * a := by
    apply signedPhase_bound d s (F := H) (G := A)
    intro y
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist y).trans hH.le
  have hg : t ∈ signedGood N r a := by by_contra h; exact ht (Or.inr h)
  have hl := signedPhase_bound b x hg.1
  rw [signedPhase_eq] at hl
  rw [physicalTest,arityTest,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (linearTest s d A *
    signedPhase b x (signedValue N t)) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul,norm_mul,signedPhase_norm,mul_one]
    exact hh
  rw [← mul_sub,norm_mul,linearTest_norm,one_mul]
  exact hl

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
