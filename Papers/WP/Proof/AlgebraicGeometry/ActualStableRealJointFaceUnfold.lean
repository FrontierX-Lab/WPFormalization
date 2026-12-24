import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceCount

/-! Unfold a finite collection of compactly weighted pants charts. -/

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

def part (w : Z → ℝ≥0∞) (j : J) (z : Z) :=
  w z * factor S D w ((read S D j).symm z)

def approx (w : Z → ℝ≥0∞) := ∑ j, ∫⁻ z, part S D w j z ∂m

theorem part_le (w : Z → ℝ≥0∞) (j : J) (z : Z) : part S D w j z ≤ w z :=
  mul_le_of_le_one_right' (factor_le S D w _)

theorem measurable_part {w : Z → ℝ≥0∞} (h : Measurable w) (j : J) :
    Measurable (part S D w j) :=
  h.mul ((measurable_factor S D h).comp (read S D j).symm.measurable)

theorem unfold_count {w : Z → ℝ≥0∞} (h : Measurable w)
    {σ : S.Q → S.X} (hσ : Measurable σ) (he : RightInverse σ S.proj)
    {f : S.X → ℝ≥0∞} (hf : Measurable f) (hi : ∀ (a : S.G) x, f (a • x) = f x) :
    (∫⁻ q, count S D w (σ q) * f (σ q) ∂S.ν) =
      ∑ j, ∫⁻ z, w z * f ((read S D j).symm z) ∂m := by
  have hm (j : J) : Measurable (fun x => w (read S D j x) * f x) :=
    (h.comp (read S D j).measurable).mul hf
  have hu (j : J) : Measurable (fun q => ∑' a : S.G, w (read S D j (a • σ q)) * f (a • σ q)) :=
    Measurable.tsum (fun a => (hm j).comp ((S.preserving a).measurable.comp hσ))
  have hr (q) : count S D w (σ q) * f (σ q) =
      ∑ j, ∑' a : S.G, w (read S D j (a • σ q)) * f (a • σ q) := by
    simp only [count,Finset.sum_mul,hi,ENNReal.tsum_mul_right]
  simp_rw [hr]
  rw [lintegral_finsetSum _ (fun j _ => hu j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₀ := measuredOrbitCharts_lintegral_group_sum S.μ S.ν S.proj σ S.measurable_proj
    hσ he S.orbit S.preserving S.measured _ (hm j)
  rw [h₀,← (preserving S D j).lintegral_comp (f := fun z => w z * f ((read S D j).symm z))
    (h.mul (hf.comp (read S D j).symm.measurable))]
  simp only [Homeomorph.symm_apply_apply]

theorem integral_count {w : Z → ℝ≥0∞} (h : Measurable w)
    {σ : S.Q → S.X} (hσ : Measurable σ) (he : RightInverse σ S.proj) :
    (∫⁻ q, count S D w (σ q) ∂S.ν) = Fintype.card J * ∫⁻ z, w z ∂m := by
  simpa only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    unfold_count S D h hσ he (f := fun _ => 1) measurable_const (fun _ _ => rfl)

theorem integral_approx {w : Z → ℝ≥0∞} (h : Measurable w)
    {σ : S.Q → S.X} (hσ : Measurable σ) (he : RightInverse σ S.proj) :
    (∫⁻ q, count S D w (σ q) * factor S D w (σ q) ∂S.ν) = approx S D w :=
  unfold_count S D h hσ he (measurable_factor S D h)
    (fun a x => by rw [factor,count_smul]; rfl)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
