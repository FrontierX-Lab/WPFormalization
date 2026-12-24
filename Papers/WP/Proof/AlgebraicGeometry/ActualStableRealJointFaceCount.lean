import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAllPants
import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredGroupOrbitUnfolding
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFiniteReferencePantsCatalogue
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceFixedLengthPantsBound

/-! Finite multiplicities of compact weights on genuine marked charts. -/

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

variable {J : Type} (S : Fixed) (D : J → S.Decomposition)

local notation "Z" => PositiveFNDomain S.g S.n
local notation "m" => positiveCoordinateMeasure S.g S.n

def coords (j : J) := calibratedFN (D j) (Fixed.exists_chart (S := S) (D j)).some

abbrev read (j : J) : S.X ≃ₜ Z := (coords S D j).chart

theorem preserving (j : J) : MeasurePreserving (read S D j) S.μ m :=
  Fixed.chart_preserving (S := S) (coords S D j)

theorem finite_hits (j : J) (x : S.X) {K : Set Z} (h : IsCompact K) :
    {a : S.G | read S D j (a • x) ∈ K}.Finite := by
  let _ : ProperlyDiscontinuousSMul S.G S.X :=
    actual_fixed_bordered_marking_properlyDiscontinuous S.F S.M S.hp
  have h₁ : IsCompact ({x} : Set S.X) := isCompact_singleton
  have h₂ := h.image (read S D j).symm.continuous
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := S.G) h₁ h₂).subset ?_
  intro a ha
  exact ⟨a • x,⟨x,mem_singleton _,rfl⟩,_,ha,(read S D j).symm_apply_apply _⟩

variable [Fintype J]

def count (w : Z → ℝ≥0∞) (x : S.X) :=
  ∑ j, ∑' a : S.G, w (read S D j (a • x))

def factor (w : Z → ℝ≥0∞) (x : S.X) := (max 1 (count S D w x))⁻¹

theorem factor_le (w : Z → ℝ≥0∞) (x : S.X) : factor S D w x ≤ 1 :=
  ENNReal.inv_le_one.mpr (le_max_left _ _)

theorem measurable_count {w : Z → ℝ≥0∞} (h : Measurable w) :
    Measurable (count S D w) :=
  Finset.measurable_fun_sum _ fun j _ => Measurable.tsum fun a =>
    h.comp ((read S D j).measurable.comp (S.preserving a).measurable)

theorem measurable_factor {w : Z → ℝ≥0∞} (h : Measurable w) :
    Measurable (factor S D w) := (measurable_const.max (measurable_count S D h)).inv

theorem count_smul (w : Z → ℝ≥0∞) (x : S.X) (a : S.G) :
    count S D w (a • x) = count S D w x := by
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← mul_smul]
  exact (Equiv.mulRight a).tsum_eq (fun b : S.G => w (read S D j (b • x)))

theorem count_finite {w : Z → ℝ≥0∞} (h : ∀ z, w z ≤ 1) {K : Set Z} (hk : IsCompact K)
    (hw : support w ⊆ K) (x : S.X) : count S D w x ≠ ⊤ := by
  apply ne_of_lt
  refine ENNReal.sum_lt_top.mpr fun j _ => ?_
  let s := finite_hits S D j x hk
  rw [tsum_eq_sum (s := s.toFinset) (fun a ha => by
    by_contra h'
    exact ha (s.mem_toFinset.mpr (hw h')))]
  exact ENNReal.sum_lt_top.mpr fun _ _ => (h _).trans_lt ENNReal.one_lt_top

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
