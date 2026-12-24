import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNativeSeam

/-! Unfold a physical gap on each true fixed-boundary quotient with one cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

local notation "r₃" => (show 2 < 2 * 0 + 3 from by decide)
local notation "r₄" => (show 2 < 2 * 0 + 4 from by decide)
local notation "d₄" => (![1,0,0,0] : Fin 4 → ℕ)

open Leading WP.V5.Local WP.V5.Local.Statements BorderedWP
open scoped ENNReal

variable {S : Fixed} {D : S.Decomposition} {k : Fin (pantsDimension S.g S.n)}

open OneBoundary

def orbitGap (D : S.Decomposition) (k : Fin (pantsDimension S.g S.n)) (x y : ℝ) (q : S.Q) :=
  ∑' c : S.G ⧸ Subgroup.zpowers (Fixed.has_native D k 1).choose,
    ENNReal.ofReal (fourMarkedNormalizedGap x y (seamCoordinates (Fixed.exists_chart D).some k
      (c.out⁻¹ • S.section_exists.choose q)).1)

theorem orbitGap_measurable (D : S.Decomposition) (k : Fin (pantsDimension S.g S.n))
    (hd : pantsDimension S.g S.n = 1) (x y : ℝ) : Measurable (orbitGap D k x y) := by
  let H := Subgroup.zpowers (Fixed.has_native D k 1).choose
  let _ : Countable (S.G ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  let F := (Fixed.exists_chart D).some
  let A := physicalSeamQuotient S
  exact Measurable.tsum fun c : S.G ⧸ H =>
    (fourMarkedNormalizedGap_measurable x y).ennreal_ofReal.comp
    ((seamCoordinates_measure F k hd).measurable.fst.comp
      ((S.preserving c.out⁻¹).measurable.comp A.section_meas))

theorem orbitGap_mass (D : S.Decomposition) (k : Fin (pantsDimension S.g S.n))
    (hd : pantsDimension S.g S.n = 1) (x y : ℝ) :
    (∫⁻ q, orbitGap D k x y q ∂S.ν) = fourMarkedChannelMass x y := by
  let f := fun z => ENNReal.ofReal (fourMarkedNormalizedGap x y z)
  have h :=
    single_seam_integral (Fixed.exists_chart D).some hd (Fixed.has_native D k 1).choose_spec f
      (fourMarkedNormalizedGap_measurable x y).ennreal_ofReal
  refine h.trans ?_
  symm
  simpa only [fourMarkedChannelMass,Fin.prod_univ_one] using
    original_one_edge_positive_coordinate_lintegral (fun t => f t * ENNReal.ofReal t)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
