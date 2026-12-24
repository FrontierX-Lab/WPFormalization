import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourChannels
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNativePeriod

/-! Realize each one-cuff seam orbit integral on the actual marked quotient. -/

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
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal

variable {S : Fixed} {D : S.Decomposition} {k : Fin (pantsDimension S.g S.n)}

def physicalSeamQuotient (S : Fixed) : SeamQuotient S.G S.μ S.ν where
  proj := S.proj
  sectionMap := S.section_exists.choose
  proj_meas := S.measurable_proj
  section_meas := S.section_exists.choose_spec.1
  rightInv := S.section_exists.choose_spec.2
  orbits := S.orbit
  invariant := S.preserving
  atlas := S.measured

def nativeSeam (F : ClassicalFNCoordinates D S.L) (hd : pantsDimension S.g S.n = 1)
    {u : S.G} (hu : Fixed.NativePeriod D k 1 u) :
    SeamChart S.μ (Subgroup.zpowers u) 1 := by
  let H := Subgroup.zpowers u
  let t : H := ⟨u,Subgroup.mem_zpowers _⟩
  let _ : Nonempty S.X :=
    ⟨F.chart.symm ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩⟩
  have hm : MeasurePreserving (seamCoordinates F k) S.μ positiveSeamPlane := by
    rw [Fixed.all_pants F]
    exact seamCoordinates_measure F k hd
  refine seamChart_of_generator hm (seamCoordinates_positive F k) t ?_
    (fun _ => 1) (fun i j _ => Subsingleton.elim i j) ?_ ?_
  · intro x
    change seamCoordinates F k (u • x) = _
    simp only [seamCoordinates,hu.acts F x,borderedFNTwistCoordinate,ite_true,one_zsmul]
  · intro _ x
    exact one_smul H x
  intro h
  obtain ⟨m,he⟩ := Subgroup.mem_zpowers_iff.mp h.property
  refine ⟨0,m,?_⟩
  rw [mul_one]
  exact Subtype.ext (by rw [Subgroup.coe_zpow]; exact he)

theorem single_seam_integral (F : ClassicalFNCoordinates D S.L)
    (hd : pantsDimension S.g S.n = 1) {u : S.G} (hu : Fixed.NativePeriod D k 1 u)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, ∑' c : S.G ⧸ Subgroup.zpowers u,
      f (seamCoordinates F k (c.out⁻¹ • S.section_exists.choose q)).1 ∂S.ν) =
      ∫⁻ l in Set.Ioi (0 : ℝ), f l * ENNReal.ofReal l := by
  have h := seam_orbit_integral (physicalSeamQuotient S) (nativeSeam F hd hu) (by decide) f hf
  simp only [Nat.cast_one,inv_one,mul_one] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
