import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedLocalReverse

/-! Oriented change of variables on a measurable subset of a single actual comparison sheet. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

open MeasureTheory

variable (R : P.Pairs) (u v : Cutoff P) {x : Model d}
    (hx : x ∈ (P u.target).coordinates.domain)
    {S : Set (RealModel d)} (hS : S ⊆ u.realSupport)
    (hG : ∀ z ∈ S, GoodAt R u.target v hx z)

local notation "J" => Branches R u.target v x
local notation "L" => sheetMove R u.target v hx
local notation "B" => branchValue R u.target v hx
local notation "e" => complexify d

theorem Cutoff.smoothReal (t : Cutoff P) : ContDiff ℝ ∞ t.realWeight :=
  t.smooth.comp (complexify d).contDiff

theorem Cutoff.supportReal (t : Cutoff P) : Function.support t.realWeight ⊆ t.realSupport :=
  fun _ h => t.supported _ h

theorem Cutoff.tsupportReal (t : Cutoff P) : tsupport t.realWeight ⊆ t.realSupport :=
  closure_minimal t.supportReal t.compactReal.isClosed

theorem Cutoff.hasCompactSupport (t : Cutoff P) : HasCompactSupport t.realWeight :=
  t.compactReal.of_isClosed_subset isClosed_closure t.tsupportReal

def pullValue (a : J) (F : RealModel d → ℝ) (z : RealModel d) : ℝ :=
  (fderiv ℝ (L a) z).det * F (L a z)

set_option maxHeartbeats 800000 in
-- The signed coefficient uses the real determinant of the complex derivative.
include hG hS in
theorem sheet_integral (hM : MeasurableSet S) (a : J) (F : RealModel d → ℝ)
    (hF : Integrable F) :
    IntegrableOn (fun z => u.realWeight z * pullValue R u v hx a F z) S ∧
    Integrable (fun w => imageWeight R u v hx S a w * F w) ∧
    (∫ z in S, u.realWeight z * pullValue R u v hx a F z) =
      ∫ w, imageWeight R u v hx S a w * F w := by
  let f := L a
  let g := u.realWeight ∘ f.symm
  let H := fun y => g y * F y
  have hD : S ⊆ f.source := fun z hz => (hG z hz).1 a
  have hT : f '' S ⊆ f.target := Set.image_subset_iff.mpr fun _ hz => f.map_source (hD hz)
  have hi := f.injOn.mono hD
  have hm := hM.image_of_continuousOn_injOn (f.continuousOn.mono hD) hi
  have hdf (z) (hz : z ∈ S) : HasFDerivWithinAt f (fderiv ℝ f z) S z :=
    ((branchArrow R u.target v hx a).derivative (hD hz)).hasFDerivWithinAt
  have hg : ContinuousOn g (f '' S) :=
    u.smoothReal.continuous.comp_continuousOn (f.symm.continuousOn.mono hT)
  have hh : IntegrableOn H (f '' S) := by
    obtain ⟨c,hc⟩ := u.compactReal.exists_bound_of_continuousOn u.smoothReal.continuous.continuousOn
    apply hF.integrableOn.bdd_mul (hg.aestronglyMeasurable hm) (c := c)
    filter_upwards [ae_restrict_mem hm] with w hw
    obtain ⟨z,hz,rfl⟩ := hw
    change ‖u.realWeight (f.symm (f z))‖ ≤ c
    rw [f.left_inv (hD hz)]
    exact hc _ (hS hz)
  have e1 : (fun w => imageWeight R u v hx S a w * F w) = (f '' S).indicator H := by
    funext w
    exact (Set.indicator_mul_left _ g F).symm
  have e2 : (fun z => u.realWeight z * pullValue R u v hx a F z) =ᵐ[volume.restrict S]
      (fun z => |(fderiv ℝ f z).det| • H (f z)) := by
    filter_upwards [ae_restrict_mem hM] with z hz
    have ho : 0 ≤ (fderiv ℝ f z).det := (branchArrow R u.target v hx a).det_nonneg (hD hz)
    change u.realWeight z * ((fderiv ℝ f z).det * F (f z)) =
      |(fderiv ℝ f z).det| • (u.realWeight (f.symm (f z)) * F (f z))
    rw [abs_of_nonneg ho,smul_eq_mul,f.left_inv (hD hz),mul_left_comm]
  refine ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hM hdf hi H).mp hh).congr
    e2.symm,?_,?_⟩
  · rw [e1]
    exact hh.integrable_indicator hm
  · rw [e1, integral_indicator hm,
      integral_image_eq_integral_abs_det_fderiv_smul volume hM hdf hi H]
    exact integral_congr_ae e2

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
