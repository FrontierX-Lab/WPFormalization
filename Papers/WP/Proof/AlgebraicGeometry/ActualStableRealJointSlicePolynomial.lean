import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCuspPotential
import Papers.WP.Proof.Local.WeilPetersson.ShiftedCohomologicalVolume

/-! Top powers computed on the actual joint presentation, allowing an infinite chart index. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows

def topForm (Ω : FormTwo hr) :=
  (charts hr).C.symplecticPower Ω (WP.dimension g n)

def sliceIntegral (Ω : FormTwo hr) : ℝ :=
  actualPair hr (((charts hr).C.exactForms (2 * WP.dimension g n)).mkQ (topForm hr Ω)) /
    (WP.dimension g n).factorial

theorem sliceIntegral_chart (Ω : FormTwo hr) {N : ℕ} (U : (domains hr).FiniteCover N) :
    sliceIntegral hr Ω =
      (∑ k, ∫ z, (U.normalized (comparisons hr) k).realWeight z *
        (topForm hr Ω).val.val (U.piece k).target z (Pi.basisFun ℝ (Fin (2 * WP.dimension g n)))) /
          (WP.dimension g n).factorial := by
  rw [sliceIntegral, actual_pair_mk hr U]

set_option synthInstance.maxHeartbeats 160000 in
-- Compare the two presentations of the direct sum on the same stable chart quotient.
set_option maxHeartbeats 1500000 in
-- Apply the primitive and top power laws in the dependent quotient ring.
theorem slice_power (w Ω : FormTwo hr) (c : CuspLaw hr w) (L : Fin n → ℝ)
    (s : SliceLaw hr w Ω L) :
    let D := classesFromCusp hr w c
    sliceIntegral hr Ω =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ WP.dimension g n) /
        (WP.dimension g n).factorial := by
  obtain ⟨η, he⟩ := length_slice_primitive (connections hr) w Ω L s
  let C := (charts hr).C
  let ψ i := cotangentForm (connections hr i)
  change _ = C.integrateEven _ (actualPair hr)
    ((C.evenCohomologyClass 1 w + ∑ i, (L i ^ 2 / 2) • C.evenCohomologyClass 1 (ψ i)) ^
      WP.dimension g n) / (WP.dimension g n).factorial
  rw [← C.shifted_representative w Ω ψ (fun i => L i ^ 2 / 2) η he, C.class_pow_integral]
  rfl

theorem slice_polynomial (w Ω : FormTwo hr) (c : CuspLaw hr w) (L : Fin n → ℝ)
    (s : SliceLaw hr w Ω L) :
    sliceIntegral hr Ω =
      ∑ d ∈ WP.degreeTuples g n, geometricBracket (classesFromCusp hr w c) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ (d i) * (2 * d i + 1).factorial) :=
  (slice_power hr w Ω c L s).trans
    (physical_shifted_class_integral_eq_boundary_polynomial _ hr L)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
