import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalCuffs
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRemark
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspVolume

/-! Actual genus-zero Fricke fillings with all prescribed centres as algebraic marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Local.WPSource
variable {n : ℕ} (hr : 2 < 2 * 0 + n)
local notation "P₁" => actualWPPeripheral 0 n hr

theorem genusZero_algebraizes : AlgebraizesSurfaces hr := by
  intro ρ
  let B := complexTrinionStableFamily (𝟙 G₀)
  let _ : Smooth B.prestable.projection := complexTrinionStableFamily_smooth (𝟙 G₀)
  have hn : 0 < n := by omega
  obtain ⟨E, _⟩ := genusZero_equivalence (actualWPPants 0 n hr) ρ (by decide) B hn
    (markedCentre ρ ⟨0, hn⟩)
  let s := fun i => E.symm (markedCentre ρ i)
  have hs : Function.Injective s := fun _ _ h =>
    centre_injective ρ (E.symm.injective h)
  obtain ⟨C, hC, F, hF⟩ := remark hr B s hs
  refine ⟨C, hC, F.trans E, ?_⟩
  intro i
  change E (F (marked hr i)) = _
  rw [hF]
  exact E.apply_symm_apply _

theorem genusZero_stabilizer (ρ : MarkedRepresentation P₁ 0) {N : GeometricMarkingGroup P₁}
    (K : InversePrecompositionAction P₁ 0 N) :
    Subsingleton (actualStabilizer P₁ 0 K (toMarkedClass ρ)) := by
  obtain ⟨C, hC, e, he⟩ := genusZero_algebraizes hr ρ
  let T := (actualStabilizerEquiv hr ρ K).trans (conjugateAut hr ρ e he)
  exact ⟨fun x y => T.injective ((genusZero_pointed_subsingleton hr).elim (T x) (T y))⟩

def genusZero_identification (hu : UniformizesCurves hr) :
    Physical.Identification 0
      (actualBorderedInversePrecompositionAction P₁ 0 (actualGeometricMarkingGroup P₁)) :=
  genusZero_orbitIdentification hr hu (genusZero_algebraizes hr)

end Surface

namespace Physical.Holonomy.Goldman.Periods

theorem LocalCuffData.genusZero {n : ℕ} {hr : 2 < 2 * 0 + n} (h : LocalCuffData hr) :
    CuffInput hr :=
  h.genusZero_cuffs (Surface.genusZero_algebraizes hr)

end Physical.Holonomy.Goldman.Periods

open WP.V5.GenuineChildCut Physical.Holonomy.Goldman.Periods

theorem genusZero_cusp_volume {n : ℕ} (hr : 2 < 2 * 0 + n)
    (h : 0 < WP.dimension 0 n → LocalCuffData hr) :
    let D := cohomologyData 0 n
    HasCuffClass hr D ∧ (actualWPModuliMeasure 0 n 0 Set.univ).toReal =
      D.integral (D.wpClass ^ WP.dimension 0 n) / (WP.dimension 0 n).factorial :=
  Physical.cusp_volume hr (fun hd => (h hd).genusZero)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
