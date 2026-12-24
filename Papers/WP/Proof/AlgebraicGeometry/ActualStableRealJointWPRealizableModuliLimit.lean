import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableOpen
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualFixedFrickeOrbifoldMeasure

/-! Proper discontinuity identifies limits of the same sequence of physical moduli. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)


local notation "Z" => BorderedWP.MarkedClass (Pₙ) 0
local notation "MC" => MappingClass (Pₙ) (actualGeometricMarkingGroup (Pₙ))

theorem moduli_limits {I : Type} (l : Ultrafilter I) {u v : I → Raw} {x y : Raw}
    (hu : Tendsto u (l : Filter I) (𝓝 x)) (hv : Tendsto v (l : Filter I) (𝓝 y))
    (he : ∀ᶠ j in (l : Filter I), toModuli (u j) = toModuli (v j)) :
    toModuli x = toModuli y := by
  let _ := (Cₙ).action
  let _ : T2Space Z := (Fₙ).chart.isEmbedding.t2Space
  let _ : LocallyCompactSpace (PositiveFNDomain g n) :=
    (fnPositiveCone_open g n).locallyCompactSpace
  let _ : LocallyCompactSpace Z := (Fₙ).chart.isOpenEmbedding.locallyCompactSpace
  let _ : ProperlyDiscontinuousSMul MC Z :=
    actual_fixed_bordered_marking_properlyDiscontinuous (Fₙ) (actualGeometricMarkingGroup (Pₙ))
      (fun _ => le_rfl)
  have hq : Continuous (toMarkedClass : Raw → Z) := continuous_quot_mk
  have h₁ := (hq.tendsto x).comp hu
  have h₂ := (hq.tendsto y).comp hv
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds (toMarkedClass x)
  obtain ⟨L,hL,hy⟩ := exists_compact_mem_nhds (toMarkedClass y)
  have hf := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := MC) hK hL
  have h₃ : ∀ᶠ j in (l : Filter I), ∃ b ∈ {a : MC | ((a • ·) '' K ∩ L).Nonempty},
      BorderedWP.move (Pₙ) 0 (Cₙ) b (toMarkedClass (u j)) = toMarkedClass (v j) := by
    filter_upwards [h₁.eventually hx,h₂.eventually hy,he] with j hj hk he'
    obtain ⟨b,hb⟩ :=
      ((Cₙ).orbit_fibres (toMarkedClass (u j)) (toMarkedClass (v j))).mp he'
    exact ⟨b,⟨_,⟨_,hj,hb⟩,hk⟩,hb⟩
  obtain ⟨b,_,hb⟩ := (Ultrafilter.eventually_exists_mem_iff hf).mp h₃
  apply ((Cₙ).orbit_fibres (toMarkedClass x) (toMarkedClass y)).mpr
  refine ⟨b,?_⟩
  exact tendsto_nhds_unique ((((Cₙ).continuous b).continuousAt.tendsto.comp h₁).congr' hb) h₂

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
