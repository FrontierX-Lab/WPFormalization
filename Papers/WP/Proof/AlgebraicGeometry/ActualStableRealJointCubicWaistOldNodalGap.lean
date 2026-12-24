import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldNodalVertical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldNodalChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedFrame

/-! The two-point separation has nonzero vertical derivative above every collision. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Function Set
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Drop.Genus

variable {g n : ℕ} (hr : 2 < 2 * g + n) (i : Index (families (stable_succ hr)))
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P₀" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "W" => Model (WP.dimension g n)
local notation "R₀" => complexify (WP.dimension g (n + 1))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "A" => Pieces.curve P₀ idx
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀ idx)) y
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "p₀" => spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)

variable {x : Model (WP.dimension g (n + 1))}
variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

set_option maxHeartbeats 650000 in
-- The nonconstant jet of the fresh marking is detected in relative coordinates.
theorem spin_gap_vertical_all (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t) :
    ∃ v, fderiv ℂ (m₀) x v = 0 ∧ fderiv ℂ (spinGap hr i t c) x v ≠ 0 := by
  have hz' : (F).density i t x = 0 := by
    change (F).density i t ((R₀) ((R₀).symm x)) = 0 at hz
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hz
  let B := (F).fixed i hx (𝟙 (A (m₀ x)))
  have hb : B.point = (A (m₀ x)).prestable.marks t :=
    (B.point_eq_iff t).mpr (((F).zero_iff hr i t hx).mp hz')
  obtain ⟨w,hw,hm,hn⟩ := (F).marked_position hr (atlas hr) (atlas (stable_succ hr))
    i hx (𝟙 (A (m₀ x))) t hb
  obtain ⟨v,rfl,hv⟩ := (F).vertical_landing hr i hx w hw hm
  obtain ⟨ha,he,hp⟩ := spin_position_plot hr i hx t hz hc ht
  refine ⟨v,hv,fun h => hn ?_⟩
  apply System.jet_constant hc ((F).position i) (((F) i).regular x hx) ha he
    (hp.mono fun _ hy => hy.1) v
  refine Prod.ext ?_ ?_
  · have h₁ : Prod.fst ∘ (c ∘ (p₀)) =ᶠ[𝓝 x] (m₀) := hp.mono fun _ hy => hy.2
    have h₂ := (hasFDerivAt_fst.comp x ha.differentiableAt.hasFDerivAt).fderiv
    rw [h₁.fderiv_eq] at h₂
    rw [h₂] at hv
    exact hv
  rw [(spin_gap_deriv hr i hx t hz hc ht).self_of_nhds v hv] at h
  exact h

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
