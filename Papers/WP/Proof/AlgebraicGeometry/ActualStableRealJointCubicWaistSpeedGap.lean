import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinVertical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLanding

/-! The two marked points in a common coordinate on the stabilized family. -/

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

def spinRetained (t : Fin n) (c : Point T → W × ℂ) (y : W) : ℂ :=
  (c ((o₀ y) ≫ (mk₀) t)).2

def spinGap (t : Fin n) (c : Point T → W × ℂ) (y : V) : ℂ :=
  (c ((p₀) y)).2 - spinRetained hr i t c (m₀ y)

set_option maxHeartbeats 650000 in
-- Compare the two affine presentations of a family point.
theorem spin_position_plot (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t) :
    AnalyticAt ℂ (c ∘ (p₀)) x ∧ (c ∘ (p₀)) x = (m₀ x, 0) ∧
      ∀ᶠ y in 𝓝 x, H ((c ∘ (p₀)) y) = (p₀) y ∧ ((c ∘ (p₀)) y).1 = m₀ y := by
  refine System.read_plot hc ((F).position i) (((F) i).regular x hx)
    ((landing_mark hr i hx t hz).trans ht.symm) (m := m₀) ?_
  filter_upwards [(Q i).coordinates.isOpen.eventually_mem hx] with y hy
  refine ⟨(F).mapsChart i hy,?_⟩
  rw [Category.assoc,(F).position_base]
  exact ((F) i).right y hy

set_option maxHeartbeats 650000 in
-- Compare the two affine presentations of a family point.
theorem spin_retained_analytic (hx : x ∈ U₀) (t : Fin n)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t) :
    AnalyticAt ℂ (spinRetained hr i t c) (m₀ x) := by
  have hm := (F).mapsChart i hx
  have hp := System.read_plot hc ((mk₀) t) ((P₀ idx).coordinates.analytic _ hm)
    ht.symm (m := id) (by
      filter_upwards [(P₀ idx).coordinates.isOpen.eventually_mem hm] with y hy
      exact ⟨hy,by rw [Category.assoc,(G₀).prestable.section_eq,Category.comp_id]; rfl⟩)
  exact analyticAt_snd.comp hp.1

set_option maxHeartbeats 650000 in
-- Compare the two affine presentations of a family point.
theorem spin_gap_analytic (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t) :
    AnalyticAt ℂ (spinGap hr i t c) x ∧ spinGap hr i t c x = 0 := by
  have hp := spin_position_plot hr i hx t hz hc ht
  have ha := spin_retained_analytic hr i hx t hc ht
  refine ⟨(analyticAt_snd.comp hp.1).sub (ha.comp ((F).analytic i x hx)),?_⟩
  rw [spinGap,spinPosition,landing_mark hr i hx t hz,spinRetained,sub_self]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
