import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeCompare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeRechart

/-! The measured curvature agrees with the native trace on every smooth fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

theorem native_curvature (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (i : I₁) {x : V} (hx : x ∈ smoothOpen hr₁ i) :
    letI := hx.2
    ∃ S : Forget.Fibre.System (forget hr₁) ((domains hr₁).curve i (c₁ x)), ∀ u v : V,
      K.N.metrics.curvature 0 i x ![u, v] = nativeTrace hx.1 S (c₁ u) (c₁ v) := by
  let _ := hx.2
  let _ := actual_marking_countable hr₁
  have hd : 0 < d₁ := by rw [Collision.dimension_succ hr]; omega
  obtain ⟨μ,hm⟩ := thick_metric hr₁
  obtain ⟨W,hW⟩ := adapted_windows (frames hr₁) hr₁
  let N := markedScalar μ hW (flat_nodes hr₁ hm)
  have hc := native_recharts (Nat.succ_pos _) hd K.J hK μ hW hm
  have he := native_curvature_eq (Nat.succ_pos _) _ K.N N K.height hN K.cuffs K.plots hc hx
  obtain ⟨S,hS⟩ := marked_levi_trace μ hW hx
  refine ⟨S,fun u v => ?_⟩
  rw [he,N.curvature_apply i hx]
  exact hS u v

theorem native_common_sweeps (hr : 2 < 2 * g + n) (hs : 2 < 2 * g + (n - 1)) (t : Fin n)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ (turnRadius / 2) ^ 2 / 2) :
    ∃ L : MeasuredCut hr t a, ActualReflection (stable_succ hr) L.J ∧
      L.atlas.Transverse (stable_succ hr) ∧ GoodPotential (stable_succ hr) L.N ∧
      L.commonSweeps ∧ ∀ i x (hx : x ∈ smoothOpen (stable_succ hr) i),
        letI := hx.2
        ∃ S : Forget.Fibre.System (forget (stable_succ hr))
          ((domains (stable_succ hr)).curve i (complexify _ x)), ∀ u v,
          L.N.metrics.curvature 0 i x ![u, v] =
            nativeTrace hx.1 S (complexify _ u) (complexify _ v) := by
  obtain ⟨L,hL,hT,hN,hc⟩ := common_sweeps hr hs t ha hu
  exact ⟨L,hL,hT,hN,hc,fun i _ hx => L.native_curvature hL hN i hx⟩

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
