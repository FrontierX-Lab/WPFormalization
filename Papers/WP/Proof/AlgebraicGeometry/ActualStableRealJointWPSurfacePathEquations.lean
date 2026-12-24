import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathPatch

/-! The actual lifts have a holomorphic family of essentially bounded coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

variable {j : Index (families (stable_succ hr))} {x : Model (WP.dimension g (n + 1))}
  (hx : x ∈ (domains (stable_succ hr) j).coordinates.domain)
  [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection]
  (S : System (Drop.forget (stable_succ hr)) ((domains (stable_succ hr)).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains (stable_succ hr)) j x
local notation "X" => Surface (stable_succ hr) Y
local notation "V" => Model (WP.dimension g (n + 1))
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains (stable_succ hr)) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains (stable_succ hr) j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization (stable_succ hr) (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains (stable_succ hr)) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g (n + 1)) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains (stable_succ hr)) j y
local notation "Y₁" y:max => Surface (stable_succ hr) (Z y)
local notation "A" y:max => above (hr := (stable_succ hr)) (j := j) (x := y)

local notation "G₀" y:max => sheet hr (Z y)

open MeasureTheory

set_option maxHeartbeats 650000 in
-- The lifted disk and the moving fibre read the same points through separate pullbacks.
theorem equations (G : F₀) (h : u₀ G) (L : V → ℂ → ℂ) (hL : Disks hr G L) :
    Working x L 𝔻₀ := by
  apply paste_coefficients (G := G₀ x) (fun _ hz =>
    (sheet_smooth hr Y hz).continuousAt.continuousWithinAt)
  intro u
  obtain ⟨l,z,hz,rfl⟩ := cover S u
  obtain ⟨d,hd,Φ,f,hΦ,hp⟩ := patch hr hx S l G h hz
  let R := diskChart h₊ Y (S.disk l)
  let D := R ∘ (G₀ x)
  have hz' : z ∈ R.target := ball_subset_ball (S.disk l).small_lt.le hz
  obtain ⟨U,hU,W,hW,hq⟩ := mem_nhds_prod_iff.mp (eventually_eventually_nhds.mpr hp)
  obtain ⟨hc,hp'⟩ := local_read S l hz
  refine ⟨_,inter_mem (R.open_source.mem_nhds (R.map_target hz'))
    (hc (inter_mem hW (closedBall_mem_nhds _ hd))),?_⟩
  intro T hT ht hu
  have ha (w) (hw : w ∈ T) : AnalyticAt ℂ D w ∧ deriv D w ≠ 0 :=
    sheet_regular hr Y (S.disk l) (ht hw) (hu hw).1
  have hb : MapsTo D T (closedBall z d) := fun _ hw => (hu hw).2.2
  apply working_patch hT ha hb hΦ (f := f)
  filter_upwards [hL,hU] with y hy hy'
  obtain ⟨_,⟨v,hv⟩,hY,h₁,h₂⟩ := hy
  intro w hw
  have hf := hq (show (y,D w) ∈ U ×ˢ W from ⟨hy',(hu hw).2.1⟩)
  obtain ⟨_,hg,h₃⟩ := hf.self_of_nhds
  obtain ⟨h₄,h₅,h₆⟩ := h₃ (hb hw)
  refine ⟨h₄,h₅,h₆,?_⟩
  have h₇ := homeo_at hv
  apply sheet_post hr h₁ (h₇.2.1.continuousAt (isOpen_ball.mem_nhds (ht hw)))
    (h₇.1 (ht hw)) hg
  have hn := (continuousAt_const (y := y)).prodMk (ha w hw).1.continuousAt
  filter_upwards [hn.eventually hf, (sheet_smooth hr Y (ht hw)).continuousAt.eventually
    (R.open_source.eventually_mem (hu hw).1)] with b he hu'
  have hs : (p l) (D b) = (G₀ x) b := R.left_inv hu'
  exact he.1.symm.trans ((congrArg (G y) hs).trans (h₂ b))

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
