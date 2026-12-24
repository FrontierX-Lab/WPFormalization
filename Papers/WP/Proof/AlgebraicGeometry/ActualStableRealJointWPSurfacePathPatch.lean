import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathRise
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathPost

/-! Local affine dependence of the displacement inputs and their Beltrami equation. -/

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

theorem patch (G : F₀) (h : u₀ G) (hz : z ∈ ball 0 (r i)) :
    ∃ r' : ℝ, 0 < r' ∧ ∃ (Φ : V → C(↥(closedBall z r'), ℂ)) (f : V → ℂ → ℂ),
      AnalyticAt ℂ Φ x ∧
      ∀ᶠ q : V × ℂ in 𝓝 (x, z), G q.1 ((p i) q.2) = (H i) (q.1, f q.1 q.2) ∧
        (germ) (H i) (Q i) (q.1, f q.1 q.2) ∧
        ∀ h : q.2 ∈ closedBall z r', Φ x ⟨q.2, h⟩ = 0 ∧ ContDiffAt ℝ 1 (f q.1) q.2 ∧
          dbar (f q.1) q.2 = Φ q.1 ⟨q.2, h⟩ * dz (f q.1) q.2 := by
  obtain ⟨T,hT,ht,hg⟩ := local_identity hx S i G h hz
  let P : V →L[ℂ] core := ((ContinuousLinearMap.id ℂ V).prod 0).prod 0
  let b := fun w : ℂ => sample S i (0,w)
  have he (y : V) (w : ℂ) : P y + b w = sample S i (y,w) := by
    simp [P,b,sample]
  have ha : AnalyticAt ℂ T (P x + b z) := he x z ▸ hT
  have hb : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 b w := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    exact ((sample_smooth S i (q := (0,w)) hw).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have he' (y : V) (w : ℂ) : Beltrami.offset P b T y w = T (s₀ (y,w)) := by
    rw [Beltrami.offset,he]
  obtain ⟨r',hr',Φ,hΦ,hp⟩ := coefficient P b T ha hb (by simpa only [he'] using ht)
  refine ⟨r',hr',Φ,Beltrami.offset P b T,hΦ,?_⟩
  have hc := hT.continuousAt.comp (sample_smooth S i (q := (x,z)) hz).continuousAt
  have hn := (continuousAt_fst.prodMk hc).tendsto
  rw [Function.comp_apply,ht.self_of_nhds] at hn
  filter_upwards [hp,hg,hn.eventually (genuine hx S i hz)] with q hq hg' hn'
  refine ⟨?_,?_,hq⟩
  · rw [he']; exact hg'
  · rw [he']; exact hn'

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
