import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCoreMajorant

/-! The shrinking moment band lies in the compact core and leaves each noncollision germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.Representation WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open BorderedWP Physical.Holonomy.Goldman.Periods Physical.SmoothCurves

local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

theorem band_defect_away (ε : ℝ) (l : b₀) {b : V} (hb : b ∈ K.compactCore l)
    (hz : (sectionAt hr t).coord (i₀ l) b ≠ 0) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 b, y ∈ interior hr (i₀ l) →
      ∀ s : ℝ, 0 < s → s < δ → K.bandDefect ε s l y = 0 := by
  obtain ⟨r,hp,hh⟩ := away_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads (i₀ l)
    (x := b) (((V₀).piece l).inside hb.1) t hz
  refine ⟨r / 3,by positivity,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hh] with y hy hi s hs hr'
  apply K.band_defect_off ε hs l y
  have hm : r ≤ K.moment (i₀ l) y := hy hi.2
  exact fun h => h.2.not_ge (by linarith)

theorem band_defect_core :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (l : b₀), ∀ y ∈ ((V₀).piece l).realSupport,
      y ∈ interior hr (i₀ l) → ∀ ε : ℝ, K.bandDefect ε s l y ≠ 0 → y ∈ K.compactCore l := by
  obtain ⟨r,hh,hp⟩ := ((pair_scale hr (sectionFN (F₁) K.waist) K.O K.J K.reads
    (by norm_num : (0 : ℝ) < 1 / 2)).and self_mem_nhdsWithin).exists
  change 0 < r at hp
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < r / 3 by positivity))] with s hs hr' l y hy hi ε he
  change s < r / 3 at hr'
  refine ⟨hy,((hh l t y hy hi.2).2 ?_).le⟩
  have hm : K.moment (i₀ l) y ∈ Set.Ioo (s / 2) (3 * s) :=
    Classical.byContradiction fun h => he (K.band_defect_off ε hs l y h)
  exact hm.2.trans (by linarith)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
