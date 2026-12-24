import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalOverlapFormula
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalOverlapSampling

/-! Extension of the determinant comparison across every collision and singular fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation
open ComplexEtale ComplexEtale.Forget Pieces Clutch.Contract
open Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}

open SmoothingDensity StableMarkedFamilyOver
variable (X : DetFrames P) (Y₀ : DetFrames Q) (hr : 2 < 2 * g + n) (hZ : chartAtlas Z)
    (F : Projection H Q P) {S : Q.Pairs} {R : P.Pairs}
    {a : Arrow S} {z : Model e} (hz : z ∈ (diagram S).overlap a)
    (G : F.ComparisonGerm R a z) (b : Functions F X Y₀)
set_option maxHeartbeats 1900000 in
-- The comparison germ selects the same old arrow throughout a neighbourhood.
include hr hZ hz in
theorem full_overlap :
    detFactor S Y₀ a.i a.j (a.branch.point z) * ((b a.i).f z).val =
      detFactor R X (F.onIndex a.i) (F.onIndex a.j)
         (G.arrow.branch.point (F.onChart a.i z)) *
        factor S a.i a.j 0 (a.branch.point z) * ((b a.j).f (a.branch.change z)).val := by
  have hf := (detFactor_analytic S Y₀ a z hz).continuousAt.mul
    ((b a.i).analytic z (a.branch.source hz)).continuousAt
  have hg := ((detFactor_analytic R X G.arrow (F.onChart a.i z)
    G.arrow.branch.center).continuousAt.comp
    (F.analytic _ _ (a.branch.source hz)).continuousAt)
  have hk : AnalyticAt ℂ (fun t => factor S a.i a.j 0 (a.branch.point t)) z :=
    (show RegularNear _ z from a.branch.regular _ hz).self_of_nhds _
  have hb := ((b a.j).analytic _ (a.branch.target
    (a.branch.change.map_source hz))).continuousAt.comp (a.branch.analytic _ hz).continuousAt
  apply overlap_eq hZ a hz hf ((hg.mul hk.continuousAt).mul hb)
  filter_upwards [a.branch.change.open_source.mem_nhds hz,
    Projection.ComparisonGerm.same_point F R hz G] with t ht hs h₁ h₂
  obtain ⟨J⟩ := F.exists_germ R a t ht
  have he := (hs J).2.2.trans J.arrow.branch.at_center
  change detFactor S Y₀ a.i a.j (a.branch.point t) * ((b a.i).f t).val =
      detFactor R X (F.onIndex a.i) (F.onIndex a.j)
        (G.arrow.branch.point (F.onChart a.i t)) *
        factor S a.i a.j 0 (a.branch.point t) * ((b a.j).f (a.branch.change t)).val
  rw [he]
  exact overlap_formula X Y₀ hr F ht J b h₁ h₂

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
