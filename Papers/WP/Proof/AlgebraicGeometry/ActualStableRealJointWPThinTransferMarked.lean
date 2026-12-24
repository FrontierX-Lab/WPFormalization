import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferLinear

/-! Preserve the actual marked and logarithmic Chern classes on the enlarged domains. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

open Drop Physical OpenSmoothChartArrows MeasureTheory WP.External
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "R₁" => comparisons hr₁
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "Z₁" => realDiagram R₁
local notation "V₀" => cover hr
local notation "T₀" => markedProjection hr
local notation "d₀" => WP.dimension g (n + 1)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open WP.External.TopPairing
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "A₁" => Cutoffs.connection (FiniteCover.cutoffs (fullCover hr)) (R₁)

theorem source_marked (k : Fin (n + 1)) (i : J₀) {z : Model d₀}
    (hz : z ∈ (source hr i).coordinates.domain) :
    (fullCover hr).cutoffs.normSq R₁ k i z = (V₀).cutoffs.normSq S₀ k i z := by
  refine finsum_congr fun b => ?_
  rw [trace_sheets R₁ _ _ (((Drop.select hr).choose i).inside hz),trace_sheets S₀ _ _ hz]
  rfl

theorem source_marked_at (k : Fin (n + 1)) (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i) :
    (A₁ k).localForm i x = (sourceConnections hr k).localForm i x := by
  have hz : complexify d₀ x ∈ (source hr i).coordinates.domain := hx
  have hu := (source hr i).coordinates.isOpen.eventually_mem hz
  have he := metric_form_eq (hu.mono fun _ ht => source_marked hr k i ht)
  exact congrArg (fun f => f.compContinuousLinearMap (fderiv ℝ (complexify d₀) x)) he

theorem source_marked_curvature (k : Fin (n + 1)) (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i) :
    (A₁ k).curvature.val i x = (sourceConnections hr k).curvature.val i x := by
  rw [OpenComplexLineConnection.curvature_apply _ _ (source_domain hr i hx),
    OpenComplexLineConnection.curvature_apply _ _ hx]
  have he : (A₁ k).localForm i =ᶠ[𝓝 x] (sourceConnections hr k).localForm i :=
    ((Y₀).chartOpen i).eventually_mem hx |>.mono fun _ hy => source_marked_at hr k i hy
  unfold realLineChernForm extDeriv
  rw [he.fderiv_eq]

def lifted : (Y₀).closedForms 2 →ₗ[ℝ] Carrier hr₁ :=
  ((DirectSum.lof ℝ ℕ (Z₁).evenClass 1).comp ((Z₁).exactForms 2).mkQ).comp
    (promote (inside hr))

theorem lifted_psi (k : Fin (n + 1)) :
    lifted hr (cotangentForm (sourceConnections hr k)) = Joint.marked hr₁ k := by
  have he : promote (inside hr) (cotangentForm (sourceConnections hr k)) =
      cotangentForm (A₁ k) := by
    apply Subtype.ext
    exact unique (inside hr) _ _ fun i x hx => (source_marked_curvature hr k i hx).symm
  rw [Joint.marked,psi_eq hr₁ (realFrames R₁) (fun j => A₁ j)]
  exact congrArg ((Z₁).evenCohomologyClass 1) he

theorem lifted_log : lifted hr (cotangentForm (sourceLog hr)) = kappa₁ hr₁ := by
  have he : promote (inside hr) (cotangentForm (sourceLog hr)) = cotangentForm (B₁) := by
    apply Subtype.ext
    exact unique (inside hr) _ _ fun i x hx => (source_curvature hr i hx).symm
  rw [kappa₁,logarithmic_eq hr₁ _ B₁]
  exact congrArg ((Z₁).evenCohomologyClass 1) he

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
