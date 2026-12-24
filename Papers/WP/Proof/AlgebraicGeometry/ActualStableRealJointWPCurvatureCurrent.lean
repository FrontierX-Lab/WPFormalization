import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureAllPairs
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreNonnegative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSemipositiveCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSphere

/-! The actual semipositive representative of the logarithmic class on every marked sphere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Several

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density
open Forget.Fibre Physical.Liouville Surface Surface.Sphere Surface.Sphere.Universal Relative Origin
open Extension

variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "c₄" => complexify (WP.dimension 0 (qₙ + 3))
local notation "J₄" => Hermitian.J (WP.dimension 0 (qₙ + 3))
local notation "V₄" => RealModel (WP.dimension 0 (qₙ + 3))
local notation "ν₄" => markedSphereMetric h₄

variable (μ : SourceMetric (stable_count qₙ)) {W : NormalWindows (frames (stable_count qₙ))}
    (hW : AdaptedWindows W) {i : Index (families (stable_count qₙ))}
    {p : RealModel (WP.dimension 0 (qₙ + 3))} (hp : p ∈ smoothOpen (stable_count qₙ) i)

local notation "Fₙ" => interiorValue μ ν₄ hW
local notation "Y₄" => Pieces.curve (domains h₄) i (c₄ p)
local notation "U" a:max => familyCover a (comparisons h₄) (And.left hp)
  (dimension_succ h₄) (atlas h₄) (atlas h₅)
local notation "j₄" => SmoothCurves.rotation d₄

theorem sphere_levi_trace :
    letI := hp.2
    ∃ S : Forget.Fibre.System (forget h₄) (Y₄), ∀ a b : V₄,
      hessian j₄ (Fₙ i) a b p = nativeTrace hp.1 S (c₄ a) (c₄ b) := by
  let _ := hp.2
  obtain ⟨S,h⟩ := sphere_split μ hW hp
  exact ⟨S,fun a b => (h a b).trans (fourth_fibre_trace hp.1 S (c₄ a) (c₄ b))⟩

include hp in
theorem sphere_positive (hf : FlatAtSites h₄ (forget h₄).nodeLocus μ) :
    Semipositive (sphereScalar μ hW hf) i p := by
  let _ := hp.2
  obtain ⟨S,h⟩ := sphere_levi_trace μ hW hp
  intro a
  change 0 ≤ hessian j₄ (Fₙ i) a (j₄ a) p
  rw [h, complex_rotation]
  exact trace_nonnegative hp.1 S (c₄ a)

theorem sphere_current (hd : 0 < d₄) (hm : FlatAtSites h₄ (specialSites h₄) μ) :
    let N := sphereScalar μ hW (flat_nodes h₄ hm)
    RepresentsCurrent h₄ ((2 * π ^ 2) • StableReal.Joint.logarithmic h₄)
      (fun j => extDeriv ((N.metrics.connections.potential 0).form j)) :=
  semipositive_current (sphereScalar μ hW (flat_nodes h₄ hm))
    (fun _ _ h => sphere_positive μ hW h (flat_nodes h₄ hm)) (sphere_bounded μ hW hd hm)

theorem sphere_log_representative (h : 2 < 2 * 0 + n) (hd : 0 < WP.dimension 0 n) :
    ∃ (ν : SourceMetric h) (_ : FlatAtSites h (specialSites h) ν)
      (A : NormalWindows (frames h)) (ha : AdaptedWindows A) (N : Scalar h 0),
        N.value = rawValue ν (genusZero_uniformizes h) ha ∧
        (∀ j, ∀ y ∈ smoothOpen h j, Semipositive N j y) ∧
        RepresentsCurrent h ((2 * π ^ 2) • StableReal.Joint.logarithmic h)
          (fun j => extDeriv ((N.metrics.connections.potential 0).form j)) := by
  obtain ⟨q,rfl⟩ : ∃ q, n = q + 3 := ⟨n - 3,by omega⟩
  obtain ⟨ν,hν⟩ := thick_metric h
  obtain ⟨A,ha⟩ := adapted_windows (frames h) h
  exact ⟨ν,hν,A,ha,_,sphere_scalar_raw ν ha (flat_nodes h hν),
    fun _ _ hy => sphere_positive ν ha hy (flat_nodes h hν),sphere_current ν ha hd hν⟩

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
