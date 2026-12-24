import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetSmall

/-! For each branch value the positive logarithmic circuit realizes the signed peripheral word. -/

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

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Sphere
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
variable (ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
local notation "Γ" => linearGroup (markedImage ρ)
local notation "π₀" => OrbitSurface.projection Γ
local notation "op" => oldPoint (Γ) ∘ π₀
local notation "X" => CompleteSurface (markedImage ρ)

theorem conformal_affine {G : SurfaceGroup} {Φ : ℂ → CompleteSurface G}
    {w a b : ℂ} (ha : a ≠ 0) (hf : Conformal G Φ (a * w + b)) :
    Conformal G (fun z => Φ (a * z + b)) w := by
  obtain ⟨h₁,u,h₂,h₃⟩ := hf
  let f := fun z : ℂ => a * z + b
  let g := fun z : ℂ => (z - b) / a
  have h₄ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
    apply contMDiff_iff_contDiff.mpr; unfold f; fun_prop
  have h₅ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g := by
    apply contMDiff_iff_contDiff.mpr; unfold g; fun_prop
  refine ⟨h₁.comp w (h₄ w),g ∘ u,(h₅ _).comp _ h₂,?_⟩
  filter_upwards [(h₄ w).continuousAt.eventually h₃] with z hz
  change g (u (Φ (f z))) = z
  change u (Φ (f z)) = f z at hz
  rw [hz]
  simp [g,f,ha]

theorem sheet_cusp (i : Fin n) {f : ℂ → X}
    (hf : Conformal (markedImage ρ) f 0) (he : f 0 = markedCentre ρ i) :
    ∃ (b : ℂ → ℍ) (R : ℝ), ∀ v : ℂ, v.re < R → ContinuousAt b v ∧
      f (Complex.exp v) = (op) (b v) ∧
      b (v + tw) = ρ.val.hom ((P).generator i) • b v := by
  obtain ⟨Q,L,T,hq,hL,hp,hm⟩ := CuspLoop.marked_period ρ (Fₙ)
    (actualWPPeripheral_positive g n h) i hf he
  obtain ⟨A,R,_,_,ha⟩ := cusp_tail hp hq hL
  refine ⟨fun v => T • cuspHeight L A v,R,fun v hv => ?_⟩
  obtain ⟨hs,hd,hi,he',_⟩ := ha v hv
  have hu := zero_lt_one.trans hi
  refine ⟨?_,hs _ he',?_⟩
  · apply (isometry_smul ℍ T).continuous.continuousAt.comp
    apply UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr
    apply hd.continuousAt.congr
    filter_upwards [(Complex.continuous_im.continuousAt.comp hd.continuousAt).eventually
      (lt_mem_nhds hu)] with w hw
    exact (congrArg (fun z : ℍ => (z : ℂ))
      (UpperHalfPlane.ofComplex_apply_of_im_pos hw)).symm
  dsimp only
  rw [cuspHeight_period L A hu,hm]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
