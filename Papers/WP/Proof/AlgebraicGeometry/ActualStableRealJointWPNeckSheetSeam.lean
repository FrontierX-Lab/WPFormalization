import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetMatch

/-! Continue the signed monodromy along the seam between the two branch points. -/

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
local notation "Γ" => linearGroup (BorderedWP.markedImage ρ)
local notation "π₀" => OrbitSurface.projection Γ
local notation "op" => oldPoint (Γ) ∘ π₀
local notation "X" => CompleteSurface (BorderedWP.markedImage ρ)

variable {R : ℝ} (hr : 0 < R)
    (i : Fin n) {f : ℂ → CompleteSurface (BorderedWP.markedImage ρ)}
    (hf : Conformal (BorderedWP.markedImage ρ) f 0)
    (he : f 0 = markedCentre ρ i)
    (H : ℂ → ℍ) (hc : ContinuousOn H (halfSheet R))
    (hs : ∀ z ∈ halfSheet R, f (Complex.cosh z - 1) =
      oldPoint (linearGroup (BorderedWP.markedImage ρ)) (OrbitSurface.projection _ (H z)))
local notation "i₀" => (Complex.ofReal (Real.pi / 2) * Complex.I)

include hr hf he hc hs in
theorem sheet_seam :
    ∃ a : D₀, H (i₀) = ρ.val.hom (a * (P).generator i * a⁻¹) • H (-(i₀)) := by
  obtain ⟨a,t,ht,ha⟩ := sheet_match h ρ hr i hf he H hc hs
  let d := lift ρ (a * (P).generator i * a⁻¹)
  let V := Ioo 0 Real.pi
  let u := fun t : ℝ => (t : ℂ) * Complex.I
  have hu : Continuous u := by unfold u; fun_prop
  have hp (t : ℝ) (ht : t ∈ V) : u t ∈ halfSheet R := strip_edge hr ht
  have hn (t : ℝ) (ht : t ∈ V) : -(u t) ∈ halfSheet R := by
    obtain ⟨_,_,hc',hd⟩ := hp t ht
    exact ⟨by simp [u],by simpa [u] using hr,by rwa [Complex.cosh_neg],
      by rwa [Complex.cosh_neg]⟩
  have h₁ : ContinuousOn (fun t => H (u t)) V := hc.comp hu.continuousOn (fun _ h => hp _ h)
  have h₂ : ContinuousOn (fun t => d.val • H (-(u t))) V :=
    (isometry_smul ℍ d.val).continuous.comp_continuousOn (hc.comp hu.neg.continuousOn
      (fun _ h => hn _ h))
  have he' (t : ℝ) (ht : t ∈ V) : π₀ (H (u t)) = π₀ (d.val • H (-(u t))) := by
    refine Eq.trans ?_ (OrbitSurface.projection_smul (Γ) d _).symm
    apply (oldPoint_isOpenEmbedding (Γ)).injective
    have hf' := hs _ (hn t ht)
    rw [Complex.cosh_neg] at hf'
    exact (hs _ (hp t ht)).symm.trans hf'
  have hv : Real.pi / 2 ∈ V := ⟨by positivity,by linarith [Real.pi_pos]⟩
  rw [← lift_smul] at ha
  refine ⟨a,?_⟩
  rw [← lift_smul]
  exact (OrbitSurface.projection_isCoveringMap (Γ)).eqOn_of_comp_eqOn isPreconnected_Ioo
    h₁ h₂ (fun t ht => he' t ht) ht ha hv


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
