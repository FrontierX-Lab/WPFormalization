import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetCusp

/-! The lift matches its opposite side by positive, conjugated monodromy at a branch value. -/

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
theorem sheet_match :
    ∃ (a : D₀) (t : ℝ), t ∈ Ioo 0 Real.pi ∧
      H (t * Complex.I) =
        ρ.val.hom (a * (P).generator i * a⁻¹) • H (-(t * Complex.I)) := by
  obtain ⟨b,D,hb⟩ := sheet_cusp h ρ i hf he
  obtain ⟨r,hr',hh⟩ := branch_small hr D
  let C := b ∘ branchLog
  have hC : ContinuousOn C (halfDisk r) := by
    intro z hz
    obtain ⟨_,hc',hv,_⟩ := hh z hz
    exact ((hb _ hv).1.comp hc').continuousWithinAt
  have hH := hc.mono (show halfDisk r ⊆ halfSheet R from fun _ hz => (hh _ hz).1)
  have hπ (z) (hz : z ∈ halfDisk r) : π₀ (C z) = π₀ (H z) := by
    obtain ⟨hz',_,hv,he'⟩ := hh z hz
    apply (oldPoint_isOpenEmbedding (Γ)).injective
    exact (hb _ hv).2.1.symm.trans ((congrArg f he').trans (hs z hz'))
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hr' Real.pi_pos)
  have hu := (lt_min_iff.mp ht').1
  let u := (t : ℂ) * Complex.I
  have h₀ : u ∈ halfDisk r := by
    refine ⟨by simpa [u,abs_of_pos ht] using hu,by simp [u],?_⟩
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have h₁ : -u ∈ halfDisk r :=
    ⟨by simpa [u,abs_of_pos ht] using hu,by simp [u],neg_ne_zero.mpr h₀.2.2⟩
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff (Γ) _ _).mp (hπ _ h₁)
  obtain ⟨a,rfl⟩ := (lift ρ).surjective d
  have h₂ : ContinuousOn (fun z => (lift ρ a).val • C z) (halfDisk r) :=
    (isometry_smul ℍ _).continuous.comp_continuousOn hC
  have h₃ : (lift ρ a).val • C u = H u := by
    apply (OrbitSurface.projection_isCoveringMap (Γ)).eqOn_of_comp_eqOn
      (half_disk_connected hr') h₂ hH _ h₁ hd h₀
    exact fun z hz => (OrbitSurface.projection_smul (Γ) (lift ρ a) _).trans (hπ z hz)
  have h₄ : C u = ρ.val.hom ((P).generator i) • C (-u) := by
    unfold C
    rw [Function.comp_apply,Function.comp_apply,show branchLog u = _ from turn_log ht,
      (hb _ (hh _ h₁).2.2.1).2.2]
  refine ⟨a,t,⟨ht,(lt_min_iff.mp ht').2⟩,?_⟩
  change (lift ρ a).val • C (-u) = H (-u) at hd
  rw [lift_smul] at h₃ hd
  change H u = _ • H (-u)
  rw [← h₃,← hd,h₄,map_mul,map_mul,map_inv,mul_smul,mul_smul,inv_smul_smul]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
