import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainDisk

/-! A fiberwise analytic disk off the markings has a holomorphic lift. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric
local notation "σ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {y : RealModel (WP.dimension g n)}
    {r : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) y)).prestable.projection]
    (e : UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) y)) r)
local notation "Γ₀" => linearGroup (BorderedWP.markedImage r)


theorem plain_patch_lift [IsClosedImmersion (v₀ y)] {d : ℝ} {c : ℂ} (hd : 0 < d)
    (a : ℂ → Point X₀) (hf : ∀ w, a w ≫ pr = v₀ y)
    (ho : ∀ w ∈ ball c d, Brody.Plot a w ∧ ∀ k, a w ≠ v₀ y ≫ (σ₀) k) :
    ∃ b : ℂ → ℍ, ∀ w ∈ ball c d, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ b w ∧ plane h i e (b w) = a w := by
  let _ := (domains h i).affine
  let K := e.choose
  let G : ℂ → Surface h (Y₀ y) := fun b =>
    ⟨pullback.lift (a b) (𝟙 k₀) (by rw [hf,Category.id_comp]),pullback.lift_snd _ _ _⟩
  let j := pullback.fst (pr) (v₀ y)
  have hG (b : ℂ) : (G b).point ≫ j = a b := pullback.lift_fst _ _ _
  have hc (w : ℂ) (hw : w ∈ ball c d) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (K ∘ G) w :=
    (K.contMDiff.of_le (by simp)).contMDiffAt.comp w
      (plot_smooth h _ G ((ho w hw).1.fibre (pr) (v₀ y) hf))
  have hk (w : ℂ) (hw : w ∈ ball c d) : K (G w) ∈ range (oldPoint Γ₀) := by
    apply (ordinary_iff r).mpr
    intro k he
    have h' : G w = marked h k := K.injective (he.trans (e.choose_spec k).symm)
    apply (ho w hw).2 k
    rw [← hG,h']
    exact pullback.lift_fst _ _ _
  obtain ⟨b,hb⟩ := plain_lift Γ₀ hd (K ∘ G) hc hk
  refine ⟨b,fun w hw => ⟨(hb w hw).1,?_⟩⟩
  have he := K.eq_symm_apply.mpr (hb w hw).2
  exact (congrArg (fun t : Surface h (Y₀ y) => t.point ≫ j) he.symm).trans (hG w)

theorem plain_disk_lift [IsClosedImmersion (v₀ y)] {d : ℝ} (hd : 0 < d) (a : ℂ → Point X₀)
    (hf : ∀ w, a w ≫ pr = v₀ y)
    (ho : ∀ w ∈ closedBall (0 : ℂ) d, Brody.Plot a w ∧ ∀ k, a w ≠ v₀ y ≫ (σ₀) k) :
    ∃ b : ℂ → ℍ, ∀ w ∈ ball (0 : ℂ) d, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ b w ∧
      plane h i e (b w) = a w :=
  plain_patch_lift h i e hd a hf fun _ hw => ho _ (ball_subset_closedBall hw)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
