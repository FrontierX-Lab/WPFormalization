import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySheet

/-! Read the hyperbolic metric using a local lift of the original frame. -/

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


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk Brody

variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0)
local notation "σ" => F.prestable.marks 0
local notation "ε" => actualMarkedOpenEvaluation
local notation "π₀" => F.prestable.projection

variable (p : Point B) [Smooth (cartesianStableFamily F p).prestable.projection]
local notation "G" => cartesianStableFamily F p
local notation "f₀" => pullback.fst (π₀) p
local notation "l₀" => fibreFrame p r
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))
local notation "half" => Brody.expand 0 (1 / 2)

def centralDisk (z : ℂ) : Point F.prestable.curve :=
  (sheet hr (G) ((half) z)).point ≫ (f₀)

theorem central_cover : CoverDisk F p (centralDisk hr F p) := by
  have hq (z : ℂ) : (sheet hr (G) ((half) z)).point ≫ pullback.snd (π₀) p =
      𝟙 _ := (sheet hr (G) ((half) z)).ground
  refine ⟨?_,inferInstance,fun z hz => ?_⟩
  · rw [centralDisk,show (half) 0 = 0 by simp [Brody.expand],sheet_zero]
    exact cartesianMarks_fst (π₀) p F.prestable.marks F.prestable.section_eq 0
  · have ht : (half) z ∈ 𝔻₀ := by
      simpa [Brody.expand] using expand_mem (x := 0) (r := 1 / 2) (by norm_num) hz
    refine ⟨(Plot.expand_disk (a := fun w => (sheet hr (G) w).point)
      (sheet_plot hr (G) ht)).post (f₀),?_,?_⟩
    · rw [centralDisk,Category.assoc,pullback.condition,← Category.assoc,hq,Category.id_comp]
    · intro i he
      apply sheet_avoids hr (G) ((half) z) i
      apply pullback.hom_ext
      · exact he.trans
          (cartesianMarks_fst (π₀) p F.prestable.marks F.prestable.section_eq i.succ).symm
      · exact (hq z).trans ((G).prestable.section_eq _).symm

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
