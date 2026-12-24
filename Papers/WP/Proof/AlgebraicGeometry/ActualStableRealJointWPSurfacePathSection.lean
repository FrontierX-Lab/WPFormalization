import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickBoundary

/-! Analytic readings of the conormal frame on the base of the moving disk. -/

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
open MarkDisk
local notation "ε" => actualMarkedOpenEvaluation

theorem section_read {d : ℕ} {M : Scheme.{0}} [IsAffine M] {x : Model d} {a : Model d → Point M}
    (ha : AnalyticPoints a x) {W : M.Opens} (h : ⊤ ≤ a x ⁻¹ᵁ W) (v : Γ(M, W)) :
    ∃ f : Model d → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
      ∃ hy : ⊤ ≤ a y ⁻¹ᵁ W, ε (a y) W hy v = f y := by
  have hm : Set.range (a x) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    exact h (show t ∈ (⊤ : (K₀).Opens) from trivial)
  let s := IsOpenImmersion.lift W.ι (a x) hm
  have hs : s ≫ W.ι = a x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨V,hV,l,r,b,hl,hb,hf⟩ := Position.immersed_lift (𝟙 _) (𝟙 _) W.ι ha
    (Eventually.of_forall fun _ => ⟨_,rfl⟩) s (by rw [Category.comp_id,Category.comp_id,hs])
  rw [Category.comp_id,Category.comp_id] at hl
  refine ⟨_, hb.self_of_nhds (r.appTop (W.topIso.inv v)), ?_⟩
  filter_upwards [hf] with y hy
  have h' : (b y ≫ r) ≫ W.ι = a y := by rw [Category.assoc,←hl,hy]
  have ho : ⊤ ≤ a y ⁻¹ᵁ W := by rw [←h', Scheme.Hom.comp_preimage]; simp
  refine ⟨ho,?_⟩
  rw [actualMarkedOpenEvaluation_factorization _ _ ho _ h']
  rfl

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
