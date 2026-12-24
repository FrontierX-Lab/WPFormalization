import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiUpper

/-! The vertical derivative of a normalized marked parameter never vanishes. -/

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

variable {j : Index (families (stable_succ hr))} {x : Model (WP.dimension g (n + 1))}
  (hx : x ∈ (domains (stable_succ hr) j).coordinates.domain)
  [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection]
  (S : System (Drop.forget (stable_succ hr)) ((domains (stable_succ hr)).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains (stable_succ hr)) j x
local notation "X" => Surface (stable_succ hr) Y
local notation "V" => Model (WP.dimension g (n + 1))
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains (stable_succ hr)) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains (stable_succ hr) j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization (stable_succ hr) (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains (stable_succ hr)) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g (n + 1)) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains (stable_succ hr)) j y
local notation "Y₁" y:max => Surface (stable_succ hr) (Z y)
local notation "A" y:max => above (hr := (stable_succ hr)) (j := j) (x := y)

local notation "G₀" y:max => sheet hr (Z y)

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk
local notation "ε" => actualMarkedOpenEvaluation

local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (base))
local notation "fr" => FramedChart.frames (domains h₊ j) 0
local notation "frame" y:max => fibreFrame (LocalChart.point coords y) fr
local notation "π" y:max => pullback.fst pr (LocalChart.point coords y)

omit [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection] in
theorem normalized_regular {B : V × ℂ → place} {e : ℂ} {f b : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (D : AtMark Y) (l : Retained.Chart Y 0)
    (hz : b 0 = 0) (ha : AnalyticAt ℂ b 0)
    (hd : deriv b 0 * D.frameValue l (frame x) = 1)
    (he : ∀ᶠ z in 𝓝 0, D.D.point (b z) ≫ π x = B (x, e + f z)) :
    deriv f 0 ≠ 0 := by
  have hn : deriv b 0 ≠ 0 := left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have ht := ha.continuousAt.tendsto
  rw [hz] at ht
  have hm := (he.and (ht.eventually (closedBall_mem_nhds _ D.D.pos))).and
    (ha.hasStrictDerivAt.eventually_left_inverse hn)
  apply Uniformization.deriv_ne_zero_of_injOn hf hm
  intro u hu v hv huv
  have hp : D.D.point (b u) = D.D.point (b v) := by
    apply pullback.hom_ext
    · exact hu.1.1.trans ((congrArg (fun c => B (x,e+c)) huv).trans hv.1.1.symm)
    · exact (D.D.ground_eq hu.1.2).trans (D.D.ground_eq hv.1.2).symm
  have hb := D.D.inj hu.1.2 hv.1.2 hp
  exact hu.2.symm.trans ((congrArg _ hb).trans hv.2)

theorem inverse_parameter {F f : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hz : F 0 = 0)
    (hd : deriv F 0 ≠ 0) (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 = 0 ∧
      deriv w 0 = (deriv F 0)⁻¹ * deriv f 0 ∧ ∀ᶠ z in 𝓝 0, F (w z) = f z := by
  let u := HasStrictDerivAt.localInverse F (deriv F 0) 0 hF.hasStrictDerivAt hd
  have hu : AnalyticAt ℂ u (F 0) := hF.analyticAt_localInverse hd
  have he : deriv u (F 0) = (deriv F 0)⁻¹ :=
    (hF.hasStrictDerivAt.to_localInverse hd).hasDerivAt.deriv
  have hu₀ : u (F 0) = 0 := (hF.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hg : ∀ᶠ z in 𝓝 (F 0), F (u z) = z := hF.hasStrictDerivAt.eventually_right_inverse hd
  rw [←show f 0 = F 0 from h₀.trans hz.symm] at hu he hu₀ hg
  exact ⟨u ∘ f, hu.comp hf, hu₀, by rw [deriv_comp _ hu.differentiableAt
    hf.differentiableAt, he], hf.continuousAt.eventually hg⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
