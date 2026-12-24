import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickBoundary

/-! An analytic family of points read in any total-space chart of the family. -/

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

omit [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection] in
theorem read_total {B : V × ℂ → place} {t : place → V × ℂ}
    (h : (germ) B t (x, (0 : ℂ))) {U : Scheme.{0}} [IsAffine U] (u : U ⟶ X₀)
    {b : V × ℂ → Point U} (hb : AnalyticPoints b (x, (0 : ℂ)))
    (he : b (x, 0) ≫ u = B (x, 0))
    (hd : ∀ᶠ z in 𝓝 (x, (0 : ℂ)), b z ≫ u ≫ pr = (coords).point z.1) :
    ∃ a : V × ℂ → V × ℂ, AnalyticAt ℂ a (x, 0) ∧ a (x, 0) = (x, 0) ∧
      ∀ᶠ z in 𝓝 (x, (0 : ℂ)), B (a z) = b z ≫ u ∧ (a z).1 = z.1 := by
  let d := Module.finrank ℂ (V × ℂ)
  let e : (V × ℂ) ≃L[ℂ] Model d :=
    (Module.finBasis ℂ (V × ℂ)).equivFun.toContinuousLinearEquiv
  let k := e (x, 0)
  have hs : e.symm k = (x, 0) := e.symm_apply_apply _
  have hn := e.symm.continuous.tendsto k
  rw [hs] at hn
  have hc : AnalyticPoints (b ∘ e.symm) k := by
    filter_upwards [hn.eventually hb] with z hz c
    exact (hz c).comp (e.symm.analyticAt z)
  have hu : ∀ᶠ z in 𝓝 k, ((b ∘ e.symm) z ≫ u) ≫ pr ≫
      ((domains h₊).family j).ground = 𝟙 _ := by
    filter_upwards [hn.eventually hd,
      hn.eventually (continuousAt_fst.eventually ((coords).isOpen.eventually_mem
        h.1.self_of_nhds.1))] with z hz hz'
    rw [Function.comp_apply, Category.assoc, ← Category.assoc u, ← Category.assoc (b _),
      hz]
    exact (coords).ground_eq hz'
  obtain ⟨a,ha,ha',hg⟩ := read_analytic h u hc (by rw [Function.comp_apply,hs,he]) hu
  have ht := ha.continuousAt.tendsto
  rw [ha'] at ht
  refine ⟨a ∘ e, ha.comp (e.analyticAt _),ha',?_⟩
  filter_upwards [(e.continuous.tendsto (x, 0)).eventually hg,hd,
    continuousAt_fst.eventually ((coords).isOpen.eventually_mem h.1.self_of_nhds.1),
    (ht.comp (e.continuous.tendsto (x, 0))).eventually h.1] with z hz hz' h₁ h₂
  rw [Function.comp_apply,e.symm_apply_apply] at hz
  exact ⟨hz,(coords).injOn h₂.1 h₁ (h₂.2.symm.trans
    ((congrArg (fun p₀ => p₀ ≫ pr) hz).trans ((Category.assoc _ _ _).trans hz')))⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
