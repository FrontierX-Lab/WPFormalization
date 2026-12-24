import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathArc

/-! The fibrewise conormal normalization varies holomorphically in a marked family. -/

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

omit [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection]
include hx

set_option maxHeartbeats 650000 in
-- The frame and the point of the pullback family are read in their original dependent types.
theorem scalar_family :
    ∃ (M : Scheme.{0}) (_ : IsAffine M) (u : M ⟶ X₀)
      (b : V × ℂ → Point M) (c : V → ℂ), AnalyticAt ℂ c x ∧
      AnalyticPoints b (x, (0 : ℂ)) ∧
      (∀ᶠ q in 𝓝 (x, (0 : ℂ)), b q ≫ u ≫ pr = (coords).point q.1) ∧
      (∀ᶠ y in 𝓝 x, b (y, 0) ≫ u = (coords).point y ≫ (mark) 0) ∧
      ∀ᶠ y in 𝓝 x, ∀ [Smooth (Z y).prestable.projection],
        ∃ (A' : AtMark (Z y)) (l : Retained.Chart (Z y) 0) (t : ℂ → ℂ),
          t 0 = 0 ∧ AnalyticAt ℂ t 0 ∧ c y * A'.frameValue l (frame y) * deriv t 0 = 1 ∧
          ∀ᶠ z in 𝓝 0, A'.D.point (t z) ≫ π y = b (y, z) ≫ u := by
  let _ := (domains h₊ j).affine
  obtain ⟨M,hM,u,hu,b,t,hb,h⟩ := MarkDisk.coordinates (P := domains h₊) (j := j) hx 0
  obtain ⟨W,v,hv⟩ := centered_test ((mark) 0) (pr) ((base).prestable.section_eq 0) u t
  have hc : ⊤ ≤ (coords).point x ⁻¹ᵁ ((mark) 0) ⁻¹ᵁ W := by
    have h' := (hv (b (x, 0)) (b (x, 0)) (by
      rw [hb.self_of_nhds,Category.assoc,← Category.assoc ((mark) 0),
        (base).prestable.section_eq,Category.id_comp])).choose
    rw [hb.self_of_nhds] at h'
    exact h'
  obtain ⟨c,hc₀,hc'⟩ := section_read ((coords).analytic _ hx) hc
    (coefficient (base) fr v)
  refine ⟨M,hM,u,b,c,hc₀,h.self_of_nhds.1,h.mono (fun _ hq => hq.2.1),hb,?_⟩
  filter_upwards [hc',hb,(coords).isOpen.eventually_mem hx,
    (continuousAt_id.prodMk continuousAt_const).eventually (eventually_eventually_nhds.mpr h)]
    with y hy hy' hy₀ hm
  intro hsm
  obtain ⟨hp,hp'⟩ := hy
  let p₀ := (coords).point y
  let _ : IsClosedImmersion p₀ := isClosedImmersion_of_comp_eq_id ((domains h₊).family j).ground p₀
    ((coords).ground_eq hy₀)
  let _ : Smooth (cartesianStableFamily (base) p₀).prestable.projection := hsm
  have hf : AnalyticAt ℂ (fun z : ℂ => (y,z)) 0 := analyticAt_const.prod analyticAt_id
  have hh : AnalyticPoints (fun z => b (y,z)) 0 := by
    filter_upwards [hf.continuousAt.eventually hm.self_of_nhds.1] with z hz w
    exact (hz w).comp (analyticAt_const.prod analyticAt_id)
  rw [← hp']
  apply disk_arc hr (base) fr v p₀ u hp hh hy'
  filter_upwards [hf.continuousAt.eventually hm] with z hz
  have he : (b (y,z) ≫ u) ≫ pr = p₀ := (Category.assoc _ _ _).trans hz.2.1
  obtain ⟨hw,hw'⟩ := hv (b (y,z)) (b (y,0)) (by rw [← Category.assoc,he,hy'])
  refine ⟨he,hw,hw'.trans ?_⟩
  rw [hz.2.2,add_sub_cancel_right]

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
