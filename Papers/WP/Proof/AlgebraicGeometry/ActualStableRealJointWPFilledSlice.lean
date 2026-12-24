import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledFibre

/-! Compare each point of a moving algebraic disk to a chart on the actual nearby fibre. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable Pieces
open Collision (stable_succ dimension_succ)
open Physical.Liouville Pieces.Moving.FibreIntegral

namespace Surface

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n}
variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
    (S : System (Drop.forget hr) ((domains hr).curve j x))
    (hx : x ∈ (domains hr j).coordinates.domain)
    [Smooth ((domains hr).curve j x).prestable.projection]
    {a b : Fin S.size → Model (WP.dimension g n) × ℂ → ℂ}

local notation "χ₀" => System.familyCover S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

open Physical.Holonomy.Goldman.Periods WP.V5.Spectral.FilledWeightCocycle
open scoped MatrixGroups

local notation "L₁" i => Patch.familyPoint (System.patch S i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "μ₀" => System.motion S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

local notation "B₀" => Model (WP.dimension g n)
local notation "X₀" => Point (PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable
  (StableMarkedFamilyOver.family (Pieces.family (domains hr) j))))

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.Representation
local notation "P₀" => actualWPPeripheral g n hr
local notation "F₀" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

open Function.Periodic
open scoped UpperHalfPlane


open Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Local.ConformalWitness.CuspDiskFamily

variable (ρ : CuspFamily hr) (F : ∀ y, Point ((domains hr).family j).family.prestable.curve →
  CompleteSurface (markedImage (ρ y)))

local notation "Γ₀" => (fun y => markedImage (ρ y))
local notation "φ₀" i => (fun (y : B₀) (w : ℂ) => F y ((L₁ i) (y, w)))

local notation "C₀" y => Pieces.curve (domains hr) j y
local notation "p₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable
  (StableMarkedFamilyOver.family (Pieces.family (domains hr) j)))
local notation "b₀" y => LocalChart.point (FramedChart.coordinates (domains hr j)) y
local notation "π₀" y => pullback.fst p₀ (b₀ y)

variable (y : Model (WP.dimension g n))

variable [Smooth ((domains hr).curve j y).prestable.projection]
variable (h : S.RegularSlice (comparisons hr) hx (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr)) y)
    (hy : y ∈ (domains hr j).coordinates.domain)
    (T : System (Drop.forget hr) ((domains hr).curve j y))
    (i : Fin S.size) (r : Fin T.size) {z : ℂ}

local notation "δ₀" => h.sliceChange hy T i r

include h in
omit [Smooth ((domains hr).curve j y).prestable.projection] in
theorem on_fibre (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    ∃ p : Surface hr (C₀ y), pushed (j := j) y p = (L₁ i) (y, z) :=
  pushed_point y (h.disk i |>.germ z hz).1.self_of_nhds.2

theorem meet_fibre (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    ∃ r, z ∈ (h.sliceChange hy T i r).source := by
  obtain ⟨p, hp⟩ := on_fibre S hx y h i hz
  obtain ⟨r, w, hw, he⟩ := T.covers ⟨p.point, p.ground⟩
  apply Exists.intro r
  apply (h.source hy T i r).mpr
  refine ⟨hz, w, quarter_small T r (ball_subset_closedBall hw), ?_⟩
  rw [← hp]
  exact congrArg (fun x => x ≫ (π₀ y)) he.symm

theorem slice_inverse (hz : z ∈ (δ₀).source) :
    AnalyticAt ℂ (δ₀).symm (δ₀ z) := by
  let h' := T.regular_centre (comparisons hr) hy (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr))
  exact ((h'.disk r).holomorphic (h.disk i) ((δ₀).map_source hz)).1

theorem Uniformizes.on_slice (hu : Uniformizes (j := j) ρ F y) (hz : z ∈ (δ₀).source) :
    Conformal (Γ₀ y) ((φ₀ i) y) z := by
  obtain ⟨e, _, hF⟩ := hu
  have ht := (h.transfer hy T i r hz).1
  have he := uniformized_disk hr e (T.disk r) (ball_subset_ball (T.disk r).small_lt.le ht)
  apply Conformal.transfer (δ₀) hz (h.analytic hy T i r hz)
    (slice_inverse S hx y h hy T i r hz) he
  filter_upwards [(δ₀).open_source.mem_nhds hz] with w hw
  obtain ⟨hw', hwt⟩ := h.transfer hy T i r hw
  change F y ((L₁ i) (y, w)) = e (parametrization hr (T.disk r) (δ₀ w))
  rw [← hF, pushed, param_point hr (T.disk r) (ball_subset_ball (T.disk r).small_lt.le hw'), hwt]

include h hy in
theorem Uniformizes.fibre (hu : Uniformizes (j := j) ρ F y)
    (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    Conformal (Γ₀ y) ((φ₀ i) y) z ∧
      (Ordinary (Γ₀ y) ((φ₀ i) y z) ↔ ¬ atMark S hx i (y, z)) := by
  obtain ⟨T⟩ := Drop.disk_system hr (C₀ y)
  obtain ⟨r, hr'⟩ := meet_fibre S hx y h hy T i hz
  refine ⟨hu.on_slice S hx ρ F y h hy T i r hr', ?_⟩
  obtain ⟨p, hp⟩ := on_fibre S hx y h i hz
  have he := hu.ordinary ρ F y p
  rw [hp] at he
  exact he

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
