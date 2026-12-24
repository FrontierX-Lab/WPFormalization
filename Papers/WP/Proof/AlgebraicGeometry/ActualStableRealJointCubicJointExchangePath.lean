import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelInclusion

/-! Physical densities and a cutoff on the chart of the reordered marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces Forget Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open Physical.SmoothCurves Physical.Boundary Weak
open Sparse

namespace Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} (hr : 2 < 2 * g + n)

local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "W₂" => heightWeight (hr := hr)

def DensityCompatible (F : J₀ → V → ℝ) : Prop :=
  ∀ (e : Arrow S₀) (x : V), x ∈ (Y₀).overlap e → x ∈ interior hr e.i →
    F e.i x = (fderiv ℝ ((Y₀).arrow e) x).det * F e.j ((Y₀).arrow e x)

def DensityRelabel (τ : Equiv.Perm (Fin (n + 1))) (F F' : J₀ → V → ℝ) : Prop :=
  ∀ (i j : J₀) (φ : V → V) (x : V), x ∈ interior hr i → PairPath (hr := hr) τ i j φ x →
    F i x = (fderiv ℝ φ x).det * F' j (φ x)

variable {hr} (H : Height (stable_succ hr)) (R : ℝ) {τ : Equiv.Perm (Fin (n + 1))}
  {i j : Index (families (stable_succ hr))}
  {φ : RealModel (WP.dimension g (n + 1)) → RealModel (WP.dimension g (n + 1))}
  {x : RealModel (WP.dimension g (n + 1))}

private theorem backward_smooth {Y Z : Physical.Object g (n + 1)}
    (h : relabelStableFamily Y τ ⟶ Z) (hz : Smooth Z.prestable.projection) :
    Smooth Y.prestable.projection := by
  have hh := smooth_transfer (Groupoid.inv h) hz
  exact hh

theorem pair_interior_iff (hx : x ∈ (Y₀).chart i) (hp : PairPath (hr := hr) τ i j φ x) :
    x ∈ interior hr i ↔ φ x ∈ interior hr j := by
  refine ⟨pair_interior hp, fun hy => ?_⟩
  have h := hp.2.2.2.2.self_of_nhds.some
  have hh := backward_smooth h hy.2.2
  exact ⟨hx, (Transfer.inside hr).sub _ hx, hh⟩

def exchangeCutoff (i : J₀) : V → ℝ :=
  (interior hr i).indicator ((W₂) H R i)

theorem exchange_cutoff_arrow (e : Arrow S₀) (hx : x ∈ (Y₀).overlap e) :
    exchangeCutoff (hr := hr) H R e.i x =
      exchangeCutoff (hr := hr) H R e.j ((Y₀).arrow e x) := by
  have hi : x ∈ interior hr e.i ↔ (Y₀).arrow e x ∈ interior hr e.j := interior_on_arrow hr e x hx
  by_cases hs : x ∈ interior hr e.i
  · rw [exchangeCutoff,exchangeCutoff,Set.indicator_of_mem hs,Set.indicator_of_mem (hi.mp hs)]
    exact congrArg (fun z => 1 - rise R z) (small_height hr H e x hx hs)
  rw [exchangeCutoff,exchangeCutoff,Set.indicator_of_notMem hs,
    Set.indicator_of_notMem (fun h => hs (hi.mpr h))]

theorem exchange_cutoff_off (hR : 0 < R) (hx : x ∈ (Y₀).chart i) (hi : x ∉ interior hr i) :
    exchangeCutoff (hr := hr) H R i =ᶠ[𝓝 x] 0 := by
  filter_upwards [small_diverges hr H i x hx hi (2 * R)] with y hy
  by_cases hm : y ∈ interior hr i
  · rw [exchangeCutoff, Set.indicator_of_mem hm, heightWeight, rise_right hR (hy hm),
      sub_self, Pi.zero_apply]
  rw [exchangeCutoff, Set.indicator_of_notMem hm, Pi.zero_apply]

theorem exchange_cutoff_continuous (hR : 0 < R) (hx : x ∈ (Y₀).chart i) :
    ContinuousAt (exchangeCutoff (hr := hr) H R i) x := by
  by_cases hi : x ∈ interior hr i
  · apply (height_smooth H R hi).continuousAt.congr_of_eventuallyEq
    filter_upwards [(interior_open hr _).mem_nhds hi] with y hy
    exact Set.indicator_of_mem hy _
  exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    (exchange_cutoff_off H R hR hx hi)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
