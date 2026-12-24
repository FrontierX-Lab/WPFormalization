import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFrameLog
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapSmooth

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

def transverseCoord (i : J₀) (x : V) : ℂ := (sectionAt hr t).coord i (c₂ x)

theorem transverse_arrow (e : Arrow S₀) :
    ∃ R : V → ℂ, ∀ᶠ y in 𝓝 e.x, ContinuousAt R y ∧ y ∈ e.branch.change.source ∧
      transverseCoord hr t e.j (e.branch.change y) =
        Complex.exp (R y) * transverseCoord hr t e.i y := by
  let L := Descent.exception (markedProjection hr) t
  have h (y : V) (hy : y ∈ e.branch.change.source) : c₂ y ∈ (Y₀).overlap e := by
    change c₁ (c₂ y) ∈ e.branch.change.source
    simpa using hy
  have hu := e.branch.change.open_source.eventually_mem e.branch.center
  have hc : ∀ᶠ y in 𝓝 e.x, ContinuousAt (fun z => L.changeFrame e (c₂ z)) y := by
    filter_upwards [hu] with y hy
    exact ((L.smooth e).continuousOn.continuousAt
      ((Y₀).overlapOpen e |>.mem_nhds (h y hy))).comp (c₂).continuous.continuousAt
  obtain ⟨R,hR⟩ := frame_log hc (L.nonzero e _ (h e.x e.branch.center))
  refine ⟨R,?_⟩
  filter_upwards [hu,hR] with y hy h₁
  refine ⟨h₁.1,hy,?_⟩
  rw [h₁.2]
  have he := (sectionAt hr t).transform e _ (h y hy)
  change _ = (sectionAt hr t).coord e.j (c₂ (e.branch.change (c₁ (c₂ y)))) at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact he.symm

theorem transverse_neq {i : J₀} {x : V} (hx : x ∈ D₀ i)
    (hs : Smooth ((Q).curve i x).prestable.projection) : transverseCoord hr t i x ≠ 0 := by
  apply section_nonzero hr t i
  · change c₁ (c₂ x) ∈ D₀ i
    simpa using hx
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hs

theorem transverse_cont {i : J₀} {x : V} (hx : x ∈ D₀ i) :
    ContinuousAt (transverseCoord hr t i) x := by
  have h : c₂ x ∈ (Y₀).chart i := by
    change c₁ (c₂ x) ∈ D₀ i
    simpa using hx
  exact (((sectionAt hr t).smooth i).continuousOn.continuousAt
    ((Y₀).chartOpen i |>.mem_nhds h)).comp (c₂).continuous.continuousAt

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
