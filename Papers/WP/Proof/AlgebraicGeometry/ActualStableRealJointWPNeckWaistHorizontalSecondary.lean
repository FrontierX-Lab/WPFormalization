import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTransfer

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

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

open Physical.Boundary Physical.SmoothCurves Physical.Weak
open WP.V5.Local.WeilPetersson
variable {hr} {t} {a : ℝ} (K : MeasuredCut hr t a)
local notation "A" => Fin d₀ → ℝ
local notation "E" => RealModel d₀
local notation "π₁" => forgetMarking (P₁) 0
local notation "J" l:max => Cutoff.target (FiniteCover.piece (H₀) l)
local notation "σ" i:max => OpenLineSection.coord (sectionAt hr t) i
local notation "N" => Fin (Exists.choose (Drop.finite hr))
local notation "Y" i:max x:max => Pieces.curve (Q) i (c₁ x)
open Physical.Holonomy

namespace HorizontalPatch
variable {K} {i : Index (families (stable_succ hr))} {δ : ℝ}
variable {x τ : RealModel (WP.dimension g (n + 1))}

local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

theorem patch_arrow_horizontal (p : HorizontalPatch K i δ) {j : J₀} (e : Arrow S₀)
    (hsrc : (Y₀).source e = j) (htgt : (Y₀).target e = i) (hx : x ∈ (Y₀).overlap e)
    (hy : (Y₀).arrow e x ∈ tsupport p.weight)
    (hi : x ∈ interior hr j) (hn : liouville (K.N.metrics.curvature 0 j x) ≠ 0)
    {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection j y = π₁ (m y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < min δ (1 / 2))
    (ht : ∀ z, (K.N.metrics.curvature 0 j x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) :
    let f := (Y₀).arrow e
    let L := fderiv ℝ f x
    (p.patchAngle (f x)).compContinuousLinearMap L ![τ] = 0 ∧
    fderiv ℝ (p.weight ∘ f) x τ = 0 ∧
    ∀ v, (p.patchCurvature (f x)).compContinuousLinearMap L ![τ, v] = 0 := by
  subst j i
  intro f L
  have hy' := p.covered hy
  have hj : DifferentiableAt ℝ f x := (((Y₀).smooth e).contDiffAt
    (((Y₀).overlapOpen e).mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨m', hm', he'⟩ := chart_lift hr K.waist K.J K.O K.plots _ _ (p.inside hy').2
  obtain ⟨hn', w', hv, ht'⟩ := short_velocity K e hx hi hn hm he
    hm' he' w ((lt_min_iff.mp hw).2) ht
  obtain ⟨hα, hw'⟩ := p.secondary _ hy' hn' m' hm' he' w' (hv.trans_lt (lt_min_iff.mp hw).1)
    (L τ) ht'
  rw [fderiv_comp x (p.smooth.differentiable one_ne_zero _) hj]
  refine ⟨?_, hw', ?_⟩
  · change p.patchAngle (f x) (L ∘ ![τ]) = _
    rw [show L ∘ ![τ] = ![L τ] by funext r; fin_cases r; rfl]
    rw [patchAngle]
    change liftedAngle hr t _ p.shift (f x) ![L τ] = 0 at hα
    rw [ContinuousAlternatingMap.smul_apply, hα, smul_zero]
  intro v
  change p.patchCurvature (f x) (L ∘ ![τ, v]) = _
  rw [show L ∘ ![τ, v] = ![L τ, L v] by funext r; fin_cases r <;> rfl]
  rw [patchCurvature, realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![L τ, L v] = ![L v] := by funext r; fin_cases r; rfl
  have h₁' : (1 : Fin 2).removeNth ![L τ, L v] = ![L τ] := by funext r; fin_cases r; rfl
  change fderiv ℝ p.weight (f x) (L τ) = 0 at hw'
  change liftedAngle hr t _ p.shift (f x) ![L τ] = 0 at hα
  simp [h₀, h₁', hw', hα]

theorem trace_horizontal (p : HorizontalPatch K i δ) (j : J₀)
    (hi : x ∈ interior hr j) (hn : liouville (K.N.metrics.curvature 0 j x) ≠ 0)
    {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection j y = π₁ (m y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < min δ (1 / 2))
    (ht : ∀ z, (K.N.metrics.curvature 0 j x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) :
    p.traceAngle j x ![τ] = 0 ∧ fderiv ℝ (p.traceWeight j) x τ = 0 ∧
      ∀ v, p.traceBend j x ![τ, v] = 0 := by
  obtain ⟨I', _, e, he', h⟩ := p.trace_expansion j hi
  let r := fun l => p.weight ∘ (Y₀).arrow (e l)
  have heq : p.traceWeight j =ᶠ[𝓝 x] fun y => ∑ l, r l y := h.mono fun _ hy => hy.1
  have hd (l : I') : DifferentiableAt ℝ (r l) x :=
    (p.smooth.differentiable one_ne_zero _).comp x
      ((((Y₀).smooth (e l)).contDiffAt
        (((Y₀).overlapOpen _).mem_nhds (he' l).2.2.1)).differentiableAt (by simp))
  have hW : HasFDerivAt (fun y => ∑ l, r l y) (∑ l, fderiv ℝ (r l) x) x :=
    HasFDerivAt.fun_sum (fun l _ => (hd l).hasFDerivAt)
  have hc := fun l => p.patch_arrow_horizontal (e l)
    (he' l).1 (he' l).2.1 (he' l).2.2.1 (he' l).2.2.2.1 hi hn hm he w hw ht
  rw [heq.fderiv_eq, hW.fderiv, h.self_of_nhds.2.1, h.self_of_nhds.2.2]
  simp only [ContinuousAlternatingMap.sum_apply, _root_.sum_apply]
  exact ⟨Finset.sum_eq_zero fun l _ => (hc l).1, Finset.sum_eq_zero fun l _ => (hc l).2.1,
    fun v => Finset.sum_eq_zero fun l _ => (hc l).2.2 v⟩

end HorizontalPatch

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
