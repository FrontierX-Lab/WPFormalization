import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTraceDirection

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

theorem patch_speed (p : HorizontalPatch K i δ) (_hx : x ∈ interior hr i)
    (hn : liouville (K.N.metrics.curvature 0 i x) ≠ 0)
    (ht : ∀ z, (K.N.metrics.curvature 0 i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    fderiv ℝ p.weight x τ = 0 := by
  by_cases hy : x ∈ p.domain
  · exact (p.primary x hy hn τ ht).2
  have hz : p.weight =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@p.covered x) hy)
  rw [hz.fderiv_eq, fderiv_zero]
  rfl

theorem patch_contraction (p : HorizontalPatch K i δ) (_hx : x ∈ interior hr i)
    (hn : liouville (K.N.metrics.curvature 0 i x) ≠ 0)
    (ht : ∀ z, (K.N.metrics.curvature 0 i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    p.patchAngle x ![τ] = p.weight x ∧
    ∀ v, p.patchCurvature x ![τ, v] = -fderiv ℝ p.weight x v := by
  by_cases hy : x ∈ p.domain
  · have hw := (p.primary x hy hn τ ht).1
    constructor
    · rw [patchAngle, ContinuousAlternatingMap.smul_apply, hw, smul_eq_mul, mul_one]
    intro v
    rw [patchCurvature, realModelOneWedge_apply, Fin.sum_univ_two]
    have h₀ : (0 : Fin 2).removeNth ![τ, v] = ![v] := by funext j; fin_cases j; rfl
    have h₁' : (1 : Fin 2).removeNth ![τ, v] = ![τ] := by funext j; fin_cases j; rfl
    simp [h₀, h₁', hw, (p.primary x hy hn τ ht).2]
  have hz : p.weight =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@p.covered x) hy)
  simp [patchAngle, patchCurvature, hz.fderiv_eq, hz.self_of_nhds, one_zero]

theorem patch_change (p : HorizontalPatch K i δ) {j : J₀} (e : Arrow S₀)
    (h₁' : (Y₀).source e = j) (h₂ : (Y₀).target e = i) (hx : x ∈ (Y₀).overlap e)
    (hi : x ∈ K.strip j) (hn : liouville (K.N.metrics.curvature 0 j x) ≠ 0)
    (ht : ∀ z, (K.N.metrics.curvature 0 j x) ![τ, z] = -fderiv ℝ (K.moment j) x z) :
    let f := (Y₀).arrow e
    let L := fderiv ℝ f x
    (p.patchAngle (f x)).compContinuousLinearMap L ![τ] = p.weight (f x) ∧
    fderiv ℝ (p.weight ∘ f) x τ = 0 ∧
    ∀ v, (p.patchCurvature (f x)).compContinuousLinearMap L ![τ, v] =
      -fderiv ℝ (p.weight ∘ f) x v := by
  subst j i
  intro f L
  have hy := ((K.strip_change e x hx).mp hi).1
  have hj : DifferentiableAt ℝ f x := (((Y₀).smooth e).contDiffAt
    (((Y₀).overlapOpen e).mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨hn', ht'⟩ := K.velocity_transfer e hx hi hn ht
  obtain ⟨hα, hA⟩ := p.patch_contraction hy hn' ht'
  rw [fderiv_comp x ((p.patch_smooth hy).differentiableAt one_ne_zero) hj]
  refine ⟨?_, p.patch_speed hy hn' ht', ?_⟩
  · change p.patchAngle (f x) (L ∘ ![τ]) = _
    rw [show L ∘ ![τ] = ![L τ] by funext r; fin_cases r; rfl]
    exact hα
  intro v
  change p.patchCurvature (f x) (L ∘ ![τ, v]) = _
  rw [show L ∘ ![τ, v] = ![L τ, L v] by funext r; fin_cases r <;> rfl]
  exact hA _

theorem trace_direction (p : HorizontalPatch K i δ) (j : J₀) (hx : x ∈ K.strip j)
    (hn : liouville (K.N.metrics.curvature 0 j x) ≠ 0)
    (ht : ∀ z, (K.N.metrics.curvature 0 j x) ![τ, z] = -fderiv ℝ (K.moment j) x z) :
    p.traceAngle j x ![τ] = p.traceWeight j x ∧ fderiv ℝ (p.traceWeight j) x τ = 0 ∧
    ∀ v, p.traceBend j x ![τ, v] = -fderiv ℝ (p.traceWeight j) x v := by
  obtain ⟨I', hJ, e, he, h⟩ := p.trace_expansion j hx.1
  let w := fun l => p.weight ∘ (Y₀).arrow (e l)
  have heq : p.traceWeight j =ᶠ[𝓝 x] fun y => ∑ l, w l y := h.mono fun _ hy => hy.1
  have hd (l : I') : DifferentiableAt ℝ (w l) x :=
    ((p.patch_smooth (he l).2.2.2.2).differentiableAt one_ne_zero).comp x
      ((((Y₀).smooth (e l)).contDiffAt
        (((Y₀).overlapOpen _).mem_nhds (he l).2.2.1)).differentiableAt (by simp))
  have hw : HasFDerivAt (fun y => ∑ l, w l y) (∑ l, fderiv ℝ (w l) x) x :=
    HasFDerivAt.fun_sum (fun l _ => (hd l).hasFDerivAt)
  have hc := fun l => p.patch_change (e l) (he l).1 (he l).2.1 (he l).2.2.1 hx hn ht
  rw [heq.fderiv_eq, hw.fderiv, h.self_of_nhds.1, h.self_of_nhds.2.1, h.self_of_nhds.2.2]
  simp only [ContinuousAlternatingMap.sum_apply, _root_.sum_apply, ← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_congr rfl fun l _ => (hc l).1,
    Finset.sum_eq_zero fun l _ => (hc l).2.1,
    fun v => Finset.sum_congr rfl fun l _ => (hc l).2.2 v⟩


end HorizontalPatch

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
