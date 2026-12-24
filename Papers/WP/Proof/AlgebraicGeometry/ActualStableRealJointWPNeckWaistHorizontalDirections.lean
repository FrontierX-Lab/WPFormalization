import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalSecondary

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
local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

namespace HorizontalPatch


variable {K} {δ : ℝ} {i : Index (families (stable_succ hr))}
variable {x τ : RealModel (WP.dimension g (n + 1))}

theorem total_horizontal (S : Family K δ)
    (hi : x ∈ interior hr i) (hn : liouville (K.N.metrics.curvature 0 i x) ≠ 0)
    {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < min δ (1 / 2))
    (ht : ∀ z, (K.N.metrics.curvature 0 i x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) :
    angleTotal S i x ![τ] = 0 ∧ fderiv ℝ (weightTotal S i) x τ = 0 ∧
      ∀ v, bendTotal S i x ![τ, v] = 0 := by
  have hd : HasFDerivAt (weightTotal S i)
      (∑ l, ∑ p ∈ S l, fderiv ℝ (p.traceWeight i) x) x :=
    HasFDerivAt.fun_sum fun _ _ => HasFDerivAt.fun_sum
      fun p _ => ((p.trace_smooth i hi).differentiableAt one_ne_zero).hasFDerivAt
  rw [hd.fderiv]
  simp only [angleTotal, bendTotal, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply,
    _root_.sum_apply]
  have hp {j : J₀} (p : HorizontalPatch K j δ) := p.trace_horizontal i hi hn hm he w hw ht
  exact ⟨Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun p _ => (hp p).1,
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun p _ => (hp p).2.1,
    fun v => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun p _ => (hp p).2.2 v⟩

theorem unit_horizontal (S : Family K δ) (hu : weightTotal S i x ≠ 0)
    (hi : x ∈ interior hr i) (hn : liouville (K.N.metrics.curvature 0 i x) ≠ 0)
    {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < min δ (1 / 2))
    (ht : ∀ z, (K.N.metrics.curvature 0 i x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) :
    unitAngle S i x ![τ] = 0 ∧ ∀ v, unitBend S i x ![τ, v] = 0 := by
  obtain ⟨hα, hτ, hA⟩ := total_horizontal S hi hn hm he w hw ht
  have hd := weightTotal_smooth S i hi
  let g := fun y => (weightTotal S i y)⁻¹
  have hg : fderiv ℝ g x τ = 0 := by
    have he' : g * weightTotal S i =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (hd.continuousAt.eventually_ne hu).mono fun _ hy => inv_mul_cancel₀ hy
    have hg' : DifferentiableAt ℝ g x := (hd.inv hu).differentiableAt one_ne_zero
    have h := DFunLike.congr_fun
      (((hg'.hasFDerivAt.mul (hd.differentiableAt one_ne_zero).hasFDerivAt).fderiv.symm.trans
        he'.fderiv_eq).trans (by simp : fderiv ℝ (fun _ : E => (1 : ℝ)) x = 0)) τ
    simpa [hτ, hu] using h
  constructor
  · rw [unitAngle, divideAngle, ContinuousAlternatingMap.smul_apply, hα, smul_zero]
  intro v
  rw [unitBend, divideBend, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hA, smul_zero, add_zero, realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![τ, v] = ![v] := by funext r; fin_cases r; rfl
  have h₁' : (1 : Fin 2).removeNth ![τ, v] = ![τ] := by funext r; fin_cases r; rfl
  unfold g at hg
  simp [h₀, h₁', hg, hα]

end HorizontalPatch

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
