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

namespace LocalAngle
variable {K} {i : Index (families (stable_succ hr))} {δ : ℝ}
variable {x τ : RealModel (WP.dimension g (n + 1))}

local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

theorem patch_arrow_horizontal (p : LocalAngle K i δ) {j : J₀} (e : Arrow S₀)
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
    (p.patchAngle (f x)).compContinuousLinearMap L ![τ] = 0 := by
  subst j i
  intro f L
  have hy' := p.covered hy
  have hp := (p.isOpen.eventually_mem hy').mono fun y hy'' => (p.plot y hy'').2
  obtain ⟨hn', v, hv, ht'⟩ := short_velocity K e hx hi hn hm he
    (p.plot _ hy').1 hp w ((lt_min_iff.mp hw).2) ht
  change p.patchAngle (f x) (L ∘ ![τ]) = _
  rw [show L ∘ ![τ] = ![L τ] by funext r; fin_cases r; rfl]
  exact p.patch_horizontal hn' v (hv.trans_lt (lt_min_iff.mp hw).1) ht'

theorem trace_horizontal (p : LocalAngle K i δ) (j : J₀)
    (hi : x ∈ interior hr j) (hn : liouville (K.N.metrics.curvature 0 j x) ≠ 0)
    {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection j y = π₁ (m y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < min δ (1 / 2))
    (ht : ∀ z, (K.N.metrics.curvature 0 j x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) :
    p.traceAngle j x ![τ] = 0 := by
  obtain ⟨I', _, e, he', h⟩ := p.trace_expansion j hi
  rw [h.self_of_nhds.2.1]
  simp only [ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_eq_zero fun l _ => p.patch_arrow_horizontal (e l)
    (he' l).1 (he' l).2.1 (he' l).2.2.1 (he' l).2.2.2.1 hi hn hm he w hw ht

end LocalAngle

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
