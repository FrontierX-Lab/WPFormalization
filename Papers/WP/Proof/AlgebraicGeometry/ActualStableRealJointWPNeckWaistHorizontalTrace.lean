import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalPatch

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

theorem patch_smooth (p : HorizontalPatch K i δ) (_hx : x ∈ interior hr i) :
    ContDiffAt ℝ 1 p.weight x := p.smooth.contDiffAt

theorem patch_closed (p : HorizontalPatch K i δ) (hx : x ∈ interior hr i) (hy : x ∈ p.domain) :
    Differentials (liftedAngle hr t i p.shift) 0 x :=
  liftedAngle_closed hr t i p.shift hx (p.regular x hy)

def patchAngle (p : HorizontalPatch K i δ) (y : E) :=
  p.weight y • liftedAngle hr t i p.shift y

def patchCurvature (p : HorizontalPatch K i δ) (y : E) :=
  realModelOneWedge (fderiv ℝ p.weight y) (liftedAngle hr t i p.shift y)

theorem patch_pair (p : HorizontalPatch K i δ) (hx : x ∈ interior hr i) :
    Differentials (p.patchAngle) (p.patchCurvature) x := by
  by_cases hy : x ∈ p.domain
  · refine ((p.patch_closed hx hy).smul (p.patch_smooth hx)).congr EventuallyEq.rfl ?_
    filter_upwards with y
    rw [Pi.zero_apply, smul_zero, add_zero]
    rfl
  have hz : p.weight =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@p.covered x) hy)
  refine Differentials.zero.congr ?_ ?_
  · filter_upwards [hz] with y he
    rw [patchAngle, he, Pi.zero_apply, zero_smul]
    rfl
  filter_upwards [eventually_eventually_nhds.mpr hz] with y he
  rw [patchCurvature, EventuallyEq.fderiv_eq he, fderiv_zero, Pi.zero_apply, one_zero]
  rfl

theorem patch_zero (p : HorizontalPatch K i δ) (hy : x ∉ tsupport p.weight) :
    p.patchAngle x = 0 ∧ p.patchCurvature x = 0 := by
  have he : p.weight =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
  simp [patchAngle, patchCurvature, he.self_of_nhds, he.fderiv_eq, one_zero]


theorem patch_pull (p : HorizontalPatch K i δ) {φ : E → E} (hφ : ContDiffAt ℝ 1 φ x)
    (hx : φ x ∈ interior hr i) (hy : φ x ∈ tsupport p.weight) :
    Differentials (fun y => (p.patchAngle (φ y)).compContinuousLinearMap (fderiv ℝ φ y))
      (fun y => (p.patchCurvature (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) x := by
  have hz := ((sectionAt hr t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx.1)
  have hn := section_nonzero hr t i hx.1 hx.2.2
  have hd := corrected_pull_closed (hz.of_le (by simp)) hn (p.regular _ (p.covered hy)) hφ
  have hw := p.patch_smooth hx
  refine (hd.smul (hw.comp x hφ)).congr .rfl ?_
  filter_upwards [hφ.continuousAt.eventually (hw.eventually (by simp)),
    hφ.eventually (by simp)] with y hv ht
  rw [Pi.zero_apply, smul_zero, add_zero, fderiv_comp y (hv.differentiableAt one_ne_zero)
    (ht.differentiableAt one_ne_zero)]
  apply ContinuousAlternatingMap.ext
  intro v
  change realModelOneWedge (fderiv ℝ p.weight (φ y))
      (liftedAngle hr t i p.shift (φ y)) (fderiv ℝ φ y ∘ v) = _
  rw [realModelOneWedge_apply, realModelOneWedge_apply]
  rfl

theorem weight_compact (p : HorizontalPatch K i δ) : HasCompactSupport p.weight := p.compact

theorem weight_inside (p : HorizontalPatch K i δ) : tsupport p.weight ⊆ (Y₀).chart i :=
  fun _ hy => (p.inside (p.covered hy)).1

local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "d₁" e:max x:max => fderiv ℝ (a₀ e) x

def traceWeight (p : HorizontalPatch K i δ) := sheetWeight hr i p.weight

theorem trace_ge (p : HorizontalPatch K i δ) (x : E) : p.weight x ≤ p.traceWeight i x :=
  sheetWeight_ge hr i p.weight (p.weight_compact) (p.weight_inside) (fun y => (p.bounds y).1) x

theorem trace_nonneg (p : HorizontalPatch K i δ) (j : J₀) (x : E) : 0 ≤ p.traceWeight j x :=
  sheetWeight_nonneg hr i p.weight (fun y => (p.bounds y).1) j x

theorem trace_smooth (p : HorizontalPatch K i δ) (j : J₀) (hx : x ∈ interior hr j) :
    ContDiffAt ℝ 1 (p.traceWeight j) x :=
  sheetWeight_regular hr i p.weight (p.weight_compact) (p.weight_inside)
    (fun _ => p.patch_smooth) j x hx

theorem trace_change (p : HorizontalPatch K i δ) (e : Arrow S₀) (hx : x ∈ (Y₀).overlap e) :
    p.traceWeight (s₀ e) x = p.traceWeight (t₀ e) ((a₀ e) x) :=
  sheetWeight_compatible hr i p.weight (p.weight_inside) e x hx


def traceAngle (p : HorizontalPatch K i δ) := sheetForm hr i p.weight (p.patchAngle)
def traceBend (p : HorizontalPatch K i δ) := sheetForm hr i p.weight (p.patchCurvature)

theorem trace_compatible (p : HorizontalPatch K i δ) :
    CompatibleOn (Y₀) (interior hr) (p.traceAngle) ∧
    CompatibleOn (Y₀) (interior hr) (p.traceBend) :=
  ⟨sheetForm_compatible hr i p.weight (p.weight_compact) (p.weight_inside)
    (p.patchAngle) (fun _ hx => (p.patch_pair hx).1)
    (fun _ _ hz => (p.patch_zero hz).1),
   sheetForm_compatible hr i p.weight (p.weight_compact) (p.weight_inside)
    (p.patchCurvature) (fun _ hx => (p.patch_pair hx).2.1)
    (fun _ _ hz => (p.patch_zero hz).2)⟩

theorem trace_expansion (p : HorizontalPatch K i δ) (j : J₀) (hx : x ∈ interior hr j) :
    ∃ (I' : Type) (_ : Fintype I') (e : I' → Arrow S₀),
      (∀ l, (Y₀).source (e l) = j ∧ (Y₀).target (e l) = i ∧ x ∈ (Y₀).overlap (e l) ∧
        (Y₀).arrow (e l) x ∈ tsupport p.weight ∧ (Y₀).arrow (e l) x ∈ interior hr i) ∧
      ∀ᶠ y in 𝓝 x,
        p.traceWeight j y = ∑ l, p.weight ((Y₀).arrow (e l) y) ∧
        p.traceAngle j y = ∑ l, (p.patchAngle ((Y₀).arrow (e l) y)).compContinuousLinearMap
          (fderiv ℝ ((Y₀).arrow (e l)) y) ∧
        p.traceBend j y = ∑ l, (p.patchCurvature ((Y₀).arrow (e l) y)).compContinuousLinearMap
          (fderiv ℝ ((Y₀).arrow (e l)) y) := by
  obtain ⟨I', hJ, e, he, h⟩ := sheetForm_local hr i p.weight (p.weight_compact)
    (p.weight_inside) j x hx
  refine ⟨I', hJ, e, fun l => ?_, ?_⟩
  · obtain ⟨hs, ht, ho, hs'⟩ := he l
    exact ⟨hs, ht, ho, hs', (h.self_of_nhds.1 l).2⟩
  filter_upwards [h] with y hy
  exact ⟨hy.2.1, hy.2.2 1 (p.patchAngle) (fun _ hz => (p.patch_pair hz).1)
    (fun _ _ hz => (p.patch_zero hz).1), hy.2.2 2 (p.patchCurvature)
    (fun _ hz => (p.patch_pair hz).2.1) (fun _ _ hz => (p.patch_zero hz).2)⟩


theorem trace_pair (p : HorizontalPatch K i δ) (j : J₀) (hx : x ∈ interior hr j) :
    Differentials (p.traceAngle j) (p.traceBend j) x := by
  obtain ⟨I', hJ, e, he, h⟩ := p.trace_expansion j hx
  let f := fun l => (Y₀).arrow (e l)
  let α := fun l y => (p.patchAngle (f l y)).compContinuousLinearMap (fderiv ℝ (f l) y)
  let A' := fun l y => (p.patchCurvature (f l y)).compContinuousLinearMap (fderiv ℝ (f l) y)
  have h' (l : I') : Differentials (α l) (A' l) x :=
    p.patch_pull (φ := f l) ((((Y₀).smooth (e l)).contDiffAt
      (((Y₀).overlapOpen _).mem_nhds (he l).2.2.1)).of_le (by simp))
      (he l).2.2.2.2 (he l).2.2.2.1
  refine (Differentials.sum (s := Finset.univ) (fun l _ => h' l)).congr ?_ ?_
  · filter_upwards [h] with y hy
    rw [Finset.sum_apply]
    exact hy.2.1
  filter_upwards [h] with y hy
  rw [Finset.sum_apply]
  exact hy.2.2


end HorizontalPatch

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
