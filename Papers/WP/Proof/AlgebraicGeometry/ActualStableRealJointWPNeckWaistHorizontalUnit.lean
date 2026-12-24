import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalPrimary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTraceDomain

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

abbrev Family (δ : ℝ) := (l : N) → Finset (HorizontalPatch K (J l) δ)

variable {K} {δ : ℝ} {i : Index (families (stable_succ hr))}
variable {x τ : RealModel (WP.dimension g (n + 1))}

def patchSum (S : Finset (HorizontalPatch K i δ)) (x : E) := ∑ p ∈ S, p.weight x

def weightTotal (S : Family K δ) (j : J₀) (y : E) :=
  ∑ l, ∑ p ∈ S l, p.traceWeight j y

theorem weightTotal_ge (S : Family K δ) (l : N) (y : E) :
    patchSum (S l) y ≤ weightTotal S (J l) y := by
  classical
  refine le_trans (b := ∑ p ∈ S l, p.traceWeight (J l) y)
    (Finset.sum_le_sum fun p _ => p.trace_ge y) ?_
  exact Finset.single_le_sum (f := fun b => ∑ p ∈ S b, p.traceWeight (J l) y)
    (fun b _ => Finset.sum_nonneg fun p _ => p.trace_nonneg _ _) (Finset.mem_univ l)

theorem weightTotal_smooth (S : Family K δ) (j : J₀) (hx : x ∈ interior hr j) :
    ContDiffAt ℝ 1 (weightTotal S j) x :=
  ContDiffAt.sum fun _ _ => ContDiffAt.sum fun p _ => p.trace_smooth j hx

theorem weightTotal_change (S : Family K δ) (e : Arrow S₀) (hx : x ∈ (Y₀).overlap e) :
    weightTotal S (s₀ e) x = weightTotal S (t₀ e) ((a₀ e) x) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun p _ => p.trace_change e hx


def angleTotal (S : Family K δ) (j : J₀) := ∑ l, ∑ p ∈ S l, p.traceAngle j

def bendTotal (S : Family K δ) (j : J₀) := ∑ l, ∑ p ∈ S l, p.traceBend j

theorem total_pair (S : Family K δ) (hx : x ∈ interior hr i) :
    Differentials (angleTotal S i) (bendTotal S i) x :=
  Differentials.sum fun _ _ => Differentials.sum fun p _ => p.trace_pair i hx

theorem total_compatible (S : Family K δ) :
    CompatibleOn (Y₀) (interior hr) (angleTotal S) ∧
    CompatibleOn (Y₀) (interior hr) (bendTotal S) := by
  constructor
  · intro e y hy hm
    apply ContinuousAlternatingMap.ext
    intro u
    simp only [angleTotal, Finset.sum_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
    rw [(trace_compatible p).1 e y hy hm]
    rfl
  intro e y hy hm
  apply ContinuousAlternatingMap.ext
  intro u
  simp only [bendTotal, Finset.sum_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
  rw [(trace_compatible p).2 e y hy hm]
  rfl


def unitAngle (S : Family K δ) (i : J₀) :=
  divideAngle (weightTotal S i) (angleTotal S i)

def unitBend (S : Family K δ) (i : J₀) :=
  divideBend (weightTotal S i) (angleTotal S i) (bendTotal S i)

theorem unit_pair (S : Family K δ) (hx : x ∈ interior hr i)
    (hu : weightTotal S i x ≠ 0) :
    Differentials (unitAngle S i) (unitBend S i) x :=
  divide_pair (weightTotal_smooth S i hx) hu (total_pair S hx)


def unitRegion (S : Family K δ) (i : J₀) :=
  {x | x ∈ interior hr i ∧ weightTotal S i x ≠ 0}

theorem unit_open (S : Family K δ) (i : J₀) : IsOpen (unitRegion S i) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  exact Filter.inter_mem ((interior_open hr i).mem_nhds hy.1)
    ((weightTotal_smooth S i hy.1).continuousAt.eventually_ne hy.2)

theorem unit_change (S : Family K δ) (e : Arrow S₀) (x : E) (hx : x ∈ (Y₀).overlap e) :
    x ∈ unitRegion S (s₀ e) ↔ (a₀ e) x ∈ unitRegion S (t₀ e) := by
  simp only [unitRegion, Set.mem_ofPred_eq, interior_on_arrow hr e x hx, weightTotal_change S e hx]

theorem unit_compatible (S : Family K δ) :
    CompatibleOn (Y₀) (unitRegion S) (unitAngle S) ∧
    CompatibleOn (Y₀) (unitRegion S) (unitBend S) := by
  constructor
  · intro e y hy hm
    unfold unitAngle divideAngle
    rw [weightTotal_change S e hy, (total_compatible S).1 e y hy hm.1]
    rfl
  intro e y hy hm
  have h := (unit_change S e y hy).mp hm
  let f := fun i z => (weightTotal S i z)⁻¹
  have hf : f (s₀ e) =ᶠ[𝓝 y] f (t₀ e) ∘ (a₀ e) := by
    filter_upwards [((Y₀).overlapOpen e).eventually_mem hy] with z hz
    exact congrArg Inv.inv (weightTotal_change S e hz)
  have hg : DifferentiableAt ℝ (f (t₀ e)) ((a₀ e) y) :=
    ((weightTotal_smooth S _ h.1).inv h.2).differentiableAt one_ne_zero
  have hj := (((Y₀).smooth e).contDiffAt (((Y₀).overlapOpen e).mem_nhds hy)).differentiableAt
    (by simp)
  unfold unitBend divideBend
  rw [show fderiv ℝ (fun z => (weightTotal S (s₀ e) z)⁻¹) y = _ from hf.fderiv_eq,
    fderiv_comp y hg hj, weightTotal_change S e hy, (total_compatible S).1 e y hy hm.1,
    (total_compatible S).2 e y hy hm.1]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    realModelOneWedge_apply]
  rfl


theorem total_direction (S : Family K δ) (hx : x ∈ K.strip i)
    (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    angleTotal S i x ![τ] = weightTotal S i x ∧ fderiv ℝ (weightTotal S i) x τ = 0 ∧
    ∀ v, bendTotal S i x ![τ, v] = -fderiv ℝ (weightTotal S i) x v := by
  have hd : HasFDerivAt (weightTotal S i)
      (∑ l, ∑ p ∈ S l, fderiv ℝ (p.traceWeight i) x) x :=
    HasFDerivAt.fun_sum fun _ _ => HasFDerivAt.fun_sum
      fun p _ => ((p.trace_smooth i hx.1).differentiableAt one_ne_zero).hasFDerivAt
  rw [hd.fderiv]
  simp only [angleTotal, bendTotal, weightTotal, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply,
    _root_.sum_apply, ← Finset.sum_neg_distrib]
  constructor
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun p _ =>
      (p.trace_direction i hx hn ht).1
  constructor
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun p _ =>
      (p.trace_direction i hx hn ht).2.1
  intro v
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun p _ =>
    (p.trace_direction i hx hn ht).2.2 v

theorem unit_direction (S : Family K δ) (hx : x ∈ K.strip i)
    (hu : weightTotal S i x ≠ 0) (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    unitAngle S i x ![τ] = 1 ∧ ∀ v, unitBend S i x ![τ, v] = 0 := by
  obtain ⟨hα, hτ, hA⟩ := total_direction S hx hn ht
  exact divide_turn (weightTotal_smooth S i hx.1) hu hα hτ hA

end HorizontalPatch

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
