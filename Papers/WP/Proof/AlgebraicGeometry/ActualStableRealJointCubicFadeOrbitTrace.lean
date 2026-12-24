import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugeOrbitBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBalancedLimit

/-! Contract the angular remainder along the actual orbits on each sheet of the chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

local notation "C" => Fin (Exists.choose (finite hr))

local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "d₁" e:max x:max => fderiv ℝ (a₀ e) x

variable {i j : Index (families (stable_succ hr))}
variable {x τ : RealModel (WP.dimension g (n + 1))}

theorem orbit_trace (p : K.PhasePatch i) (hx : x ∈ K.strip j)
    (hn : liouville ((Q₁) j x) ≠ 0)
    (ht : ∀ z, ((Q₁) j x) ![τ, z] = -fderiv ℝ (K.moment j) x z) (ε G : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (y : J → V),
      (∀ l, y l ∈ p.domain ∧ y l ∈ interior hr i ∧ K.moment i (y l) = K.moment j x) ∧
      K.traceWeight p j x = ∑ l, p.weight (y l) ∧
      K.traceRemainder p ε G j x τ =
        ∑ l, p.weight (y l) * K.orbitConnection ε i (y l) (deriv (p.orbit (y l)) 0) := by
  let hx' := hx.1
  obtain ⟨J,hJ,e,h,hw,hs,ha⟩ := K.trace_joint p hx'
  refine ⟨J,hJ,fun l => (a₀ (e l)) x,?_,hw.self_of_nhds,?_⟩
  · intro l
    obtain ⟨hf,hg,ho,hp,hi⟩ := h l
    have he := K.moment_change (e l) x ho (hf.symm ▸ hx' : x ∈ interior hr (s₀ (e l)))
    rw [hf,hg] at he
    exact ⟨hp,hi,he.symm⟩
  have hd (l : J) := (((Y₀).smooth (e l)).contDiffAt
    (((Y₀).overlapOpen _).mem_nhds (h l).2.2.1)).differentiableAt (by simp)
  let w := fun l => p.weight ∘ (a₀ (e l))
  let u := fun l => K.shiftMass p ∘ (a₀ (e l))
  have h₁ : HasFDerivAt (fun y => ∑ l, w l y) (∑ l, fderiv ℝ (w l) x) x :=
    HasFDerivAt.fun_sum fun l _ => (((K.patch_smooth p (h l).2.2.2.2).differentiableAt
      one_ne_zero).comp x (hd l)).hasFDerivAt
  have h₂ : HasFDerivAt (fun y => ∑ l, u l y) (∑ l, fderiv ℝ (u l) x) x :=
    HasFDerivAt.fun_sum fun l _ => (((K.shiftMass_smooth p (h l).2.2.2.2).differentiableAt
      one_ne_zero).comp x (hd l)).hasFDerivAt
  rw [traceRemainder,ha,hs.fderiv_eq,hw.fderiv_eq,hw.self_of_nhds]
  change (∑ l, (K.patchAngle p ((a₀ (e l)) x)).compContinuousLinearMap (d₁ (e l) x)) ![τ] -
    _ - fderiv ℝ (fun y => ∑ l, u l y) x τ + G * fderiv ℝ (fun y => ∑ l, w l y) x τ = _
  rw [h₁.fderiv,h₂.fderiv]
  simp only [ContinuousAlternatingMap.sum_apply,_root_.sum_apply,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨hf,hg,ho,hp,hi⟩ := h l
  rw [K.branch_remainder p ε G (e l) hf hg ho hx' hp τ,localRemainder]
  subst j i
  obtain ⟨hn',ht'⟩ := K.velocity_transfer (e l) ho hx hn ht
  rw [K.patch_speed p hi hn' ht',mul_zero,add_zero,
    (K.phase_deriv _ hi hn' ht' (p.phase _ hp hi)).deriv,K.orbitConnection_apply]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
