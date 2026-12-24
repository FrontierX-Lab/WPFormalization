import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhasePatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeRingWindow

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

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

open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))


def limitLocus (k : ℕ) (l : b₀) :=
  ((V₀).piece l).realSupport ∩ ⋂ r : ℝ, ⋂ (_ : 0 < r),
    closure {y | y ∈ interior hr (i₀ l) ∧ K.barrier k (i₀ l) y ≠ 0 ∧ K.momentAt l y < r}

theorem compact_locus (k : ℕ) (l : b₀) : IsCompact (K.limitLocus k l) :=
  ((V₀).piece l).compactReal.inter_right (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_closure)

theorem locus_patch (hK : ActualReflection hr₁ K.J) (k : ℕ) (l : b₀) {x : V}
    (hx : x ∈ K.limitLocus k l) :
    ∃ p : K.PhasePatch (i₀ l), ∀ᶠ y in 𝓝 x, p.weight y = 1 := by
  have hi := ((V₀).piece l).inside hx.1
  obtain ⟨hz,hs⟩ := K.shield_cluster hK (shieldSize_bounds k).1 (shieldSize_bounds k).2
    (i₀ l) x hi (fun r hp =>
      mem_closure_iff_frequently.mp (Set.mem_iInter₂.mp hx.2 r hp))
  exact K.local_patch hK _ x hi hz hs

theorem finite_patch (hK : ActualReflection hr₁ K.J) (k : ℕ) (l : b₀) :
    ∃ S : Finset (K.PhasePatch (i₀ l)), ∀ x ∈ K.limitLocus k l,
      ∃ p ∈ S, ∀ᶠ y in 𝓝 x, p.weight y = 1 := by
  let U := fun p : K.PhasePatch (i₀ l) => _root_.interior {y | p.weight y = 1}
  have hu : K.limitLocus k l ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨p,hp⟩ := K.locus_patch hK k l hx
    exact Set.mem_iUnion.mpr ⟨p,mem_interior_iff_mem_nhds.mpr hp⟩
  obtain ⟨S,hS⟩ := (K.compact_locus k l).elim_finite_subcover U (fun _ => isOpen_interior) hu
  refine ⟨S,fun x hx => ?_⟩
  obtain ⟨p,hp,hq⟩ := Set.mem_iUnion₂.mp (hS hx)
  exact ⟨p,hp,mem_interior_iff_mem_nhds.mp hq⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
