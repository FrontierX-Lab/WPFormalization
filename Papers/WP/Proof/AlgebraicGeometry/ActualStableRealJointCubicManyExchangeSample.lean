import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchange

/-! Integrable physical volume samples with a closed two-form in the background. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

variable (E : (realDiagram (arrows hr)).closedForms 2) (G : CrossWeight hr)

abbrev manySampleDensity (i : I₁) (y : V) :=
  G.value i y * liouville (Ω₁ i y + E.val.val i y)

def manySample :=
  coveredMass hr (fun i y => G.value i y * liouville (Ω₁ i y + E.val.val i y))

theorem many_sample_integrable (l : b₀) :
    Integrable fun y => ((V₀).normalized S₀ l).realWeight y *
      (G.value (i₀ l) y * liouville (Ω₁ (i₀ l) y + E.val.val (i₀ l) y)) := by
  have hi := K.fixed_sample_integrable E.val.val (fun i => (E.val.property.1 i).continuousOn) l
  have hh := G.integrable_mul l hi (fun _ hw => by rw [hw,zero_mul])
  refine hh.congr (Eventually.of_forall fun y => ?_)
  ring

theorem many_sample_continuous (i : I₁) (x : V) (hx : x ∈ interior hr i) :
    ContinuousAt (K.manySampleDensity E G i) x := by
  have hq := (scalar_closed hr K.N i hx.2).1
  have he := ((onInterior hr E).closed i x hx).1
  exact (G.smooth i x hx).continuousAt.mul ((liouville_continuous _).continuousAt.comp (hq.add he))

theorem many_liouville_pull {d : ℕ} (Q E : Alt d 2) (A : RealModel d →L[ℝ] RealModel d) :
    liouville (Q.compContinuousLinearMap A + E.compContinuousLinearMap A) =
      A.det * liouville (Q + E) :=
  liouville_pullback (Q + E) A

theorem many_sample_compatible : DensityCompatible hr (K.manySampleDensity E G) := by
  intro e x hx hy
  have hg : G.value e.i x = G.value e.j ((Y₀).arrow e x) := G.invariant e x hx hy
  have hq : Ω₁ e.i x = (Ω₁ e.j ((Y₀).arrow e x)).compContinuousLinearMap
      (fderiv ℝ ((Y₀).arrow e) x) := scalar_compatible hr K.N K.height e x hx hy
  have he : E.val.val e.i x = (E.val.val e.j ((Y₀).arrow e x)).compContinuousLinearMap
      (fderiv ℝ ((Y₀).arrow e) x) := E.val.property.2.2 e x hx
  rw [manySampleDensity,manySampleDensity,hg,hq,he,many_liouville_pull,mul_left_comm]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
