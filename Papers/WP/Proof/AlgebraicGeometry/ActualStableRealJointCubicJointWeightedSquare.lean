import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldSample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightActual

/-! The signed curvature coefficient and the two scalar cutoffs on the second atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (E : FixedClosed hr)

local notation "W₂" => heightWeight (hr := hr)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Holonomy

local notation "F₁" => actualWPStableFN g (n + 1) hr₁ 0 (fun _ => le_rfl)

def fixedSquareDensity (ε : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    fixedVolume (K.N.metrics.curvature 0 i y) (E.form i y)
      (-(localized hr t ε).curvature.val i y) 2 2

def fixedSquareMass (ε : ℝ) :=
  ∑ l, ∫ y, K.fixedSquareDensity E ε l y

def weightedSquareMass (τ : Equiv.Perm (Fin (n + 1))) (u : Fin n) (ε s : ℝ) :=
  ∑ l, ∫ y, rise s (K.otherMoment τ u (i₀ l) y) *
    (rise (s ^ 2) (K.moment (i₀ l) y) * K.fixedSquareDensity E ε l y)

theorem fixed_square_integrable (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (ε : ℝ) (l : b₀) :
    Integrable (K.fixedSquareDensity E ε l) :=
  K.fold_volume E.form (fixedCollision hr t ε).form hc
    (fun i => ((localized hr t ε).curvature.property.1 i).continuousOn.neg) l 2 2

theorem other_measurable (τ : Equiv.Perm (Fin (n + 1))) (u : Fin n) (i : J₀) :
    Measurable (K.otherMoment τ u i) := by
  let _ := actual_marking_countable hr₁
  have h := K.J.point_measurable hr₁ (sectionFN (F₁) K.waist) K.O _ K.cuffs i
  exact (measurable_pairMoment (τ 0) (τ u.succ)).comp h

theorem other_positive {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) (i : J₀) {y : V} (hy : y ∈ interior hr i) :
    0 < K.otherMoment τ u i y := by
  obtain ⟨j,φ,hφ⟩ := pair_path τ hy.1
  have hp := hφ.self_of_nhds
  rw [(K.pair_germ L hK hL hp hy).self_of_nhds]
  exact L.moment_pos j (pair_interior hp hy)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
