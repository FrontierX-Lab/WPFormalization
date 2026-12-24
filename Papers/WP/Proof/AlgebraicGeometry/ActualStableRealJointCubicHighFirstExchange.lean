import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstSwitch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchange

/-! Transport the slow cap into the fast chart with its exact signed coefficient. -/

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

variable {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (τ : Equiv.Perm (Fin (n + 1)))

theorem high_exchange (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (p q : ℕ) (hd : p < d₁) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ b / 4)
    (hv : 3 * s ^ 2 ≤ a / 4) :
    L.pairHighCap τ.symm t p q ε s =
      -orderWeight p * coveredMass hr (K.pencilDensity (onInterior hr (movedCap hr τ.symm u ε))
        (K.crossRise (pow_pos hs 2) hv (q + 1)) (K.fixedOtherRise L hK hL τ hs hu) (p + 1)) := by
  rw [L.pair_high_mass K τ.symm hL hK p q hd ε hs hu hv]
  congr 1
  symm
  let E := onInterior hr (movedCap hr τ.symm u ε)
  let T := fixedCollision hr u ε
  have hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i) := fun i =>
    ((movedCap hr τ.symm u ε).val.property.1 i).continuousOn
  have ht : ∀ i, ContinuousOn (T.form i) ((Y₀).chart i) := fun i =>
    ((localized hr u ε).curvature.property.1 i).continuousOn.neg
  exact density_exchange hr τ (K.pencil_continuous E _ _ (p + 1))
    (L.pencil_continuous T _ _ (p + 1)) (K.pencil_integrable E _ _ hc (p + 1))
    (L.pencil_integrable T _ _ ht (p + 1)) (K.pencil_compatible E _ _ (p + 1))
    (L.pencil_compatible T _ _ (p + 1)) (K.high_relabel L τ hK hN hL hM p q ε hs hu hv)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
