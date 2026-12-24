import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyWeightMain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyExchange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapCompose

/-! Move any chosen mark to the active position without altering the full integral. -/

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

open Sparse.Cubic.JointCap Sparse.Cubic.ManyCap
variable {m : ℕ} (u : Fin (m + 1) → Fin n) (L : ∀ j, MeasuredCut hr (u j) a)
    (σ : Fin (m + 1) → Equiv.Perm (Fin (n + 1))) (r : Fin (m + 1) → ℕ)
local notation "mv" ρ:max => movedClosed (arrows hr) (StableReal.atlas hr₁) hr₁ ρ 2

def manyRaw (E : (Y₀).closedForms 2) (s : ℝ) :=
  coveredMass hr fun i y =>
    (∏ j, iteratedDeriv (r j) (rise s) (K.otherMoment (σ j) (u j) i y)) *
      liouville (Ω₁ i y + E.val.val i y)

theorem many_raw_eq (hK : ActualReflection hr₁ K.J)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (E : (Y₀).closedForms 2)
    {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    K.manyRaw u σ r E s = K.manySample E (K.manyWeight u L σ hK hL r hs hu) := rfl

theorem many_raw_move (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (hM : ∀ j, GoodPotential hr₁ (L j).N)
    (E : (Y₀).closedForms 2) (j : Fin (m + 1)) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    K.manyRaw u σ r E s =
      (L j).manyRaw u (fun b => (σ b).trans (σ j).symm) r ((mv (σ j)) E) s := by
  rw [K.many_raw_eq u L σ r hK hL E hs hu,
    (L j).many_raw_eq u L _ r (hL j) hL _ hs hu]
  have hE : (mv (σ j).symm) ((mv (σ j)) E) = E := by
    rw [← moved_comp,Equiv.symm_trans_self,moved_refl]
  conv_lhs => rw [← hE]
  refine K.many_sample_exchange (L j) (σ j) hK hN (hL j) (hM j) _ _ _ ?_
  intro i i' φ x hp hx
  have hy := pair_interior hp hx
  rw [many_value,many_value]
  refine Finset.prod_congr rfl fun b _ => ?_
  have hh := K.joint_moment_change hK (L j) (hL j) hx.2 hy.2 hp.2.2.2.2.self_of_nhds
    ((σ j).symm (σ b 0)) ((σ j).symm (σ b (u b).succ))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
  exact congrArg (iteratedDeriv (r b) (rise s)) hh.symm

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
