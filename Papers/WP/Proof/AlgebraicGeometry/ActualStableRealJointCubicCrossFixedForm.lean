import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderHeight

/-! Closed background perturbations compatible with the chart changes on the smooth locus. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)


variable (hr) in
structure FixedClosed where
  form : J₀ → V → Alt d₀ 2
  closed : ∀ i y, y ∈ interior hr i → Differentials (form i) 0 y
  invariant : CompatibleOn (Y₀) (interior hr) form

variable (hr) in
def fixedCollision (t : Fin n) (ε : ℝ) : FixedClosed hr where
  form i := -(localized hr t ε).curvature.val i
  closed i y hy := by
    simpa only [neg_smul,one_smul] using (residue_weak hr t (-1) ε i hy.1 hy.2).closed
  invariant := by
    intro e y hy _
    dsimp only [Pi.neg_apply]
    rw [(localized hr t ε).curvature.property.2.2 e y hy]
    rfl

variable (E : FixedClosed hr)

def fixedBackground (z : ℝ) (i : J₀) := K.N.metrics.curvature 0 i + z • E.form i

theorem fixed_background_closed (z : ℝ) (i : J₀) (y : V) (hy : y ∈ interior hr i) :
    Differentials (K.fixedBackground E z i) 0 y := by
  have h : Differentials (z • E.form i) 0 y := by
    have ht := (E.closed i y hy).smul (f := fun _ => z) contDiffAt_const
    refine ht.congr .rfl ?_
    filter_upwards with x
    simp only [Pi.zero_apply,fderiv_const_apply,smul_zero,add_zero]
    ext v
    simp [realModelOneWedge_apply]
  simpa only [fixedBackground,add_zero] using (scalar_closed hr K.N i hy.2).add h

theorem fixed_background_compatible (z : ℝ) :
    CompatibleOn (Y₀) (interior hr) (K.fixedBackground E z) := by
  intro e y hy hi
  simp only [fixedBackground,Pi.add_apply,Pi.smul_apply]
  rw [scalar_compatible hr K.N K.height e y hy hi,E.invariant e y hy hi]
  rfl

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
