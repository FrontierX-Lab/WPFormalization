import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeCompatible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeVolume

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

open Physical.SmoothCurves Physical.Boundary Weak


def residual (t : Fin n) (a ε : ℝ) (η : J₀ → V → Alt d₀ 1) (i : J₀) :
    V → Alt d₀ 1 := η i + (-a) • collisionAngular hr t ε i

def remainderForm (t : Fin n) (a ε : ℝ) (B : J₀ → V → Alt d₀ 2) (i : J₀) :
    V → Alt d₀ 2 := B i + a • (localized hr t ε).curvature.val i

def WeakPair (η : J₀ → V → Alt d₀ 1) (B : J₀ → V → Alt d₀ 2) : Prop :=
  CompatibleOn (Y₀) (interior hr) η ∧ CompatibleOn (Y₀) (interior hr) B ∧
  ∀ i, ∀ x ∈ interior hr i, Differentials (η i) (B i) x

theorem subtract_pair (t : Fin n) (a ε : ℝ) (η : J₀ → V → Alt d₀ 1) (B : J₀ → V → Alt d₀ 2)
    (hη : CompatibleOn (Z₁) (smoothOpen hr₁) η)
    (hB : CompatibleOn (Z₁) (smoothOpen hr₁) B)
    (hd : ∀ i, ∀ x ∈ smoothOpen hr₁ i, Differentials (η i) (B i) x) :
    WeakPair hr (residual hr t a ε η) (remainderForm hr t a ε B) := by
  refine ⟨?_,?_,fun i x hx => (hd i x hx.2).add (residue_weak hr t a ε i hx.1 hx.2)⟩
  · intro e x hx hs
    have he := section_nonzero hr t _ hs.1 hs.2.2
    simp only [residual,Pi.add_apply,Pi.smul_apply]
    rw [small_compatible hr hη e x hx hs,collisionAngular_overlap hr t ε e hx he]
    rfl
  intro e x hx hs
  simp only [remainderForm,Pi.add_apply,Pi.smul_apply]
  rw [small_compatible hr hB e x hx hs,(localized hr t ε).curvature.property.2.2 e x hx]
  rfl

theorem restore_pair (N : Scalar hr₁ 0) (t : Fin n) (a ε : ℝ) (B : J₀ → V → Alt d₀ 2)
    (i : J₀) (x : V) :
    regularPart hr N t a ε i x + remainderForm hr t a ε B i x =
      N.metrics.curvature 0 i x + B i x := by
  rw [regularPart,remainderForm,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,neg_smul]
  abel

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
