import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentBalance

/-! Bounded scalar tests on the smooth locus of a measured collision chart. -/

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
structure CrossWeight where
  value : J₀ → V → ℝ
  smooth : ∀ i y, y ∈ interior hr i → ContDiffAt ℝ 1 (value i) y
  invariant : ∀ e y, y ∈ (Y₀).overlap e → y ∈ interior hr ((Y₀).source e) →
    value ((Y₀).source e) y = value ((Y₀).target e) ((Y₀).arrow e y)
  bounded : ∃ C : ℝ, ∀ i y, y ∈ interior hr i → ‖value i y‖ ≤ C

def crossProfile {u : ℝ → ℝ} {c C : ℝ} (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) (hm : ∀ z, ‖u z‖ ≤ C) : CrossWeight hr where
  value i := u ∘ K.moment i
  smooth i _ hy := (K.cap_profile hu hc i hy).1
  invariant e y hy hi := congrArg u (K.moment_change e y hy hi)
  bounded := ⟨C,fun _ _ _ => hm _⟩

theorem cross_profile_deriv {u : ℝ → ℝ} {c C : ℝ} (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) (hm : ∀ z, ‖u z‖ ≤ C) (i : J₀)
    {y : V} (hy : y ∈ interior hr i) :
    fderiv ℝ ((K.crossProfile hu hc hm).value i) y =
      deriv u (K.moment i y) • fderiv ℝ (K.moment i) y :=
  (K.cap_profile hu hc i hy).2

variable (G : CrossWeight hr)

def crossFluxTerm (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  G.value i y * (K.heightCapFlux k ε u l y -
    u (K.moment i y) * K.heightCapCoeff k ε l y) +
    u (K.moment i y) * (((V₀).normalized S₀ l).realWeight y *
      bendCoeff (K.N.metrics.curvature 0 i y) (-(localized hr t ε).curvature.val i y)
        (collisionAngular hr t ε i y) (fderiv ℝ (G.value i) y) k)

def crossFluxBalance (H : Height hr₁) (R : ℝ) (k : ℕ) (ε : ℝ) (u : ℝ → ℝ)
    (l : b₀) (y : V) :=
  (W₂) H R (i₀ l) y * K.crossFluxTerm G k ε u l y +
    G.value (i₀ l) y * K.heightCapEdge H R k ε u l y

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
