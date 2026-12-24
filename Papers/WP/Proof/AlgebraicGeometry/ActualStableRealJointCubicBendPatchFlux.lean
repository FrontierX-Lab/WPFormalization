import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendPatch

/-! Evaluate the same angular data at any second cut level. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

/-- Vary only the endpoint of the curvature segment, keeping the collar and the phase fixed. -/
def sharedFlux (S : K.PatchList) (k : ℕ) (δ b : ℝ) (l : b₀) (y : V) : ℝ :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    flux (K.N.metrics.curvature 0 i y - K.moment i y • K.innerBend S k i y)
      (b • K.innerBend S k i y) (b • K.innerAngle S k i y)
      (fderiv ℝ (K.radialCut δ i) y)

theorem shared_self (S : K.PatchList) (k : ℕ) (δ : ℝ) :
    K.sharedFlux S k δ a = K.physicalFlux S k δ := rfl

variable {b : ℝ} (L : MeasuredCut hr t b) (hp : L.projection = K.projection)

include hp in
theorem shared_barrier (j : ℕ) : L.barrier j = K.barrier j := by
  funext i y
  rw [barrier, barrier, shield, shield, hp]

theorem transfer_inner_angle (ht : L.atlas = K.atlas) (S : K.PatchList) (k : ℕ) :
    L.innerAngle (K.transferList L hp S) k = K.innerAngle S k := by
  funext i y
  rw [innerAngle, innerAngle, unitAngle, unitAngle, K.transfer_weight L hp,
    K.transfer_angle L hp, K.shared_barrier L hp, connection, connection, ht, hp]

theorem transfer_inner_bend (ht : L.atlas = K.atlas) (S : K.PatchList) (k : ℕ) :
    L.innerBend (K.transferList L hp S) k = K.innerBend S k := by
  funext i y
  rw [innerBend, innerBend, unitBend, unitBend, unitAngle, unitAngle,
    K.transfer_weight L hp, K.transfer_angle L hp, K.transfer_bend L hp,
    K.shared_barrier L hp, connection, connection, bending, bending, ht, hp]

theorem transfer_physical (ht : L.atlas = K.atlas) (hn : L.N = K.N)
    (S : K.PatchList) (k : ℕ) (δ : ℝ) :
    L.physicalFlux (K.transferList L hp S) k δ = K.sharedFlux S k δ b := by
  funext l y
  rw [physicalFlux, K.transfer_inner_angle L hp ht, K.transfer_inner_bend L hp ht,
    hn, moment, hp]
  rfl

include hp in
theorem shared_flux (ht : L.atlas = K.atlas) (hn : L.N = K.N)
    (S : K.PatchList) (hS : K.FullBand S) :
    ∃ U : L.PatchList, L.FullBand U ∧ ∀ k δ, L.physicalFlux U k δ = K.sharedFlux S k δ b :=
  ⟨K.transferList L hp S, K.transfer_full L hp S hS, K.transfer_physical L hp ht hn S⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
