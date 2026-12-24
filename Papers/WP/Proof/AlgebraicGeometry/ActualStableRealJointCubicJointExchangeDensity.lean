import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangeCutoff

/-! The truncated densities are continuous on the full charts and obey the Jacobian law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces Forget Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open Physical.SmoothCurves Physical.Boundary Weak
open Sparse

namespace Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} (hr : 2 < 2 * g + n)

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
local notation "W₂" => heightWeight (hr := hr)

variable {hr} (H : Height (stable_succ hr)) (R : ℝ) (τ : Equiv.Perm (Fin (n + 1)))
  {i j : Index (families (stable_succ hr))}
  {φ : RealModel (WP.dimension g (n + 1)) → RealModel (WP.dimension g (n + 1))}
  {x y : RealModel (WP.dimension g (n + 1))}

local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (complexify d₀ z)

def FullDensity (F : J₀ → V → ℝ) : Prop :=
  (∀ i, ∀ y ∈ (Y₀).chart i, ContinuousAt (F i) y) ∧
  ∀ (e : Arrow S₀) (x : V), x ∈ (Y₀).overlap e →
    F e.i x = (fderiv ℝ ((Y₀).arrow e) x).det * F e.j ((Y₀).arrow e x)

theorem cutoff_density {F : J₀ → V → ℝ} (hc : ∀ i, ∀ y ∈ interior hr i, ContinuousAt (F i) y)
    (hf : DensityCompatible hr F) {χ : J₀ → V → ℝ}
    (hχ : ∀ i, ∀ x ∈ (Y₀).chart i, ContinuousAt (χ i) x)
    (ho : ∀ i, ∀ x ∈ (Y₀).chart i, x ∉ interior hr i → χ i =ᶠ[𝓝 x] 0)
    (ha : ∀ (e : Arrow S₀) (x : V), x ∈ (Y₀).overlap e →
      χ e.i x = χ e.j ((Y₀).arrow e x)) :
    FullDensity (hr := hr) (χ * F) := by
  constructor
  · intro i x hx
    by_cases hi : x ∈ interior hr i
    · exact (hχ _ _ hx).mul (hc _ _ hi)
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ho i x hx hi] with y hy
    rw [Pi.mul_apply,Pi.mul_apply,hy,Pi.zero_apply,zero_mul]
  intro e x hx
  simp only [Pi.mul_apply]
  rw [← ha e x hx]
  by_cases hi : x ∈ interior hr e.i
  · rw [hf e x hx hi, mul_left_comm]
  rw [(ho e.i x ((Y₀).overlapSub e hx) hi).self_of_nhds,Pi.zero_apply,
    zero_mul,zero_mul,mul_zero]

theorem cutoff_mixed {F F' : J₀ → V → ℝ} (hd : DensityRelabel hr τ F F')
    (hx : x ∈ (Y₀).chart i) (hp : PairPath (hr := hr) τ i j φ x) :
    (relabelCutoff (hr := hr) H R τ * F) i x =
      (fderiv ℝ φ x).det * (exchangeCutoff (hr := hr) H R * F') j (φ x) := by
  simp only [Pi.mul_apply]
  rw [relabel_cutoff_rel H R τ hx hp.2.1 hp.2.2.2.2.self_of_nhds]
  by_cases hi : x ∈ interior hr i
  · rw [hd i j φ x hi hp, mul_left_comm]
  rw [exchangeCutoff,Set.indicator_of_notMem (mt (pair_interior_iff hx hp).mpr hi),
    zero_mul,zero_mul,mul_zero]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
