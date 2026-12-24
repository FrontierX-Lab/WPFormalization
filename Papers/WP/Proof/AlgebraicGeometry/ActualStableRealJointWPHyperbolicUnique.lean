import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRatioDescent

/-! A compatible Liouville solution is unique on each compact smooth fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

open Physical.Liouville ComplexEtale.Pieces.Moving.FibreIntegral
open ComplexEtale.Pieces.Moving.FibreIntegral.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Z₀" => (ver E 1, ver E Complex.I)
variable {hr} {C} [Smooth C.prestable.projection]


variable (S : System (Drop.forget hr) C)
  {J : E →L[ℝ] E} {x : E} {K : Cover (Fin S.size) J x}
  {A B : Curvature K} {φ ψ : Fin S.size → E × ℂ → ℝ}


variable (hk : ∀ i j, (K.change i j).coord = (S.disk i).small.change (S.disk j).small)

include hk in
omit [Smooth C.prestable.projection] in
theorem small_locus (i : Fin S.size) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) : locus K i z := by
  refine Or.inr ⟨i, Or.inl ?_⟩
  rw [hk]
  exact ⟨hz, z, hz, rfl⟩

include hk in
theorem hyperbolic_unique (h : Hyperbolic A φ) (h' : Hyperbolic B ψ)
    (i : Fin S.size) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    φ i (x, z) = ψ i (x, z) := by
  obtain ⟨r, he⟩ := ratio_exists S hk h h'
  have hr' : LocalRatio x r := by
    intro y
    obtain ⟨l, w, hw, hw'⟩ := small_cover S y
    have hu := small_locus S hk l hw
    exact ⟨(S.disk l).small, w, φ l, ψ l, hw, Surface.ext
      ((param_point hr (S.disk l).small hw).trans hw'), h.1 l, h'.1 l,
      (h.2 l w hu).1, (h'.2 l w hu).1, (isOpen_ball.eventually_mem hw).mono (he l)⟩
  exact sub_eq_zero.mp ((he i z hz).symm.trans (hr'.zero _))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
