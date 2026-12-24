import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskOpposite

/-! Orient the two sides using a local disk, without any global planar model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

local notation "A₀" => φ '' ball (0 : ℂ) 1
local notation "B₀" => φ '' closedBall (0 : ℂ) 1


variable (hpos : ∀ γ : ℂ → ℍ, γ 0 = a.axis 0 →
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0 → (∃ δ : ℝ, 0 < δ ∧ InjOn γ (ball 0 δ)) →
    positive (invFun φ ∘ (E ∘ referenceProjection R) ∘ γ))

include hpos hφ hr in
theorem direction
    (U : C(ℝ, ℝ)) (hi : Injective U) (hu : ∀ x, circleParam (U x) = ρ (circleParam x))
    {b : ℝ} (hb : b = 1 ∨ b = -1) (hp : ∀ x, U (x + 1) = U x + b) :
    (b = 1 ∧ (∀ z ∈ componentRegion a s.left, p z ∈ A₀) ∧
      (∀ z ∈ componentRegion a s.right, p z ∉ B₀)) ∨
    (b = -1 ∧ (∀ z ∈ componentRegion a s.left, p z ∉ B₀) ∧
      (∀ z ∈ componentRegion a s.right, p z ∈ A₀)) := by
  obtain ⟨γ,ha,hγ,⟨δ,hδ,hj⟩,hs⟩ := axis_sides s
  let g := invFun φ ∘ p ∘ γ
  have ht : γ 0 = a.axis 0 := by simpa using ha 0
  have hbase := hpos γ ht hγ ⟨δ,hδ,hj⟩
  have hm := (E.continuous.comp (projection_local R).continuous).continuousAt.comp
    hγ.continuousAt
  have hn₀ : p (γ 0) ∈ range φ :=
    ⟨_,by rw [ht]; simpa using (read_axis_all E φ ρ hr 0).symm⟩
  have heq : φ ∘ g =ᶠ[𝓝 (0 : ℂ)] p ∘ γ :=
    (hm.eventually (hφ.isOpen_range.eventually_mem hn₀)).mono fun _ hx => invFun_eq hx
  have hc : ContinuousAt g 0 :=
    hφ.isEmbedding.isInducing.continuousAt_iff.mpr (hm.congr heq.symm)
  have h (x : ℝ) : g (x : ℂ) = (circleParam (U (x / a.period)) : ℂ) := by
    have hx := read_axis_all E φ ρ hr (x / a.period)
    rw [div_mul_cancel₀ _ a.period_pos.ne'] at hx
    rw [hu,show g (x : ℂ) = invFun φ (p (γ (x : ℂ))) from rfl,ha,hx]
    exact leftInverse_invFun hφ.injective _
  have h0 : ‖g 0‖ = 1 := by simpa using
    (congrArg norm (h 0)).trans (Circle.norm_coe _)
  have hn : g 0 ≠ 0 := norm_ne_zero_iff.mp (h0 ▸ one_ne_zero)
  have hpos := positive_flatten hbase hc hn
  have hb' : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have he := sign_along a.period_pos hb' U hi hp h
  by_contra hneg
  apply not_opposite hpos (flatten_at hn) hb'
  have hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z ≠ 0 := hc.eventually (eventually_ne_nhds hn)
  filter_upwards [hs,hz,heq, (Complex.continuous_re.continuousAt (x := 0)).eventually he]
    with z hside hz' hzφ hreal hz0
  by_cases hzi : z.im = 0
  · left
    have hr' : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzi])
    have hnz : z.re ≠ 0 := fun hh' => hz0 (by rw [← hr',hh',Complex.ofReal_zero])
    exact (show 0 < (flatten (g 0) (g z)).re * z.re * b from by
      have hv := hreal hnz
      rw [hr'] at hv
      exact hv)
  right
  change (flatten (g 0) (g z)).im * z.im * b < 0
  rw [flatten_im h0]
  have hsmall (h : p (γ z) ∈ A₀) : ‖g z‖ < 1 := by
    change φ (g z) = p (γ z) at hzφ
    rwa [← hzφ,hφ.injective.mem_set_image,mem_ball_zero_iff] at h
  have hlarge (h : p (γ z) ∉ B₀) : 1 < ‖g z‖ :=
    lt_of_not_ge fun h' => h ⟨_,mem_closedBall_zero_iff.mpr h',hzφ⟩
  rcases opposite E s φ hφ ρ hr with hS | hS
  · have hb'' := hb.resolve_left fun h' => hneg (Or.inl ⟨h',hS⟩)
    rw [hb'',mul_neg_one,neg_lt_zero]
    rcases lt_or_gt_of_ne hzi with hlt | hgt
    · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.log_pos
        (hlarge (hS.2 _ (hside.2 hlt))))) hlt
    · exact mul_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hz')
        (hsmall (hS.1 _ (hside.1 hgt))))) hgt
  · have hb'' := hb.resolve_right fun h' => hneg (Or.inr ⟨h',hS⟩)
    rw [hb'',mul_one]
    rcases lt_or_gt_of_ne hzi with hlt | hgt
    · exact mul_neg_of_pos_of_neg (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hz')
        (hsmall (hS.2 _ (hside.2 hlt))))) hlt
    · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos
        (hlarge (hS.1 _ (hside.1 hgt))))) hgt

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
