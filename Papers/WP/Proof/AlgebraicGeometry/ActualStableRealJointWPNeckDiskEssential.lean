import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskClosed

/-! A punctured disk containing no label away from its centre cannot bound a pants seam. -/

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


include hφ hr in
theorem central_side (c : CutComponent a)
    (hcl : axisWall a ⊆ frontier (componentRegion a c))
    (ho : ∀ z ∈ componentRegion a c, p z ∈ A₀)
    (hA : ∀ u, 0 < ‖u‖ → ‖u‖ ≤ 1 → φ u ∈ range p)
    (b : Word) (hb : b ∈ componentStabilizer a c) : Commute a.deck b := by
  obtain ⟨f,hf⟩ := coordinate_exists E φ hφ
  let v (t : I) := (ρ (circleParam t.val) : ℂ)
  have hv : Continuous v := continuous_subtype_val.comp (ρ.continuous.comp
    (continuous_circleParam.comp continuous_subtype_val))
  let u (t : I) := v t * (v 0)⁻¹
  have hu : Continuous u := hv.mul continuous_const
  have hn (t : I) : ‖v t‖ = 1 := Circle.norm_coe _
  have hu₀ : u 0 = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mp ((hn 0).symm ▸ one_ne_zero))
  have hu₁ : u 1 = 1 := by
    have h : v 1 = v 0 := congrArg (fun z : Circle => (ρ z : ℂ)) circleParam_closes.symm
    unfold u
    rw [h]
    exact hu₀
  let B (q : I × M) := φ (u q.1 * f q.2)
  have hB : Continuous B := hφ.continuous.comp
    ((hu.comp continuous_fst).mul (f.continuous.comp continuous_snd))
  have hp : Continuous p := E.continuous.comp (projection_local R).continuous
  have hc : IsClosed (B₀) := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  have ht : closure (componentRegion a c) ⊆ p ⁻¹' B₀ :=
    closure_minimal (fun z hz => image_mono ball_subset_closedBall (ho z hz))
      (hc.preimage hp)
  have he (z) (hz : z ∈ closure (componentRegion a c)) :
      φ (f (p z)) = p z ∧ ‖f (p z)‖ ≤ 1 := by
    obtain ⟨w,hw,hw'⟩ := ht hz
    have hh := mem_closedBall_zero_iff.mp hw
    rw [← hw',hf w (by linarith)]
    exact ⟨rfl,hh⟩
  have hO (t) (z) (hz : z ∈ closure (componentRegion a c)) : B (t, p z) ∈ range p := by
    dsimp only [B]
    by_cases h : f (p z) = 0
    · rw [h,mul_zero,← h,(he z hz).1]
      exact mem_range_self _
    have h' : ‖u t * f (p z)‖ = ‖f (p z)‖ := by
      unfold u
      rw [norm_mul,norm_mul,norm_inv,hn,hn,inv_one,one_mul,one_mul]
    exact hA _ (by rw [h']; exact norm_pos_iff.mpr h) (by rw [h']; exact (he z hz).2)
  let q : C(I, ℍ) := ⟨fun t => a.axis (t.val * a.period),
    a.isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  have hq (t : I) : p (q t) = B (t,p (a.axis 0)) := by
    have h : p (a.axis 0) = φ (v 0) := by simpa [v] using hr 0
    dsimp only [B,u]
    rw [h,hf _ ((hn 0).trans_le (by norm_num)),mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mp ((hn 0).symm ▸ one_ne_zero)),mul_one]
    exact hr t
  have hd : q 1 = (a.deck : PSL2) • a.axis 0 := by simp [q,a.translates]
  have h := restricted_transport E (Homeomorph.refl M) (Homeomorph.refl ℍ)
    (fun _ => rfl) (a := a) rfl c hcl B hB hO
    (fun z hz => by simp only [B,hu₀,one_mul]; exact (he _ hz).1)
    (fun z hz => by simp only [B,hu₁,one_mul]; exact (he _ hz).1)
    q hq (by simp [q]) a.deck hd b hb
  have hi : b = a.deck⁻¹ * b * a.deck := by
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    refine WP.V5.IntrinsicLift.psl_eq_one_of_fix_open _ univ isOpen_univ univ_nonempty ?_
    intro z _
    rw [mul_smul,inv_smul_eq_iff]
    exact (h z).symm
  change a.deck * b = b * a.deck
  exact (congrArg (a.deck * ·) hi).trans (by group)

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
