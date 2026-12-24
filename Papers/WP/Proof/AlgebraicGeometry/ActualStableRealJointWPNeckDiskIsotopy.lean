import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskPair

/-! An oriented lift of a developed chart preserves the positive angular germ. -/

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

theorem plane_isotopy (F : ℍ ≃ₜ ℍ) (ho : IsotopicToIdentity F) (γ : ℂ → ℍ)
    (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0) {δ : ℝ} (hδ : 0 < δ) (hi : InjOn γ (ball 0 δ)) :
    positive (fun z => (F (γ z) : ℂ)) := by
  obtain ⟨H,h₀,h₁,hH,-⟩ := ho
  let g (z) := (γ z : ℂ)
  have ha : AnalyticAt ℂ g 0 :=
    ((UpperHalfPlane.contMDiff_coe _).comp 0 hγ).contDiffAt.analyticAt
  have hn : deriv g 0 ≠ 0 := Uniformization.deriv_ne_zero_of_injOn ha (ball_mem_nhds _ hδ)
    (fun _ hx _ hy h => hi hx hy (UpperHalfPlane.coe_injective h))
  have hpos := positive_coordinate ha.differentiableAt.hasDerivAt hn
    (ha.eventually_analyticAt.mono fun _ hx => hx.continuousAt)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  filter_upwards [hpos,Ioo_mem_nhdsGT hε,Ioo_mem_nhdsGT hδ] with r hr hr' hr''
  obtain ⟨hc,hn',ht⟩ := hr
  let u (z : Circle) := (z : ℂ) * r
  have hh (z : Circle) : dist (u z) 0 = r := by
    simp only [u,dist_zero_right,norm_mul,Circle.norm_coe,one_mul,
      Complex.norm_real,Real.norm_of_nonneg hr'.1.le]
  have hu : Continuous (γ ∘ u) := UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff.mpr
    (continuous_iff_continuousAt.mpr fun z =>
      (he ((hh z).trans_lt hr'.2)).continuousAt.comp
        (continuous_subtype_val.mul continuous_const).continuousAt)
  let A (t : I × Circle) := (H t.1 (γ (u t.2)) : ℂ) - (H t.1 (γ 0) : ℂ)
  have hA : Continuous A :=
    (UpperHalfPlane.continuous_coe.comp (hH.comp
      (continuous_fst.prodMk (hu.comp continuous_snd)))).sub
      (UpperHalfPlane.continuous_coe.comp (hH.comp
        (continuous_fst.prodMk continuous_const)))
  have hne (t : I × Circle) : A t ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h' := (H t.1).injective (UpperHalfPlane.coe_injective h)
    have heq := hi (show u t.2 ∈ ball 0 δ from (hh _).trans_lt hr''.2)
      (mem_ball_self hδ) h'
    have hd := hh t.2
    rw [heq,dist_self] at hd
    exact hr'.1.ne hd
  have he₁ (z : Circle) : A (1,z) = (F (γ (u z)) : ℂ) - (F (γ 0) : ℂ) := by
    change H (1 : I) = F at h₁
    simp only [A,h₁]
  have he₀ (z : Circle) : A (0,z) = g (u z) - g 0 := by
    change H (0 : I) = Homeomorph.refl ℍ at h₀
    simp only [A,h₀,Homeomorph.refl_apply,g,id_eq]
  refine ⟨(UpperHalfPlane.continuous_coe.comp (F.continuous.comp hu)).sub continuous_const,
    fun z => he₁ z ▸ hne (1,z),?_⟩
  exact (turn_homotopy A hA hne he₀ he₁).symm.trans ht

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
