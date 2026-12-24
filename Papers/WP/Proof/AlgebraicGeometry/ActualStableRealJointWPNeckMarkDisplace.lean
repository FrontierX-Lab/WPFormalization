import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkAmbient
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkBump

/-! A single family implements all small displacements inside the motion disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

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

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



local notation "D₀" => ball (0 : ℂ) 1
variable (φ : ℂ → M) [ChartedSpace ℂ M]
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (ho : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
local notation "χ₀" => invFunOn φ D₀

variable [T2Space M] [CompactSpace M]

include hi ho in
theorem local_disks {a : ℂ} (ha : a ∈ D₀) (ha' : a ≠ 0) :
    ∃ (H : ℂ → M ≃ₜ M) (K U : Set ℂ) (f : ℂ → ℂ),
      IsCompact K ∧ K ⊆ D₀ ∧ 0 ∉ K ∧ U ∈ 𝓝 a ∧ HasCompactSupport f ∧ ContDiff ℝ 1 f ∧
      Continuous (fun q : ℂ × M => H q.1 q.2) ∧ (∀ z, H 0 z = z) ∧
      (∀ t, EqOn (H t) id (φ '' K)ᶜ) ∧
      (∀ z ∈ U, ∀ w ∈ U, H (w-z) (φ z) = φ w ∧ PositiveGerm (H (w-z)) (φ z)) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ D₀, H t (φ z) = φ (z + t * f z) ∧ z + t * f z ∈ D₀ := by
  obtain ⟨r,hr,hK⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds ha) (isClosed_singleton.isOpen_compl.mem_nhds ha'))
  let b : ContDiffBump a := ⟨r/4,r/2,by positivity,by linarith⟩
  let K := closedBall a b.rOut
  have hk : K ⊆ D₀ ∩ {(0 : ℂ)}ᶜ :=
    Subset.trans (closedBall_subset_ball (show b.rOut < r from half_lt_self hr)) hK
  obtain ⟨e,d,hd,hc,he⟩ := global_bump b
  have h₀ : d 0 = 0 := hd.self_of_nhds
  have he' (t : ℂ) : EqOn (e t) id Kᶜ := by
    intro z hz
    rw [he,b.zero_of_le_dist (le_of_not_ge (show ¬dist z a ≤ b.rOut from hz)),
      zero_smul,add_zero]
    rfl
  obtain ⟨H,hH,hI,hO,hD⟩ :=
    ambient_slide φ hi ho e hc (isCompact_closedBall _ _) (fun _ h => (hk h).1) he'
  have hu : ∀ᶠ q : ℂ × ℂ in 𝓝 (a,a), d (q.2-q.1) = q.2-q.1 := by
    have ht : ContinuousAt (fun q : ℂ × ℂ => q.2-q.1) (a,a) :=
      continuousAt_snd.sub continuousAt_fst
    exact ht.eventually (show ∀ᶠ u in 𝓝 (a-a), d u = u from by rw [sub_self]; exact hd)
  obtain ⟨S,hS,T,hT,hst⟩ := mem_nhds_prod_iff.mp hu
  let U := S ∩ T ∩ ball a b.rIn
  have hU : U ∈ 𝓝 a := inter_mem (inter_mem hS hT) (ball_mem_nhds _ b.rIn_pos)
  let f (z : ℂ) : ℂ := b z
  have hs : HasCompactSupport f := b.hasCompactSupport.comp_left (g := Complex.ofReal)
    Complex.ofReal_zero
  have hf : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨H,K,U,f,isCompact_closedBall _ _,fun _ h => (hk h).1,
    fun h => (hk h).2 rfl,hU,hs,hf,hH,?_,hO,?_,?_⟩
  · intro z
    by_cases hz : z ∈ φ '' K
    · obtain ⟨w,hw,rfl⟩ := hz
      rw [hI _ _ (hk hw).1,he,h₀,smul_zero,add_zero]
    exact hO 0 hz
  · intro z hz w hw
    have hz' : z ∈ D₀ := (hk (ball_subset_closedBall (ball_subset_ball b.rIn_lt_rOut.le
      hz.2))).1
    have h₁ : d (w-z) = w-z := hst (show (z,w) ∈ S ×ˢ T from ⟨hz.1.1,hw.1.2⟩)
    constructor
    · rw [hI _ _ hz',he,b.one_of_mem_closedBall (ball_subset_closedBall hz.2),one_smul,h₁]
      exact congrArg φ (by abel)
    apply slide_read φ hi ho (H _) _ (hD _) (hI _) hz'
    filter_upwards [isOpen_ball.eventually_mem hz.2] with x hx
    refine (analyticAt_id.add (analyticAt_const (v := d (w-z)))).congr ?_
    filter_upwards [isOpen_ball.eventually_mem hx] with u hu'
    rw [he,b.one_of_mem_closedBall (ball_subset_closedBall hu'),one_smul]
    rfl
  filter_upwards [hd] with t ht
  intro z hz
  have hu : e t z = z + t * f z := by rw [he,ht,Complex.real_smul,mul_comm]; rfl
  rw [← hu]
  exact ⟨hI _ z hz,hD _ hz⟩

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
