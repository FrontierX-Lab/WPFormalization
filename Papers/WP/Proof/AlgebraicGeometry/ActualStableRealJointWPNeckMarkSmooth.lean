import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkCentre

/-! Actual FN regularity for one moving puncture in an arbitrary compact surface. -/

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



open MeasureTheory WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped ENNReal
local notation "𝔻₀" => ball (0 : ℂ) 1

local notation "D₀" => ball (0 : ℂ) 1
variable (φ : ℂ → M) [ChartedSpace ℂ M]
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (ho : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
local notation "χ₀" => invFunOn φ D₀

variable {K : Set ℂ} (hk : IsClosed (φ '' K)) (hd : K ⊆ ball (0 : ℂ) 1)
    {f : ℂ → ℂ} (hs : HasCompactSupport f) (hc : ContDiff ℝ 1 f)


open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open Physical.Holonomy WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "SL₂" => SL(2, ℝ)
variable {g : ℕ} {D : ReferencePants R P g} (N : ClassicalFNCoordinates D 0)

include hi ho hk hd hs hc
set_option maxHeartbeats 660000 in
-- Uniformize each displaced surface and recover the normalized trace samples at the same centre.
theorem smooth_tracked [T2Space M] (H : ℂ → M ≃ₜ M) (h₀ : 0 ∉ K)
    (hH : ∀ t, EqOn (H t) id (φ '' K)ᶜ) (hᵢ : ∀ z, H 0 z = z)
    (he : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ D₀, H t (φ z) = φ (z + t * f z) ∧ z + t * f z ∈ D₀)
    (u : ℂ → Raw) (hu : ∀ᶠ t in 𝓝 (0 : ℂ), Tracked P (E.trans (H t)) (u t)) :
    ContDiffAt ℝ 1 (coords (intrinsicFN N) ∘ toMarkedClass ∘ u) 0 := by
  have hf : Tracked P E (u 0) := by
    have h' : E.trans (H 0) = E := Homeomorph.ext fun z => hᵢ (E z)
    exact h' ▸ hu.self_of_nhds
  obtain ⟨F,hf⟩ := tracked_map P E hf
  obtain ⟨b,hb⟩ := choose_centre P E φ hi ho hk hd h₀ F
  let G := projected E F b.toSL2R
  have hg : OrdinaryDisk G := hf.2 _
  have hor (w : Word) (A : SL₂) (ha : proj A = (u 0).val.hom w) (j) :
      G (diskOrbit b.toSL2R A b j) ∉ φ '' K := by
    unfold G projected
    simp only [comp_apply,diskLift,diskOrbit_reference b.toSL2R F b hf.1 ha]
    exact hb
  have hz : G 0 ∉ φ '' K := by
    have h : cayley UpperHalfPlane.I = 0 := by
      simp [cayley]
    unfold G projected
    rw [← h]
    simp only [comp_apply,diskLift,disk_source,b.toSL2R_smul_I]
    exact hb
  have hL (t : ℂ) : ∃ L : ℍ ≃ₜ ℍ, Tracked P (E.trans (H t)) (u t) →
      Presents P (E.trans (H t)) (u t) L := by
    by_cases h : Tracked P (E.trans (H t)) (u t)
    · obtain ⟨L,h'⟩ := tracked_map P _ h
      exact ⟨L,fun _ => h'⟩
    exact ⟨F,fun h' => (h h').elim⟩
  choose L hl using hL
  let Z (t : ℂ) := diskMove b.toSL2R (diskCenter F (L t) b) F (L t)
  have hZ : ∀ᶠ t in 𝓝 (0 : ℂ), Lifted (H t) (Z t) G :=
    hu.mono fun t ht => presented_move P E F b _ (hl t ht)
  obtain ⟨μ,r,ha,hμ,hr,hc',hw⟩ := solve_motion φ hi ho hg hk hd hs hc hz hH he hZ
  apply coordinates_of_trace_lifts
  intro w A hA
  by_cases hn : w = 1
  · subst w
    apply (analyticAt_const (v := (4 : ℝ))).congr
    filter_upwards [hA] with y hy using (trace_square_one (ρ := (u y).val) hy).symm
  obtain ⟨A₀,hA₀⟩ := QuotientGroup.mk_surjective ((u 0).val.hom w)
  change proj A₀ = (u 0).val.hom w at hA₀
  refine trace_disk ha hμ hr hc' hw A
    (diskOrbit b.toSL2R A₀ b) (diskOrbit_mem _ _ _) (diskOrbit_ne _ F b hf.1 hn hA₀) ?_ ?_
  · intro j
    have hh : diskOrbit b.toSL2R A₀ b j ∈ D₀ \ (D₀ ∩ G ⁻¹' (φ '' K)) :=
      ⟨mem_ball_zero_iff.mpr (diskOrbit_mem _ _ _ _),fun h => hor w A₀ hA₀ j h.2⟩
    filter_upwards [continuousAt_fst.eventually hZ,
      continuousAt_snd.eventually ((off_open φ hg hk).eventually_mem hh)] with z h₁ h₂
    exact (off_regular φ hg hk h₁ (hH z.1) h₂).differentiableAt
  filter_upwards [hu,hA] with t ht ht'
  exact ⟨diskCenter F (L t) b,L t (F.symm b),
    diskMove_orbit _ _ F (L t) b hf.1 (hl t ht).1 hA₀ ht'⟩

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
