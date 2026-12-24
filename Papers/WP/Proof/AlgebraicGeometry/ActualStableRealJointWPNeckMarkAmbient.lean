import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkImage

/-! Extend compactly supported plane motions over an embedded disk. -/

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
theorem ambient_slide (e : ℂ → ℂ ≃ₜ ℂ)
    (hc : Continuous fun q : ℂ × ℂ => e q.1 q.2) {K : Set ℂ} (hk : IsCompact K)
    (hd : K ⊆ D₀) (he : ∀ t, EqOn (e t) id Kᶜ) :
    ∃ H : ℂ → M ≃ₜ M, Continuous (fun q : ℂ × M => H q.1 q.2) ∧
      (∀ t z, z ∈ D₀ → H t (φ z) = φ (e t z)) ∧ (∀ t, EqOn (H t) id (φ '' K)ᶜ) ∧
      ∀ t, MapsTo (e t) D₀ D₀ := by
  classical
  let A := φ '' D₀
  have hop : IsOpen A := disk_image φ hi ho
  have hmap (t : ℂ) (z : ℂ) : e t z ∈ D₀ ↔ z ∈ D₀ := by
    constructor
    · intro h
      by_contra hz
      have ha : e t z = z := he t (fun h' => hz (hd h'))
      rw [ha] at h
      exact hz h
    intro h
    by_contra hz
    have hh : e t (e t z) = e t z := he t (fun h' => hz (hd h'))
    rw [(e t).injective hh] at hz
    exact hz h
  let f (t : ℂ) (x : M) := if x ∈ A then φ (e t (χ₀ x)) else x
  have hin (t : ℂ) (z : ℂ) (hz : z ∈ D₀) : f t (φ z) = φ (e t z) := by
    rw [show f t (φ z) = _ from ite_eq_left (show φ z ∈ A from ⟨z,hz,rfl⟩),
      hi.leftInvOn_invFunOn hz]
  have hout (t : ℂ) : EqOn (f t) id (φ '' K)ᶜ := by
    intro x hx
    by_cases h : x ∈ A
    · obtain ⟨z,hz,rfl⟩ := h
      rw [hin t z hz,show e t z = z from he t (fun h => hx ⟨z,h,rfl⟩)]
      rfl
    exact ite_eq_right h
  have hb (t : ℂ) : Bijective (f t) := by
    have memA (x) : f t x ∈ A ↔ x ∈ A := by
      by_cases h : x ∈ A
      · obtain ⟨z,hz,rfl⟩ := h
        rw [hin t z hz]
        exact iff_of_true ⟨_,(hmap t z).mpr hz,rfl⟩ ⟨_,hz,rfl⟩
      rw [show f t x = x from ite_eq_right h]
    constructor
    · intro x y h
      by_cases hx : x ∈ A
      · have hy := (memA y).mp (h ▸ (memA x).mpr hx)
        obtain ⟨a,ha,rfl⟩ := hx
        obtain ⟨b,hb',rfl⟩ := hy
        rw [hin t _ ha,hin t _ hb'] at h
        exact congrArg φ ((e t).injective (hi ((hmap _ _).mpr ha) ((hmap _ _).mpr hb') h))
      have hy : y ∉ A := fun hy => hx ((memA x).mp (h.symm ▸ (memA y).mpr hy))
      simpa only [f,ite_eq_right hx,ite_eq_right hy] using h
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨z,hz,rfl⟩ := hx
      obtain ⟨u,rfl⟩ := (e t).surjective z
      exact ⟨_,hin t _ ((hmap t u).mp hz)⟩
    exact ⟨x,ite_eq_right hx⟩
  have hfc : Continuous fun q : ℂ × M => f q.1 q.2 := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    by_cases h : q.2 ∈ A
    · have h' := h
      obtain ⟨z,hz,heq⟩ := h'
      have hm : e q.1 (χ₀ q.2) ∈ D₀ := by
        rw [← heq,hi.leftInvOn_invFunOn hz]
        exact (hmap _ _).mpr hz
      have hh := hc.continuousAt.comp (continuousAt_fst (p := q) |>.prodMk
        ((disk_chart φ hi ho h).continuousAt.comp continuousAt_snd))
      apply ((ho _ hm).continuousAt.comp (f := fun q : ℂ × M => e q.1 (χ₀ q.2)) hh).congr
      filter_upwards [continuousAt_snd.eventually (hop.eventually_mem h)] with y hy
      exact (ite_eq_left hy).symm
    have hk' := (hk.image_of_continuousOn
      (show ContinuousOn φ K from fun z hz => (ho z (hd hz)).continuousAt.continuousWithinAt))
    apply continuousAt_snd.congr
    filter_upwards [continuousAt_snd.eventually
      (hk'.isClosed.isOpen_compl.eventually_mem (fun hh => h (image_mono hd hh)))] with y hy
    exact (hout _ hy).symm
  have ht (t) : Continuous (f t) := hfc.comp (continuous_const.prodMk continuous_id)
  let H (t) : M ≃ₜ M :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hb t)) (ht t)
  exact ⟨H,hfc,hin,hout,fun t z hz => (hmap t z).mpr hz⟩

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
