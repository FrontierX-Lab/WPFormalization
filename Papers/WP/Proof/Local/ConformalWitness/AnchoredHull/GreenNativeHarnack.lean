import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenHarnack
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenSuperlevel
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Mathlib.Analysis.Normed.Module.Connected

/-! Apply the harmonic comparison along an actual increasing exhaustion of
a complete quotient, with its original pole removed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Metric Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
/-- The actual deleted universal-cover fibre is countable. Its complement
is path connected by the plane homeomorphism of the original half-plane. -/
private theorem punctured_cover_preconnected (o : OrbitSurface Γ) :
    IsPreconnected ((fun z : ℍ => (z : ℂ)) '' {z | OrbitSurface.projection Γ z ≠ o}) := by
  let P : Set ℍ := {z | OrbitSurface.projection Γ z = o}
  have hP : P.Countable := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ o
    apply (countable_range (fun a : Γ => a • z)).mono
    intro w hw
    exact (OrbitSurface.projection_eq_iff Γ z w).mp hw.symm
  let e : ℍ ≃ₜ ℂ := planeCoordinates.trans Complex.equivRealProdCLM.symm.toHomeomorph
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hPath : IsPathConnected (e '' P)ᶜ :=
    (hP.image e).isPathConnected_compl_of_one_lt_rank hRank
  have hEq : e.symm '' (e '' P)ᶜ = Pᶜ := by
    rw [← e.image_compl, image_image]
    simp
  have hConnected : IsPreconnected Pᶜ :=
    hEq ▸ (hPath.isConnected.isPreconnected.image _ e.symm.continuous.continuousOn)
  exact hConnected.image _ UpperHalfPlane.continuous_coe.continuousOn

/-- Successive functions along the actual exhaustion have the Harnack
comparison between every pair of points away from the actual pole. The
comparison constant depends on the two points and the common geometry. -/
theorem actual_green_exhaustion_harnack (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q) :
    ∀ p ≠ o, ∀ q ≠ o, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, c * u n p ≤ u n q := by
  let Z : ℍ → ℂ := fun z => (z : ℂ)
  let D := Z '' {z | OrbitSurface.projection Γ z ≠ o}
  let W (n : ℕ) := Z '' (OrbitSurface.projection Γ ⁻¹' (U n \ {o}))
  have hW (n : ℕ) : IsOpen (W n) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
      (((hU n).sdiff isClosed_singleton).preimage (OrbitSurface.continuous_projection Γ))
  have hWMono : Monotone W :=
    fun _ _ h => image_mono (preimage_mono fun _ hx => ⟨hMono h hx.1, hx.2⟩)
  have hDW : D = ⋃ n, W n := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzU : OrbitSurface.projection Γ z ∈ ⋃ n, U n := by
        rw [hCover]
        exact mem_univ _
      obtain ⟨n, hn⟩ := mem_iUnion.mp hzU
      exact mem_iUnion.mpr ⟨n, z, ⟨hn, hz⟩, rfl⟩
    · intro h
      obtain ⟨n, z, hz, rfl⟩ := mem_iUnion.mp h
      exact ⟨z, hz.2, rfl⟩
  have hD : IsOpen D := by rw [hDW]; exact isOpen_iUnion hW
  have hLocal : ∀ x ∈ D, ∃ R : ℝ, 0 < R ∧ closedBall x R ⊆ D ∧
      ∀ᶠ n in atTop, HarmonicOnNhd (realComplexLift Γ (u n)) (closedBall x R) ∧
        ∀ z ∈ sphere x R, 0 ≤ realComplexLift Γ (u n) z := by
    intro x hx
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hD x hx
    have hSub : closedBall x (r / 2) ⊆ D :=
      (closedBall_subset_ball (by linarith : r / 2 < r)).trans hB
    have hSubW : closedBall x (r / 2) ⊆ ⋃ n, W n := hDW ▸ hSub
    obtain ⟨N, hN⟩ := (isCompact_closedBall x (r / 2)).elim_directed_cover W
      hW hSubW hWMono.directed_le
    refine ⟨r / 2, by positivity, hSub, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hCurrent := hN.trans (hWMono hn)
    constructor
    · intro b hb
      obtain ⟨z, hz, rfl⟩ := hCurrent hb
      exact hHarmonic n z hz
    · intro b hb
      obtain ⟨z, hz, rfl⟩ := hCurrent (sphere_subset_closedBall hb)
      rw [realComplexLift_projection]
      exact hPos n _ hz
  intro p hp q hq
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨y, rfl⟩ := OrbitSurface.projection_surjective Γ q
  have h := eventual_harmonic_harnack_chain D (punctured_cover_preconnected Γ o)
    (fun n => realComplexLift Γ (u n)) hLocal (x : ℂ) ⟨x, hp, rfl⟩ (y : ℂ) ⟨y, hq, rfl⟩
  simpa only [realComplexLift_projection] using h

end WP.V5.Local.ConformalWitness.AnchoredHull
