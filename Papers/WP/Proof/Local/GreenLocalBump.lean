import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeCapacityCutoff
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitUnitSource
import Batteries.Tactic.OpenPrivate

/-! Smooth localization on an arbitrary quotient neighborhood. The
injectivity ball construction in NativeCapacityCutoff is restricted
before the Euclidean cutoff is chosen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem greenLocalBump (D : Set (OrbitSurface Γ)) (hD : IsOpen D)
    (q : OrbitSurface Γ) (hq : q ∈ D) :
    ∃ b : OrbitSurface Γ → ℝ, Continuous b ∧ HasCompactSupport b ∧ tsupport b ⊆ D ∧
      (∀ᶠ x in 𝓝 q, b x = 1) ∧
      ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ b) (z : ℂ) := by
  classical
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨ρ, hρ, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
  let B := ball x ρ ∩ OrbitSurface.projection Γ ⁻¹' D
  have hB : IsOpen B := isOpen_ball.inter (hD.preimage (OrbitSurface.continuous_projection Γ))
  let W := UpperHalfPlane.coe '' B
  have hW : IsOpen W := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hB
  have hxW : (x : ℂ) ∈ W := ⟨x, ⟨mem_ball_self hρ, hq⟩, rfl⟩
  obtain ⟨s, hs, hS⟩ := Metric.isOpen_iff.mp hW _ hxW
  let r := s / 3
  have hr : 0 < r := by positivity
  have h2 : closedBall (x : ℂ) (2 * r) ⊆ W :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hS
  let b : ContDiffBump (x : ℂ) := ⟨r, 2 * r, hr, by linarith only [hr]⟩
  let A := OrbitSurface.projection Γ '' B
  let j := Function.invFunOn (OrbitSurface.projection Γ) B
  let v := A.piecewise (fun q => b (j q : ℂ)) (fun _ => 0)
  have hA : IsOpen A := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ hB
  have hInj : InjOn (OrbitSurface.projection Γ) B := by
    intro z hz w hw h
    exact congrArg Subtype.val
      (hIso.injective (a₁ := ⟨z, hz.1⟩) (a₂ := ⟨w, hw.1⟩) h)
  have hvB (w : ℍ) (hw : w ∈ B) : v (OrbitSurface.projection Γ w) = b (w : ℂ) := by
    have hMem : OrbitSurface.projection Γ w ∈ A := ⟨w, hw, rfl⟩
    have hLeft : j (OrbitSurface.projection Γ w) = w := hInj.leftInvOn_invFunOn hw
    simp [v, hMem, hLeft]
  have hF (y : ℍ) (hy : y ∈ B) : ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (y : ℂ) := by
    have hEq : realComplexLift Γ v =ᶠ[𝓝 (y : ℂ)] (b : ℂ → ℝ) := by
      filter_upwards [hW.mem_nhds (show (y : ℂ) ∈ W from ⟨y, hy, rfl⟩)] with p hp
      obtain ⟨z, hz, rfl⟩ := hp
      exact (realComplexLift_projection Γ v z).trans (hvB z hz)
    exact
      (b.contDiff.contDiffAt : ContDiffAt ℝ (⊤ : ENat) (b : ℂ → ℝ) (y : ℂ)).congr_of_eventuallyEq
        hEq
  have hC (t : ℝ) (ht : t ≤ 2 * r) : ∀ p ∈ closedBall (x : ℂ) t,
      UpperHalfPlane.ofComplex p ∈ B := by
    intro p hp
    obtain ⟨y, hy, he⟩ := h2 (closedBall_subset_closedBall ht hp)
    rw [← he, UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos]
    exact hy
  have hComp (t : ℝ) (ht : t ≤ 2 * r) : IsCompact
      (UpperHalfPlane.ofComplex '' closedBall (x : ℂ) t) := by
    apply (isCompact_closedBall _ _).image_of_continuousOn
    intro p hp
    obtain ⟨y, hy, rfl⟩ := h2 (closedBall_subset_closedBall ht hp)
    exact (UpperHalfPlane.contMDiffAt_ofComplex
      (n := (1 : ℕ)) y.im_pos).continuousAt.continuousWithinAt
  let C := UpperHalfPlane.ofComplex '' closedBall (x : ℂ) (2 * r)
  let V := OrbitSurface.projection Γ '' (UpperHalfPlane.coe ⁻¹' ball (x : ℂ) r)
  have hCcomp : IsCompact (OrbitSurface.projection Γ '' C) :=
    (hComp _ le_rfl).image (OrbitSurface.continuous_projection Γ)
  have hSupp : Function.support v ⊆ OrbitSurface.projection Γ '' C := by
    intro q hq
    have hqA : q ∈ A := by
      by_contra hn
      exact hq (by simp [v, hn])
    obtain ⟨y, hy, rfl⟩ := hqA
    have hY : (y : ℂ) ∈ closedBall (x : ℂ) (2 * r) := by
      by_contra hn
      have hDist : 2 * r ≤ dist (y : ℂ) (x : ℂ) := (not_le.mp hn).le
      exact hq ((hvB y hy).trans (b.zero_of_le_dist hDist))
    refine ⟨y, ⟨(y : ℂ), hY, ?_⟩, rfl⟩
    exact UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos
  have hTs : tsupport v ⊆ OrbitSurface.projection Γ '' C :=
    closure_minimal hSupp hCcomp.isClosed
  have hCompactSupport : HasCompactSupport v := hCcomp.of_isClosed_subset isClosed_closure hTs
  have hv : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (z : ℂ) := by
    intro z
    by_cases hz : OrbitSurface.projection Γ z ∈ A
    · obtain ⟨y, hy, he⟩ := hz
      obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z y).mp he.symm
      let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
      have hg : 0 < g.val.det := by simp [g]
      have hC : ContDiffAt ℂ (⊤ : ENat) (moebiusComplex g) (z : ℂ) :=
        (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
      have hY : moebiusComplex g (z : ℂ) = (y : ℂ) := by
        change ((g • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) = (y : ℂ)
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
        exact congrArg UpperHalfPlane.coe hγ
      have hLoc := hF y hy
      rw [← hY] at hLoc
      exact (hLoc.comp (z : ℂ) (hC.restrict_scalars ℝ)).congr_of_eventuallyEq
        (realComplexLift_deck_neighborhood Γ v γ z).symm
    · have hzC : OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' C := by
        rintro ⟨w, ⟨p, hp, rfl⟩, hw⟩
        exact hz ⟨UpperHalfPlane.ofComplex p, hC _ le_rfl p hp, hw⟩
      have hN : OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' C)ᶜ ∈ 𝓝 z :=
        (OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds
          (hCcomp.isClosed.isOpen_compl.mem_nhds hzC)
      have hEq : realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := by
        filter_upwards [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hN] with p hp
        obtain ⟨w, hw, rfl⟩ := hp
        have hz : v (OrbitSurface.projection Γ w) = 0 := by
          by_contra h
          exact hw (hSupp h)
        exact (realComplexLift_projection Γ v w).trans hz
      exact
        (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat) (fun _ : ℂ => (0 : ℝ))
          (z : ℂ)).congr_of_eventuallyEq
          hEq
  have hVO : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
  have hVD : OrbitSurface.projection Γ '' C ⊆ D := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact (hC _ le_rfl p hp).2
  have hcont : Continuous v := by
    apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
    have he : v ∘ OrbitSurface.projection Γ = realComplexLift Γ v ∘ UpperHalfPlane.coe :=
      funext (fun w => (realComplexLift_projection Γ v w).symm)
    rw [he]
    exact continuous_iff_continuousAt.mpr fun w =>
      (hv w).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  refine ⟨v, hcont, hCompactSupport, hTs.trans hVD, ?_, fun z => (hv z).of_le (by norm_num)⟩
  have hx : OrbitSurface.projection Γ x ∈ V := ⟨x, mem_ball_self hr, rfl⟩
  filter_upwards [hVO.mem_nhds hx] with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  have hwB : w ∈ B := by
    obtain ⟨z, hz, he⟩ := h2
      (closedBall_subset_closedBall (by linarith only [hr]) (ball_subset_closedBall hw))
    exact UpperHalfPlane.coe_injective he ▸ hz
  exact (hvB w hwB).trans (b.one_of_mem_closedBall (ball_subset_closedBall hw))

end WP.V5.Local.ConformalWitness.AnchoredHull
