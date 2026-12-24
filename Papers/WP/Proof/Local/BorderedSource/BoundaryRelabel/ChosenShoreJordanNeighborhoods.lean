import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PuncturedDiskTwoShores

/-! Identify the four original deleted disk points on the exact new
Jordan partition from their inverse charts and the exterior radial map. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Filter Metric Topology
open scoped Topology

namespace WP.V5.BoundaryRelabelProposal

private def shoreRadialInfinity (z : ℂ) : ℂ := (‖z‖⁻¹)^2 • z

private theorem shoreRadialInfinity_norm (z : ℂ) (hz : z ≠ 0) :
    ‖shoreRadialInfinity z‖ = ‖z‖⁻¹ := by
  have h := norm_ne_zero_iff.mpr hz
  rw [shoreRadialInfinity,norm_smul,Real.norm_of_nonneg (sq_nonneg _),sq,mul_assoc,
    inv_mul_cancel₀ h,mul_one]

private theorem shoreRadialInfinity_continuousAt {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt shoreRadialInfinity z :=
  ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz)).pow 2).smul continuous_id.continuousAt

private theorem finite_leftCircleCoordinates_marks :
    leftCircleCoordinates (2/3) = 0 ∧ leftCircleCoordinates (-2/3) = -1 ∧
      leftCircleCoordinates 2 = 1 := by
  constructor
  · change ((-1/2 : ℝ) : ℂ) + (3/4 : ℝ) • (2/3 : ℂ) = 0
    norm_num [Complex.real_smul]
  constructor
  · change ((-1/2 : ℝ) : ℂ) + (3/4 : ℝ) • (-2/3 : ℂ) = -1
    norm_num [Complex.real_smul]
  · change ((-1/2 : ℝ) : ℂ) + (3/4 : ℝ) • (2 : ℂ) = 1
    norm_num [Complex.real_smul]

/-- The positive old inner and negative old outer markers are inside the
actual replacement circle. The remaining two markers are outside it. -/
theorem four_ended_marked_shore_neighborhoods_of_jordan_partition
    (E J₀ J₁ : ℂ ≃ₜ ℂ)
    (h₀ : ‖E.symm 0‖ < 1) (h₁ : ‖E.symm 1‖ < 1) (hN : 1 < ‖E.symm (-1)‖)
    (hI₀ : J₀ (1/2) = 2/3) (hI₁ : J₀ (-(1/2)) = -2/3)
    (hO₀ : J₁ (1/2) = 0) (hO₁ : J₁ (-(1/2)) = 1/2) :
    (∃ U : Set ℂ, IsOpen U ∧ (1/2 : ℂ) ∈ U ∧
      ∀ w ∈ U, ‖E.symm (leftCircleCoordinates (J₀ w))‖ < 1) ∧
    (∃ U : Set ℂ, IsOpen U ∧ -(1/2 : ℂ) ∈ U ∧
      ∀ w ∈ U, 1 < ‖E.symm (leftCircleCoordinates (J₀ w))‖) ∧
    (∃ U : Set ℂ, IsOpen U ∧ -(1/2 : ℂ) ∈ U ∧
      ∀ w ∈ U, ‖E.symm (leftCircleCoordinates ((‖J₁ w‖⁻¹)^2 • J₁ w))‖ < 1) ∧
    (∃ U : Set ℂ, IsOpen U ∧ (1/2 : ℂ) ∈ U ∧
      ∀ w ∈ U, w ≠ 1/2 → 1 < ‖E.symm (leftCircleCoordinates ((‖J₁ w‖⁻¹)^2 • J₁ w))‖) := by
  obtain ⟨hL₀,hLN,hL₁⟩ := finite_leftCircleCoordinates_marks
  let s : ℂ → ℝ := fun w => ‖E.symm (leftCircleCoordinates (J₀ w))‖
  have hS : Continuous s := (E.symm.continuous.comp (leftCircleCoordinates.continuous.comp J₀.continuous)).norm
  refine ⟨⟨s ⁻¹' Iio 1,isOpen_Iio.preimage hS,?_,fun _ h => h⟩,
    ⟨s ⁻¹' Ioi 1,isOpen_Ioi.preimage hS,?_,fun _ h => h⟩,?_,?_⟩
  · change ‖E.symm (leftCircleCoordinates (J₀ (1/2)))‖ < 1
    rwa [hI₀,hL₀]
  · change 1 < ‖E.symm (leftCircleCoordinates (J₀ (-(1/2))))‖
    rwa [hI₁,hLN]
  · let t : ℂ → ℝ := fun w => ‖E.symm (leftCircleCoordinates (shoreRadialInfinity (J₁ w)))‖
    have hJ : J₁ (-(1/2)) ≠ 0 := by rw [hO₁]; norm_num
    have hCt : ContinuousAt t (-(1/2)) :=
      (E.symm.continuous.continuousAt.comp (leftCircleCoordinates.continuous.continuousAt.comp
        ((shoreRadialInfinity_continuousAt hJ).comp J₁.continuous.continuousAt))).norm
    have hInv : shoreRadialInfinity (1/2) = 2 := by
      have hN : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by
        rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
        norm_num
      rw [shoreRadialInfinity,hN]
      norm_num [Complex.real_smul]
    have hT : t (-(1/2)) < 1 := by dsimp [t]; rwa [hO₁,hInv,hL₁]
    obtain ⟨U,hSub,hOpen,hMem⟩ := _root_.mem_nhds_iff.mp (hCt (isOpen_Iio.mem_nhds hT))
    exact ⟨U,hOpen,hMem,fun w hw => hSub hw⟩
  · let T := leftCircleCoordinates.symm '' (E '' closedBall (0 : ℂ) 1)
    have hT : IsCompact T := ((isCompact_closedBall (0 : ℂ) 1).image E.continuous).image leftCircleCoordinates.symm.continuous
    obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hT.isBounded
    let M := max R 1 + 1
    have hM : 0 < M := by dsimp [M]; linarith [le_max_right R (1 : ℝ)]
    let U := J₁ ⁻¹' ball (0 : ℂ) M⁻¹
    have hMem : (1/2 : ℂ) ∈ U := by
      change J₁ (1/2) ∈ ball (0 : ℂ) M⁻¹
      rw [hO₀]
      exact mem_ball_self (inv_pos.mpr hM)
    refine ⟨U,isOpen_ball.preimage J₁.continuous,hMem,fun w hw hNe => ?_⟩
    have hwN : ‖J₁ w‖ < M⁻¹ := mem_ball_zero_iff.mp hw
    have hwZ : J₁ w ≠ 0 := fun hz => hNe (J₁.injective (hz.trans hO₀.symm))
    have hLarge : M < ‖J₁ w‖⁻¹ := by
      have h := one_div_lt_one_div_of_lt (norm_pos_iff.mpr hwZ) hwN
      rwa [one_div,one_div,inv_inv] at h
    by_contra! hInside
    have hY : shoreRadialInfinity (J₁ w) ∈ T := by
      refine ⟨leftCircleCoordinates (shoreRadialInfinity (J₁ w)),?_,leftCircleCoordinates.symm_apply_apply _⟩
      refine ⟨E.symm (leftCircleCoordinates (shoreRadialInfinity (J₁ w))),?_,E.apply_symm_apply _⟩
      exact mem_closedBall_zero_iff.mpr hInside
    have hBound := hR _ hY
    rw [shoreRadialInfinity_norm _ hwZ] at hBound
    dsimp [M] at hLarge
    linarith [le_max_left R (1 : ℝ)]

#print axioms four_ended_marked_shore_neighborhoods_of_jordan_partition

end WP.V5.BoundaryRelabelProposal
