import Papers.WP.Proof.Spectral.Cusps.ShortPantsExactHalfCollar
import Papers.WP.Proof.Spectral.Cusps.ShortPantsLinearCellEnergy
import Papers.WP.Proof.Spectral.Cusps.ShortPantsLipschitzEnergy
import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualSaturatedPieceEnergy

/-! Exact whole-surface weak energy of the original short-pants cutoff.
The derivative vanishes at all differentiability points on either plateau,
so no endpoint seam contributes to the integral. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.V5.CuspOpening

/-- The original inward distance cutoff has exact weak Dirichlet energy
`ℓ sinh 1` on the same complete surface. -/
theorem actual_short_pants_exact_cutoff_energy (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (v : Components Γ F) (c : F)
    (hOne : Nat.card (ConnectedComponents (boundary (groupAt Γ F v)
      (pieceDomain Γ F (GlobalFactory.lift Γ F v)))) = 1)
    (hFront : frontier (componentImage Γ F v) = Classes.trace Γ c.val)
    (hWidth : 1 < Real.arsinh (1 / Real.sinh (Classes.length Γ c.val / 2))) :
    let U := componentImage Γ F v
    let f (x : OrbitSurface Γ) := min 1 (infDist x Uᶜ)
    weakEnergy Γ (fun x => (f x : ℂ)) = ENNReal.ofReal (Classes.length Γ c.val * Real.sinh 1) := by
  dsimp only
  let U := componentImage Γ F v
  let f (x : OrbitSurface Γ) := min 1 (infDist x Uᶜ)
  let u (x : OrbitSurface Γ) := (f x : ℂ)
  let l := originalRealLift Γ f
  let gx (p : Plane) : ℂ := (lineDeriv ℝ l p (1,0) : ℝ)
  let gy (p : Plane) : ℂ := (lineDeriv ℝ l p (0,1) : ℝ)
  let ρ (z : ℍ) := ENNReal.ofReal
    (z.im ^ 2 * (‖gx (z.re,z.im)‖ ^ 2 + ‖gy (z.re,z.im)‖ ^ 2))
  let A := {x ∈ U | infDist x Uᶜ < 1}
  have hLipschitz : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using
      (abs_min_sub_min_le_max (1 : ℝ) (infDist p Uᶜ) 1 (infDist q Uᶜ)).trans
        (max_le (by simp) (by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
          (lipschitz_infDist_pt (s := Uᶜ)).dist_le_mul p q))
  have hWeak : WeakGradientOn upperPlane (planeLift Γ u) gx gy :=
    old_opening_plane_lift_weak_gradient Γ hLipschitz
  have hBound (p : Plane) : 0 ≤ l p ∧ l p ≤ 1 := by
    unfold l originalRealLift
    split
    · exact ⟨le_min zero_le_one infDist_nonneg,min_le_left ..⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have hPlateau (z : ℍ) (h : OrbitSurface.projection Γ z ∉ A) :
      l (z.re,z.im) = 0 ∨ l (z.re,z.im) = 1 := by
    change (if hp : 0 < z.im then f (OrbitSurface.projection Γ ⟨⟨z.re,z.im⟩,hp⟩) else 0) = 0 ∨
      (if hp : 0 < z.im then f (OrbitSurface.projection Γ ⟨⟨z.re,z.im⟩,hp⟩) else 0) = 1
    simp only [dite_eq_left z.im_pos]
    change f (OrbitSurface.projection Γ z) = 0 ∨ f (OrbitSurface.projection Γ z) = 1
    by_cases hz : OrbitSurface.projection Γ z ∈ U
    · right
      exact min_eq_left (le_of_not_gt (fun hD => h ⟨hz,hD⟩))
    · left
      exact (congrArg (min 1) (infDist_zero_of_mem hz)).trans (min_eq_right zero_le_one)
  have hFlat : ∀ᵐ z : ℍ ∂volume, OrbitSurface.projection Γ z ∉ A → ρ z = 0 := by
    filter_upwards [upperHalfPlane_ae_of_plane_ae
      (old_opening_plane_lift_ae_differentiableAt Γ hLipschitz)] with z hz
    intro hZ
    have hzD : fderiv ℝ l (z.re,z.im) = 0 := by
      rcases hPlateau z hZ with h0 | h1
      · have hMin : IsLocalMin l (z.re,z.im) := by
          filter_upwards [] with p
          rw [h0]
          exact (hBound p).1
        exact hMin.fderiv_eq_zero
      · have hMax : IsLocalMax l (z.re,z.im) := by
          filter_upwards [] with p
          rw [h1]
          exact (hBound p).2
        exact hMax.fderiv_eq_zero
    have hDiff : DifferentiableAt ℝ l (z.re,z.im) := hz z.im_pos
    have hLine (v : Plane) : lineDeriv ℝ l (z.re,z.im) v = 0 := by
      rw [hDiff.lineDeriv_eq_fderiv,hzD]
      rfl
    simp [ρ,gx,gy,hLine]
  obtain ⟨b,hInside,hActive⟩ := actual_short_pants_cutoff_active_band Γ F hs hd v c hOne hFront hWidth
  let lo : ℝ := if b then -1 else 0
  let hi : ℝ := if b then 0 else 1
  let s : ℝ := if b then -1 else 1
  have hLo : lo < hi := by cases b <;> norm_num [lo,hi]
  have hS₀ : |s| = 1 := by cases b <;> norm_num [s]
  let S := (actualPrimitiveFermiChart Γ c.val).symm '' (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)
  let T := OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' S)
  have hImage : A = OrbitSurface.projection Γ '' S := by
    cases b <;> simpa [S,lo,hi,A,U] using hActive
  have hMeas : MeasurableSet S := (actualPrimitiveFermiChart Γ c.val).symm
    |>.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioo.prod measurableSet_Ico)
  have hInj : InjOn (OrbitSurface.projection Γ) S :=
    (actual_primitive_closed_cell_projection_inj Γ c.val (hs c.val c.property) lo hi (fun r hr => by
      have hl : (-1 : ℝ) ≤ lo := by cases b <;> norm_num [lo]
      have hh : hi ≤ (1 : ℝ) := by cases b <;> norm_num [hi]
      exact (abs_le.mpr ⟨hl.trans hr.1,hr.2.trans hh⟩).trans_lt hWidth)).mono
        (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hCell : actualWeakPieceEnergy S gx gy =
      ENNReal.ofReal (Classes.length Γ c.val * (Real.sinh hi - Real.sinh lo)) := by
    apply actual_linear_radial_cell_energy Γ c.val lo hi s hLo hS₀ u gx gy hWeak
    intro p hp
    have hRad : |p.1| < 1 ∧ p.1 ≠ 0 ∧ decide (p.1 < 0) = b ∧ |p.1| = s * p.1 := by
      cases b
      · change p.1 ∈ Ioo 0 1 at hp
        exact ⟨by rw [abs_of_pos hp.1]; exact hp.2,hp.1.ne',decide_eq_false (not_lt_of_ge hp.1.le),
          by rw [abs_of_pos hp.1]; simp [s]⟩
      · change p.1 ∈ Ioo (-1) 0 at hp
        exact ⟨abs_lt.mpr ⟨hp.1,hp.2.trans zero_lt_one⟩,hp.2.ne,decide_eq_true hp.2,
          by rw [abs_of_neg hp.2]; simp [s]⟩
    have hInside' := (hInside p (hRad.1.trans hWidth) hRad.2.1).mpr hRad.2.2.1
    have hVal := actual_pants_distance_cutoff_in_fermi_chart Γ F
      (GlobalFactory.lift Γ F v) (lift_mem Γ F v) c.val (hs c.val c.property)
      hFront p (hRad.1.trans hWidth)
    change min 1 (infDist (OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c.val).symm p)) Uᶜ) = _ at hVal
    have hInside'' : OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c.val).symm p) ∈
        ambientComponentImage Γ F (GlobalFactory.lift Γ F v) := hInside'
    rw [ite_eq_left hInside'',min_eq_right hRad.1.le,hRad.2.2.2] at hVal
    exact congrArg (fun r : ℝ => (r : ℂ)) hVal
  have hIntegral := actual_injective_lintegral_eq_saturated_FD Γ S hMeas hInj ρ
    (actual_whole_weak_density_aemeasurable Γ u gx gy hWeak)
    (actual_whole_weak_density_deck_invariant Γ u gx gy hWeak)
  calc
    _ = gradientEnergy Γ gx gy := weakEnergy_eq_gradientEnergy Γ hWeak
    _ = ∫⁻ z in OrbitSurface.fundamentalDomain Γ, T.indicator ρ z := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hFlat] with z hz
      change ρ z = T.indicator ρ z
      by_cases hzT : z ∈ T
      · exact (indicator_of_mem hzT _).symm
      · exact (hz (by simpa only [T,← hImage,mem_preimage] using hzT)).trans
          (indicator_of_notMem hzT _).symm
    _ = actualWeakPieceEnergy S gx gy := hIntegral.symm
    _ = ENNReal.ofReal (Classes.length Γ c.val * Real.sinh 1) := by
      rw [hCell]
      cases b <;> simp [lo,hi,Real.sinh_neg]

end WP.V5.Spectral.ShortPantsResidual
