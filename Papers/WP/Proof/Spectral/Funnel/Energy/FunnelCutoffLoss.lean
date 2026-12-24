import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceRadialCutoff

/-! The removed part of the actual cutoff tends to zero in actual area norm
as the cutoff radius goes to infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The difference between the original state and its genuine radial cutoff
has square mass at most the physical tail loss in (K.14). -/
theorem actual_funnel_cutoff_loss
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (R : ℝ) (hR : 0 ≤ R) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hBound : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1) (hNear : ∀ r ≤ R, χ r = 1)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
    MemLp w 2 (OrbitSurface.area Γ) ∧
      (∫ x, ‖u x - w x‖ ^ 2 ∂OrbitSurface.area Γ) ≤
        Real.exp (-2 * k * R) * ∫ x, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ := by
  dsimp only
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let σ := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let p (x : σ) := OrbitSurface.projection Γ (e x.val)
  let T := actualFunnelRadialCutoff Γ γ hγ χ
  let w (x : ActualPDE.Surface Γ) := T x • u x
  let μ := OrbitSurface.area Γ
  let B := OrbitSurface.projection Γ '' (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1))
  have hw : MemLp w 2 μ :=
    (actual_funnel_cutoff_square_mass Γ u k hk hu γ hγ R hR χ hχ
      (fun r => by rw [abs_of_nonneg (hBound r).1]; exact (hBound r).2) hNear hinj).1
  refine ⟨hw, ?_⟩
  have hBinj : InjOn (OrbitSurface.projection Γ) (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1)) :=
    hinj.mono (image_mono (prod_mono (Ioi_subset_Ioi hR) (Subset.refl _)))
  have hBmeas : MeasurableSet B := by
    have he : MeasurableSet (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1)) :=
      e.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioi.prod measurableSet_Ico)
    exact he.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn hBinj
  have hTp (q : σ) : T (p q) = χ q.val.1 := by
    have h := actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj (e q.val) (by
      change 0 < (e.symm (e q.val)).1
      rw [e.symm_apply_apply]
      exact q.property.1)
    change T (p q) = χ (e.symm (e q.val)).1 at h
    rwa [e.symm_apply_apply] at h
  have hT_out {x : ActualPDE.Surface Γ} (hx : x ∉ range p) : T x = 1 :=
    Function.extend_apply' (fun q : σ => χ q.val.1) (fun _ => 1) x hx
  have hTfix (x : ActualPDE.Surface Γ) (hx : x ∉ B) : T x = 1 := by
    by_cases h : x ∈ range p
    · obtain ⟨q, rfl⟩ := h
      rw [hTp]
      apply hNear
      by_contra! hr
      exact hx ⟨e q.val, ⟨q.val, ⟨hr,q.property.2⟩,rfl⟩,rfl⟩
    · exact hT_out h
  have hTbound (x : ActualPDE.Surface Γ) : 0 ≤ T x ∧ T x ≤ 1 := by
    by_cases h : x ∈ range p
    · obtain ⟨q,rfl⟩ := h
      rw [hTp]
      exact hBound _
    · rw [hT_out h]
      exact ⟨zero_le_one, le_rfl⟩
  have huInt := (memLp_two_iff_integrable_sq_norm hu.1.2.aestronglyMeasurable).mp hu.1.2
  have hd := hu.1.2.sub hw
  have hdInt := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hTail (x : ActualPDE.Surface Γ) :
      ‖u x - w x‖ ^ 2 ≤ B.indicator (fun z => ‖u z‖ ^ 2) x := by
    by_cases h : x ∈ B
    · rw [indicator_of_mem h]
      have hEq : u x - w x = (1 - T x) • u x := by simp [w, sub_smul]
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hTbound x).2), mul_pow]
      have h1 := pow_le_pow_left₀ (sub_nonneg.mpr (hTbound x).2)
        (sub_le_self (1 : ℝ) (hTbound x).1) 2
      simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u x‖)
    · simp [w, hTfix x h, indicator_of_notMem h]
  have h := integral_mono hdInt (huInt.indicator hBmeas) hTail
  rw [integral_indicator hBmeas] at h
  exact h.trans (by
    simpa only [zero_add] using actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu γ hγ 0 R hR hinj)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The affine cutoff extension commutes with taking the difference of two
radial multipliers. The corresponding difference vanishes off the funnel. -/
theorem actual_funnel_cutoff_sub
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (f g : ℝ → ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (x : ActualPDE.Surface Γ) :
    actualFunnelRadialCutoff Γ γ hγ f x - actualFunnelRadialCutoff Γ γ hγ g x =
      1 - actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - (f r - g r)) x := by
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let σ := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let p (q : σ) := OrbitSurface.projection Γ (E.symm q.val)
  by_cases h : x ∈ range p
  · obtain ⟨q,rfl⟩ := h
    have hR : 0 < (E (E.symm q.val)).1 := by rw [E.apply_symm_apply]; exact q.property.1
    dsimp only [p]
    rw [actualFunnelRadialCutoff_pullback Γ γ hγ f hinj _ hR,
      actualFunnelRadialCutoff_pullback Γ γ hγ g hinj _ hR,
      actualFunnelRadialCutoff_pullback Γ γ hγ (fun r => 1 - (f r - g r)) hinj _ hR]
    simp
  · have hT (q : ℝ → ℝ) : actualFunnelRadialCutoff Γ γ hγ q x = 1 :=
      Function.extend_apply' (fun z : σ => q z.val.1) (fun _ => 1) x h
    rw [hT f, hT g, hT (fun r => 1 - (f r - g r))]

end WP.V5.Spectral.FunnelModes
