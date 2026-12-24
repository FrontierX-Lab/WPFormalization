import Papers.WP.Proof.Geometry.ClutchingNecessityFrames

/-! A genuine bundle isomorphism forces equality of the original boundary
covering winding. The two extracted plane gauges give a true disk ratio gauge. -/
noncomputable section
namespace WP.Geometry.ComplexClutching.Necessity
open ProjectiveNodal WP.CircleLift Set Topology Bundle

variable (f g : C(Circle,ℂ)) (hf : ∀ z,f z ≠ 0) (hg : ∀ z,g z ≠ 0)
  (Φ : ∀ b,ClutchingFiber f hf b ≃L[ℂ] ClutchingFiber g hg b)
  (e : ClutchingTotal f hf ≃ₜ ClutchingTotal g hg)
  (he : ∀ (b : PLine) (v : ClutchingFiber f hf b),e ⟨b,v⟩ = ⟨b,Φ b v⟩)

theorem inverse_patch (z : ℂ) (hz : z ≠ 0) : pointPatch true z⁻¹ = (z : PLine) := by
  change OnePointMobiusTopology.reciprocal ((z⁻¹ : ℂ) : PLine) = (z : PLine)
  rw [OnePointMobiusTopology.reciprocal_coe _ (inv_ne_zero hz),inv_inv]

theorem planeGauge_boundary_ratio (z : Circle) :
    planeGauge f g hf hg Φ e he false (z : ℂ) /
      planeGauge f g hf hg Φ e he true ((z : ℂ)⁻¹) = g z / f z := by
  have h0 : ((z : ℂ) : PLine) ∈ (lineChart false).source := patch_mem false z
  have h1 : ((z : ℂ) : PLine) ∈ (lineChart true).source := by
    rw [←inverse_patch z z.coe_ne_zero]
    exact patch_mem true _
  have h := gaugeAt_cross f g hf hg Φ ((z : ℂ) : PLine) ⟨h0,h1⟩
  rw [radialClutchingScalar_circle,radialClutchingScalar_circle] at h
  have hv0 : planeGauge f g hf hg Φ e he false (z : ℂ) =
      gaugeAt f g hf hg Φ false ((z : ℂ) : PLine) h0 := rfl
  have hv1 : planeGauge f g hf hg Φ e he true ((z : ℂ)⁻¹) =
      gaugeAt f g hf hg Φ true ((z : ℂ) : PLine) h1 := by
    dsimp only [planeGauge,ContinuousMap.coe_mk]
    simp only [inverse_patch z z.coe_ne_zero]
  apply (div_eq_div_iff (planeGauge_nonzero f g hf hg Φ e he true _) (hf z)).2
  rw [hv0,hv1]
  simpa only [mul_comm] using h

def ratioDiskGauge : C(ClosedDisk,ℂ) where
  toFun z := planeGauge f g hf hg Φ e he false (z : ℂ) /
    planeGauge f g hf hg Φ e he true (star (z : ℂ))
  continuous_toFun :=
    ((planeGauge f g hf hg Φ e he false).continuous.comp continuous_subtype_val).div
      ((planeGauge f g hf hg Φ e he true).continuous.comp continuous_subtype_val.star)
      (fun z => planeGauge_nonzero f g hf hg Φ e he true (star (z : ℂ)))

theorem ratioDiskGauge_nonzero (z : ClosedDisk) : ratioDiskGauge f g hf hg Φ e he z ≠ 0 :=
  div_ne_zero (planeGauge_nonzero f g hf hg Φ e he false _) (planeGauge_nonzero f g hf hg Φ e he true _)

theorem ratioDiskGauge_boundary (z : Circle) :
    ratioDiskGauge f g hf hg Φ e he (boundaryPoint z) = g z / f z := by
  change planeGauge f g hf hg Φ e he false (z : ℂ) /
    planeGauge f g hf hg Φ e he true (star (z : ℂ)) = _
  have hz : star (z : ℂ) = (z : ℂ)⁻¹ :=
    (Circle.coe_inv_eq_conj z).symm.trans (Circle.coe_inv z)
  rw [hz]
  exact planeGauge_boundary_ratio f g hf hg Φ e he z

include e he in
/-- The original winding equality is a consequence of the actual total-space
homeomorphism and its fiberwise complex-linear action. -/
theorem clutching_homeomorph_winding_eq :
    winding (normalizedLoop (phaseMap f hf)) = winding (normalizedLoop (phaseMap g hg)) := by
  apply Eq.symm
  apply (equal_winding_iff_ratio_disk_gauge g f hg hf).2
  exact ⟨ratioDiskGauge f g hf hg Φ e he,ratioDiskGauge_nonzero f g hf hg Φ e he,
    ratioDiskGauge_boundary f g hf hg Φ e he⟩

end WP.Geometry.ComplexClutching.Necessity
