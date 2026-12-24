import Papers.WP.Proof.Geometry.SimpleAxisTranslations

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial Classification

theorem range_eq_of_parameter_shift {X : Type*} (f g : ℝ → X) (r : ℝ)
    (h : ∀ t, f t = g (t + r)) : range f = range g := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + r, (h t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t - r, by rw [h, sub_add_cancel]⟩

theorem simple_lift_collar_axis_separation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (HyperbolicModel.OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ))
    (hF : ∀ t, HyperbolicModel.OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (b : Γ) (hb : ¬ ∃ n : ℤ, b = γ ^ n) (s t : ℝ) :
    2 * Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) ≤
      dist (hyperbolicAxis γ hγ s) ((b : SL(2, ℝ)) • hyperbolicAxis γ hγ t) := by
  obtain ⟨hd₀, hd₁, hd₂⟩ := simple_axis_three_disjoint Γ f hf F hF γ hend hγ b hb
  let δ : Γ := b * γ * b⁻¹
  have htrace : Matrix.trace (δ : SL(2, ℝ)).val = Matrix.trace (γ : SL(2, ℝ)).val :=
    trace_conjugate γ b
  have hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val| := by rw [htrace]; exact hγ
  have hL : translationLength (δ : SL(2, ℝ)) = translationLength (γ : SL(2, ℝ)) :=
    translationLength_conjugate γ b
  let g := fun t => (b : SL(2, ℝ)) • hyperbolicAxis γ hγ t
  have hg : Isometry g := (isometry_smul ℍ (b : SL(2, ℝ))).comp (isometry_hyperbolicAxis γ hγ)
  have htrans (t : ℝ) : (δ : SL(2, ℝ)) • g t =
      g (t + translationLength (γ : SL(2, ℝ))) := by
    change ((b : SL(2, ℝ)) * γ * (b : SL(2, ℝ))⁻¹) •
      ((b : SL(2, ℝ)) • hyperbolicAxis γ hγ t) = _
    simp only [mul_smul, inv_smul_smul]
    rw [hyperbolicAxis_translates]
  obtain ⟨r, hr⟩ := HyperbolicModel.FreeLoops.axes_eq_shift δ g (hyperbolicAxis δ hδ)
    hg (isometry_hyperbolicAxis δ hδ) (translationLength (γ : SL(2, ℝ)))
    (translationLength (δ : SL(2, ℝ))) (translationLength_pos γ hγ) (translationLength_pos δ hδ)
    htrans (hyperbolicAxis_translates δ hδ)
  have hrange := range_eq_of_parameter_shift _ _ r hr
  have hrangeA := range_eq_of_parameter_shift
    (fun u => (γ : SL(2, ℝ)) • hyperbolicAxis δ hδ u)
    (fun u => (γ : SL(2, ℝ)) • g u) r (fun u => congrArg (fun z : ℍ => (γ : SL(2, ℝ)) • z) (hr u))
  have h₀ : Disjoint (range (hyperbolicAxis γ hγ)) (range (hyperbolicAxis δ hδ)) := by
    rw [hrange]
    exact hd₀
  have h₁ : Disjoint (range (hyperbolicAxis δ hδ))
      (range (fun u => (γ : SL(2, ℝ)) • hyperbolicAxis δ hδ u)) := by
    rw [hrange, hrangeA]
    exact hd₁
  have h := actual_hyperbolic_axes_separation Γ γ δ hγ hδ h₀ h₁ hd₂ s (t - r)
  rw [hL, hr, sub_add_cancel] at h
  simpa only [two_mul] using h

/-- Precise invariance of the genuine standard open collar about the lifted
axis of an original simple loop. A deck identification inside that tube is
proved to belong to the original cyclic subgroup; no separation hypothesis
or extra primitivity assumption is supplied to this theorem. -/
theorem simple_lift_collar_identification_is_power (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (HyperbolicModel.OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ))
    (hF : ∀ t, HyperbolicModel.OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (b : Γ) (z : ℍ)
    (hz : infDist z (range (hyperbolicAxis γ hγ)) <
      Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hbz : infDist ((b : SL(2, ℝ)) • z) (range (hyperbolicAxis γ hγ)) <
      Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    ∃ n : ℤ, b = γ ^ n := by
  by_contra hb
  obtain ⟨u, ⟨s, rfl⟩, hs⟩ := (Metric.infDist_lt_iff (range_nonempty _)).mp hz
  obtain ⟨v, ⟨t, rfl⟩, ht⟩ := (Metric.infDist_lt_iff (range_nonempty _)).mp hbz
  have hsep := simple_lift_collar_axis_separation Γ f hf F hF γ hend hγ b hb t s
  have htri := dist_triangle (hyperbolicAxis γ hγ t) ((b : SL(2, ℝ)) • z)
    ((b : SL(2, ℝ)) • hyperbolicAxis γ hγ s)
  rw [(isometry_smul ℍ (b : SL(2, ℝ))).dist_eq] at htri
  have ht' : dist (hyperbolicAxis γ hγ t) ((b : SL(2, ℝ)) • z) <
      Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) := by
    simpa only [dist_comm] using ht
  linarith

end WP.Geometry.HyperbolicCollar
